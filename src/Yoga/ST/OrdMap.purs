-- | A mutable ordered map, kept as an in-memory B-tree.
-- |
-- | Each node holds up to 31 keys side by side, so a lookup touches a handful
-- | of nodes and binary-searches inside each, which is kinder to CPU caches
-- | than a binary tree with one key per node.
-- |
-- | All nodes live in a few flat `STArray`s indexed by node number: creating a
-- | node appends to them, and deleted nodes are recycled.
module Yoga.ST.OrdMap
  ( STOrdMap
  , new
  , newBy
  , fromArray
  , fromMap
  , insert
  , insertWith
  , alter
  , delete
  , pop
  , lookup
  , member
  , size
  , isEmpty
  , findMin
  , findMax
  , popMin
  , popMax
  , lookupLE
  , lookupLT
  , lookupGE
  , lookupGT
  , foldl
  , foldr
  , foldlRange
  , forEach
  , toArray
  , toMap
  ) where

import Prelude

import Control.Monad.ST (ST)
import Control.Monad.ST as ST
import Control.Monad.ST.Ref (STRef)
import Control.Monad.ST.Ref as STRef
import Data.Array.ST (STArray)
import Data.Array.ST as STArray
import Data.Array.ST.Partial as Unchecked
import Data.Foldable as Foldable
import Data.FoldableWithIndex (forWithIndex_)
import Data.Int.Bits (shr)
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..))
import Data.Tuple.Nested (type (/\), (/\))
import Partial.Unsafe (unsafePartial)

-- | A mutable map from `k` to `v`, ordered by the comparison it was created
-- | with.
newtype STOrdMap r k v = STOrdMap (Tree r k v)

-- | The B-tree behind a map.
-- |
-- | Node `n` keeps its keys and values in slots `n * maxKeys ..` of `keys` and
-- | `values`, its children in slots `n * maxChildren ..` of `children`, and
-- | how many keys it holds in `keyCounts`. Slots beyond a node's key count
-- | are leftovers and never read.
type Tree r k v =
  { order :: k -> k -> Ordering
  , keys :: STArray r k
  , values :: STArray r v
  , children :: STArray r Int
  , keyCounts :: STArray r Int
  , leaves :: STArray r Boolean
  , freeNodes :: STArray r Int
  , root :: STRef r Int
  , entryCount :: STRef r Int
  }

-- | An empty map ordered by the key type's `Ord` instance.
new :: forall r k v. Ord k => ST r (STOrdMap r k v)
new = newBy compare

-- | An empty map ordered by the given comparison.
newBy :: forall r k v. (k -> k -> Ordering) -> ST r (STOrdMap r k v)
newBy order = do
  keys <- STArray.new
  values <- STArray.new
  children <- STArray.new
  keyCounts <- STArray.new
  leaves <- STArray.new
  freeNodes <- STArray.new
  root <- STRef.new noNode
  entryCount <- STRef.new 0
  pure (STOrdMap { order, keys, values, children, keyCounts, leaves, freeNodes, root, entryCount })

-- | A map holding the given entries; later entries win over earlier ones with
-- | the same key.
fromArray :: forall r k v. Ord k => Array (k /\ v) -> ST r (STOrdMap r k v)
fromArray entries = do
  map <- new
  ST.foreach entries \(key /\ value) -> map # insert key value
  pure map

-- | A mutable copy of an immutable map.
fromMap :: forall r k v. Ord k => Map k v -> ST r (STOrdMap r k v)
fromMap immutable = do
  map <- new
  forWithIndex_ immutable \key value -> map # insert key value
  pure map

-- | Adds an entry, replacing the value of an existing key.
insert :: forall r k v. k -> v -> STOrdMap r k v -> ST r Unit
insert = insertWith \_ replacement -> replacement

-- | Adds an entry; for an existing key, the new value is
-- | `combine existingValue value`.
insertWith :: forall r k v. (v -> v -> v) -> k -> v -> STOrdMap r k v -> ST r Unit
insertWith combine key value (STOrdMap tree) = do
  root <- STRef.read tree.root
  if root == noNode then plantRoot
  else do
    rootCount <- keyCountOf tree root
    start <- if rootCount == maxKeys then growRoot root else pure root
    insertBelow start
  where
  plantRoot = do
    leaf <- allocateNode tree true key value
    writeEntry tree leaf 0 key value
    setKeyCount tree leaf 1
    _ <- STRef.write leaf tree.root
    void (STRef.write 1 tree.entryCount)

  growRoot oldRoot = do
    newRoot <- allocateNode tree false key value
    setChild tree newRoot 0 oldRoot
    splitChild tree newRoot 0
    _ <- STRef.write newRoot tree.root
    pure newRoot

  -- Every node visited here has room for one more key, so a split of a full
  -- child always has somewhere to put the key it pushes up.
  insertBelow node = do
    position <- searchNode tree key node
    if wasFound position then combineValueAt node position
    else do
      leaf <- isLeaf tree node
      if leaf then insertIntoLeaf node (insertionPointOf position)
      else descendInto node (insertionPointOf position)

  descendInto node index = do
    child <- childOf tree node index
    childCount <- keyCountOf tree child
    if childCount < maxKeys then insertBelow child
    else do
      splitChild tree node index
      promoted <- keyAt tree node index
      case tree.order key promoted of
        EQ -> combineValueAt node index
        LT -> insertBelow child
        GT -> childOf tree node (index + 1) >>= insertBelow

  combineValueAt node index = do
    existing <- valueAt tree node index
    writeAt tree.values (keySlot node index) (combine existing value)

  insertIntoLeaf node index = do
    count <- keyCountOf tree node
    shiftEntriesRight tree node index count
    writeEntry tree node index key value
    setKeyCount tree node (count + 1)
    void (STRef.modify (_ + 1) tree.entryCount)

-- | Changes, adds or removes the entry for a key, like `Data.Map.alter`.
alter :: forall r k v. (Maybe v -> Maybe v) -> k -> STOrdMap r k v -> ST r Unit
alter change key map = do
  existing <- map # lookup key
  case change existing of
    Just value -> map # insert key value
    Nothing -> map # delete key

-- | Removes the entry for a key, if there is one.
delete :: forall r k v. k -> STOrdMap r k v -> ST r Unit
delete key map = void (map # pop key)

-- | Removes the entry for a key, returning its value.
pop :: forall r k v. k -> STOrdMap r k v -> ST r (Maybe v)
pop key map@(STOrdMap tree) = do
  existing <- map # lookup key
  case existing of
    Nothing -> pure Nothing
    Just _ -> do
      removePresent tree key
      pure existing

-- | The value for a key.
lookup :: forall r k v. k -> STOrdMap r k v -> ST r (Maybe v)
lookup key (STOrdMap tree) = STRef.read tree.root >>= descend
  where
  descend node
    | node == noNode = pure Nothing
    | otherwise = do
        position <- searchNode tree key node
        if wasFound position then Just <$> valueAt tree node position
        else do
          leaf <- isLeaf tree node
          if leaf then pure Nothing
          else childOf tree node (insertionPointOf position) >>= descend

-- | Whether the map has an entry for the key.
member :: forall r k v. k -> STOrdMap r k v -> ST r Boolean
member key map = do
  found <- map # lookup key
  pure case found of
    Just _ -> true
    Nothing -> false

-- | The number of entries.
size :: forall r k v. STOrdMap r k v -> ST r Int
size (STOrdMap tree) = STRef.read tree.entryCount

isEmpty :: forall r k v. STOrdMap r k v -> ST r Boolean
isEmpty map = (_ == 0) <$> size map

-- | The entry with the smallest key.
findMin :: forall r k v. STOrdMap r k v -> ST r (Maybe { key :: k, value :: v })
findMin (STOrdMap tree) = do
  root <- STRef.read tree.root
  if root == noNode then pure Nothing
  else do
    leaf <- leftmostLeaf tree root
    Just <$> entryAt tree leaf 0

-- | The entry with the largest key.
findMax :: forall r k v. STOrdMap r k v -> ST r (Maybe { key :: k, value :: v })
findMax (STOrdMap tree) = do
  root <- STRef.read tree.root
  if root == noNode then pure Nothing
  else do
    leaf <- rightmostLeaf tree root
    count <- keyCountOf tree leaf
    Just <$> entryAt tree leaf (count - 1)

-- | Removes and returns the entry with the smallest key.
popMin :: forall r k v. STOrdMap r k v -> ST r (Maybe { key :: k, value :: v })
popMin map = map # findMin >>= removeFound map

-- | Removes and returns the entry with the largest key.
popMax :: forall r k v. STOrdMap r k v -> ST r (Maybe { key :: k, value :: v })
popMax map = map # findMax >>= removeFound map

-- | The entry with the largest key at most the given one.
lookupLE :: forall r k v. k -> STOrdMap r k v -> ST r (Maybe { key :: k, value :: v })
lookupLE = nearestBelow { inclusive: true }

-- | The entry with the largest key below the given one.
lookupLT :: forall r k v. k -> STOrdMap r k v -> ST r (Maybe { key :: k, value :: v })
lookupLT = nearestBelow { inclusive: false }

-- | The entry with the smallest key at least the given one.
lookupGE :: forall r k v. k -> STOrdMap r k v -> ST r (Maybe { key :: k, value :: v })
lookupGE = nearestAbove { inclusive: true }

-- | The entry with the smallest key above the given one.
lookupGT :: forall r k v. k -> STOrdMap r k v -> ST r (Maybe { key :: k, value :: v })
lookupGT = nearestAbove { inclusive: false }

-- | Folds over the entries, smallest key first.
foldl :: forall r k v accumulator. (accumulator -> k -> v -> accumulator) -> accumulator -> STOrdMap r k v -> ST r accumulator
foldl step initial (STOrdMap tree) = do
  root <- STRef.read tree.root
  if root == noNode then pure initial else foldNode root initial
  where
  foldNode node accumulator = do
    count <- keyCountOf tree node
    leaf <- isLeaf tree node
    if leaf then foldEntries node count 0 accumulator
    else foldChildren node count 0 accumulator

  foldEntries node count index accumulator
    | index >= count = pure accumulator
    | otherwise = do
        key <- keyAt tree node index
        value <- valueAt tree node index
        foldEntries node count (index + 1) (step accumulator key value)

  foldChildren node count index accumulator = do
    child <- childOf tree node index
    afterChild <- foldNode child accumulator
    if index >= count then pure afterChild
    else do
      key <- keyAt tree node index
      value <- valueAt tree node index
      foldChildren node count (index + 1) (step afterChild key value)

-- | Folds over the entries, largest key first.
foldr :: forall r k v accumulator. (k -> v -> accumulator -> accumulator) -> accumulator -> STOrdMap r k v -> ST r accumulator
foldr step initial (STOrdMap tree) = do
  root <- STRef.read tree.root
  if root == noNode then pure initial else foldNode root initial
  where
  foldNode node accumulator = do
    count <- keyCountOf tree node
    leaf <- isLeaf tree node
    if leaf then foldEntries node (count - 1) accumulator
    else foldChildren node count accumulator

  foldEntries node index accumulator
    | index < 0 = pure accumulator
    | otherwise = do
        key <- keyAt tree node index
        value <- valueAt tree node index
        foldEntries node (index - 1) (step key value accumulator)

  foldChildren node index accumulator = do
    child <- childOf tree node index
    afterChild <- foldNode child accumulator
    if index == 0 then pure afterChild
    else do
      key <- keyAt tree node (index - 1)
      value <- valueAt tree node (index - 1)
      foldChildren node (index - 1) (step key value afterChild)

-- | Folds over the entries with keys from `from` to `to`, both included,
-- | smallest key first. Only the nodes overlapping the range are visited.
foldlRange :: forall r k v accumulator. { from :: k, to :: k } -> (accumulator -> k -> v -> accumulator) -> accumulator -> STOrdMap r k v -> ST r accumulator
foldlRange { from, to } step initial (STOrdMap tree) = do
  root <- STRef.read tree.root
  if root == noNode then pure initial else accumulatorOf <$> foldNode root initial
  where
  accumulatorOf (accumulator /\ _) = accumulator

  -- Returns the accumulator and whether the fold may continue to the right.
  foldNode node accumulator = do
    count <- keyCountOf tree node
    leaf <- isLeaf tree node
    position <- searchNode tree from node
    foldFrom node count leaf (startOf position) accumulator

  startOf position = if wasFound position then position else insertionPointOf position

  foldFrom node count leaf index accumulator = do
    afterChild /\ mayContinue <-
      if leaf then pure (accumulator /\ true)
      else childOf tree node index >>= \child -> foldNode child accumulator
    if not mayContinue || index >= count then pure (afterChild /\ mayContinue)
    else do
      key <- keyAt tree node index
      if tree.order key to == GT then pure (afterChild /\ false)
      else do
        value <- valueAt tree node index
        foldFrom node count leaf (index + 1) (step afterChild key value)

-- | Runs the action on every entry, smallest key first.
forEach :: forall r k v. (k -> v -> ST r Unit) -> STOrdMap r k v -> ST r Unit
forEach action (STOrdMap tree) = do
  root <- STRef.read tree.root
  when (root /= noNode) (visitNode root)
  where
  visitNode node = do
    count <- keyCountOf tree node
    leaf <- isLeaf tree node
    if leaf then visitEntries node count 0 else visitChildren node count 0

  visitEntries node count index =
    when (index < count) do
      key <- keyAt tree node index
      value <- valueAt tree node index
      action key value
      visitEntries node count (index + 1)

  visitChildren node count index = do
    childOf tree node index >>= visitNode
    when (index < count) do
      key <- keyAt tree node index
      value <- valueAt tree node index
      action key value
      visitChildren node count (index + 1)

-- | Every entry, smallest key first.
toArray :: forall r k v. STOrdMap r k v -> ST r (Array (k /\ v))
toArray map = do
  entries <- STArray.new
  map # forEach \key value -> void (STArray.push (key /\ value) entries)
  STArray.unsafeFreeze entries

-- | An immutable copy.
toMap :: forall r k v. Ord k => STOrdMap r k v -> ST r (Map k v)
toMap map = Map.fromFoldable <$> toArray map

-- Searching ------------------------------------------------------------------

-- | Binary search for a key among a node's keys.
-- |
-- | A found key's index is returned as is; a missing key comes back as
-- | `-(insertionPoint + 1)`, see `wasFound` and `insertionPointOf`.
searchNode :: forall r k v. Tree r k v -> k -> Int -> ST r Int
searchNode tree key node = do
  count <- keyCountOf tree node
  narrow 0 count
  where
  narrow low high
    | low >= high = pure (-low - 1)
    | otherwise = do
        let middle = (low + high) `shr` 1
        middleKey <- keyAt tree node middle
        case tree.order key middleKey of
          EQ -> pure middle
          LT -> narrow low middle
          GT -> narrow (middle + 1) high

wasFound :: Int -> Boolean
wasFound position = position >= 0

insertionPointOf :: Int -> Int
insertionPointOf position = -position - 1

-- | The entry with the smallest key above (or, when inclusive, equal to) the
-- | given one: descend, remembering the last key seen that qualifies.
nearestAbove :: forall r k v. { inclusive :: Boolean } -> k -> STOrdMap r k v -> ST r (Maybe { key :: k, value :: v })
nearestAbove { inclusive } key (STOrdMap tree) = STRef.read tree.root >>= descend noNode 0
  where
  descend bestNode bestIndex node
    | node == noNode = answerAt tree bestNode bestIndex
    | otherwise = do
        position <- searchNode tree key node
        if inclusive && wasFound position then answerAt tree node position
        else do
          let firstAbove = if wasFound position then position + 1 else insertionPointOf position
          count <- keyCountOf tree node
          leaf <- isLeaf tree node
          let bestNode' /\ bestIndex' = if firstAbove < count then node /\ firstAbove else bestNode /\ bestIndex
          if leaf then answerAt tree bestNode' bestIndex'
          else childOf tree node firstAbove >>= descend bestNode' bestIndex'

-- | The entry with the largest key below (or, when inclusive, equal to) the
-- | given one.
nearestBelow :: forall r k v. { inclusive :: Boolean } -> k -> STOrdMap r k v -> ST r (Maybe { key :: k, value :: v })
nearestBelow { inclusive } key (STOrdMap tree) = STRef.read tree.root >>= descend noNode 0
  where
  descend bestNode bestIndex node
    | node == noNode = answerAt tree bestNode bestIndex
    | otherwise = do
        position <- searchNode tree key node
        if inclusive && wasFound position then answerAt tree node position
        else do
          let childBetween = if wasFound position then position else insertionPointOf position
          let lastBelow = childBetween - 1
          leaf <- isLeaf tree node
          let bestNode' /\ bestIndex' = if lastBelow >= 0 then node /\ lastBelow else bestNode /\ bestIndex
          if leaf then answerAt tree bestNode' bestIndex'
          else childOf tree node childBetween >>= descend bestNode' bestIndex'

answerAt :: forall r k v. Tree r k v -> Int -> Int -> ST r (Maybe { key :: k, value :: v })
answerAt tree node index
  | node == noNode = pure Nothing
  | otherwise = Just <$> entryAt tree node index

leftmostLeaf :: forall r k v. Tree r k v -> Int -> ST r Int
leftmostLeaf tree node = do
  leaf <- isLeaf tree node
  if leaf then pure node else childOf tree node 0 >>= leftmostLeaf tree

rightmostLeaf :: forall r k v. Tree r k v -> Int -> ST r Int
rightmostLeaf tree node = do
  leaf <- isLeaf tree node
  if leaf then pure node
  else do
    count <- keyCountOf tree node
    childOf tree node count >>= rightmostLeaf tree

-- Growing --------------------------------------------------------------------

-- | Splits the full child at `index` of `parent` in two, moving its middle
-- | entry up into `parent`, which must have room for it.
splitChild :: forall r k v. Tree r k v -> Int -> Int -> ST r Unit
splitChild tree parent index = do
  full <- childOf tree parent index
  leaf <- isLeaf tree full
  middleKey <- keyAt tree full minKeys
  middleValue <- valueAt tree full minKeys
  sibling <- allocateNode tree leaf middleKey middleValue
  copyEntries tree { from: full, fromIndex: minKeys + 1, to: sibling, toIndex: 0, count: minKeys }
  unless leaf do
    copyChildren tree { from: full, fromIndex: minKeys + 1, to: sibling, toIndex: 0, count: minKeys + 1 }
  setKeyCount tree full minKeys
  setKeyCount tree sibling minKeys
  parentCount <- keyCountOf tree parent
  shiftEntriesRight tree parent index parentCount
  shiftChildrenRight tree parent (index + 1) (parentCount + 1)
  writeEntry tree parent index middleKey middleValue
  setChild tree parent (index + 1) sibling
  setKeyCount tree parent (parentCount + 1)

-- Shrinking ------------------------------------------------------------------

-- | Removes a key known to be in the subtree under `node`, which (unless it
-- | is the root) has more than the minimum number of keys.
removeBelow :: forall r k v. Tree r k v -> k -> Int -> ST r Unit
removeBelow tree key node = do
  position <- searchNode tree key node
  leaf <- isLeaf tree node
  if wasFound position then
    if leaf then removeFromLeaf tree node position
    else replaceWithNeighbour position
  else when (not leaf) do
    child <- prepareChildForRemoval tree node (insertionPointOf position)
    removeBelow tree key child
  where
  -- An internal key is replaced by its predecessor or successor, which is
  -- then removed from a leaf further down.
  replaceWithNeighbour index = do
    left <- childOf tree node index
    right <- childOf tree node (index + 1)
    leftCount <- keyCountOf tree left
    rightCount <- keyCountOf tree right
    if leftCount > minKeys then do
      predecessorLeaf <- rightmostLeaf tree left
      predecessorIndex <- (_ - 1) <$> keyCountOf tree predecessorLeaf
      replaced <- moveEntry predecessorLeaf predecessorIndex index
      removeBelow tree replaced left
    else if rightCount > minKeys then do
      successorLeaf <- leftmostLeaf tree right
      replaced <- moveEntry successorLeaf 0 index
      removeBelow tree replaced right
    else do
      mergeChildren tree node index
      removeBelow tree key left

  moveEntry fromNode fromIndex toIndex = do
    movedKey <- keyAt tree fromNode fromIndex
    movedValue <- valueAt tree fromNode fromIndex
    writeEntry tree node toIndex movedKey movedValue
    pure movedKey

-- | Makes sure the child at `index` has a key to spare before descending into
-- | it, by borrowing from a sibling or merging with one. Returns the node that
-- | now covers that child's keys.
prepareChildForRemoval :: forall r k v. Tree r k v -> Int -> Int -> ST r Int
prepareChildForRemoval tree parent index = do
  child <- childOf tree parent index
  childCount <- keyCountOf tree child
  if childCount > minKeys then pure child
  else do
    parentCount <- keyCountOf tree parent
    leftCount <- if index > 0 then childOf tree parent (index - 1) >>= keyCountOf tree else pure 0
    rightCount <- if index < parentCount then childOf tree parent (index + 1) >>= keyCountOf tree else pure 0
    if leftCount > minKeys then borrowFromLeft tree parent index $> child
    else if rightCount > minKeys then borrowFromRight tree parent index $> child
    else if index < parentCount then mergeChildren tree parent index $> child
    else mergeChildren tree parent (index - 1) *> childOf tree parent (index - 1)

-- | Rotates the left sibling's last entry through the parent into the child.
borrowFromLeft :: forall r k v. Tree r k v -> Int -> Int -> ST r Unit
borrowFromLeft tree parent index = do
  child <- childOf tree parent index
  left <- childOf tree parent (index - 1)
  childCount <- keyCountOf tree child
  leftCount <- keyCountOf tree left
  leaf <- isLeaf tree child
  shiftEntriesRight tree child 0 childCount
  copyEntries tree { from: parent, fromIndex: index - 1, to: child, toIndex: 0, count: 1 }
  copyEntries tree { from: left, fromIndex: leftCount - 1, to: parent, toIndex: index - 1, count: 1 }
  unless leaf do
    shiftChildrenRight tree child 0 (childCount + 1)
    copyChildren tree { from: left, fromIndex: leftCount, to: child, toIndex: 0, count: 1 }
  setKeyCount tree child (childCount + 1)
  setKeyCount tree left (leftCount - 1)

-- | Rotates the right sibling's first entry through the parent into the child.
borrowFromRight :: forall r k v. Tree r k v -> Int -> Int -> ST r Unit
borrowFromRight tree parent index = do
  child <- childOf tree parent index
  right <- childOf tree parent (index + 1)
  childCount <- keyCountOf tree child
  rightCount <- keyCountOf tree right
  leaf <- isLeaf tree child
  copyEntries tree { from: parent, fromIndex: index, to: child, toIndex: childCount, count: 1 }
  copyEntries tree { from: right, fromIndex: 0, to: parent, toIndex: index, count: 1 }
  shiftEntriesLeft tree right 0 rightCount
  unless leaf do
    copyChildren tree { from: right, fromIndex: 0, to: child, toIndex: childCount + 1, count: 1 }
    shiftChildrenLeft tree right 0 (rightCount + 1)
  setKeyCount tree child (childCount + 1)
  setKeyCount tree right (rightCount - 1)

-- | Merges the children at `index` and `index + 1`, together with the parent
-- | entry between them, into the left one, and recycles the right one.
mergeChildren :: forall r k v. Tree r k v -> Int -> Int -> ST r Unit
mergeChildren tree parent index = do
  left <- childOf tree parent index
  right <- childOf tree parent (index + 1)
  leftCount <- keyCountOf tree left
  rightCount <- keyCountOf tree right
  leaf <- isLeaf tree left
  copyEntries tree { from: parent, fromIndex: index, to: left, toIndex: leftCount, count: 1 }
  copyEntries tree { from: right, fromIndex: 0, to: left, toIndex: leftCount + 1, count: rightCount }
  unless leaf do
    copyChildren tree { from: right, fromIndex: 0, to: left, toIndex: leftCount + 1, count: rightCount + 1 }
  setKeyCount tree left (leftCount + 1 + rightCount)
  parentCount <- keyCountOf tree parent
  shiftEntriesLeft tree parent index parentCount
  shiftChildrenLeft tree parent (index + 1) (parentCount + 1)
  setKeyCount tree parent (parentCount - 1)
  void (STArray.push right tree.freeNodes)

removeFromLeaf :: forall r k v. Tree r k v -> Int -> Int -> ST r Unit
removeFromLeaf tree leaf index = do
  count <- keyCountOf tree leaf
  shiftEntriesLeft tree leaf index count
  setKeyCount tree leaf (count - 1)

-- | Replaces a root left without keys by its only child, or by nothing.
shrinkRoot :: forall r k v. Tree r k v -> ST r Unit
shrinkRoot tree = do
  root <- STRef.read tree.root
  count <- keyCountOf tree root
  when (count == 0) do
    leaf <- isLeaf tree root
    newRoot <- if leaf then pure noNode else childOf tree root 0
    _ <- STRef.write newRoot tree.root
    void (STArray.push root tree.freeNodes)

removeFound :: forall r k v. STOrdMap r k v -> Maybe { key :: k, value :: v } -> ST r (Maybe { key :: k, value :: v })
removeFound (STOrdMap tree) found = do
  Foldable.for_ found \{ key } -> removePresent tree key
  pure found

-- | Removes a key known to be in the map.
removePresent :: forall r k v. Tree r k v -> k -> ST r Unit
removePresent tree key = do
  root <- STRef.read tree.root
  removeBelow tree key root
  shrinkRoot tree
  void (STRef.modify (_ - 1) tree.entryCount)

-- Node storage ---------------------------------------------------------------

maxKeys :: Int
maxKeys = 31

maxChildren :: Int
maxChildren = maxKeys + 1

-- | Every node but the root keeps at least this many keys.
minKeys :: Int
minKeys = maxKeys `shr` 1

noNode :: Int
noNode = -1

keySlot :: Int -> Int -> Int
keySlot node index = node * maxKeys + index

childSlot :: Int -> Int -> Int
childSlot node index = node * maxChildren + index

-- | A node without keys, recycled or appended. The filler entry occupies its
-- | slots until real entries arrive, since an `STArray` cannot hold gaps.
allocateNode :: forall r k v. Tree r k v -> Boolean -> k -> v -> ST r Int
allocateNode tree leaf fillerKey fillerValue = do
  recycled <- STArray.pop tree.freeNodes
  node <- case recycled of
    Just node -> pure node
    Nothing -> appendNode
  setKeyCount tree node 0
  writeAt tree.leaves node leaf
  pure node
  where
  appendNode = do
    node <- STArray.length tree.keyCounts
    _ <- STArray.push 0 tree.keyCounts
    _ <- STArray.push leaf tree.leaves
    ST.for 0 maxKeys \_ -> do
      _ <- STArray.push fillerKey tree.keys
      void (STArray.push fillerValue tree.values)
    ST.for 0 maxChildren \_ -> void (STArray.push noNode tree.children)
    pure node

type Copy = { from :: Int, fromIndex :: Int, to :: Int, toIndex :: Int, count :: Int }

copyEntries :: forall r k v. Tree r k v -> Copy -> ST r Unit
copyEntries tree { from, fromIndex, to, toIndex, count } =
  ST.for 0 count \offset -> do
    key <- keyAt tree from (fromIndex + offset)
    value <- valueAt tree from (fromIndex + offset)
    writeEntry tree to (toIndex + offset) key value

copyChildren :: forall r k v. Tree r k v -> Copy -> ST r Unit
copyChildren tree { from, fromIndex, to, toIndex, count } =
  ST.for 0 count \offset -> do
    child <- childOf tree from (fromIndex + offset)
    setChild tree to (toIndex + offset) child

-- | Moves the entries `from .. count - 1` one slot to the right.
shiftEntriesRight :: forall r k v. Tree r k v -> Int -> Int -> Int -> ST r Unit
shiftEntriesRight tree node from count = move (count - 1)
  where
  move index = when (index >= from) do
    keyAt tree node index >>= writeAt tree.keys (keySlot node (index + 1))
    valueAt tree node index >>= writeAt tree.values (keySlot node (index + 1))
    move (index - 1)

-- | Moves the entries `from + 1 .. count - 1` one slot to the left,
-- | overwriting the entry at `from`.
shiftEntriesLeft :: forall r k v. Tree r k v -> Int -> Int -> Int -> ST r Unit
shiftEntriesLeft tree node from count =
  copyEntries tree { from: node, fromIndex: from + 1, to: node, toIndex: from, count: count - from - 1 }

shiftChildrenRight :: forall r k v. Tree r k v -> Int -> Int -> Int -> ST r Unit
shiftChildrenRight tree node from count = move (count - 1)
  where
  move index = when (index >= from) do
    childOf tree node index >>= setChild tree node (index + 1)
    move (index - 1)

shiftChildrenLeft :: forall r k v. Tree r k v -> Int -> Int -> Int -> ST r Unit
shiftChildrenLeft tree node from count =
  copyChildren tree { from: node, fromIndex: from + 1, to: node, toIndex: from, count: count - from - 1 }

keyAt :: forall r k v. Tree r k v -> Int -> Int -> ST r k
keyAt tree node index = readAt tree.keys (keySlot node index)

valueAt :: forall r k v. Tree r k v -> Int -> Int -> ST r v
valueAt tree node index = readAt tree.values (keySlot node index)

entryAt :: forall r k v. Tree r k v -> Int -> Int -> ST r { key :: k, value :: v }
entryAt tree node index = do
  key <- keyAt tree node index
  value <- valueAt tree node index
  pure { key, value }

writeEntry :: forall r k v. Tree r k v -> Int -> Int -> k -> v -> ST r Unit
writeEntry tree node index key value = do
  writeAt tree.keys (keySlot node index) key
  writeAt tree.values (keySlot node index) value

childOf :: forall r k v. Tree r k v -> Int -> Int -> ST r Int
childOf tree node index = readAt tree.children (childSlot node index)

setChild :: forall r k v. Tree r k v -> Int -> Int -> Int -> ST r Unit
setChild tree node index child = writeAt tree.children (childSlot node index) child

keyCountOf :: forall r k v. Tree r k v -> Int -> ST r Int
keyCountOf tree node = readAt tree.keyCounts node

setKeyCount :: forall r k v. Tree r k v -> Int -> Int -> ST r Unit
setKeyCount tree node count = writeAt tree.keyCounts node count

isLeaf :: forall r k v. Tree r k v -> Int -> ST r Boolean
isLeaf tree node = readAt tree.leaves node

-- | Reads an index the caller knows to be in bounds.
readAt :: forall r a. STArray r a -> Int -> ST r a
readAt array index = unsafePartial (Unchecked.peek index array)

-- | Writes an index the caller knows to be in bounds.
writeAt :: forall r a. STArray r a -> Int -> a -> ST r Unit
writeAt array index value = unsafePartial (Unchecked.poke index value array)
