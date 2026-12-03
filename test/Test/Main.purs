module Test.Main where

import Prelude

import Control.Monad.ST (ST)
import Control.Monad.ST as ST
import Control.Monad.ST.Ref as STRef
import Data.Array as Array
import Data.Array.ST as STArray
import Data.Foldable (foldl, for_)
import Data.Identity (Identity(..))
import Data.Map (Map)
import Data.Map as Map
import Data.Maybe (Maybe(..))
import Data.Newtype (un)
import Data.Tuple.Nested (type (/\), (/\))
import Effect (Effect)
import Effect.Aff (launchAff_, throwError)
import Effect.Exception (error)
import Test.Spec (Spec, describe, it)
import Test.Spec.Assertions (shouldEqual)
import Test.Spec.Reporter (consoleReporter)
import Test.Spec.Runner (defaultConfig, evalSpecT)
import Test.Spec.Summary (successful)
import Yoga.ST.OrdMap (STOrdMap)
import Yoga.ST.OrdMap as OrdMap

main :: Effect Unit
main = launchAff_ do
  results <- un Identity (evalSpecT defaultConfig { exit = false } [ consoleReporter ] spec)
  unless (successful results) (throwError (error "Some tests failed"))

spec :: Spec Unit
spec = do
  describe "Yoga.ST.OrdMap" do
    it "finds shortest distances with Dijkstra's algorithm" do
      shortestDistances `shouldEqual` [ 0 /\ 0, 1 /\ 3, 2 /\ 1, 3 /\ 4, 4 /\ 7 ]

    it "keeps entries ordered by key" do
      ST.run (OrdMap.fromArray [ 3 /\ "c", 1 /\ "a", 2 /\ "b", 1 /\ "z" ] >>= OrdMap.toArray)
        `shouldEqual` [ 1 /\ "z", 2 /\ "b", 3 /\ "c" ]

    it "orders by a custom comparison" do
      ST.run (afterInserting (OrdMap.newBy (flip compare)) (Array.range 1 100) OrdMap.findMin)
        `shouldEqual` Just { key: 100, value: 100 }

    it "finds neighbouring keys" do
      let evens = Array.range 0 500 <#> (_ * 2)
      ST.run (afterInserting OrdMap.new evens (OrdMap.lookupLE 7)) `shouldEqual` Just { key: 6, value: 6 }
      ST.run (afterInserting OrdMap.new evens (OrdMap.lookupLT 6)) `shouldEqual` Just { key: 4, value: 4 }
      ST.run (afterInserting OrdMap.new evens (OrdMap.lookupGE 7)) `shouldEqual` Just { key: 8, value: 8 }
      ST.run (afterInserting OrdMap.new evens (OrdMap.lookupGT 8)) `shouldEqual` Just { key: 10, value: 10 }
      ST.run (afterInserting OrdMap.new evens (OrdMap.lookupLT 0)) `shouldEqual` Nothing
      ST.run (afterInserting OrdMap.new evens (OrdMap.lookupGT 1000)) `shouldEqual` Nothing

    it "folds a range of keys, both ends included" do
      ST.run (afterInserting OrdMap.new (Array.range 1 1000) (OrdMap.foldlRange { from: 10, to: 20 } (\sum key _ -> sum + key) 0))
        `shouldEqual` 165
      ST.run (afterInserting OrdMap.new (Array.range 1 1000) (OrdMap.foldlRange { from: 20, to: 10 } (\sum key _ -> sum + key) 0))
        `shouldEqual` 0

    it "folds in both directions" do
      ST.run (afterInserting OrdMap.new (Array.range 1 2000) (OrdMap.foldl (\keys key _ -> keys <> [ key ]) []))
        `shouldEqual` Array.range 1 2000
      ST.run (afterInserting OrdMap.new (Array.range 1 2000) (OrdMap.foldr (\key _ keys -> keys <> [ key ]) []))
        `shouldEqual` Array.reverse (Array.range 1 2000)

    it "converts to and from Data.Map" do
      let immutable = Map.fromFoldable (Array.range 1 300 <#> \key -> key /\ show key)
      ST.run (OrdMap.fromMap immutable >>= OrdMap.toMap) `shouldEqual` immutable

    it "drains smallest and largest first" do
      ST.run (afterInserting OrdMap.new (Array.range 1 1000) (drainWith OrdMap.popMin)) `shouldEqual` Array.range 1 1000
      ST.run (afterInserting OrdMap.new (Array.range 1 1000) (drainWith OrdMap.popMax)) `shouldEqual` Array.reverse (Array.range 1 1000)

    it "behaves like Data.Map over short random operation sequences" do
      for_ (Array.range 1 200) \seed -> do
        let operations = randomOperations { seed, count: 300, keyRange: 120 }
        ST.run (observeOrdMap operations) `shouldEqual` observeModel operations

    it "behaves like Data.Map while growing deep trees and deleting them down again" do
      for_ (Array.range 1 12) \seed -> do
        let operations = growThenShrink seed
        ST.run (observeOrdMap operations) `shouldEqual` observeModel operations

data Operation
  = Insert Int Int
  | InsertWith Int Int
  | Alter Int
  | Delete Int
  | Pop Int
  | Lookup Int
  | Member Int
  | Size
  | FindMin
  | FindMax
  | PopMin
  | PopMax
  | LookupLE Int
  | LookupLT Int
  | LookupGE Int
  | LookupGT Int
  | FoldRange Int Int
  | Entries

observeOrdMap :: forall r. Array Operation -> ST r (Array (Array Int))
observeOrdMap operations = do
  map <- OrdMap.new
  observations <- STArray.new
  ST.foreach operations \operation -> do
    observation <- observe map operation
    void (STArray.push observation observations)
  STArray.unsafeFreeze observations
  where
  observe :: STOrdMap r Int Int -> Operation -> ST r (Array Int)
  observe map = case _ of
    Insert key value -> map # OrdMap.insert key value <#> nothingObserved
    InsertWith key value -> map # OrdMap.insertWith (+) key value <#> nothingObserved
    Alter key -> map # OrdMap.alter alteration key <#> nothingObserved
    Delete key -> map # OrdMap.delete key <#> nothingObserved
    Pop key -> map # OrdMap.pop key <#> Array.fromFoldable
    Lookup key -> map # OrdMap.lookup key <#> Array.fromFoldable
    Member key -> map # OrdMap.member key <#> fromBoolean >>> Array.singleton
    Size -> map # OrdMap.size <#> Array.singleton
    FindMin -> map # OrdMap.findMin <#> fromEntry
    FindMax -> map # OrdMap.findMax <#> fromEntry
    PopMin -> map # OrdMap.popMin <#> fromEntry
    PopMax -> map # OrdMap.popMax <#> fromEntry
    LookupLE key -> map # OrdMap.lookupLE key <#> fromEntry
    LookupLT key -> map # OrdMap.lookupLT key <#> fromEntry
    LookupGE key -> map # OrdMap.lookupGE key <#> fromEntry
    LookupGT key -> map # OrdMap.lookupGT key <#> fromEntry
    FoldRange from to -> map # OrdMap.foldlRange { from, to } (\entries key value -> entries <> [ key, value ]) []
    Entries -> map # OrdMap.toArray <#> flattenEntries

observeModel :: Array Operation -> Array (Array Int)
observeModel operations = observationsOf (foldl step (Map.empty /\ []) operations)
  where
  observationsOf (_ /\ observations) = observations

  step (map /\ observations) operation = do
    let map' /\ observation = apply map operation
    map' /\ Array.snoc observations observation

  apply :: Map Int Int -> Operation -> Map Int Int /\ Array Int
  apply map = case _ of
    Insert key value -> Map.insert key value map /\ []
    InsertWith key value -> Map.insertWith (+) key value map /\ []
    Alter key -> Map.alter alteration key map /\ []
    Delete key -> Map.delete key map /\ []
    Pop key -> Map.delete key map /\ Array.fromFoldable (Map.lookup key map)
    Lookup key -> map /\ Array.fromFoldable (Map.lookup key map)
    Member key -> map /\ [ fromBoolean (Map.member key map) ]
    Size -> map /\ [ Map.size map ]
    FindMin -> map /\ fromEntry (Map.findMin map)
    FindMax -> map /\ fromEntry (Map.findMax map)
    PopMin -> withoutFound (Map.findMin map)
    PopMax -> withoutFound (Map.findMax map)
    LookupLE key -> map /\ fromEntry (Map.lookupLE key map)
    LookupLT key -> map /\ fromEntry (Map.lookupLT key map)
    LookupGE key -> map /\ fromEntry (Map.lookupGE key map)
    LookupGT key -> map /\ fromEntry (Map.lookupGT key map)
    FoldRange from to -> map /\ flattenEntries (Map.toUnfoldable (Map.filterKeys (\key -> key >= from && key <= to) map))
    Entries -> map /\ flattenEntries (Map.toUnfoldable map)
    where
    withoutFound found = case found of
      Just { key, value } -> Map.delete key map /\ [ key, value ]
      Nothing -> map /\ []

-- | Removes even values, increments odd ones, and adds missing keys.
alteration :: Maybe Int -> Maybe Int
alteration = case _ of
  Nothing -> Just 1
  Just value
    | value `mod` 2 == 0 -> Nothing
    | otherwise -> Just (value + 1)

randomOperations :: { seed :: Int, count :: Int, keyRange :: Int } -> Array Operation
randomOperations { seed, count, keyRange } = Array.range 1 count <#> \step -> operationFrom (randomInts (seed * 100003 + step) 3)
  where
  operationFrom randoms = do
    let kind = randomAt randoms 0 `mod` 40
    let key = randomAt randoms 1 `mod` keyRange
    let other = randomAt randoms 2 `mod` keyRange
    operationOfKind kind key other

  operationOfKind kind key other
    | kind < 10 = Insert key other
    | kind < 13 = InsertWith key other
    | kind < 15 = Alter key
    | kind < 21 = Delete key
    | kind < 23 = Pop key
    | kind < 26 = Lookup key
    | kind < 27 = Member key
    | kind < 28 = Size
    | kind < 29 = FindMin
    | kind < 30 = FindMax
    | kind < 31 = PopMin
    | kind < 32 = PopMax
    | kind < 33 = LookupLE key
    | kind < 34 = LookupLT key
    | kind < 35 = LookupGE key
    | kind < 36 = LookupGT key
    | kind < 38 = FoldRange key (key + other `mod` 15)
    | otherwise = Entries

-- | Thousands of inserts build a tree three or four levels deep; deleting
-- | most keys again forces borrowing and merging all the way to the root.
growThenShrink :: Int -> Array Operation
growThenShrink seed = inserts <> checks <> deletes <> checks <> randomOperations { seed, count: 2000, keyRange: 5000 } <> [ Entries ]
  where
  keys = randomInts seed 6000 <#> (_ `mod` 5000)
  inserts = keys <#> \key -> Insert key (key * 3)
  deletes = Array.take 5800 (Array.reverse keys) <#> Delete
  checks = [ Entries, Size, FindMin, FindMax, LookupGE 2500, LookupLT 2500 ]

-- | Park–Miller pseudo-random numbers via Schrage's method, which never
-- | overflows 32 bits and so agrees on every backend.
randomInts :: Int -> Int -> Array Int
randomInts seed count = Array.drop 1 (Array.scanl (\previous _ -> next previous) (start seed) (Array.replicate (count + 1) unit))
  where
  start value = 1 + (value * 7919) `mod` 2147483646
  next value = do
    let candidate = 16807 * (value `mod` 127773) - 2836 * (value / 127773)
    if candidate > 0 then candidate else candidate + 2147483647

randomAt :: Array Int -> Int -> Int
randomAt randoms position = case Array.index randoms position of
  Just random -> random
  Nothing -> 0

-- | Dijkstra's shortest paths from node 0. One map orders the nodes still to
-- | settle by tentative distance, another records the settled distances.
shortestDistances :: Array (Int /\ Int)
shortestDistances = ST.run do
  closestFirst <- OrdMap.new
  settled <- OrdMap.new
  closestFirst # OrdMap.insert (0 /\ 0) unit
  hasMore <- STRef.new true
  ST.while (STRef.read hasMore) do
    closest <- closestFirst # OrdMap.popMin
    case closest of
      Nothing -> void (STRef.write false hasMore)
      Just { key: distance /\ node } -> do
        alreadySettled <- settled # OrdMap.member node
        unless alreadySettled do
          settled # OrdMap.insert node distance
          for_ (edgesFrom node) \(neighbour /\ weight) ->
            closestFirst # OrdMap.insert ((distance + weight) /\ neighbour) unit
  OrdMap.toArray settled
  where
  edgesFrom node = Array.filter (\(from /\ _ /\ _) -> from == node) edges <#> \(_ /\ to /\ weight) -> to /\ weight
  edges = [ 0 /\ 1 /\ 4, 0 /\ 2 /\ 1, 2 /\ 1 /\ 2, 1 /\ 3 /\ 1, 2 /\ 3 /\ 5, 3 /\ 4 /\ 3 ]

afterInserting :: forall r a. ST r (STOrdMap r Int Int) -> Array Int -> (STOrdMap r Int Int -> ST r a) -> ST r a
afterInserting create keys inspect = do
  map <- create
  ST.foreach keys \key -> map # OrdMap.insert key key
  inspect map

drainWith :: forall r. (STOrdMap r Int Int -> ST r (Maybe { key :: Int, value :: Int })) -> STOrdMap r Int Int -> ST r (Array Int)
drainWith popNext map = do
  drained <- STArray.new
  hasMore <- STRef.new true
  ST.while (STRef.read hasMore) do
    next <- popNext map
    case next of
      Just { key } -> void (STArray.push key drained)
      Nothing -> void (STRef.write false hasMore)
  STArray.unsafeFreeze drained

fromEntry :: Maybe { key :: Int, value :: Int } -> Array Int
fromEntry = case _ of
  Just { key, value } -> [ key, value ]
  Nothing -> []

flattenEntries :: Array (Int /\ Int) -> Array Int
flattenEntries entries = entries >>= \(key /\ value) -> [ key, value ]

nothingObserved :: Unit -> Array Int
nothingObserved _ = []

fromBoolean :: Boolean -> Int
fromBoolean isTrue = if isTrue then 1 else 0
