# purescript-yoga-st-ordmap

A mutable ordered map for the `ST` monad. Like `Data.Map`, but you change it in place.

It's pure PureScript (no FFI), so it runs on every backend. Under the hood it's a B-tree with up to 31 keys per node, which is friendlier to CPU caches than a binary tree.

## Installation

```
spago install yoga-st-ordmap
```

## Usage

Dijkstra's shortest paths, with one map ordering what to visit next by distance and another holding the distances we're sure about:

```purescript
import Yoga.ST.OrdMap as OrdMap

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
```

The map always comes last, so calls read nicely with `#`.

In `Effect`, wrap calls in `liftST`.

## API

- Creating: `new` (uses `Ord`), `newBy` (your own comparison), `fromArray`, `fromMap`
- Changing: `insert`, `insertWith`, `alter`, `delete`, `pop`, `popMin`, `popMax`
- Asking: `lookup`, `member`, `size`, `isEmpty`, `findMin`, `findMax`, `lookupLE`, `lookupLT`, `lookupGE`, `lookupGT`
- Walking in key order: `foldl`, `foldr`, `foldlRange { from, to }`, `forEach`, `toArray`, `toMap`

Entries come back as `{ key, value }` records, the same as `Data.Map.findMin` and friends.

## Good to know

- With the Go backend (googoo), a `Data.Map` with `Int` keys that's only ever used by one owner already gets compiled to an in-place B-tree, and that's faster than this. Reach for `STOrdMap` when your keys aren't `Int`s, when you need a custom ordering, or when you're on the JavaScript backend.
- Removed entries can stay reachable from unused slots of their old node until those slots get reused.
