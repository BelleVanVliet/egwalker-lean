import EgWalker

open EgWalker

/-!
Executable regression runner for the basic and optimized replay engines.
`lake exe egwalker` returns a nonzero exit status if a regression fails.
The examples here are small local behavior checks, not correctness proofs.
-/

private def checkReplay (name : String) (graph : EventGraph)
    (expected : Option Document) : IO Unit := do
  let actual := replayEgWalker graph
  if actual == expected then
    IO.println s!"PASS {name}"
  else
    throw (IO.userError s!"FAIL {name}: expected {reprStr expected}, got {reprStr actual}")

private def checkSameResult (name : String)
    (first second : EventGraph) : IO Unit := do
  if replayEgWalker first == replayEgWalker second then
    IO.println s!"PASS {name}"
  else
    throw (IO.userError s!"FAIL {name}: replay depends on input event-list order")

private def checkOptimized (name : String) (graph : EventGraph) (minCritical : Nat) : IO Unit := do
  let n := criticalCount graph
  if replayOpt graph == replayEgWalker graph && replayOptTagged graph == replayEgWalkerTagged graph
      && replayOptFast graph == replayEgWalker graph && replayOptMemo graph == replayEgWalker graph
      && n ≥ minCritical then
    IO.println s!"PASS optimized = basic: {name} ({n} critical versions cleared)"
  else
    throw (IO.userError s!"FAIL optimized replay differs or too few critical versions: {name}")

/-- All orderings of a small list (local helper; core Lean has no `List.permutations`). -/
private partial def allOrders {α} : List α → List (List α)
  | [] => [[]]
  | l => (List.range l.length).flatMap (fun i =>
      match l[i]? with
      | none => []
      | some x => (allOrders (l.eraseIdx i)).map (x :: ·))

/-- Exhaustive runtime instance of `replay_input_permutation` and its optimized
    corollaries: every reordering of the input list gives the same tagged result
    (including the same failure). The theorem is the proof; this is a smoke test. -/
private def checkAllInputOrders (name : String) (graph : EventGraph) : IO Unit := do
  let expected := replayEgWalkerTagged graph
  let orders := allOrders graph
  for g in orders do
    if replayEgWalkerTagged g != expected || replayOptTagged g != expected ||
        replayFastTagged g != expected then
      throw (IO.userError s!"FAIL input permutation: {name}")
  IO.println s!"PASS all {orders.length} input orders agree: {name}"

def main : IO Unit := do
  checkReplay "empty history" [] (some [])
  checkReplay "sequential insertion and deletion" sequentialExample (some ['c', 't'])
  checkReplay "concurrent insertion and deletion" concurrentDeletionExample (some ['X'])
  checkReplay "two concurrent deletes" doubleDeleteExample (some [])
  checkReplay "invalid edit index" invalidIndexExample none
  checkReplay "missing causal parent" missingParentExample none
  checkReplay "duplicate event ID" repeatedIdExample none
  checkReplay "causal cycle" cyclicExample none
  checkSameResult "concurrent input permutation" concurrentExample concurrentExampleReversed
  checkSameResult "insert/delete input permutation"
    concurrentDeletionExample concurrentDeletionExampleReversed
  -- every input-list order (formal statement: `replay_input_permutation`)
  checkAllInputOrders "concurrent insertion and deletion" concurrentDeletionExample
  checkAllInputOrders "two concurrent deletes" doubleDeleteExample
  checkAllInputOrders "tombExample" tombExample
  checkAllInputOrders "fullExample" fullExample
  checkAllInputOrders "duplicate event ID (fails in every order)" repeatedIdExample
  checkAllInputOrders "causal cycle (fails in every order)" cyclicExample
  -- optimized (critical-version history clearing) executable vs basic
  checkOptimized "sequential" sequentialExample 2
  checkOptimized "concurrent insertion and deletion" concurrentDeletionExample 0
  checkOptimized "two concurrent deletes" doubleDeleteExample 0
  checkOptimized "concurrent insertions" concurrentExample 0
  checkOptimized "invalid edit index" invalidIndexExample 0
  checkOptimized "causal cycle" cyclicExample 0
  -- tombstone-run compression at the critical version after the deletion
  let compressed := (replayCompressedAt tombExample 3).map (fun s => effectTaggedDocument s.items)
  if compressed == replayEgWalkerTagged tombExample then
    IO.println "PASS tombstone-run compression = basic (tombExample)"
  else
    throw (IO.userError "FAIL tombstone-run compression differs (tombExample)")
  -- online tombstone-run compression (after every critical version)
  if (replayCompressedOnline tombExample).map (fun s => effectTaggedDocument s.items) ==
      replayEgWalkerTagged tombExample then
    IO.println "PASS online tombstone-run compression = basic (tombExample)"
  else
    throw (IO.userError "FAIL online tombstone-run compression differs (tombExample)")
  -- memoized-closure replay
  if replayFastTagged tombExample == replayEgWalkerTagged tombExample then
    IO.println "PASS memoized-closure replay = basic (tombExample)"
  else
    throw (IO.userError "FAIL memoized-closure replay differs (tombExample)")
  -- full tombstone clearing, once and at every critical version
  for (name, g) in [("fullExample", fullExample), ("multiClearExample", multiClearExample)] do
    let basic := (replayEgWalkerState g).map (fun s => effectTaggedDocument s.items)
    if (replayFullClearing g).map (fun s => effectTaggedDocument s.items) == basic &&
        (replayRepeatedClearing g).map (fun s => effectTaggedDocument s.items) == basic then
      IO.println s!"PASS full and repeated full clearing = basic ({name}, {repeatedClearCount g} clearings)"
    else
      throw (IO.userError s!"FAIL full clearing differs ({name})")
  IO.println "All basic Eg-walker regression checks passed."
