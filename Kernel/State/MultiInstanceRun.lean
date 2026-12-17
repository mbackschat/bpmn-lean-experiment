module

public import Kernel.State.Reach

/-! # A Multi-Instance Activity's run

The instances one running Multi-Instance Activity keeps by item, the indexes over them, and the operations that alone
write them, with the map of runs by body occurrence (`FeatureSlots.multiInstanceMap`). Part of `Kernel.State.Slots`,
which re-exports it. Its TypeScript pair is `state/multi-instance-run.ts`.
-/

public section

namespace Kernel

/-- One instance of a Multi-Instance Activity: waiting to start, running in its instance scope occurrence, completed
with the value its output data item received, `none` for a loop without one, or terminated, ended without completing
(`numberOfTerminatedInstances`, BPMN 2.0.2 Table 10.30). -/
inductive Iteration where
  | waiting
  | active (scope : ScopeOccurrenceId)
  | completed (output : Option Value)
  | terminated

/-- The scope occurrence an instance runs in, `none` for one that does not run. -/
def Iteration.runningIn? : Iteration → Option ScopeOccurrenceId
  | .active scope => some scope
  | .waiting => none
  | .completed _ => none
  | .terminated => none

/-- The running-scope index's shape (`MultiInstanceRun.active`): under each scope occurrence an instance runs in, the
items running there, as `OwnerIndex` keeps the scope occurrences under each owner; no scope occurrence keeps an empty
set. -/
abbrev ActiveIndex := TreeMap ScopeOccurrenceId (TreeMap Nat Unit compare) compare

/-- `index` with item `item` running in `scope`. -/
def activeAdd (index : ActiveIndex) (scope : ScopeOccurrenceId) (item : Nat) : ActiveIndex :=
  index.insert scope ((index.getD scope ∅).insert item ())

/-- `index` without item `item` running in `scope`, a scope occurrence left with no item erased. -/
def activeDrop (index : ActiveIndex) (scope : ScopeOccurrenceId) (item : Nat) : ActiveIndex :=
  let rest := (index.getD scope ∅).erase item
  if rest.isEmpty then index.erase scope else index.insert scope rest

/-- `index` with the items `items` also running in `scope`: the commit's renaming of the index, where two scope
occurrences the renaming merges keep the items of both. -/
def activeMerge (index : ActiveIndex) (scope : ScopeOccurrenceId) (items : TreeMap Nat Unit compare) : ActiveIndex :=
  index.insert scope (index.getD scope ∅ ∪ items)

/-- A running Multi-Instance Activity (`Kernel.Feature.MultiInstance`): the scope occurrence it holds its instances
in, its element and body occurrence, the input collection's members as evaluated once on entry and its form, and one
instance per item, keyed by the item's index, with four indexes over them (DC21): how many began, how many completed, how
many were terminated and the items running in each scope occurrence. Instances begin in item order and never wait again, so the waiting ones are
those from the begun count on. The running-scope index is exact in every state, reachable or not
(`Laws.State.Coherent.running`): it keeps a set of items per scope occurrence, so two instances running in one scope
occurrence, which the commit's renaming may merge (it keeps only standing ones apart), both stay indexed. Only
`MultiInstanceRun.beginAt`, `MultiInstanceRun.fill`, `MultiInstanceRun.terminate` and the commit's renaming
(`activeMerge`) write the instances and their indexes. -/
structure MultiInstanceRun where
  scope : ScopeOccurrenceId
  element : ElementId
  occurrence : OccurrenceId
  /-- The input collection's members as evaluated once on entry, indexed by item, so an instance reads its item without
  a walk along the collection (probe P11: a sequential loop's list read made it quadratic); none for a cardinality
  loop. -/
  members : Array Value
  /-- Whether the input collection is a String List, whose instances submit Strings and whose output collection is
  one. -/
  strings : Bool
  /-- One instance per item, keyed by the item's index from `0`; its list view is `instances`. -/
  iterations : TreeMap Nat Iteration compare
  /-- Index of `iterations`: how many instances began, the ones below it in item order. -/
  begun : Nat := 0
  /-- Index of `iterations`: how many instances completed. -/
  completed : Nat := 0
  /-- Index of `iterations`: how many instances were terminated. -/
  terminated : Nat := 0
  /-- Index of `iterations`: the items running in each scope occurrence. -/
  active : ActiveIndex := ∅
  /-- The effect-result names earlier sequential instances left, which CIB keeps on the body until it ends
  (EXPRESSION-SEMANTICS-SPEC "Multi-Instance level", result locals). -/
  results : List String := []
  /-- Each instance whose `asyncAfter` job stands (R-04), by item: its completion writes, kept from the instance's
  completion to its job's run, which counts the instance with them (`Feature.MultiInstance.instanceCompleted`). Values
  only, no identity, so the commit renames nothing here; `fill` and `terminate` drop an item's. -/
  awaiting : TreeMap Nat (List (String × Value)) compare := ∅

/-- A running Multi-Instance Activity's record under its body occurrence's key (`MultiInstanceMap`): the
`MultiInstanceRun` without the body occurrence, which the key holds, so one record per body occurrence holds by
type. -/
structure MultiInstanceRecord where
  scope : ScopeOccurrenceId
  element : ElementId
  members : Array Value
  strings : Bool
  /-- The instances by item (`MultiInstanceRun.iterations`). -/
  iterations : TreeMap Nat Iteration compare
  /-- Index of `iterations` (`MultiInstanceRun.begun`). -/
  begun : Nat := 0
  /-- Index of `iterations` (`MultiInstanceRun.completed`). -/
  completed : Nat := 0
  /-- Index of `iterations` (`MultiInstanceRun.terminated`). -/
  terminated : Nat := 0
  /-- Index of `iterations` (`MultiInstanceRun.active`). -/
  active : ActiveIndex := ∅
  /-- The effect-result names earlier sequential instances left (`MultiInstanceRun.results`). -/
  results : List String := []
  /-- The instances whose `asyncAfter` job stands (`MultiInstanceRun.awaiting`). -/
  awaiting : TreeMap Nat (List (String × Value)) compare := ∅

/-- The instances in item order, the list view of `iterations`: the body's output collection reads its outputs in it. -/
def MultiInstanceRun.instances (run : MultiInstanceRun) : List Iteration :=
  (List.range run.iterations.size).map fun index => run.iterations[index]?.getD .waiting

/-- A record's instances in item order (`MultiInstanceRun.instances`). -/
def MultiInstanceRecord.instances (record : MultiInstanceRecord) : List Iteration :=
  (List.range record.iterations.size).map fun index => record.iterations[index]?.getD .waiting

/-- `count` instances, every one waiting: a run's instances when its body is entered. -/
def Iteration.waitingFor (count : Nat) : TreeMap Nat Iteration compare :=
  (List.range count).foldl (fun iterations index => iterations.insert index .waiting) ∅

/-- The run with its instance `index`, the next in item order, begun in the scope occurrence `scope`, counted, which the
running-scope index then lists under `scope`. -/
def MultiInstanceRun.beginAt (run : MultiInstanceRun) (index : Nat) (scope : ScopeOccurrenceId) :
    MultiInstanceRun :=
  { run with
    iterations := run.iterations.insert index (.active scope), begun := run.begun + 1
    active := activeAdd run.active scope index }

/-- The run with its instance `index` ended as `slot`, no longer listed by the running-scope index under the scope
occurrence it ran in, and no longer awaiting its `asyncAfter` job (R-04). -/
def MultiInstanceRun.endSlot (run : MultiInstanceRun) (index : Nat) (slot : Iteration) : MultiInstanceRun :=
  { run with
    iterations := run.iterations.insert index slot
    active := match run.iterations[index]? with
      | some (.active scope) => activeDrop run.active scope index
      | some .waiting | some (.completed _) | some .terminated | none => run.active
    awaiting := run.awaiting.erase index }

/-- The run with its instance `index` completed with `output`, counted (`endSlot`). -/
def MultiInstanceRun.fill (run : MultiInstanceRun) (index : Nat) (output : Option Value) : MultiInstanceRun :=
  { run.endSlot index (.completed output) with completed := run.completed + 1 }

/-- The run with its instance `index` terminated, counted (`endSlot`). -/
def MultiInstanceRun.terminate (run : MultiInstanceRun) (index : Nat) : MultiInstanceRun :=
  { run.endSlot index .terminated with terminated := run.terminated + 1 }

/-- Whether every instance completed or was terminated. -/
def MultiInstanceRun.allEnded (run : MultiInstanceRun) : Bool :=
  run.completed + run.terminated == run.iterations.size

/-- The first item in item order running in the scope occurrence `scope`, the least of the index's set there: what
`Laws.State.activeIndex_eq` reads as the first instance of the list view running there. -/
def MultiInstanceRun.activeIndex (run : MultiInstanceRun) (scope : ScopeOccurrenceId) : Option Nat :=
  (run.active.getD scope ∅).minKey?

/-- Whether the loop began an instance that has not completed, so is not compensable (BPMN 2.0.2 §13.3.7): one still
running or one whose `asyncAfter` job stands, which the loop's end cancels, or one that was terminated. The begun and
completed counts say so, without a walk over the instances. -/
abbrev MultiInstanceRecord.cancelsInstances (record : MultiInstanceRecord) : Bool :=
  record.completed != record.begun

/-- The run of the body occurrence `occurrence` whose record is `record`. -/
def MultiInstanceRecord.asRun (record : MultiInstanceRecord) (occurrence : OccurrenceId) : MultiInstanceRun :=
  { scope := record.scope, element := record.element, occurrence, members := record.members, strings := record.strings
    iterations := record.iterations, begun := record.begun, completed := record.completed, terminated := record.terminated
    active := record.active, results := record.results, awaiting := record.awaiting }

/-- A run's record under its body occurrence's key. -/
def MultiInstanceRun.asRecord (run : MultiInstanceRun) : MultiInstanceRecord :=
  { scope := run.scope, element := run.element, members := run.members, strings := run.strings
    iterations := run.iterations, begun := run.begun, completed := run.completed, terminated := run.terminated
    active := run.active, results := run.results, awaiting := run.awaiting }

/-- The running Multi-Instance Activities, each its record under its body occurrence's key (DC21). Every reader looks
a run up by its body occurrence (`MultiInstance.runOf?`, `Step.finishOf?`), filters or searches all of them; none
takes an order from the map. -/
abbrev MultiInstanceMap := TreeMap OccurrenceId MultiInstanceRecord compare

/-- The runs of `runs` in key order, the list view the state codec writes; no reader takes an order from it. -/
def multiInstanceList (runs : MultiInstanceMap) : List MultiInstanceRun :=
  runs.toList.map fun (occurrence, record) => record.asRun occurrence

/-- Whether some run lists `scope` as a running instance's. An instance runs in a child of its body's scope occurrence
(`Laws.State.Coherent.under`), and the run of a body's scope occurrence is keyed by the occurrence that owns it
(`owner`, `RenameCovered.bodies`), so it is one owner lookup and one run lookup (DC21) that asks what a pass over every
run would (`Laws.State.instanceRunning_eq`). -/
def instanceRunning (owner : ScopeOccurrenceId → Option OccurrenceId) (runs : MultiInstanceMap)
    (scope : ScopeOccurrenceId) : Bool :=
  match scope.parent?.bind owner with
  | none => false
  | some body => (runs[body]?).any (·.active.contains scope)

/-- `runs` without the runs whose body scope occurrence is `scope`: the run keyed by the occurrence that owns `scope`
(`owner`), if its body scope occurrence is `scope` (DC21). It is the filter of every run for runs keyed by their body
scope occurrence's owner (`Laws.State.clearRun_eq`). -/
def clearRun (owner : ScopeOccurrenceId → Option OccurrenceId) (runs : MultiInstanceMap) (scope : ScopeOccurrenceId) :
    MultiInstanceMap :=
  match owner scope with
  | none => runs
  | some body => if (runs[body]?).any (·.scope == scope) then runs.erase body else runs

/-- `runs` without the runs whose body scope occurrence is one of `inside`, each through `clearRun`. -/
def clearRuns (owner : ScopeOccurrenceId → Option OccurrenceId) (runs : MultiInstanceMap)
    (inside : List ScopeOccurrenceId) : MultiInstanceMap :=
  inside.foldl (clearRun owner) runs

end Kernel
