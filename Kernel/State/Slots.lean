module

public import Kernel.State.Input
public import Kernel.State.ParkedOrder
public import Kernel.State.Range
public import Kernel.State.Reach

/-! # Feature slots

The feature-owned data of `FeatureSlots`, which is always present and empty by default, with the records a compensation
run resumes by. Part of `Kernel.State`, which re-exports it.
-/

public section

namespace Kernel

/-- One variable set, keyed by name (DC21): one value per name, as a Data Association's copy replaces its target's value
(BPMN 2.0.2 §10.4.2) and CIB keys a scope's variables by name (`VariableStore.java:39`). Its list view (`toList`) is
in name order, the form the state codec writes (T75); no reader takes another order from it. -/
abbrev Variables := TreeMap String Value compare

/-- `bindings` as a variable set: a name bound twice keeps the value bound last (#147). -/
def Variables.ofBindings (bindings : List (String × Value)) : Variables :=
  bindings.foldl (fun set binding => set.insert binding.1 binding.2) ∅

/-- How an occurrence leaves: its element's own outgoing selection, the flows given (`flows []` consumes the
token), or `raised` by an event, which runs no retention, outflow or continuation. -/
inductive Leave where
  | outgoing
  | flows (selected : List FlowId)
  | raised

/-- What a triggered compensation run does for its thrower once its handlers have completed: complete an existing
occurrence, or begin and complete a fresh one (a caught Cancel's boundary, which `Step` numbers when the run ends). -/
inductive Resume where
  | complete (occurrence : OccurrenceId) (leave : Leave)
  | occur (element : ElementId) (scope : ScopeOccurrenceId) (leave : Leave)

/-- What a compensation run does once its handlers have completed: resume its thrower, if it waited (`Signal.compensate`
carries no other end), or, for a group's nested run, which `Feature.Compensation.beginHandler` alone starts, leave the
group's context, the run's own scope occurrence, and advance the run holding it as a completed handler does. -/
inductive RunEnd where
  | resume (waiting : Option Resume)
  | group

/-- The resume a run's end holds, none for a group's. -/
abbrev RunEnd.resume? : RunEnd → Option Resume
  | .resume waiting => waiting
  | .group => none

/-- One instance of a Multi-Instance Activity: waiting to start, running in its instance scope occurrence, or
completed with the value its output data item received, `none` for a loop without one. -/
inductive Iteration where
  | waiting
  | active (scope : ScopeOccurrenceId)
  | completed (output : Option Value)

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
instance per item, keyed by the item's index, with three indexes over them (DC21): how many began, how many completed and
the items running in each scope occurrence. Instances begin in item order and never wait again, so the waiting ones are
those from the begun count on. The running-scope index is exact in every state, reachable or not
(`Laws.State.Coherent.running`): it keeps a set of items per scope occurrence, so two instances running in one scope
occurrence, which the commit's renaming may merge (it keeps only standing ones apart), both stay indexed. Only
`MultiInstanceRun.beginAt`, `MultiInstanceRun.fill` and the commit's renaming (`activeMerge`) write the instances and
their indexes. -/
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
  /-- Index of `iterations`: the items running in each scope occurrence. -/
  active : ActiveIndex := ∅
  /-- The effect-result names earlier sequential instances left, which CIB keeps on the body until it ends
  (EXPRESSION-SEMANTICS-SPEC "Multi-Instance level", result locals). -/
  results : List String := []
  /-- Each instance whose `asyncAfter` job stands (R-04), by item: its completion writes, kept from the instance's
  completion to its job's run, which counts the instance with them (`Feature.MultiInstance.instanceCompleted`). Values
  only, no identity, so the commit renames nothing here; `fill` drops an item's. -/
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

/-- The run with its instance `index` completed with `output`, counted, no longer listed by the
running-scope index under the scope occurrence it ran in, and no longer awaiting its `asyncAfter` job (R-04). -/
def MultiInstanceRun.fill (run : MultiInstanceRun) (index : Nat) (output : Option Value) :
    MultiInstanceRun :=
  { run with
    iterations := run.iterations.insert index (.completed output), completed := run.completed + 1
    active := match run.iterations[index]? with
      | some (.active scope) => activeDrop run.active scope index
      | some .waiting | some (.completed _) | none => run.active
    awaiting := run.awaiting.erase index }

/-- The first item in item order running in the scope occurrence `scope`, the least of the index's set there: what
`Laws.State.activeIndex_eq` reads as the first instance of the list view running there. -/
def MultiInstanceRun.activeIndex (run : MultiInstanceRun) (scope : ScopeOccurrenceId) : Option Nat :=
  (run.active.getD scope ∅).minKey?

/-- Whether the loop began an instance that has not completed: one still running, or one whose `asyncAfter` job stands,
which the loop's end cancels. The begun and completed counts say so, without a walk over the instances. -/
abbrev MultiInstanceRecord.cancelsInstances (record : MultiInstanceRecord) : Bool :=
  record.completed != record.begun

/-- The run of the body occurrence `occurrence` whose record is `record`. -/
def MultiInstanceRecord.toRun (record : MultiInstanceRecord) (occurrence : OccurrenceId) : MultiInstanceRun :=
  { scope := record.scope, element := record.element, occurrence, members := record.members, strings := record.strings
    iterations := record.iterations, begun := record.begun, completed := record.completed, active := record.active
    results := record.results, awaiting := record.awaiting }

/-- A run's record under its body occurrence's key. -/
def MultiInstanceRun.toRecord (run : MultiInstanceRun) : MultiInstanceRecord :=
  { scope := run.scope, element := run.element, members := run.members, strings := run.strings
    iterations := run.iterations, begun := run.begun, completed := run.completed, active := run.active
    results := run.results, awaiting := run.awaiting }

/-- A record a completed Sub-Process's record keeps (`Compensable.children`), flat: the `Compensable` it was, without a
scope occurrence, which it takes only when its holder's handler or group begins, and its group key `group`, the
completion positions of the kept records it lies within, outermost first, `[]` for one its holder keeps directly. The
key, not a nested list, says which records a begun record keeps in turn, so no state type nests. -/
structure CompensableChild where
  subject : ElementId
  handler : Option ElementId
  occurrence : OccurrenceKey
  completion : Issue := .committed 0
  closure : Nat := 0
  rank : Nat × Nat := (0, 0)
  snapshot : Variables := ∅
  group : List Issue := []

/-- Compensation records keyed by their completion position (DC13): content with no order of entry, so two units that
complete records leave one map in either order. A reader that orders records sorts them (`retainedBefore`). -/
abbrev Records (α : Type) := TreeMap Issue α compare

/-- `records` without the ones keyed `taken`. -/
def Records.without {α : Type} (records : Records α) (taken : List Issue) : Records α :=
  taken.foldl (fun records key => records.erase key) records

/-- `records` with `added` under their completions (`key`). -/
def Records.adding {α β : Type} (records : Records α) (key : β → Issue) (value : β → α) (added : List β) : Records α :=
  added.foldl (fun records entry => records.insert (key entry) (value entry)) records

/-- A completed Activity or Scope whose compensation handler may still run: it completed in `scope`, and its
handler restores `snapshot` ([BPMN 2.0.2 §13.5.5](../docs/reference/bpmn-2.0.2/README.md)). `completion` is the
record's order position (DC13), issued by the unit that completed it and numbered at commit in the closure's position
order: its key among the records (`Records`) and a kept record's group key (`CompensableChild.group`). `closure`
stamps the closure it completed in (`State.completionBase`) and `rank` its completion's place in that closure's run
order, which together order the records (`Feature.Compensation.completedBefore`). `children` keeps the records of a
completed Sub-Process at every depth, each under its group key,
for its handler to trigger recursively (§13.5.5; CIB moves them into an event-scope tree,
`CompensationUtil.createEventScopeExecution`). A record without a `handler` is a group whose compensation runs its
children. `occurrence` is the subject occurrence's complete key, its role included, since a Multi-Instance body and its
first instance share element and activation: the context its handler or group restores publishes it
(`Publish.publishedScopes`). -/
structure Compensable where
  subject : ElementId
  handler : Option ElementId
  scope : ScopeOccurrenceId
  occurrence : OccurrenceKey
  completion : Issue := .committed 0
  closure : Nat := 0
  /-- The completion's place in its closure's run order (`Ctx.issueRank`, DC13): under `declarationDepthFirst` the
  `orderKey` of the unit that completed the record and of its issue, so `(closure, rank)` orders records as they
  completed once the commit has renamed their positions; `(0, 0)` under `orderInvariant`, whose order reads no log. -/
  rank : Nat × Nat := (0, 0)
  snapshot : Variables := ∅
  children : Records CompensableChild := ∅

/-- One compensation trigger in progress for the records retained in `scope`: handlers still `pending`, and those
`running` in their own context scope occurrence, each keyed by it. Once all completed, the occurrence `leave` is
cancelled and `onEnd` says what follows. `joins` holds the completion positions of the run's records whose handler
waits for two or more of the run's other handlers, whose start is readiness work under `BranchSchedule.orderInvariant`
(DC30), each with its readiness ordinal, its place among them in the run's record order when the run began; `readied`
those of them whose readiness is queued: still pending, so a handler that waits for one of them waits on, and never
started by an advance, only by their own readiness unit. Every one is keyed content with no order of entry, so two
units that advance one run leave one record in either order. -/
structure CompensationRun where
  trigger : OccurrenceName
  scope : ScopeOccurrenceId
  pending : Records Compensable
  running : TreeMap ScopeOccurrenceId Compensable compare := ∅
  leave : Option OccurrenceId
  onEnd : RunEnd
  joins : Records Nat := ∅
  readied : Records Unit := ∅

/-- The occurrence a run's readiness key names beside its scope occurrence (DC30): its trigger's, the Compensation
throw the run resumes, or for a caught Cancel the Transaction occurrence it leaves, the one occurrence whose rollback the
Cancel triggered, since the Cancel End's own occurrence is gone; none for a group's nested run, whose context scope
occurrence its trigger's run holds once. -/
def CompensationRun.anchor? (run : CompensationRun) : Option OccurrenceId :=
  match run.onEnd with
  | .resume (some (.complete occurrence _)) => some occurrence
  | .resume (some (.occur _ _ _)) => run.leave
  | .resume none => run.leave
  | .group => none

/-- A compensation run's key, the scope occurrence it runs in and its trigger, which `Feature.Compensation.isRun`
finds it by: two runs may share a scope occurrence (#103), never a trigger there, since a group's nested run has a
context of its own. -/
structure RunKey where
  scope : ScopeOccurrenceId
  trigger : OccurrenceName
  deriving DecidableEq

/-- The scope occurrence's key, then the trigger's key, oriented (`orientCmp`). -/
instance : Ord RunKey where
  compare := compareLex (compareOn (·.scope)) (orientCmp (compareOn (·.trigger))).val

instance : Std.TransOrd RunKey := inferInstanceAs <| Std.TransCmp (compareLex _ (orientCmp _).val)

instance : Std.LawfulEqOrd RunKey where
  eq_of_compare {a b} h := by
    have h : compareLex (compareOn fun key : RunKey => key.scope)
        (orientCmp (compareOn fun key : RunKey => key.trigger)).val a b = .eq := h
    rw [compareLex_eq_eq] at h
    have triggers := ((orientCmp (compareOn fun key : RunKey => key.trigger)).property a b).mp h.2
    obtain ⟨scope, trigger⟩ := a
    obtain ⟨scope', trigger'⟩ := b
    have scopes : scope = scope' := Std.LawfulEqOrd.eq_of_compare h.1
    have same : trigger = trigger' := Std.LawfulEqOrd.eq_of_compare triggers
    subst scopes same
    rfl

/-- The key that anchors the run keys of `scope`, which lead with it (`Ord RunKey`): a key range read of them starts
here (DC21). -/
def RunKey.scopeAnchor (scope : ScopeOccurrenceId) : RunKey :=
  { scope, trigger := { processInstanceId := .named "", element := ⟨""⟩, activation := .committed 0, role := .element } }

/-- A compensation run's record under its key (`RunMap`): the `CompensationRun` without its scope occurrence and
trigger, which the key holds, so one run per key holds by type. -/
structure RunRecord where
  pending : Records Compensable
  running : TreeMap ScopeOccurrenceId Compensable compare := ∅
  leave : Option OccurrenceId
  onEnd : RunEnd
  joins : Records Nat := ∅
  readied : Records Unit := ∅

/-- The run of key `key` whose record is `record`. -/
def RunRecord.toRun (record : RunRecord) (key : RunKey) : CompensationRun :=
  { trigger := key.trigger, scope := key.scope, pending := record.pending, running := record.running
    leave := record.leave, onEnd := record.onEnd, joins := record.joins, readied := record.readied }

/-- A run's key. -/
def CompensationRun.key (run : CompensationRun) : RunKey := { scope := run.scope, trigger := run.trigger }

/-- A run's record under its key. -/
def CompensationRun.toRecord (run : CompensationRun) : RunRecord :=
  { pending := run.pending, running := run.running, leave := run.leave, onEnd := run.onEnd, joins := run.joins
    readied := run.readied }

/-- The resume a run holds for its thrower (`RunEnd.resume?`). -/
abbrev CompensationRun.resume (run : CompensationRun) : Option Resume := run.onEnd.resume?

@[inherit_doc CompensationRun.resume]
abbrev RunRecord.resume (record : RunRecord) : Option Resume := record.onEnd.resume?

/-- An occurrence a slot holds suspended: neither an open item nor a token, yet it continues in scope occurrence
`scope` once its wait ends, leaving as `leave` says. -/
structure Suspended where
  element : ElementId
  scope : ScopeOccurrenceId
  leave : Leave

/-- The occurrence a compensation run's resume holds suspended, a waiting Compensation throw's or a caught Cancel's
boundary, which continues once the run's handlers have completed. A group's nested run holds no resume: it goes on in the
run holding it, whose own resume counts. -/
def Resume.suspended? : Resume → Option Suspended
  | .complete occurrence leave => some { element := occurrence.element, scope := occurrence.scope, leave }
  | .occur element scope leave => some { element, scope, leave }

/-- A suspended occurrence is a position an Inclusive join's reach starts from (CIB-INT-0016): of the element it leaves
from by its outgoing flows, or of each flow it leaves on, in its scope occurrence; one that leaves raising continues on
none. -/
def Suspended.reach (waiting : Suspended) : List (ScopeOccurrenceId × ReachKey) :=
  match waiting.leave with
  | .outgoing => [(waiting.scope, .element waiting.element)]
  | .flows selected => selected.map fun sequenceFlow => (waiting.scope, .flow sequenceFlow)
  | .raised => []

/-- A compensation run's record is the positions of the occurrence its resume holds suspended (`Resume.suspended?`). -/
def RunRecord.reach (record : RunRecord) : List (ScopeOccurrenceId × ReachKey) :=
  (record.resume.bind Resume.suspended?).toList.flatMap Suspended.reach

/-- The compensation runs in progress, each its record under its key. Every reader looks a run up by its key
(`Feature.Compensation.advance`) or by a context it runs, or filters or searches all of them; none takes an order from
the map. -/
abbrev RunMap := TreeMap RunKey RunRecord compare

/-- The runs of `runs` in key order, the list view the state codec writes; no reader takes an order from it. -/
def runList (runs : RunMap) : List CompensationRun := runs.toList.map fun (key, record) => record.toRun key

/-- `runs` with `run` under its key, in place of the run there. -/
def RunMap.put (runs : RunMap) (run : CompensationRun) : RunMap := runs.insert run.key run.toRecord

/-- The handler and group contexts a run's record holds running. -/
def RunRecord.contexts (record : RunRecord) : List ScopeOccurrenceId := record.running.keys

/-- The running-context index (DC21, DC29) of a `RunMap`: under each handler or group context, the keys of the runs
whose `running` holds it, so a reader finds a context's run by one lookup instead of searching every run (K12q: five
readers did). Absent and empty buckets read alike; `holdersUnmark` erases a bucket it empties. It summarizes
`Compensations.runMap`, and `Laws.State.HoldersIndexed` is its coherence law. -/
abbrev Holders := TreeMap ScopeOccurrenceId (TreeMap RunKey Unit compare) compare

/-- `holders` with the run `key` holding each of `contexts`. -/
def holdersMark (holders : Holders) (key : RunKey) (contexts : List ScopeOccurrenceId) : Holders :=
  contexts.foldl (fun holders context => holders.insert context ((holders.getD context ∅).insert key ())) holders

/-- `holders` with the run `key` holding none of `contexts`, a bucket left empty erased. -/
def holdersUnmark (holders : Holders) (key : RunKey) (contexts : List ScopeOccurrenceId) : Holders :=
  contexts.foldl (fun holders context =>
    let rest := (holders.getD context ∅).erase key
    if rest.isEmpty then holders.erase context else holders.insert context rest) holders

/-- The retained records' index (DC21): under each scope occurrence that holds one, the keys of the records retained
in it, so a reader finds a scope occurrence's records by one lookup instead of passing over every record, which a
closure may do at every completion (measured 2026-12-10: 5.4 s against 3.8 s for 14,000 completions beside 640
records). Absent and empty buckets read alike; `retainedUnmark` erases a bucket it empties. It summarizes
`Compensations.retained`, and `Laws.State.RetainedIndexed` is its coherence law. -/
abbrev RetainedIndex := TreeMap ScopeOccurrenceId (TreeMap Issue Unit compare) compare

/-- `index` with the record `record` under its scope occurrence, at `key`. -/
def retainedMark (index : RetainedIndex) (key : Issue) (record : Compensable) : RetainedIndex :=
  index.insert record.scope ((index.getD record.scope ∅).insert key ())

/-- `index` without the record `record` at `key`, a bucket left empty erased. -/
def retainedUnmark (index : RetainedIndex) (key : Issue) (record : Compensable) : RetainedIndex :=
  let rest := (index.getD record.scope ∅).erase key
  if rest.isEmpty then index.erase record.scope else index.insert record.scope rest

/-- `index` moved from the records `before` to the records `after` at the keys `keys` alone: every record `before`
holds at one of them unmarked, then every record `after` holds there marked, so a key named twice moves once. -/
def retainedReindex (index : RetainedIndex) (before after : Records Compensable) (keys : List Issue) : RetainedIndex :=
  let unmarked := keys.foldl (fun index key => (before[key]?).elim index (retainedUnmark index key)) index
  keys.foldl (fun index key => (after[key]?).elim index (retainedMark index key)) unmarked

/-- The index of `records`, built in one pass: what a host restores a decoded state's index to. -/
def retainedOf (records : Records Compensable) : RetainedIndex :=
  records.foldl (fun index key record => retainedMark index key record) ∅

/-- `Kernel.Feature.Compensation`'s data: the retained records and the triggers in progress, with the running-context
index `holders` of the runs, their resume index `resumes` (DC21): under each scope occurrence, how many of the
occurrences the runs' resumes hold suspended there are positions of each key (`RunRecord.reach`), which an Inclusive
join's reach counts beside `State.reachIn` (`Feature.Flow.positions`, `Laws.State.ResumesCounted`), and their trigger
index `triggers` (DC21, DC24): how many runs each process instance name throws in, which the commit reads where it asks
whether a closure still names an instance (`Step.instanceLive`, `Laws.State.TriggersCounted`). It lives in the slot,
as the runs do, so a compensation primitive writes the slot alone. `touchedRuns` names the runs a closure wrote and
`touchedRetained` names the retained records it wrote, by key (`State.retain`); these are the only ones that may hold
an identity it issued, so the commit renames only them (`State.renameSlots`, `Laws.State.TouchedCommitted`); both are empty in every committed state
(`Step.orderJournal`, `Step.compact`). `retainedIn` indexes the retained records by scope occurrence (`RetainedIndex`). -/
structure Compensations where
  retained : Records Compensable := ∅
  runMap : RunMap := ∅
  holders : Holders := ∅
  resumes : ReachIndex := ∅
  triggers : TreeMap InstanceName Nat compare := ∅
  touchedRuns : TreeMap RunKey Unit compare := ∅
  touchedRetained : Records Unit := ∅
  retainedIn : RetainedIndex := ∅

/-- The runs in key order (`runList`). -/
abbrev Compensations.runs (compensation : Compensations) : List CompensationRun := runList compensation.runMap

/-- `run` in place of the run under its key, the indexes moved with it: the contexts and the resume the replaced run
held go, the ones `run` holds come; marked for the commit's renaming. -/
def Compensations.putRun (compensation : Compensations) (run : CompensationRun) : Compensations :=
  let replaced := (compensation.runMap[run.key]?).toList.flatMap (·.contexts)
  { compensation with
      runMap := compensation.runMap.put run
      holders := holdersMark (holdersUnmark compensation.holders run.key replaced) run.key run.running.keys
      resumes := reachUnmark (reachMark compensation.resumes run.toRecord.reach)
        ((compensation.runMap[run.key]?).toList.flatMap RunRecord.reach)
      triggers := countUnmark (countMark compensation.triggers [run.trigger.processInstanceId])
        ((compensation.runMap[run.key]?).toList.map fun _ => run.trigger.processInstanceId)
      touchedRuns := compensation.touchedRuns.insert run.key () }

/-- The run of key `key` gone, with the contexts and the resume it held. -/
def Compensations.removeRun (compensation : Compensations) (key : RunKey) : Compensations :=
  { compensation with
      runMap := compensation.runMap.erase key
      holders := holdersUnmark compensation.holders key ((compensation.runMap[key]?).toList.flatMap (·.contexts))
      resumes := reachUnmark compensation.resumes ((compensation.runMap[key]?).toList.flatMap RunRecord.reach)
      triggers := countUnmark compensation.triggers ((compensation.runMap[key]?).toList.map fun _ => key.trigger.processInstanceId) }

/-- The runs `found` replaced by `moved`, each through `removeRun` and `putRun`, so every index shifts at them alone. -/
def Compensations.moveRuns (found moved : List CompensationRun) (compensation : Compensations) : Compensations :=
  moved.foldl Compensations.putRun (found.foldl (fun kept run => kept.removeRun run.key) compensation)

/-- The context `context` no longer running in the run of key `key`: that run's record alone, found by its key, marked
for the commit's renaming. -/
def Compensations.unholdContext (compensation : Compensations) (key : RunKey) (context : ScopeOccurrenceId) : Compensations :=
  { compensation with
      runMap := compensation.runMap.modify key fun record => { record with running := record.running.erase context }
      holders := holdersUnmark compensation.holders key [context]
      touchedRuns := compensation.touchedRuns.insert key () }

/-- The scope occurrences whose resumes `putRun run` moves: those of the replaced run's and of `run`'s (DC21). -/
def Compensations.putReach (compensation : Compensations) (run : CompensationRun) : List ScopeOccurrenceId :=
  (run.toRecord.reach ++ (compensation.runMap[run.key]?).toList.flatMap RunRecord.reach).map (·.1)

/-- The scope occurrences whose resumes `removeRun key` moves: those of the removed run's (DC21). -/
def Compensations.removeReach (compensation : Compensations) (key : RunKey) : List ScopeOccurrenceId :=
  ((compensation.runMap[key]?).toList.flatMap RunRecord.reach).map (·.1)

/-- The scope occurrences whose resumes `dropScopes inside` moves: those of the dropped runs', each scope occurrence's
runs one key range (`RunKey.scopeAnchor`) (DC21). -/
def Compensations.dropReach (compensation : Compensations) (inside : List ScopeOccurrenceId) :
    List ScopeOccurrenceId :=
  inside.flatMap fun scope =>
    ((rangeValues compensation.runMap (RunKey.scopeAnchor scope) (·.scope == scope)).flatMap RunRecord.reach).map (·.1)

/-- The records retained in one of the scope occurrences `scopes`, in key order: each scope occurrence's keys read off
the index (`retainedIn`), each record looked up by key and kept only if it lies in one of them, so what it reads needs
no invariant (DC29: read as the retained records in `scopes`, `Laws.State.retainedWithin_eq`). -/
def Compensations.retainedWithin (compensation : Compensations) (scopes : List ScopeOccurrenceId) : List Compensable :=
  let keys := scopes.foldl (fun keys scope => (compensation.retainedIn.getD scope ∅).foldl (fun keys key _ => keys.insert key ()) keys)
    (∅ : TreeMap Issue Unit compare)
  keys.keys.filterMap fun key => (compensation.retained[key]?).filter (scopes.contains ·.scope)

/-- The records retained in the scope occurrences `scopes` gone, each scope occurrence's keys read off the index and
each record erased by key, the index moved at them alone (DC21). -/
def Compensations.dropRetainedIn (compensation : Compensations) (scopes : List ScopeOccurrenceId) : Compensations :=
  let keys := scopes.flatMap fun scope => (compensation.retainedIn.getD scope ∅).keys
  let retained := keys.foldl (·.erase ·) compensation.retained
  { compensation with retained, retainedIn := retainedReindex compensation.retainedIn compensation.retained retained keys }

/-- The runs whose scope occurrence lies in `inside` gone, each through `removeRun`, so every index shifts at the runs
it drops alone: a scope occurrence's runs are one key range (`RunKey.scopeAnchor`), read in O((runs + 1) · log size)
(DC21). -/
def Compensations.dropScopes (compensation : Compensations) (inside : List ScopeOccurrenceId) : Compensations :=
  inside.foldl (fun compensation scope =>
    (rangeKeys compensation.runMap (RunKey.scopeAnchor scope) (·.scope == scope)).foldl Compensations.removeRun
      compensation)
    compensation

/-- The run holding the context `context`, the first in key order: the run under the index's least key there, which
the read checks holds `context`, so an incoherent index finds no run rather than a wrong one (DC29: read as the first run
of `runs` holding it, `Laws.State.holder?_find`). -/
def Compensations.holder? (compensation : Compensations) (context : ScopeOccurrenceId) : Option CompensationRun :=
  ((compensation.holders.getD context ∅).minKey?).bind fun key => (compensation.runMap[key]?).bind fun record =>
    if record.running.contains context then some (record.toRun key) else none

/-- Whether some run holds the context `context` (`holder?`; DC29: read as whether some run of `runs` does,
`Laws.State.held_any`). -/
def Compensations.held (compensation : Compensations) (context : ScopeOccurrenceId) : Bool :=
  (compensation.holder? context).isSome

/-- The record whose handler or group runs in the context scope occurrence `context`, of the first run holding it: the
one record a context restores, since a run begins each record it takes in a context of its own. -/
def Compensations.restoredIn? (compensation : Compensations) (context : ScopeOccurrenceId) : Option Compensable :=
  (compensation.holder? context).bind fun run => run.running[context]?

/-- An occurrence waiting at a join, with the flow its token arrived on. -/
structure Parked where
  occurrence : OccurrenceId
  flow : FlowId
  deriving DecidableEq

/-- The place of `waiting` in the parking order at `rank` (`Kernel.State.ParkedOrder`). -/
abbrev Parked.placeAt (rank : Nat) (waiting : Parked) : ParkedPlace := .ofArrival rank waiting.occurrence waiting.flow

/-- A parked arrival is a position of its flow, parked, in its scope occurrence (`State.reachIn`). -/
def Parked.reach (waiting : Parked) : List (ScopeOccurrenceId × ReachKey) :=
  [(waiting.occurrence.scope, .parked waiting.flow)]

/-- The parked arrival of `entries` whose occurrence's issue comes first under `le`, the first of those tied. The
arrivals at one join in one scope occurrence are occurrences of one element there, so their issues are their order
positions (DC13): committed ordinals in the order the commit numbered them, then the closure's issues in its unit order. -/
def Parked.leastBy (le : Issue → Issue → Bool) (entries : List Parked) : Option Parked :=
  entries.foldl (init := none) fun found waiting =>
    match found with
    | some best => if le best.occurrence.ordinal waiting.occurrence.ordinal then found else some waiting
    | none => some waiting

/-- Which of two arrivals a least read keeps: the first under `le`, of two tied the one of lesser occurrence key, as
`Parked.leastBy` keeps the first of a list in key order. -/
def Parked.earlier (le : Issue → Issue → Bool) (a b : Parked) : Parked :=
  if le a.occurrence.ordinal b.occurrence.ordinal then
    if le b.occurrence.ordinal a.occurrence.ordinal then (if compare a.occurrence b.occurrence != .gt then a else b) else a
  else b

/-- One step of a least read over candidates: the earlier of the least so far and `waiting`. -/
def Parked.pickStep (le : Issue → Issue → Bool) (found : Option Parked) (waiting : Parked) : Option Parked :=
  some (match found with | some best => Parked.earlier le best waiting | none => waiting)

/-- The arrivals waiting at joins, each its flow under its occurrence's key (DC14, DC21): a join arrival is its own
occurrence, so one entry per occurrence holds by type, and its key leads with its scope occurrence and then its join, so
a join slot's arrivals are one key range. No reader takes an order from the map: parking order is read as the order
positions of the arrivals (`Parked.leastBy`, `Step.offerSlots`). -/
abbrev ParkedMap := TreeMap OccurrenceId FlowId compare

/-- The parked arrivals of `parked` in key order, the list view the state codec writes and the readers filter; no reader
takes an order from it. Exposed so a law witness can read a literal state's arrivals without the slot laws. -/
def parkedList (parked : ParkedMap) : List Parked := parked.toList.map fun (occurrence, flow) => { occurrence, flow }

/-- The arrivals whose parking each unit of the closure changed, under the unit, as each was parked: what it parked,
took off or cleared, which the closure's settle record of fresh arrivals re-reads once the unit ran
(`Step.rereadRuns`). Content keyed by unit, holding no run-log value (DC4); the commit empties it
(`Step.orderJournal`). -/
abbrev ParkedReports := TreeMap UnitKey (List Parked) compare

/-- `reports` with `arrivals` reported under `issuer`. -/
def parkedReport (reports : ParkedReports) (issuer : UnitKey) (arrivals : List Parked) : ParkedReports :=
  if arrivals.isEmpty then reports else reports.insert issuer (arrivals ++ reports.getD issuer [])

/-- Every arrival `reports` holds under any unit, a list whose one reader re-reads each arrival from the state
(`Step.seededRuns`), so the order of the units, which is no order of entry, is read nowhere (KD7). -/
def parkedReported (reports : ParkedReports) : List Parked :=
  reports.foldl (fun all _ arrivals => arrivals ++ all) []

/-- An occurrence waiting for an unavailable InputSet in its scope occurrence. It records no flow: it waits whether or
not a token began it, and only its scope occurrence's clearing ends the wait. -/
structure Held where
  occurrence : OccurrenceId
  scope : ScopeOccurrenceId

/-- A held occurrence is a position of its element in its scope occurrence (`State.reachIn`), which it leaves by its
outgoing flows once its InputSet is available. -/
def Held.reach (held : Held) : List (ScopeOccurrenceId × ReachKey) := [(held.scope, .element held.occurrence.element)]

/-- The held occurrences, each its scope occurrence under its occurrence's key (DC21), so one entry per occurrence
holds by type. The Ready list a micro-step journals stays per occurrence (PD2). -/
abbrev HeldMap := TreeMap OccurrenceId ScopeOccurrenceId compare

/-- The held occurrences of `held` in key order, the list view the state codec writes; no reader takes an order from
it. -/
def heldList (held : HeldMap) : List Held := held.toList.map fun (occurrence, scope) => { occurrence, scope }

/-- The running Multi-Instance Activities, each its record under its body occurrence's key (DC21). Every reader looks
a run up by its body occurrence (`MultiInstance.runOf?`, `Step.finishOf?`), filters or searches all of them; none
takes an order from the map. -/
abbrev MultiInstanceMap := TreeMap OccurrenceId MultiInstanceRecord compare

/-- The runs of `runs` in key order, the list view the state codec writes; no reader takes an order from it. -/
def multiInstanceList (runs : MultiInstanceMap) : List MultiInstanceRun :=
  runs.toList.map fun (occurrence, record) => record.toRun occurrence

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

/-- A process instance's own facts, under its root scope occurrence (`FeatureSlots.instances`): its business key, for a
called instance the definition its Call bound, kept per instance so recovery never re-resolves it (PC-SCOPE-03,
PC-MESSAGE-08), and whether it is suspended (`SuspensionState`). -/
structure InstanceData where
  businessKey : Option String := none
  definition : Option DefinitionRef := none
  suspension : SuspensionState := .active

/-- Feature-owned data. `parkedMap` holds the occurrences that reached a join and wait for its other incoming flows
(`Kernel.Feature.Flow`), by occurrence, `FeatureSlots.parked` its list view; `heldMap` holds those at an Activity whose InputSet is unavailable
([BPMN 2.0.2 §10.4.2](../docs/reference/bpmn-2.0.2/README.md), `Kernel.Feature.Work`), by occurrence;
`FeatureSlots.held` is its list view. `parkedIndex` is the parking order index of `parkedMap` (DC14, DC21,
`Laws.State.ParkedIndexed`), written with it only by the State layer; `parkedBy` the closure's reports of it.
`touchedBodies` names the Multi-Instance records a closure wrote (`Feature.MultiInstance.setRun`), which may hold scope
occurrences it entered under a body key it did not issue, so the commit renames them (`State.renameTouched`); empty
in every committed state (`Step.orderJournal`, `Step.compact`). -/
structure FeatureSlots where
  parkedMap : ParkedMap := ∅
  parkedIndex : ParkedIndex := ∅
  parkedBy : ParkedReports := ∅
  heldMap : HeldMap := ∅
  multiInstanceMap : MultiInstanceMap := ∅
  touchedBodies : TreeMap OccurrenceId Unit compare := ∅
  compensation : Compensations := {}
  /-- Each process instance's facts under its root scope occurrence: content with no order of entry, so two Calls that
  enter instances leave one map in either order. -/
  instances : TreeMap ScopeOccurrenceId InstanceData compare := ∅

/-- The parked arrivals in key order (`parkedList`). -/
abbrev FeatureSlots.parked (slots : FeatureSlots) : List Parked := parkedList slots.parkedMap

/-- The held occurrences in key order (`heldList`). -/
abbrev FeatureSlots.held (slots : FeatureSlots) : List Held := heldList slots.heldMap

/-- The running Multi-Instance Activities in key order (`multiInstanceList`). -/
abbrev FeatureSlots.multiInstances (slots : FeatureSlots) : List MultiInstanceRun :=
  multiInstanceList slots.multiInstanceMap

/-- The scope occurrences a slot keeps alive. Every slot's own entry is an open occurrence or a child occurrence
already, so only the join and held waits count here. One of the three places that enumerate the slots. -/
def FeatureSlots.keptAlive (slots : FeatureSlots) : List ScopeOccurrenceId :=
  slots.parked.map (·.occurrence.scope) ++ slots.held.map (·.scope)

/-- The slot entries that survive removing the scope occurrences `inside`, of which `nested` are the children. The
arrivals parked in each are cut as its key range, since a parked key is its occurrence's, which leads with the scope
occurrence (DC21), and so are the occurrences held in each, the Multi-Instance runs by the owner of each (`owner`,
`clearRuns`), the called instances by the key of each child, and the retained compensation records of each child as
the keys the index lists there (`Compensations.dropRetainedIn`). One of the three places that enumerate the slots. -/
def FeatureSlots.clear (slots : FeatureSlots) (owner : ScopeOccurrenceId → Option OccurrenceId)
    (inside nested : List ScopeOccurrenceId) : FeatureSlots :=
  { parkedMap := inside.foldl (fun parked scope => eraseRange parked (OccurrenceId.anchor scope) (·.scope == scope))
      slots.parkedMap
    parkedIndex := inside.foldl ParkedIndex.clearScope slots.parkedIndex
    parkedBy := slots.parkedBy
    heldMap := inside.foldl (fun held scope => eraseRange held (OccurrenceId.anchor scope) (·.scope == scope)) slots.heldMap
    multiInstanceMap := clearRuns owner slots.multiInstanceMap inside
    touchedBodies := slots.touchedBodies
    compensation := (slots.compensation.dropScopes inside).dropRetainedIn nested
    instances := nested.foldl (·.erase ·) slots.instances }

end Kernel
