module

public import Kernel.Laws.MultiInstance.Rules
public import Kernel.Laws.MultiInstance.Entering
public import Kernel.Laws.MultiInstance.Opening
public import Kernel.Feature.MultiInstance
import Kernel.Laws.IL.Types.Options
import all Kernel.Feature.MultiInstance

/-! # Laws of Multi-Instance Activities

What `Kernel.Feature.MultiInstance`'s hooks keep and do: the state invariant of the proof wave through the operations
record `MultiInstanceOps`, what a committed hook did (`*_spec`), what a body's completion writes (`WritesCollection`),
and the Multi-Instance lane's rules of `Kernel.Laws.MultiInstance.Rules`. This is the one module that sees the feature's
bodies; what follows from these facts without them is `Kernel.Proofs.MultiInstance.Hooks`'. Nothing executable imports
this module.
-/

@[expose] public section

namespace Kernel.Laws.MultiInstance

variable {le : Issue → Issue → Bool}

open Kernel
open Kernel.Laws.State (Within)

/-! ## The body's slot record

`MultiInstance.setRun` sets a body's slot record in place of every record of its occurrence, or adds it
(`Kernel.Proofs.MultiInstance.Records` reads what it keeps). -/

/-- Setting a body's slot record changes the Multi-Instance slot and its marks only. -/
theorem setRun_eq (state : State) (next : MultiInstanceRun) :
    Feature.MultiInstance.setRun state next = { state with slots := { state.slots with
      multiInstanceMap := (Feature.MultiInstance.setRun state next).slots.multiInstanceMap
      touchedBodies := (Feature.MultiInstance.setRun state next).slots.touchedBodies } } := by
  unfold Feature.MultiInstance.setRun
  rfl

/-- The records after setting `next`: `next`'s under its body occurrence's key, in place of the one there. -/
theorem setRun_runs (state : State) (next : MultiInstanceRun) :
    (Feature.MultiInstance.setRun state next).slots.multiInstanceMap =
      state.slots.multiInstanceMap.insert next.occurrence next.toRecord := by
  unfold Feature.MultiInstance.setRun
  rfl

/-- The marks after setting `next`: its body occurrence's among them. -/
theorem setRun_marks (state : State) (next : MultiInstanceRun) :
    (Feature.MultiInstance.setRun state next).slots.touchedBodies = state.slots.touchedBodies.insert next.occurrence () := by
  unfold Feature.MultiInstance.setRun
  rfl

/-- **Multiplicity of the Multi-Instance runs** (K5a): setting the run of a body no running record is keyed by adds one
record. Its creating caller, `Hooks.arriveMultiInstance`, sets the run of the body `Step.begin` has just begun, which no
running record is keyed by (`Laws.Step.BodyPhases.unrun`, the premise `Laws.Step.HookContract.arriveMultiInstance`
hands over). -/
theorem setRun_size (state : State) (next : MultiInstanceRun)
    (unrun : ∀ run ∈ state.slots.multiInstances, run.occurrence ≠ next.occurrence) :
    (Feature.MultiInstance.setRun state next).slots.multiInstanceMap.size = state.slots.multiInstanceMap.size + 1 := by
  have unkeyed : state.slots.multiInstanceMap.contains next.occurrence = false := by
    cases found : state.slots.multiInstanceMap[next.occurrence]? with
    | none => rw [Std.ExtTreeMap.contains_eq_isSome_getElem?, found]; rfl
    | some record =>
      have member : record.toRun next.occurrence ∈ state.slots.multiInstances := by
        rw [Laws.State.multiInstances_eq, Laws.State.mem_multiInstanceList]
        simpa only [Laws.State.run_occurrence, Laws.State.record_run] using found
      exact absurd (Laws.State.run_occurrence record next.occurrence) (unrun _ member)
  rw [setRun_runs, Std.ExtTreeMap.size_insert, unkeyed]
  simp only [Bool.false_eq_true, ↓reduceIte]

/-- The state an instance's completion leaves: its scope occurrence `scope` left and the body's slot record `next`
set. -/
def leftWith (le : Issue → Issue → Bool) (state : State) (scope : ScopeOccurrenceId) (next : MultiInstanceRun) : State :=
  Feature.MultiInstance.setRun (state.leaveScope le scope) next

/-- The state `counted` an instance's completion reaches before it completes or continues its body: `leftWith`, then
the body's counters written or not. -/
def Counted (le : Issue → Issue → Bool) (state : State) (scope : ScopeOccurrenceId) (next : MultiInstanceRun)
    (counted : State) : Prop :=
  counted = leftWith le state scope next ∨
    ∃ target writes rule, counted = (leftWith le state scope next).signal (.write target writes rule)

/-- What entering instances made of the body's slot record `base`: `next` differs only in the slots
`MultiInstance.opening` names under the loop's mode, each now active in a scope occurrence `EnteredFor` it, of its
own. -/
structure Opens (s : State) (base next : MultiInstanceRun) (loop : MultiInstance) : Prop where
  kept : next = { base with iterations := next.iterations, begun := next.begun, active := next.active }
  length : next.instances.length = base.instances.length
  unopened : ∀ index, index ∉ Feature.MultiInstance.opening loop.mode base →
    next.instances[index]? = base.instances[index]?
  opened : ∀ index ∈ Feature.MultiInstance.opening loop.mode base, ∃ scope,
    next.instances[index]? = some (.active scope) ∧ EnteredFor s base scope
  apart : ∀ (first second : Nat) (scope : ScopeOccurrenceId),
    first ∈ Feature.MultiInstance.opening loop.mode base → next.instances[first]? = some (.active scope) →
    next.instances[second]? = some (.active scope) → first = second
  /-- The slots it opens waited. -/
  waits : ∀ index ∈ Feature.MultiInstance.opening loop.mode base, base.instances[index]? = some .waiting

/-! ## Beginning instances over the keyed map

`MultiInstance.beginInstances` begins each instance `MultiInstance.opening` names through `MultiInstanceRun.beginAt`,
folding the body's run (`keyedFold`). Read through the list view it is the fold over the instance list the laws were
written for (`listFold`), its begins queued newest first and then reversed (`beginInstances_list`), and it keeps a
coherent run coherent (`keyedFold_coherent`). -/

/-- The locals an instance's scope occurrence is entered with (`MultiInstance.beginInstances`). -/
def instanceLocals (ctx : Ctx) (loop : MultiInstance) (items : Array Value) (index : Nat) : List (String × Value) :=
  Feature.MultiInstance.counterLocals ctx (Feature.MultiInstance.instanceCounts index) ++
    match Feature.MultiInstance.itemName ctx loop, items[index]? with
    | some name, some value => [(name, value)]
    | _, _ => []

/-- Entering an instance's scope occurrence (`MultiInstance.beginInstances`). -/
def enterAt (ctx : Ctx) (loop : MultiInstance) (items : Array Value) (run : MultiInstanceRun) (s : State)
    (index : Nat) : State × ScopeOccurrenceId :=
  s.enterScope run.element run.scope (instanceLocals ctx loop items index) none

/-- The begin queued for an instance's scope occurrence. -/
def requestOf (run : MultiInstanceRun) (scope : ScopeOccurrenceId) : BeginRequest :=
  { element := run.element, scope, continuation := .multiInstance run.occurrence }

/-- The fold `MultiInstance.beginInstances` runs: each opened instance entered, begun in the run, its begin queued
newest first. -/
def keyedFold (ctx : Ctx) (loop : MultiInstance) (items : Array Value) (run : MultiInstanceRun) (state : State) :
    State × MultiInstanceRun × List BeginRequest :=
  (Feature.MultiInstance.opening loop.mode run).foldl (fun (acc : State × MultiInstanceRun × List BeginRequest) index =>
      ((enterAt ctx loop items run acc.1 index).1, acc.2.1.beginAt index (enterAt ctx loop items run acc.1 index).2,
        requestOf run (enterAt ctx loop items run acc.1 index).2 :: acc.2.2))
    (state, run, [])

/-- The fold over the instance list `keyedFold` simulates (`enterFold_sim`). -/
def listFold (ctx : Ctx) (loop : MultiInstance) (items : Array Value) (run : MultiInstanceRun) (state : State) :
    State × List Iteration × List BeginRequest :=
  (Feature.MultiInstance.opening loop.mode run).foldl (fun (acc : State × List Iteration × List BeginRequest) index =>
      ((enterAt ctx loop items run acc.1 index).1,
        acc.2.1.set index (.active (enterAt ctx loop items run acc.1 index).2),
        acc.2.2 ++ [requestOf run (enterAt ctx loop items run acc.1 index).2]))
    (state, run.instances, [])

/-- `beginInstances` sets the run `keyedFold` leaves and queues its begins oldest first. -/
theorem beginInstances_eq (ctx : Ctx) (loop : MultiInstance) (items : Array Value) (run : MultiInstanceRun)
    (state : State) : Feature.MultiInstance.beginInstances ctx loop items run state =
      Feature.MultiInstance.setRun (Feature.MultiInstance.queueInstances ctx loop.mode
        (keyedFold ctx loop items run state).2.2.reverse (keyedFold ctx loop items run state).1)
        (keyedFold ctx loop items run state).2.1 := by
  unfold Feature.MultiInstance.beginInstances
  rfl

theorem slotsOf_insert {l : List Iteration} {i : Nat} (below : i < l.length) (x : Iteration) :
    (Iteration.slotsOf l).insert i x = Iteration.slotsOf (l.set i x) := by
  apply Std.ExtTreeMap.ext_getElem?
  intro k
  rw [Std.ExtTreeMap.getElem?_insert, Laws.State.slotsOf_getElem?, Laws.State.slotsOf_getElem?]
  by_cases same : i = k
  · subst same; simp only [Std.compare_self, ↓reduceIte, List.length_set, below, getElem?_pos, List.getElem_set_self]
  · rw [ite_eq_right fun eq => same (Std.LawfulEqCmp.eq_of_compare eq)]
    simp only [ne_eq, same, not_false_eq_true, List.getElem?_set_ne]

/-- A fold that enters a scope occurrence for each instance of `opened` (`enter`), begins the instance there and
queues a begin (`request`) newest first, from a run whose instances are keyed from the list `l`: its state and begins
are those of the fold over the list, its begins reversed, and its run's instances keyed from the list fold's list. -/
theorem enterFold_sim (enter : State → Nat → State × ScopeOccurrenceId) (request : ScopeOccurrenceId → BeginRequest)
    (opened : List Nat) (s : State) (l : List Iteration) (b : MultiInstanceRun) (requests : List BeginRequest)
    (slots : b.iterations = Iteration.slotsOf l) (bounded : ∀ index ∈ opened, index < l.length) :
    (opened.foldl (fun (acc : State × MultiInstanceRun × List BeginRequest) index =>
        ((enter acc.1 index).1, acc.2.1.beginAt index (enter acc.1 index).2, request (enter acc.1 index).2 :: acc.2.2))
      (s, b, requests)).1 =
      (opened.foldl (fun (acc : State × List Iteration × List BeginRequest) index =>
        ((enter acc.1 index).1, acc.2.1.set index (.active (enter acc.1 index).2), acc.2.2 ++ [request (enter acc.1 index).2]))
      (s, l, requests.reverse)).1 ∧
    (opened.foldl (fun (acc : State × MultiInstanceRun × List BeginRequest) index =>
        ((enter acc.1 index).1, acc.2.1.beginAt index (enter acc.1 index).2, request (enter acc.1 index).2 :: acc.2.2))
      (s, b, requests)).2.1 =
      { b with
        iterations := Iteration.slotsOf (opened.foldl (fun (acc : State × List Iteration × List BeginRequest) index =>
          ((enter acc.1 index).1, acc.2.1.set index (.active (enter acc.1 index).2),
            acc.2.2 ++ [request (enter acc.1 index).2])) (s, l, requests.reverse)).2.1
        begun := (opened.foldl (fun (acc : State × MultiInstanceRun × List BeginRequest) index =>
          ((enter acc.1 index).1, acc.2.1.beginAt index (enter acc.1 index).2, request (enter acc.1 index).2 :: acc.2.2))
          (s, b, requests)).2.1.begun
        active := (opened.foldl (fun (acc : State × MultiInstanceRun × List BeginRequest) index =>
          ((enter acc.1 index).1, acc.2.1.beginAt index (enter acc.1 index).2, request (enter acc.1 index).2 :: acc.2.2))
          (s, b, requests)).2.1.active } ∧
    (opened.foldl (fun (acc : State × MultiInstanceRun × List BeginRequest) index =>
        ((enter acc.1 index).1, acc.2.1.beginAt index (enter acc.1 index).2, request (enter acc.1 index).2 :: acc.2.2))
      (s, b, requests)).2.2 =
      (opened.foldl (fun (acc : State × List Iteration × List BeginRequest) index =>
        ((enter acc.1 index).1, acc.2.1.set index (.active (enter acc.1 index).2), acc.2.2 ++ [request (enter acc.1 index).2]))
      (s, l, requests.reverse)).2.2.reverse := by
  induction opened generalizing s l b requests with
  | nil =>
    simp only [List.foldl_nil, List.reverse_reverse, and_true, true_and]
    rw [← slots]
  | cons index rest ih =>
    simp only [List.foldl_cons]
    have below := bounded index (List.mem_cons_self ..)
    have step := ih (enter s index).1 (l.set index (.active (enter s index).2)) (b.beginAt index (enter s index).2)
      (request (enter s index).2 :: requests)
      (by rw [← slotsOf_insert below, ← slots, Laws.State.beginAt_def])
      (fun other inside => by rw [List.length_set]; exact bounded other (List.mem_cons_of_mem _ inside))
    rw [List.reverse_cons] at step
    exact ⟨step.1, step.2.1.trans (by rw [Laws.State.beginAt_def]), step.2.2⟩

/-- Beginning a run's instances, whose instances are keyed from their list view, sets a run whose instances are keyed
from the list fold's list and queues the list fold's begins. -/
theorem beginInstances_list (ctx : Ctx) (loop : MultiInstance) (items : Array Value) (run : MultiInstanceRun)
    (state : State) (slots : run.iterations = Iteration.slotsOf run.instances)
    (bounded : ∀ index ∈ Feature.MultiInstance.opening loop.mode run, index < run.instances.length) :
    Feature.MultiInstance.beginInstances ctx loop items run state =
      Feature.MultiInstance.setRun
        (Feature.MultiInstance.queueInstances ctx loop.mode (listFold ctx loop items run state).2.2
          (listFold ctx loop items run state).1)
        { run with iterations := Iteration.slotsOf (listFold ctx loop items run state).2.1,
                   begun := (keyedFold ctx loop items run state).2.1.begun,
                   active := (keyedFold ctx loop items run state).2.1.active } := by
  obtain ⟨first, second, third⟩ := enterFold_sim (enterAt ctx loop items run) (requestOf run)
    (Feature.MultiInstance.opening loop.mode run) state run.instances run [] slots bounded
  rw [List.reverse_nil] at first second third
  rw [beginInstances_eq]
  unfold keyedFold listFold
  rw [first, second, third, List.reverse_reverse]

/-- The run `keyedFold` leaves, from a run whose instances are keyed from their list view: the run with its instances
keyed from the list fold's list. -/
theorem keyedFold_run (ctx : Ctx) (loop : MultiInstance) (items : Array Value) (run : MultiInstanceRun)
    (state : State) (slots : run.iterations = Iteration.slotsOf run.instances)
    (bounded : ∀ index ∈ Feature.MultiInstance.opening loop.mode run, index < run.instances.length) :
    (keyedFold ctx loop items run state).2.1 =
      { run with iterations := Iteration.slotsOf (listFold ctx loop items run state).2.1,
                 begun := (keyedFold ctx loop items run state).2.1.begun,
                 active := (keyedFold ctx loop items run state).2.1.active } := by
  have second := (enterFold_sim (enterAt ctx loop items run) (requestOf run)
    (Feature.MultiInstance.opening loop.mode run) state run.instances run [] slots bounded).2.1
  rw [List.reverse_nil] at second
  exact second

/-- Beginning the `k` instances from the begun count on keeps a run coherent. -/
theorem beginFold_coherent (enter : State → Nat → State × ScopeOccurrenceId)
    (request : ScopeOccurrenceId → BeginRequest) {body : ScopeOccurrenceId}
    (parent : ∀ s index, (enter s index).2.parent? = some body) :
    ∀ (k : Nat) (run : MultiInstanceRun) (s : State) (requests : List BeginRequest),
      Laws.State.Coherent run → run.scope = body → run.begun + k ≤ run.iterations.size →
      Laws.State.Coherent ((List.range' run.begun k).foldl
        (fun (acc : State × MultiInstanceRun × List BeginRequest) index =>
          ((enter acc.1 index).1, acc.2.1.beginAt index (enter acc.1 index).2, request (enter acc.1 index).2 :: acc.2.2))
        (s, run, requests)).2.1
  | 0, _, _, _, coherent, _, _ => coherent
  | k + 1, run, s, requests, coherent, entered, bound => by
    have stepped := Laws.State.beginAt_coherent coherent rfl (by omega) (enter s run.begun).2
      (by rw [entered]; exact parent s run.begun)
    have kept : (run.beginAt run.begun (enter s run.begun).2).iterations.size = run.iterations.size := by
      rw [Laws.State.beginAt_def, Std.ExtTreeMap.size_insert,
        ite_eq_left (Std.ExtTreeMap.contains_iff_mem.mpr ((coherent.dense _).mpr (by omega)))]
    have ih := beginFold_coherent enter request parent k _ (enter s run.begun).1 (request (enter s run.begun).2 :: requests)
      stepped (by rw [Laws.State.beginAt_def]; exact entered) (by rw [kept, Laws.State.beginAt_begun]; exact (show run.begun + 1 + k ≤ run.iterations.size by omega))
    rw [Laws.State.beginAt_begun] at ih
    simp only [List.range'_succ, List.foldl_cons]
    exact ih

/-- Beginning a coherent run's instances leaves a coherent run. -/
theorem keyedFold_coherent (ctx : Ctx) (loop : MultiInstance) (items : Array Value) {run : MultiInstanceRun}
    (state : State) (coherent : Laws.State.Coherent run) :
    Laws.State.Coherent (keyedFold ctx loop items run state).2.1 := by
  obtain ⟨k, named, bound⟩ := opening_range loop.mode coherent.begun_le
  unfold keyedFold
  rw [named]
  exact beginFold_coherent (enterAt ctx loop items run) (requestOf run) (body := run.scope)
    (fun s index => by simp only [enterAt, Laws.State.enterScope_eq]; exact Laws.State.ScopeOccurrenceId.parent?_child _ _ _)
    k run state [] coherent rfl bound

/-! ## Preservation

A body that completes completes the occurrence its run holds, which may since have left the state; `MultiInstanceOps`
names what such an occurrence keeps as `settled`, which `Kernel.Proofs.Step` fills with `Laws.State.Settled`. An
arrival enters the body's scope occurrence below its own and one per instance below that, and queues each instance's
begin, which names no reservation, in its instance's scope occurrence. The two operations that set a body's slot record
carry what they set it to, `recorded` and `Opens`, so that an invariant over the slot records, such as the
Multi-Instance lane's, is kept by them alone and holds wherever a hook's other operations apply. -/

/-- What the Multi-Instance hooks need of the state operations they apply, for an invariant `inv` of states running
`program` and what the occurrence a body completes keeps, `settled`. -/
structure MultiInstanceOps (program : Program) (inv : State → Prop) (settled : State → OccurrenceId → Prop) : Prop where
  bodies : ∀ state run, inv state → run ∈ state.slots.multiInstances → settled state run.occurrence
  placed : ∀ state run, inv state → run ∈ state.slots.multiInstances → Laws.State.Placed state run
  /-- A held body's indexes agree with its instances. -/
  coherent : ∀ state run, inv state → run ∈ state.slots.multiInstances → Laws.State.Coherent run
  complete : ∀ state id leave writes rule, inv state → settled state id →
    (∀ selected, leave = .flows selected → selected = []) → inv (state.signal (.complete id leave writes rule))
  begun : ∀ state occurrence, inv state → occurrence ∈ state.occurrences → occurrence.begun = true →
    settled state occurrence.id
  housed : ∀ state occurrence, inv state → occurrence ∈ state.occurrences →
    occurrence.scope ∈ Laws.State.scopeIds state
  /-- Every occurrence sits under a key of its own scope occurrence. -/
  keys : ∀ state occurrence, inv state → occurrence ∈ state.occurrences → occurrence.id.scope = occurrence.scope
  /-- A held body's scope occurrence stands below its occurrence's, which owns it. -/
  linked : ∀ state run, inv state → run ∈ state.slots.multiInstances →
    ∃ entry ∈ state.scopes, entry.id = run.scope ∧ entry.parent = some run.occurrence.scope ∧
      entry.occurrence = some run.occurrence
  /-- Every scope occurrence was issued, so one entered later is new. -/
  issued : ∀ state, inv state → ∀ entry ∈ state.scopes, Laws.State.ScopeIssued state entry.id
  /-- Every scope occurrence sits under its own key, so one entered under a new key leaves the others standing. -/
  keyed : ∀ state, inv state → Laws.State.ScopesKeyed state.scopeMap
  /-- Every running compensation handler's context was issued, so no scope occurrence entered later is one. -/
  contexts : ∀ state, inv state → ∀ run ∈ state.slots.compensation.runs, ∀ context ∈ run.running.map (·.1),
    Laws.State.ScopeIssued state context
  hold : ∀ state held, inv state → held ∈ state.occurrences → inv (state.hold held)
  /-- A scope occurrence entered below one that stands, for an element anchored there, under a key never issued before,
  which every history then holds. -/
  enter : ∀ state element parent locals owner, inv state → parent ∈ Laws.State.scopeIds state →
    (∀ id, owner = some id → ∃ occurrence ∈ state.occurrences, occurrence.id = id ∧ occurrence.begun = true ∧
      occurrence.scope = parent) → Laws.Flow.Anchored inv program state element parent →
    inv (state.enterScope element parent locals owner).1 ∧
      (∀ id, settled state id → settled (state.enterScope element parent locals owner).1 id) ∧
      Laws.State.ScopeFresh state (state.enterScope element parent locals owner).1 (state.enterScope element parent locals owner).2
  arm : ∀ state occurrence element, inv state → occurrence ∈ state.occurrences → occurrence.begun = true →
    element = occurrence.element → inv (state.signal (.arm occurrence.id element occurrence.scope)) ∧
      ∀ id, settled state id → settled (state.signal (.arm occurrence.id element occurrence.scope)) id
  begin : ∀ state request, inv state → Laws.State.names request = [] → request.scope ∈ Laws.State.scopeIds state →
    (∃ body, request.continuation = .multiInstance body ∧ settled state body) → Laws.Flow.BeginAnchored inv program state request →
    inv (state.signal (.begin request)) ∧ ∀ id, settled state id → settled (state.signal (.begin request)) id
  defer : ∀ state requests, inv state →
    (∀ request ∈ requests, Laws.State.names request = [] ∧ request.scope ∈ Laws.State.scopeIds state ∧
      ∃ body, request.continuation = .multiInstance body ∧ settled state body) →
    (∀ request ∈ requests, Laws.Flow.BeginAnchored inv program state request) →
    inv (state.deferBegins requests) ∧ ∀ id, settled state id → settled (state.deferBegins requests) id
  /-- An instance's completion recorded: its scope occurrence left and its slot filled with an output that fits,
  which keeps the body's occurrence settled, its scope occurrence standing and its instances placed. -/
  record : ∀ le state run index scope output results, inv state → run ∈ state.slots.multiInstances →
    run.instances[index]? = some (.active scope) → scope ∈ Laws.State.scopeIds state → OutputFits program run output →
    inv (leftWith le state scope (recorded run index output results)) ∧
      settled (leftWith le state scope (recorded run index output results)) run.occurrence ∧
      run.scope ∈ Laws.State.scopeIds (leftWith le state scope (recorded run index output results)) ∧
      Laws.State.Placed (leftWith le state scope (recorded run index output results)) (recorded run index output results)
  /-- A body's slot record set once its instances are entered: `next` opens `base`, which, unless every slot of it
  waits, is the body's record already held and opens by its element's loop; its element is anchored at its scope
  occurrence. -/
  runs : ∀ state base next loop, inv state → settled state next.occurrence → Laws.State.Placed state next →
    Laws.State.Coherent next → Opens state base next loop → Laws.Flow.Anchored inv program state next.element next.scope →
    ((∃ slot ∈ base.instances, slot ≠ .waiting) → base ∈ state.slots.multiInstances ∧ LoopOf program base.element loop) →
    (∃ entry ∈ state.scopes, entry.id = next.scope ∧ entry.parent = some next.occurrence.scope ∧
      entry.occurrence = some next.occurrence) →
    inv (Feature.MultiInstance.setRun state next) ∧
      ∀ id, settled state id → settled (Feature.MultiInstance.setRun state next) id
  write : ∀ state scope writes rule, inv state → inv (state.signal (.write scope writes rule)) ∧
    ∀ id, settled state id → settled (state.signal (.write scope writes rule)) id

variable {program : Program} {inv : State → Prop} {settled : State → OccurrenceId → Prop}

/-- A committed `Hooks.completeBody` finished the slot record `MultiInstance.runOf?` finds for its occurrence. -/
theorem completeBody_spec {ctx : Ctx} {header : Header} {envelope : Envelope} {loop : MultiInstance}
    {occurrence : Occurrence} {state after : State}
    (ran : Feature.MultiInstance.completeBody ctx header envelope loop occurrence state = .ok after) :
    ∃ run, Feature.MultiInstance.runOf? state occurrence.id = some run ∧
      after = Feature.MultiInstance.finish ctx loop run state := by
  unfold Feature.MultiInstance.completeBody at ran
  split at ran
  · cases ran
  · rename_i run found
    cases ran
    exact ⟨run, found, rfl⟩

/-- Queuing begins keeps everything but the queued signals and tokens, and queues them as `QueuedAs` says. -/
theorem queueInstances_frame (ctx : Ctx) (mode : MultiInstanceMode) (requests : List BeginRequest) (state : State) :
    QueueKeeps state (Feature.MultiInstance.queueInstances ctx mode requests state) ∧
      QueuedAs ctx.program mode state (Feature.MultiInstance.queueInstances ctx mode requests state) requests := by
  have signalled : ∀ (rest : List BeginRequest) (current : State),
      QueueKeeps current (rest.foldl (fun state request => state.signal (.begin request)) current) ∧
      (rest.foldl (fun state request => state.signal (.begin request)) current).batchSignals =
        current.batchSignals ++ rest.map .begin ∧
      (rest.foldl (fun state request => state.signal (.begin request)) current).batchTokens = current.batchTokens := by
    intro rest
    induction rest with
    | nil => intro _; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, by simp only [List.foldl_nil, List.map_nil,
        List.append_nil], rfl⟩
    | cons request rest held =>
      intro current
      rw [List.foldl_cons]
      obtain ⟨keeps, signals, tokens⟩ := held (current.signal (.begin request))
      have same := Laws.State.signal_eq current (.begin request)
      exact ⟨⟨keeps.queuedSignals.trans (by rw [same]), keeps.queuedTokens.trans (by rw [same]),
        keeps.scopes.trans (by rw [same]), keeps.occurrences.trans (by rw [same]),
        keeps.variables.trans (by rw [same]), keeps.slots.trans (by rw [same]), keeps.occurrenceOrdinals.trans (by rw [same])⟩,
        by rw [signals, same]; simp only [List.append_assoc, List.cons_append, List.nil_append, List.map_cons], tokens.trans (by rw [same])⟩
  unfold Feature.MultiInstance.queueInstances
  split
  · obtain ⟨keeps, signals, tokens⟩ := signalled requests state
    exact ⟨keeps, .inl ⟨signals, tokens⟩⟩
  · rename_i schedule
    split
    · rename_i parallel
      rw [Laws.State.deferBegins_eq]
      exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, .inr ⟨schedule, beq_iff_eq.mp parallel, rfl, rfl⟩⟩
    · obtain ⟨keeps, signals, tokens⟩ := signalled requests state
      exact ⟨keeps, .inl ⟨signals, tokens⟩⟩

/-- Queuing the instances' begins keeps what a body keeps while it enters. -/
theorem queueInstances_keeps (ops : MultiInstanceOps program inv settled)
    {ctx : Ctx} {mode : MultiInstanceMode} {run : MultiInstanceRun} {state : State} {instances : List Iteration}
    {requests : List BeginRequest} (entering : Entering inv settled run state instances requests) :
    Entering inv settled run (Feature.MultiInstance.queueInstances ctx mode requests state) instances [] := by
  have empty : ∀ {current}, Entering inv settled run current instances requests →
      Entering inv settled run current instances [] := fun held =>
        ⟨held.1, held.2.1, held.2.2.1, held.2.2.2.1, by simp only [List.not_mem_nil, false_implies, implies_true], held.2.2.2.2.2⟩
  have signalled : Entering inv settled run
      (requests.foldl (fun state request => state.signal (.begin request)) state) instances requests := by
    refine Laws.State.foldl_keeps (fun state => Entering inv settled run state instances requests) _ requests state
      (fun current request member held => ?_) entering
    obtain ⟨begun, carry⟩ := ops.begin _ _ held.1 (held.2.2.2.2.1 request member).1
      (held.2.2.2.2.1 request member).2.1 ⟨_, (held.2.2.2.2.1 request member).2.2.2.1, held.2.1⟩ (held.begins member)
    exact held.frame begun (carry _ held.2.1) (by rw [Laws.State.signal_eq])
      (by rw [Laws.State.signal_eq]; exact .refl _) (by rw [Laws.State.signal_eq])
  unfold Feature.MultiInstance.queueInstances
  split
  · exact empty signalled
  · split
    · obtain ⟨deferred, carry⟩ := ops.defer _ _ entering.1
        (fun request member => ⟨(entering.2.2.2.2.1 request member).1, (entering.2.2.2.2.1 request member).2.1, _,
          (entering.2.2.2.2.1 request member).2.2.2.1, entering.2.1⟩)
        fun _ member => entering.begins member
      exact empty (entering.frame deferred (carry _ entering.2.1) (by rw [Laws.State.deferBegins_eq])
        (by rw [Laws.State.deferBegins_eq]; exact .refl _) (by rw [Laws.State.deferBegins_eq]))
    · exact empty signalled

/-- Under `cibLocals` and an item local not named `loopCounter`, the scope occurrence `scope` holds
`loopCounter = index` (CIB-INT-0018). -/
def CounterIn (ctx : Ctx) (loop : MultiInstance) (s : State) (index : Nat) (scope : ScopeOccurrenceId) : Prop :=
  ctx.program.options.multiInstanceCounters = .cibLocals → Feature.MultiInstance.itemName ctx loop ≠ some "loopCounter" →
    ∃ entries, s.variables[scope]? = some entries ∧ entries["loopCounter"]? = some (Value.int index)

/-- What entering the instances `done`, the first of those `MultiInstance.opening` names, keeps and records from the
state `start` the entering began in: `Entering`, the occurrence counters, the feature slots, the occurrences,
the queued signals and tokens, each scope occurrence of `start` and new since `start` issued afresh below the body's and
owned by no occurrence, the other slots as `run` had them, each entered slot active in a scope occurrence of its own
issued since `start`, holding its counter, and the begins of the entered slots in the order entered. -/
structure Opening (inv : State → Prop) (settled : State → OccurrenceId → Prop) (ctx : Ctx) (loop : MultiInstance)
    (start : State) (run : MultiInstanceRun) (acc : State × List Iteration × List BeginRequest) (done : List Nat) :
    Prop where
  entering : Entering inv settled run acc.1 acc.2.1 acc.2.2
  counters : acc.1.occurrenceOrdinals = start.occurrenceOrdinals
  grows : Laws.State.ScopeGrows start acc.1
  slots : acc.1.slots = start.slots
  occurrences : acc.1.occurrences = start.occurrences
  signals : acc.1.batchSignals = start.batchSignals
  tokens : acc.1.batchTokens = start.batchTokens
  queuedSignals : acc.1.queuedSignals = start.queuedSignals
  queuedTokens : acc.1.queuedTokens = start.queuedTokens
  kept : ∀ entry ∈ start.scopes, entry ∈ acc.1.scopes
  scopes : ∀ entry ∈ acc.1.scopes, entry ∈ start.scopes ∨
    ¬ Laws.State.ScopeIssued start entry.id ∧ entry.parent = some run.scope ∧ entry.occurrence = none ∧
      entry.calledInstance = none
  length : acc.2.1.length = run.instances.length
  untouched : ∀ index, index ∉ done → acc.2.1[index]? = run.instances[index]?
  entered : ∀ index ∈ done, ∃ scope, acc.2.1[index]? = some (.active scope) ∧
    (¬ Laws.State.ScopeIssued start scope ∧ Laws.State.ScopeIssued acc.1 scope) ∧ scope ∈ Laws.State.scopeIds acc.1 ∧
    CounterIn ctx loop acc.1 index scope
  apart : ∀ first ∈ done, ∀ (second : Nat) (scope : ScopeOccurrenceId), acc.2.1[first]? = some (.active scope) →
    acc.2.1[second]? = some (.active scope) → first = second
  requested : Requested run done acc.2.1 acc.2.2

/-- Entering one instance's scope occurrence below the body's keeps what the body keeps, its slot active there and its
begin queued, under a key never issued before, which every history then holds. -/
theorem enterInstance_entering (ops : MultiInstanceOps program inv settled)
    {run : MultiInstanceRun} {state : State} {instances : List Iteration} {requests : List BeginRequest}
    (entering : Entering inv settled run state instances requests) (index : Nat) (locals : List (String × Value)) :
    Entering inv settled run (state.enterScope run.element run.scope locals none).1
      (instances.set index (.active (state.enterScope run.element run.scope locals none).2))
      (requests ++ [{ element := run.element, continuation := .multiInstance run.occurrence, scope := (state.enterScope
        run.element run.scope locals none).2 }]) ∧
      Laws.State.ScopeFresh state (state.enterScope run.element run.scope locals none).1
        (state.enterScope run.element run.scope locals none).2 := by
  have anchored := entering.anchored (program := program)
  obtain ⟨holds, carried, stands, rest⟩ := entering
  obtain ⟨placed, queued, held⟩ := rest
  obtain ⟨entered, carry, fresh⟩ := ops.enter state run.element run.scope locals none holds stands
    (fun _ named => by cases named) anchored
  obtain ⟨unissued, issuedAfter, grows⟩ := fresh
  have apart : ∀ entry ∈ state.scopes, entry.id ≠ (state.enterScope run.element run.scope locals none).2 :=
    fun entry member same => unissued (same ▸ ops.issued state holds entry member)
  have scopesKeyed := ops.keyed state holds
  rw [Laws.State.enterScope_eq] at entered carry apart unissued issuedAfter grows ⊢
  refine ⟨⟨entered, carry _ carried, Laws.State.mem_keys_insert_of scopesKeyed stands apart,
    fun scope active => ?_, fun request inside => ?_,
    held.imp id fun ⟨entry, member, facts⟩ =>
      ⟨entry, Laws.State.mem_scopeList_insert_of scopesKeyed member (apart entry member), facts⟩⟩,
    unissued, issuedAfter, grows⟩
  · simp only [Laws.State.instances_mk_slotsOf] at active
    rcases List.mem_or_eq_of_mem_set active with old | new
    · obtain ⟨below, parent⟩ := placed scope (by simpa only [State.instances_mk_slotsOf] using old)
      refine ⟨grows.issued below, fun entry member named => ?_⟩
      rcases Laws.State.mem_scopeList_insert_cases member with present | added
      · exact parent entry present named
      · rw [added] at named
        rw [← named] at below
        exact absurd below unissued
    · obtain rfl := Iteration.active.inj new
      refine ⟨issuedAfter, fun entry member named => ?_⟩
      rcases Laws.State.mem_scopeList_insert_cases member with present | added
      · exact absurd named (apart entry present)
      · rw [added]
        simp only [State.ScopeOccurrence.parent_eq, State.ScopeOccurrenceId.parent?_child]
  · rcases List.mem_append.mp inside with old | new
    · obtain ⟨bare, standing, rest⟩ := queued request old
      obtain ⟨incoming, continued, entry, ⟨member, facts⟩⟩ := rest
      exact ⟨bare, Laws.State.mem_keys_insert_of scopesKeyed standing apart, incoming, continued, entry,
        Laws.State.mem_scopeList_insert_of scopesKeyed member (apart entry member), facts⟩
    · rw [List.mem_singleton.mp new]
      exact ⟨by simp only [State.names, Option.toList_none, List.append_nil], List.mem_map_of_mem Laws.State.mem_scopeList_insert_self, rfl, rfl, _,
        Laws.State.mem_scopeList_insert_self, rfl, rfl, rfl⟩

/-- Entering the waiting slot `index` extends what entering the instances keeps and records. -/
theorem enterInstance_opening (ops : MultiInstanceOps program inv settled) {ctx : Ctx} {loop : MultiInstance}
    {start : State} {run : MultiInstanceRun} {s : State} {instances : List Iteration} {requests : List BeginRequest}
    {done : List Nat} (opening : Opening inv settled ctx loop start run (s, instances, requests) done) (index : Nat)
    (fresh : index ∉ done) (waiting : run.instances[index]? = some .waiting)
    (placedStart : ∀ scope, Iteration.active scope ∈ run.instances → Laws.State.ScopeIssued start scope)
    (locals : List (String × Value))
    (counted : ctx.program.options.multiInstanceCounters = .cibLocals →
      Feature.MultiInstance.itemName ctx loop ≠ some "loopCounter" → ∃ earlier later,
        locals = earlier ++ ("loopCounter", Value.int index) :: later ∧ ∀ other ∈ later, other.1 ≠ "loopCounter") :
    Opening inv settled ctx loop start run ((s.enterScope run.element run.scope locals none).1,
      instances.set index (.active (s.enterScope run.element run.scope locals none).2),
      requests ++ [instanceRequest run (s.enterScope run.element run.scope locals none).2]) (done ++ [index]) := by
  obtain ⟨entering, unissued, issuedAfter, grows⟩ :=
    enterInstance_entering ops opening.entering index locals
  have below : index < instances.length := by
    rw [opening.length]
    exact (List.getElem?_eq_some_iff.mp waiting).1
  have unissuedStart := fun issued => unissued (opening.grows.issued issued)
  have scopesKeyed := ops.keyed s opening.entering.1
  have keyApart : ∀ entry ∈ s.scopes, entry.id ≠ (s.enterScope run.element run.scope locals none).2 :=
    fun entry member same => unissued (same ▸ ops.issued s opening.entering.1 entry member)
  rw [Laws.State.enterScope_eq] at entering unissued issuedAfter grows unissuedStart keyApart ⊢
  have counters := opening.counters
  have untouched := opening.untouched
  have entered := opening.entered
  have apart := opening.apart
  dsimp only at counters untouched entered apart
  have requested := opening.requested
  dsimp only at requested
  refine ⟨entering, counters, opening.grows.trans grows, opening.slots, opening.occurrences, opening.signals, opening.tokens,
    opening.queuedSignals, opening.queuedTokens, fun entry member =>
      Laws.State.mem_scopeList_insert_of scopesKeyed (opening.kept entry member) (keyApart _ (opening.kept entry member)),
    fun entry member => ?_,
    by simp only [List.length_set, opening.length], fun other outside => ?_, fun other inside => ?_, fun first inside second scope one two => ?_,
    ?_⟩
  · rcases Laws.State.mem_scopeList_insert_cases member with old | new
    · exact opening.scopes entry old
    · rw [new]
      exact .inr ⟨unissuedStart, Kernel.Laws.State.ScopeOccurrenceId.parent?_child _ _ _, rfl, rfl⟩
  · have differs : index ≠ other := fun same => outside (by simp only [same, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false, or_true])
    rw [List.getElem?_set_ne differs]
    exact untouched other fun inside => outside (List.mem_append_left _ inside)
  · rcases List.mem_append.mp inside with old | new
    · have differs : index ≠ other := fun same => fresh (same ▸ old)
      obtain ⟨scope, slot, bounds, rest⟩ := entered other old
      obtain ⟨stands, counter⟩ := rest
      refine ⟨scope, by rw [List.getElem?_set_ne differs]; exact slot, ⟨bounds.1, grows.issued bounds.2⟩,
        Laws.State.mem_keys_insert_of scopesKeyed stands keyApart, fun cib named => ?_⟩
      obtain ⟨entries, present, entry⟩ := counter cib named
      refine ⟨entries, ?_, entry⟩
      simp only [Std.ExtTreeMap.getElem?_insert]
      rw [ite_eq_right ?_]
      · exact present
      · intro same
        obtain rfl := Std.LawfulEqCmp.compare_eq_iff_eq.mp same
        exact unissued bounds.2
    · rw [List.mem_singleton.mp new]
      refine ⟨_, by rw [List.getElem?_set_self below], ⟨unissuedStart, issuedAfter⟩,
        List.mem_map_of_mem Laws.State.mem_scopeList_insert_self, fun cib named => ?_⟩
      obtain ⟨earlier, later, split, last⟩ := counted cib named
      refine ⟨Variables.ofBindings locals, by simp only [Std.ExtTreeMap.getElem?_insert_self], ?_⟩
      rw [split]
      exact Laws.State.ofBindings_getElem?_last earlier last
  · have fresh' : ∀ other, other ∈ done → ∀ scope', instances[other]? = some (.active scope') →
        Laws.State.ScopeIssued s scope' := fun other inside scope' slot => by
      obtain ⟨found, slot', bounds, _⟩ := entered other inside
      rw [slot] at slot'
      cases slot'
      exact bounds.2
    have older : ∀ other, other ≠ index → instances[other]? =
        some (.active (run.scope.child run.element (.fresh s.issuing s.issueNext))) → False := by
      intro other differs slot
      by_cases inside' : other ∈ done
      · exact unissued (fresh' other inside' _ slot)
      · rw [untouched other inside'] at slot
        exact unissuedStart (placedStart _ (List.mem_of_getElem? slot))
    rcases List.mem_append.mp inside with old | new
    · have differs : index ≠ first := fun same => fresh (same ▸ old)
      rw [List.getElem?_set_ne differs] at one
      by_cases at_ : index = second
      · subst at_
        rw [List.getElem?_set_self below] at two
        obtain rfl := Iteration.active.inj (Option.some.inj two)
        exact absurd (fresh' first old _ one) unissued
      · rw [List.getElem?_set_ne at_] at two
        exact apart first old second scope one two
    · rw [List.mem_singleton.mp new] at one ⊢
      rw [List.getElem?_set_self below] at one
      obtain rfl := Iteration.active.inj (Option.some.inj one)
      by_cases at_ : index = second
      · exact at_
      · rw [List.getElem?_set_ne at_] at two
        exact absurd two fun slot => older second (Ne.symm at_) slot
  · obtain ⟨slots, indices, requests, active⟩ := requested
    refine ⟨slots ++ [(index, run.scope.child run.element (.fresh s.issuing s.issueNext))],
      by simp only [List.map_append, indices, List.map_cons, List.map_nil], by rw [requests]; simp only [instanceRequest,
          List.map_append, List.map_cons, List.map_nil],
      fun slot member => ?_⟩
    rcases List.mem_append.mp member with old | new
    · have differs : index ≠ slot.1 := fun same => fresh (indices ▸ List.mem_map.mpr ⟨slot, old, same.symm⟩)
      rw [List.getElem?_set_ne differs]
      exact active slot old
    · rw [List.mem_singleton.mp new]
      exact List.getElem?_set_self below

/-- The locals an instance is entered with hold its `loopCounter` last under `cibLocals` and an item local not named
`loopCounter`. -/
theorem instanceLocals_counted (ctx : Ctx) (loop : MultiInstance) (index : Nat) (item : List (String × Value))
    (named : ∀ other ∈ item, ∃ name, Feature.MultiInstance.itemName ctx loop = some name ∧ other.1 = name) :
    ctx.program.options.multiInstanceCounters = .cibLocals →
      Feature.MultiInstance.itemName ctx loop ≠ some "loopCounter" → ∃ earlier later,
        Feature.MultiInstance.counterLocals ctx (Feature.MultiInstance.instanceCounts index) ++ item =
          earlier ++ ("loopCounter", Value.int index) :: later ∧ ∀ other ∈ later, other.1 ≠ "loopCounter" := by
  intro cib apart
  refine ⟨[], item, ?_, fun other inside same => ?_⟩
  · unfold Feature.MultiInstance.counterLocals Feature.MultiInstance.instanceCounts
    rw [cib, Laws.IL.multiInstanceCounterNames_eq]
    rfl
  · obtain ⟨name, found, is⟩ := named other inside
    exact apart (by rw [found, ← is, same])

/-- The run `MultiInstance.beginInstances` sets: `run` with its instances keyed from `instances`, `count` of them begun
and `active` naming the running ones' scope occurrences. -/
abbrev begunRun (run : MultiInstanceRun) (instances : List Iteration) (count : Nat)
    (active : ActiveIndex) : MultiInstanceRun :=
  { run with iterations := Iteration.slotsOf instances, begun := count, active }

/-- `Placed` reads only a run's list view and scope occurrence. -/
theorem _root_.Kernel.Laws.State.Placed.of_instances {s : State} {run next : MultiInstanceRun}
    (placed : Laws.State.Placed s run) (same : next.instances = run.instances) (scope : next.scope = run.scope) :
    Laws.State.Placed s next := by
  intro active member
  rw [same] at member
  rw [scope]
  exact placed active member

/-- What a body keeps while it enters, stated over its own list view. -/
theorem Entering.view {run : MultiInstanceRun} {state : State} {instances : List Iteration}
    {requests : List BeginRequest} (entering : Entering inv settled run state instances requests)
    (view : run.instances = instances) : Entering inv settled run state run.instances requests :=
  view ▸ entering

@[simp] theorem begunRun_instances (run : MultiInstanceRun) (instances : List Iteration) (count : Nat)
    (active : ActiveIndex) : (begunRun run instances count active).instances = instances :=
  Laws.State.instances_mk_slotsOf

/-- What beginning a body's instances, from `state`, leaves in the state `queued` it sets the body's slot record in, to
`run` with the slots `instances`: what the body keeps while it enters, slots that open `run` by the loop's mode, the
feature slots and occurrences of `state`, its scope occurrences and others issued since, its occurrence
counters, each slot active anew in a scope occurrence issued since `state` that, under `cibLocals`, holds its counter, the
begins of the opened slots, in index order, queued as the loop's mode and the branch schedule say, and scope
occurrences new since `state` of no called instance, so that an instance shares its body's activation counter. -/
structure Begun (inv : State → Prop) (settled : State → OccurrenceId → Prop) (ctx : Ctx) (loop : MultiInstance) (state : State)
    (run : MultiInstanceRun) (queued : State) (instances : List Iteration) (count : Nat)
    (active : ActiveIndex) : Prop where
  entering : Entering inv settled run queued instances []
  opens : Opens queued run (begunRun run instances count active) loop
  /-- The run it sets is coherent. -/
  coherent : Laws.State.Coherent (begunRun run instances count active)
  slots : queued.slots = state.slots
  occurrences : queued.occurrences = state.occurrences
  kept : ∀ entry ∈ state.scopes, entry ∈ queued.scopes
  scopes : ∀ entry ∈ queued.scopes, entry ∈ state.scopes ∨ ¬ Laws.State.ScopeIssued state entry.id
  counters : queued.occurrenceOrdinals = state.occurrenceOrdinals
  queues : ∃ requests, Requested run (Feature.MultiInstance.opening loop.mode run) instances requests ∧
    QueuedAs ctx.program loop.mode state queued requests
  counted : ∀ index scope, instances[index]? = some (.active scope) → run.instances[index]? = some (.active scope) ∨
    ¬ Laws.State.ScopeIssued state scope ∧ CounterIn ctx loop queued index scope
  uncalled : ∀ entry ∈ queued.scopes, entry ∉ state.scopes → entry.calledInstance = none
  /-- It queues into the running batch only, so the keyed queues stay. -/
  keyed : queued.queuedSignals = state.queuedSignals ∧ queued.queuedTokens = state.queuedTokens

/-- Beginning a body's instances, from a state where it keeps what it keeps while it enters, queues their begins in a
state it then sets the body's slot record in, as `Begun` says, for a coherent body. -/
theorem beginInstances_spec (ops : MultiInstanceOps program inv settled) {ctx : Ctx} {loop : MultiInstance}
    {items : Array Value} {run : MultiInstanceRun} {state : State} (coherent : Laws.State.Coherent run)
    (entering : Entering inv settled run state run.instances []) :
    ∃ queued instances count active, Feature.MultiInstance.beginInstances ctx loop items run state =
        Feature.MultiInstance.setRun queued (begunRun run instances count active) ∧
      Begun inv settled ctx loop state run queued instances count active := by
  have placedStart : ∀ scope, Iteration.active scope ∈ run.instances → Laws.State.ScopeIssued state scope :=
    fun scope active => (entering.2.2.2.1 scope (by simpa only [State.instances_mk_slotsOf] using active)).1
  have dense := Laws.State.iterations_slotsOf coherent.dense
  have indexed := Coherent.indexed coherent
  have bounded : ∀ index ∈ Feature.MultiInstance.opening loop.mode run, index < run.instances.length :=
    fun index inside => (List.getElem?_eq_some_iff.mp (opening_waiting indexed inside)).1
  have eq := beginInstances_list ctx loop items run state dense bounded
  have keyed := keyedFold_coherent ctx loop items state coherent
  rw [keyedFold_run ctx loop items run state dense bounded] at keyed
  generalize (keyedFold ctx loop items run state).2.1.active = running at eq keyed
  generalize (keyedFold ctx loop items run state).2.1.begun = count at eq keyed
  have opened : Opening inv settled ctx loop state run (listFold ctx loop items run state)
      (Feature.MultiInstance.opening loop.mode run) := by
    unfold listFold enterAt requestOf
    refine foldl_prefix (fun pre acc => Opening inv settled ctx loop state run acc pre) _ _ _ [] _ (by simp only [List.nil_append])
      (fun pre index post acc whole held => ?_)
      ⟨entering, rfl, .refl _, rfl, rfl, rfl, rfl, rfl, rfl, fun _ member => member, fun entry member => .inl member, rfl,
        fun _ _ => rfl, fun _ none => (by cases none), fun _ none => (by cases none),
        ⟨[], rfl, rfl, fun _ none => by cases none⟩⟩
    obtain ⟨s, held_instances, held_requests⟩ := acc
    have nodup := whole ▸ opening_nodup loop.mode run
    have fresh : index ∉ pre := fun inside =>
      (List.nodup_append.mp nodup).2.2 index inside index (List.mem_cons_self ..) rfl
    have waiting := opening_waiting indexed (whole ▸ List.mem_append_right _ (List.mem_cons_self ..) :
      index ∈ Feature.MultiInstance.opening loop.mode run)
    refine enterInstance_opening ops held index fresh waiting placedStart _
      (instanceLocals_counted ctx loop index _ fun other inside => ?_)
    split at inside
    · rename_i name value found _
      exact ⟨name, found, (List.mem_singleton.mp inside) ▸ rfl⟩
    · cases inside
  rw [eq]
  generalize listFold ctx loop items run state = result at opened keyed
  obtain ⟨current, instances, requests⟩ := result
  obtain ⟨keeps, queuedAs⟩ := queueInstances_frame ctx loop.mode requests current
  have scopes := keeps.scopes
  have slots := keeps.slots
  have variables := keeps.variables
  have signals : current.batchSignals = state.batchSignals := opened.signals
  have tokens : current.batchTokens = state.batchTokens := opened.tokens
  have scopeIds : Laws.State.scopeIds (Feature.MultiInstance.queueInstances ctx loop.mode requests current) =
      Laws.State.scopeIds current := by simp only [State.scopeIds, scopes]
  refine ⟨_, instances, count, running, rfl, queueInstances_keeps ops opened.entering, ⟨rfl, by simpa only [State.instances_mk_slotsOf] using opened.length, fun index outside =>
    by simpa only [State.instances_mk_slotsOf] using opened.untouched index outside, fun index inside => ?_, fun first second scope inside one two =>
    opened.apart first inside second scope (by simpa only [State.instances_mk_slotsOf] using one) (by simpa only [State.instances_mk_slotsOf] using two),
    fun index inside => opening_waiting indexed inside⟩, keyed, slots.trans opened.slots,
    keeps.occurrences.trans opened.occurrences, fun entry member => scopes ▸ opened.kept entry member,
    fun entry member => ?_, keeps.occurrenceOrdinals.trans opened.counters, ⟨requests, opened.requested, ?_⟩, ?_,
    fun entry member outside => (opened.scopes entry (scopes ▸ member)).elim (fun old => absurd old outside)
      fun fresh => fresh.2.2.2, ⟨keeps.queuedSignals.trans opened.queuedSignals, keeps.queuedTokens.trans opened.queuedTokens⟩⟩
  · obtain ⟨scope, slot, bounds, rest⟩ := opened.entered index inside
    refine ⟨scope, by simpa only [State.instances_mk_slotsOf] using slot, scopeIds ▸ rest.1, fun entry member named => ?_, fun other held context => ?_, fun active => ?_⟩
    · rcases opened.scopes entry (scopes ▸ member) with old | new
      · have := ops.issued state entering.1 entry old
        rw [named] at this
        exact absurd this bounds.1
      · exact ⟨new.2.1, new.2.2.1⟩
    · rw [slots, opened.slots] at held
      exact absurd (ops.contexts state entering.1 other held scope context) bounds.1
    · exact absurd (placedStart scope active) bounds.1
  · rcases opened.scopes entry (scopes ▸ member) with old | ⟨fresh, _⟩
    · exact .inl old
    · exact .inr fresh
  · rcases queuedAs with ⟨queued, kept⟩ | ⟨schedule, parallel, queued, kept⟩
    · exact .inl ⟨signals ▸ queued, tokens ▸ kept⟩
    · exact .inr ⟨schedule, parallel, signals ▸ queued, tokens ▸ kept⟩
  · intro index scope slot
    by_cases inside : index ∈ Feature.MultiInstance.opening loop.mode run
    · obtain ⟨found, slot', bounds, rest⟩ := opened.entered index inside
      rw [slot] at slot'
      obtain rfl := Iteration.active.inj (Option.some.inj slot')
      refine .inr ⟨bounds.1, fun cib named => ?_⟩
      obtain ⟨entries, present, entry⟩ := rest.2 cib named
      exact ⟨entries, variables ▸ present, entry⟩
    · rw [opened.untouched index inside] at slot
      exact .inl slot

/-- What a committed `Hooks.arriveMultiInstance` did: an unavailable read held the begun occurrence, an empty body
completed it, and otherwise it entered the body's scope occurrence below the occurrence's own, which it owns, armed its
boundaries or not, and began the instances, at least one, every slot waiting. -/
theorem arriveMultiInstance_spec {ctx : Ctx} {header : Header} {envelope : Envelope} {loop : MultiInstance}
    {occurrence : Occurrence} {state after : State}
    (ran : Feature.MultiInstance.arriveMultiInstance ctx header envelope loop occurrence state = .ok after) :
    after = state.hold occurrence ∨
      (∃ writes, after = state.signal (.complete occurrence.id .outgoing writes .outward)) ∨
      ∃ locals, ∃ unarmed : Bool, ∃ strings count items, 0 < count ∧
        after = Feature.MultiInstance.beginInstances ctx loop items
        { scope := (state.enterScope header.id occurrence.scope locals (some occurrence.id)).2, element := header.id,
          occurrence := occurrence.id, members := items, strings,
          iterations := Iteration.slotsOf (List.replicate count .waiting) }
        (if unarmed then (state.enterScope header.id occurrence.scope locals (some occurrence.id)).1
          else (state.enterScope header.id occurrence.scope locals (some occurrence.id)).1.signal
            (.arm occurrence.id header.id occurrence.scope)) := by
  unfold Feature.MultiInstance.arriveMultiInstance at ran
  simp only [bind, Except.bind] at ran
  split at ran
  · cases ran
  · split at ran
    · cases ran
      exact .inl rfl
    · cases ran
      exact .inr (.inl ⟨_, rfl⟩)
    · rename_i nonempty _
      cases ran
      refine .inr (.inr ⟨_, _, _, _, _, Nat.pos_of_ne_zero fun empty => ?_, by rw [← Laws.State.waitingFor_eq]⟩)
      subst empty
      exact nonempty rfl

/-- What an instance submits fits the loop of its body's element and the input collection. -/
theorem submitted_fits {ctx : Ctx} {run : MultiInstanceRun} {loop : MultiInstance} {writes : List (String × Value)}
    {output : Option Value} (looped : Feature.MultiInstance.loopOf? ctx run = some loop)
    (ran : Feature.MultiInstance.submitted loop run writes = .ok output) : OutputFits ctx.program run output := by
  unfold Feature.MultiInstance.submitted at ran
  constructor
  · intro other linked named
    obtain rfl : other = loop := Option.some.inj ((linked : _ = some other).symm.trans looped)
    split at ran
    · simp_all only [Option.isSome_none, Bool.false_eq_true]
    · split at ran <;> (try split at ran) <;> cases ran <;> rfl
    · cases ran
  · intro value is strings
    split at ran
    · cases ran
      cases is
    · simp only [strings, ↓reduceIte] at ran
      split at ran
      · cases ran
        cases is
        exact ⟨_, rfl⟩
      all_goals cases ran
    · cases ran

/-- What a committed `Hooks.instanceCompleted` did for the instance in `scope`: it found the body's record `run` and
its loop, the slot `index` active in `scope`, an output that fits and the counters held (its `intact` check), recorded
the slot (`recorded`), leaving `scope`, wrote the body's counters or not, and completed the body or began the next
instances, completing it whenever the slot it recorded was the body's last unfilled one (`exhausts`). -/
structure Completes (ctx : Ctx) (body : OccurrenceId) (scope : ScopeOccurrenceId) (state after : State) (run : MultiInstanceRun)
    (loop : MultiInstance) (index : Nat) (output : Option Value) : Prop where
  found : Feature.MultiInstance.runOf? state body = some run
  looped : LoopOf ctx.program run.element loop
  /-- The running-scope index reads the slot (`MultiInstanceRun.activeIndex`, `Completes.slot`). -/
  named : run.activeIndex scope = some index
  fits : OutputFits ctx.program run output
  intact : Feature.MultiInstance.holdsCounts ctx (state.ownVariables run.scope)
      (Feature.MultiInstance.bodyCounts loop run.iterations.size run.completed) = true ∧
    Feature.MultiInstance.holdsCounts ctx (state.ownVariables scope) (Feature.MultiInstance.instanceCounts index) = true
  ends : ∃ results counted, Counted ctx.positionLe state scope (recorded run index output results) counted ∧
    (after = Feature.MultiInstance.finish ctx loop (recorded run index output results) counted ∨
      ∃ items, after = Feature.MultiInstance.beginInstances ctx loop items (recorded run index output results) counted)
  /-- Read off the counts (`Completes.exhausted`). -/
  exhausts : (run.fill index output).completed = (run.fill index output).iterations.size →
    ∃ results counted, Counted ctx.positionLe state scope (recorded run index output results) counted ∧
      after = Feature.MultiInstance.finish ctx loop (recorded run index output results) counted

/-- Slots each filled are all filled, as `MultiInstance.instanceCompleted` reads its exhaustion. -/
theorem filled_all {slots : List Iteration} (filled : ∀ slot ∈ slots, ∃ output, slot = .completed output) :
    slots.all Feature.MultiInstance.slotFilled = true :=
  List.all_eq_true.mpr fun slot inside => by
    obtain ⟨_, rfl⟩ := filled slot inside
    rfl

/-- A name none of a loop's item locals carries is not the item local's name under either binding. -/
theorem itemName_ne {ctx : Ctx} {loop : MultiInstance} {name : String} (data : loop.inputDataItem ≠ some name)
    (named : loop.inputDataItemName ≠ some name) (element : loop.elementVariable ≠ some name) :
    Feature.MultiInstance.itemName ctx loop ≠ some name := by
  unfold Feature.MultiInstance.itemName
  split
  · exact data
  · intro same
    cases found : loop.inputDataItemName with
    | none => rw [found] at same; exact element same
    | some other => rw [found] at same; exact named (found.trans same)

/-- The record `MultiInstance.runOf?` finds is one of the state's. -/
theorem found_mem {state : State} {body : OccurrenceId} {run : MultiInstanceRun}
    (found : Feature.MultiInstance.runOf? state body = some run) : run ∈ state.slots.multiInstances := by
  unfold Feature.MultiInstance.runOf? at found
  obtain ⟨record, stored, rfl⟩ := Option.map_eq_some_iff.mp found
  exact Laws.State.mem_multiInstanceList.mpr (by simpa only [State.run_occurrence, State.record_run] using stored)

/-- The record `MultiInstance.runOf?` finds for a body occurrence is that occurrence's. -/
theorem found_occurrence {state : State} {body : OccurrenceId} {run : MultiInstanceRun}
    (found : Feature.MultiInstance.runOf? state body = some run) : run.occurrence = body := by
  unfold Feature.MultiInstance.runOf? at found
  obtain ⟨record, _, rfl⟩ := Option.map_eq_some_iff.mp found
  exact Laws.State.run_occurrence record body

/-- A committed `Hooks.instanceCompleted` did what `Completes` says. -/
theorem instanceCompleted_spec {ctx : Ctx} {body : OccurrenceId} {occurrence : Occurrence} {writes : List (String × Value)}
    {state after : State} (ran : Feature.MultiInstance.instanceCompleted ctx body occurrence writes state = .ok after) :
    ∃ run loop index output, Completes ctx body occurrence.scope state after run loop index output := by
  unfold Feature.MultiInstance.instanceCompleted at ran
  simp only [bind, Except.bind] at ran
  cases found : Feature.MultiInstance.runOf? state body with
  | none => rw [found] at ran; cases ran
  | some run =>
  rw [found] at ran
  dsimp only at ran
  cases looped : Feature.MultiInstance.loopOf? ctx run with
  | none => rw [looped] at ran; cases ran
  | some loop =>
  rw [looped] at ran
  dsimp only at ran
  split at ran
  rotate_left
  · cases ran
  rename_i index indexed
  split at ran
  · cases ran
  rename_i output submittedOk
  split at ran
  · cases ran
  rename_i passed
  simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at passed
  refine ⟨run, loop, index, output, found, looped, indexed, submitted_fits looped submittedOk,
    Bool.and_eq_true _ _ ▸ passed.2, ?ends, fun filled => ?exhausts⟩
  case ends =>
    simp only [recorded_eq]
    repeat' split at ran
    -- The split's hypothesis on the body's counter locals says which `Counted` case holds: a wrong guess fails only
    -- after unfolding both outcomes, about 0.3 s a goal (2026-12-02, profiled).
    all_goals first
      | (cases ran; done)
      | (have _ : Feature.MultiInstance.counterLocals ctx (Feature.MultiInstance.bodyCounts loop
            (run.fill index output).iterations.size (run.fill index output).completed) = [] := by assumption
         cases ran
         first | exact ⟨_, _, .inl rfl, .inl rfl⟩ | exact ⟨_, _, .inl rfl, .inr ⟨_, rfl⟩⟩)
      | (cases ran
         first | exact ⟨_, _, .inr ⟨_, _, _, rfl⟩, .inl rfl⟩ | exact ⟨_, _, .inr ⟨_, _, _, rfl⟩, .inr ⟨_, rfl⟩⟩)
  case exhausts =>
    simp only [recorded_eq]
    repeat' split at ran
    all_goals first
      | (cases ran; done)
      | (cases ran; exact ⟨_, _, .inl rfl, rfl⟩)
      | (cases ran; exact ⟨_, _, .inr ⟨_, _, _, rfl⟩, rfl⟩)
      | simp_all

/-- The slot of a coherent body's run that its running-scope index reads for a completing instance is active in that
instance's scope occurrence. -/
theorem Completes.slot {ctx : Ctx} {body : OccurrenceId} {scope : ScopeOccurrenceId} {state after : State}
    {run : MultiInstanceRun} {loop : MultiInstance} {index : Nat} {output : Option Value}
    (done : Completes ctx body scope state after run loop index output) (coherent : Laws.State.Coherent run) :
    run.instances[index]? = some (.active scope) :=
  coherent.slot_of done.named

/-- A completing instance of a coherent body's run that fills the body's last unfilled slot completes the body. -/
theorem Completes.exhausted {ctx : Ctx} {body : OccurrenceId} {scope : ScopeOccurrenceId} {state after : State}
    {run : MultiInstanceRun} {loop : MultiInstance} {index : Nat} {output : Option Value}
    (done : Completes ctx body scope state after run loop index output) (coherent : Laws.State.Coherent run)
    (filled : ∀ slot ∈ run.instances.set index (.completed output), ∃ filled, slot = .completed filled) :
    ∃ results counted, Counted ctx.positionLe state scope (recorded run index output results) counted ∧
      after = Feature.MultiInstance.finish ctx loop (recorded run index output results) counted := by
  have held := coherent.held_of done.named
  have below : index < run.iterations.size :=
    (coherent.dense index).mp (Std.ExtTreeMap.isSome_getElem?_iff_mem.mp (by simp only [held, Option.isSome_some]))
  exact done.exhausts ((Laws.State.Coherent.full (Laws.State.fill_coherent coherent held output)).mpr
    (by rw [Laws.State.fill_instances coherent below]; exact filled))

/-- The run a completing instance of a coherent body's run records lists that instance completed. -/
theorem Completes.recorded_instances {ctx : Ctx} {body : OccurrenceId} {scope : ScopeOccurrenceId} {state after : State}
    {run : MultiInstanceRun} {loop : MultiInstance} {index : Nat} {output : Option Value}
    (done : Completes ctx body scope state after run loop index output) (coherent : Laws.State.Coherent run)
    (results : List String) : (recorded run index output results).instances = run.instances.set index (.completed output) := by
  have held := coherent.held_of done.named
  have below : index < run.iterations.size :=
    (coherent.dense index).mp (Std.ExtTreeMap.isSome_getElem?_iff_mem.mp (by simp only [held, Option.isSome_some]))
  exact (Laws.State.instances_congr (run := recorded run index output results) (other := run.fill index output) rfl).trans
    (Laws.State.fill_instances coherent below output)

/-- A run `fill` leaves coherent is coherent with any result names recorded. -/
theorem coherent_recorded {run : MultiInstanceRun} {index : Nat} {output : Option Value}
    (filled : Laws.State.Coherent (run.fill index output)) (results : List String) :
    Laws.State.Coherent (recorded run index output results) := by
  rw [recorded_eq]
  have view : ({ run.fill index output with results } : MultiInstanceRun).instances = (run.fill index output).instances :=
    Laws.State.instances_congr rfl
  exact ⟨filled.dense, filled.waiting, filled.running, filled.compact, view ▸ filled.counted, view ▸ filled.begun,
    filled.under⟩

/-- The run a completing instance of a coherent body's run records is coherent. -/
theorem Completes.recorded_coherent {ctx : Ctx} {body : OccurrenceId} {scope : ScopeOccurrenceId} {state after : State}
    {run : MultiInstanceRun} {loop : MultiInstance} {index : Nat} {output : Option Value}
    (done : Completes ctx body scope state after run loop index output) (coherent : Laws.State.Coherent run)
    (results : List String) : Laws.State.Coherent (recorded run index output results) := by
  exact coherent_recorded (Laws.State.fill_coherent coherent (coherent.held_of done.named) output) results

/-! ## The output collection

What a body's completion writes (`MultiInstance.finish`, `MultiInstance.written`) and what else the Multi-Instance hooks
queue: the begins of instances (`MultiInstance.queueInstances`). -/

/-- Slots each filled with an output are those `MultiInstance.output?` reads off them, in order. -/
theorem filled_outputs : ∀ {slots : List Iteration}, (∀ slot ∈ slots, ∃ value, slot = .completed (some value)) →
    slots = (slots.filterMap Feature.MultiInstance.output?).map fun value => .completed (some value)
  | [], _ => rfl
  | slot :: rest, filled => by
    obtain ⟨value, rfl⟩ := filled slot (List.mem_cons_self ..)
    rw [List.filterMap_cons_some (by rfl), List.map_cons,
      ← filled_outputs fun other inside => filled other (List.mem_cons_of_mem _ inside)]

/-- The output collection of outputs that are Strings whenever the input collection is a String List lists them. -/
theorem outputCollection_lists {strings : Bool} {outputs : List Value}
    (texts : ∀ value ∈ outputs, strings = true → ∃ text, value = .string text) :
    ListsOutputs (Feature.MultiInstance.outputCollection strings outputs) outputs := by
  unfold Feature.MultiInstance.outputCollection
  cases strings with
  | true =>
    refine .inr ⟨_, rfl, ?_⟩
    induction outputs with
    | nil => rfl
    | cons value rest held =>
      obtain ⟨text, rfl⟩ := texts value (List.mem_cons_self ..) rfl
      rw [List.filterMap_cons_some (by rfl), List.map_cons,
        held fun other inside => texts other (List.mem_cons_of_mem _ inside)]
  | false => exact .inl rfl

/-- A body's completion completes its occurrence, writing what `WritesCollection` allows. -/
theorem finish_spec (ctx : Ctx) (loop : MultiInstance) (run : MultiInstanceRun) (state : State) :
    ∃ writes, Feature.MultiInstance.finish ctx loop run state =
      state.signal (.complete run.occurrence .outgoing writes .outward) ∧ WritesCollection ctx.program loop run writes := by
  refine ⟨_, rfl, fun name value member => ?_⟩
  split at member
  · rename_i filled
    have each : ∀ slot ∈ run.instances, ∃ output, slot = .completed output := fun slot inside => by
      have := List.all_eq_true.mp filled slot inside
      cases slot <;> first | exact ⟨_, rfl⟩ | cases this
    unfold Feature.MultiInstance.written at member
    split at member
    · rename_i _ aggregates _
      obtain ⟨-, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp member)
      refine ⟨aggregates, each, fun named fits => ⟨_, outputCollection_lists fun value inside strings => ?_,
        filled_outputs fun slot inside => ?_⟩⟩
      · obtain ⟨slot, present, read⟩ := List.mem_filterMap.mp inside
        obtain ⟨output, rfl⟩ := each slot present
        exact (fits output present).2 value read strings
      · obtain ⟨output, rfl⟩ := each slot inside
        obtain ⟨value, rfl⟩ := Option.isSome_iff_exists.mp ((fits output inside).1 named)
        exact ⟨value, rfl⟩
    · cases member
    · cases member
  · cases member

/-- Under `MultiInstanceOutputs.aggregates` the completion of a body whose loop names an output collection and whose
every slot is filled writes that collection. -/
theorem finish_collects (ctx : Ctx) {loop : MultiInstance} (run : MultiInstanceRun) (state : State) {name : String}
    (aggregates : ctx.program.options.multiInstanceOutputs = .aggregates) (named : loop.outputCollection = some name)
    (filled : ∀ slot ∈ run.instances, ∃ output, slot = .completed output) :
    ∃ writes value, Feature.MultiInstance.finish ctx loop run state =
      state.signal (.complete run.occurrence .outgoing writes .outward) ∧ (name, value) ∈ writes := by
  refine ⟨_, Feature.MultiInstance.outputCollection run.strings (run.instances.filterMap Feature.MultiInstance.output?),
    rfl, ?_⟩
  rw [ite_eq_left_of_eq_true _ _ (eq_true (filled_all filled))]
  unfold Feature.MultiInstance.written
  rw [aggregates, named]
  exact List.mem_singleton_self _

/-- Beginning a body's instances queues only signals that begin its instances (`instanceRequest`). -/
theorem beginInstances_signals (ctx : Ctx) (loop : MultiInstance) (items : Array Value) (run : MultiInstanceRun)
    (state : State) : ∃ begins : List BeginRequest,
      (Feature.MultiInstance.beginInstances ctx loop items run state).batchSignals = state.batchSignals ++ begins.map .begin ∧
        (Feature.MultiInstance.beginInstances ctx loop items run state).queuedSignals = state.queuedSignals ∧
        ∀ request ∈ begins, ∃ scope, request = instanceRequest run scope := by
  rw [beginInstances_eq]
  generalize hfold : keyedFold ctx loop items run state = folded
  obtain ⟨current, begun, requests⟩ := folded
  have kept : (fun acc : State × MultiInstanceRun × List BeginRequest => acc.1.batchSignals = state.batchSignals ∧
      acc.1.queuedSignals = state.queuedSignals ∧ ∀ request ∈ acc.2.2, ∃ scope, request = instanceRequest run scope)
      (current, begun, requests) := by
    rw [← hfold]
    unfold keyedFold
    refine Laws.State.foldl_keeps (fun acc : State × MultiInstanceRun × List BeginRequest =>
      acc.1.batchSignals = state.batchSignals ∧ acc.1.queuedSignals = state.queuedSignals ∧
        ∀ request ∈ acc.2.2, ∃ scope, request = instanceRequest run scope) _ _ _
      (fun acc _ _ held => ?_) ⟨rfl, rfl, fun _ none => by cases none⟩
    obtain ⟨s, _, _⟩ := acc
    dsimp only [enterAt, requestOf] at held ⊢
    rw [Laws.State.enterScope_eq]
    refine ⟨held.1, held.2.1, fun request member => ?_⟩
    rcases List.mem_cons.mp member with new | old
    · exact ⟨_, new⟩
    · exact held.2.2 request old
  dsimp only
  obtain ⟨keeps, queuedAs⟩ := queueInstances_frame ctx loop.mode requests.reverse current
  rw [setRun_eq]
  rcases queuedAs with ⟨queued, _⟩ | ⟨_, _, queued, _⟩
  · exact ⟨requests.reverse, queued.trans (by rw [kept.1]), keeps.queuedSignals.trans kept.2.1,
      fun request inside => kept.2.2 request (List.mem_reverse.mp inside)⟩
  · exact ⟨[], queued.trans (by rw [kept.1]; simp only [List.map_nil, List.append_nil]), keeps.queuedSignals.trans kept.2.1, fun _ none => by cases none⟩

/-! ## Counters

What `Hooks.instanceCompleted` reads of CIB's counter locals (CIB-INT-0018). -/

/-- The run `MultiInstance.runOf?` finds for a body occurrence is the one record of it. -/
theorem runOf?_keyed {state : State} {body : OccurrenceId} {found run : MultiInstanceRun} (_keyed : RunsKeyed state)
    (located : Feature.MultiInstance.runOf? state body = some found) (member : run ∈ state.slots.multiInstances)
    (owns : run.occurrence = body) : found = run := by
  unfold Feature.MultiInstance.runOf? at located
  obtain ⟨record, stored, rfl⟩ := Option.map_eq_some_iff.mp located
  have mine := Laws.State.mem_multiInstanceList.mp member
  rw [owns, stored] at mine
  rw [← Laws.State.run_record run, ← Option.some.inj mine, owns]

/-- `MultiInstance.holdsCounts` holding a count binds its counter local to it. -/
theorem holdsCounts_lookup {ctx : Ctx} {variables : List (String × Value)} {name : String} {count : Nat}
    {counts : List (String × Nat)} (cib : ctx.program.options.multiInstanceCounters = .cibLocals)
    (held : Feature.MultiInstance.holdsCounts ctx variables counts = true) (named : counts.lookup name = some count)
    (listed : (name, count) ∈ counts) : variables.lookup name = some (.int count) := by
  unfold Feature.MultiInstance.holdsCounts Feature.MultiInstance.counterLocals at held
  rw [cib] at held
  have each := List.all_eq_true.mp held (name, .int count) (List.mem_map.mpr ⟨(name, count), listed, rfl⟩)
  dsimp only at each
  rw [named] at each
  split at each
  · rename_i actual expected found same
    obtain rfl := Option.some.inj same
    rw [found]
    cases actual <;> first
      | exact absurd each Bool.false_ne_true
      | exact congrArg (some ∘ Value.int) (eq_of_beq each)
  · cases each

/-- The filled slots `MultiInstance.bodyCounts` counts. -/
theorem filledCount_eq (run : MultiInstanceRun) :
    (run.instances.filter Feature.MultiInstance.slotFilled).length = filledCount run := by
  unfold filledCount
  congr 2

/-- An instance's counter and its body's counts as `MultiInstance.instanceCounts` and `MultiInstance.bodyCounts` list
them. -/
theorem counts_eq (loop : MultiInstance) (run : MultiInstanceRun) (index : Nat) (coherent : Laws.State.Coherent run) :
    Feature.MultiInstance.instanceCounts index = [("loopCounter", index)] ∧
      Feature.MultiInstance.bodyCounts loop run.iterations.size run.completed = [("nrOfInstances", run.instances.length),
        ("nrOfActiveInstances", activeCount loop.mode run), ("nrOfCompletedInstances", filledCount run)] := by
  have names := Laws.IL.multiInstanceCounterNames_eq
  have size := (Laws.State.instances_length run).symm
  have completed : run.completed = filledCount run := by
    rw [coherent.counted]
    unfold filledCount
    congr 2
  refine ⟨?_, ?_⟩
  · unfold Feature.MultiInstance.instanceCounts
    rw [names]
    rfl
  · unfold Feature.MultiInstance.bodyCounts activeCount
    rw [names, size, completed]
    cases loop.mode <;> rfl

end Kernel.Laws.MultiInstance
