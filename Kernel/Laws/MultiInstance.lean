module

public import Kernel.Laws.MultiInstance.Rules
public import Kernel.Laws.MultiInstance.Entering
public import Kernel.Laws.MultiInstance.Opening
public import Kernel.Feature.MultiInstance
import Kernel.Laws.IL.Types.Options
import all Kernel.Feature.MultiInstance
import Kernel.Laws.IL

/-! # Laws of Multi-Instance Activities

What `Kernel.Feature.MultiInstance`'s hooks keep and do: the state invariant of the proof wave through the operations
record `MultiInstanceOps`, what a committed hook did (`*_spec`), what a body's completion writes (`WritesCollection`),
and the Multi-Instance lane's rules of `Kernel.Laws.MultiInstance.Rules`. This is the one module that sees the feature's
bodies; what follows from these facts without them is `Kernel.Proofs.MultiInstance.Hooks`'. Nothing executable imports
this module.
-/

-- guard-exception(10): the hook specs read `Feature.MultiInstance`'s bodies, which only this module may open; 2026-12-12:
-- split-off `Laws.MultiInstance.Staged` (R-01's staged instances) drew one `import all` finding, two guard-15 cone
-- findings and a sixth direct importer of this module (guard 15).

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

/-- Setting a body's slot record leaves every reservation still to be made (`Laws.Step.OccurPending`) as it was. -/
theorem setRun_occurPending (state : State) (next : MultiInstanceRun) (element : ElementId) :
    Laws.Step.OccurPending (Feature.MultiInstance.setRun state next) element ↔ Laws.Step.OccurPending state element := by
  unfold Feature.MultiInstance.setRun
  rfl

/-- The records after setting `next`: `next`'s under its body occurrence's key, in place of the one there. -/
theorem setRun_runs (state : State) (next : MultiInstanceRun) :
    (Feature.MultiInstance.setRun state next).slots.multiInstanceMap =
      state.slots.multiInstanceMap.insert next.occurrence next.asRecord := by
  unfold Feature.MultiInstance.setRun
  rfl

/-- The marks after setting `next`: its body occurrence's among them. -/
theorem setRun_marks (state : State) (next : MultiInstanceRun) :
    (Feature.MultiInstance.setRun state next).slots.touchedBodies = state.slots.touchedBodies.insert next.occurrence () := by
  unfold Feature.MultiInstance.setRun
  rfl

/-- **Multiplicity of the Multi-Instance runs** (K5a): setting the run of a body no running record is keyed by adds one
record. Its creating caller, `Hooks.behaveBody`, sets the run of the body `Step.begin` has just begun, which no
running record is keyed by (`Laws.Step.BodyPhases.unrun`, the premise `Laws.Step.HookContract.enterBody`
hands over). -/
theorem setRun_size (state : State) (next : MultiInstanceRun)
    (unrun : ∀ run ∈ state.slots.multiInstances, run.occurrence ≠ next.occurrence) :
    (Feature.MultiInstance.setRun state next).slots.multiInstanceMap.size = state.slots.multiInstanceMap.size + 1 := by
  have unkeyed : state.slots.multiInstanceMap.contains next.occurrence = false := by
    cases found : state.slots.multiInstanceMap[next.occurrence]? with
    | none => rw [Std.ExtTreeMap.contains_eq_isSome_getElem?, found]; rfl
    | some record =>
      have member : record.asRun next.occurrence ∈ state.slots.multiInstances := by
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
the body's counters written or not, and the facts of the instances it begins next recorded. -/
def Counted (le : Issue → Issue → Bool) (state : State) (scope : ScopeOccurrenceId) (next : MultiInstanceRun)
    (counted : State) : Prop :=
  ∃ facts, counted = (leftWith le state scope next).recordWrites facts ∨
    ∃ target writes writer, (writer.offered = true ∧ writer.transients = []) ∧
      counted = ((leftWith le state scope next).signal (.write target writes writer)).recordWrites facts

/-- Recording nothing changes nothing, as where a completion begins no instance (`Counted`). -/
private theorem unrecorded (state : State) : state = state.recordWrites [] := by
  rw [Laws.State.recordWrites_eq, List.append_nil]

theorem Counted.left (le : Issue → Issue → Bool) (state : State) (scope : ScopeOccurrenceId) (next : MultiInstanceRun) :
    Counted le state scope next (leftWith le state scope next) := ⟨[], .inl (unrecorded _)⟩

theorem Counted.wrote (le : Issue → Issue → Bool) (state : State) (scope : ScopeOccurrenceId) (next : MultiInstanceRun)
    (target : ScopeOccurrenceId) (writes : List (String × Value)) (writer : Writer) (offered : writer.offered = true ∧ writer.transients = []) :
    Counted le state scope next ((leftWith le state scope next).signal (.write target writes writer)) :=
  ⟨[], .inr ⟨_, _, _, offered, unrecorded _⟩⟩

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

/-- Entering an instance's scope occurrence (`MultiInstance.beginInstances`). -/
def enterAt (ctx : Ctx) (loop : MultiInstance) (items : Array Value) (run : MultiInstanceRun) (s : State)
    (index : Nat) : State × ScopeOccurrenceId :=
  s.enterScope run.element run.scope (Feature.MultiInstance.instanceLocals ctx loop items index) none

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
  unfold Feature.MultiInstance.beginInstances Feature.MultiInstance.enterInstances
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
  /-- An instance staged behind its `asyncBefore` job in its slot's scope occurrence before the slot opens (R-01, C2). -/
  stage : ∀ state element scope body dueMs priority, inv state → scope ∈ Laws.State.scopeIds state →
    (∀ run ∈ state.slots.multiInstances, Iteration.active scope ∉ run.instances) → settled state body →
    program.stagesInstances element = true →
    Laws.Flow.Anchored inv program state element scope →
    inv (state.openInstanceJob dueMs priority element scope body).1 ∧
      (∀ id, settled state id → settled (state.openInstanceJob dueMs priority element scope body).1 id) ∧
      Laws.State.ScopeGrows state (state.openInstanceJob dueMs priority element scope body).1
  /-- An instance's `asyncAfter` job (R-04) stood once the instance completed in the scope occurrence whose active slot
  the running-scope index reads (`MultiInstanceRun.activeIndex`), which stands (`Feature.MultiInstance.stand`): the slot keeping its writes, then its anchor opened on the
  element's job counter, anchored where the instance was entered for it, as `stage` is. -/
  standAfter : ∀ state run index scope writes priority, inv state → run ∈ state.slots.multiInstances →
    run.activeIndex scope = some index → scope ∈ Laws.State.scopeIds state →
    Laws.Flow.Anchored inv program
      (Feature.MultiInstance.setRun state { run with awaiting := run.awaiting.insert index writes }) run.element scope →
    inv (Feature.MultiInstance.setRun state { run with awaiting := run.awaiting.insert index writes }) ∧
      inv (Feature.MultiInstance.stand run index scope writes priority state) ∧
      ∀ id, settled state id → settled (Feature.MultiInstance.stand run index scope writes priority state) id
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
  /-- Every scope occurrence a slot holds was issued (`Laws.State.SlotScope`), so no scope occurrence entered later is
  one. -/
  slotScopesIssued : ∀ state, inv state → ∀ scope, Laws.State.SlotScope state scope → Laws.State.ScopeIssued state scope
  /-- A scope occurrence entered below one that stands, for an element anchored there, under a key never issued before,
  which every history then holds: an instance's, which no occurrence owns. -/
  enter : ∀ state element parent locals, inv state → parent ∈ Laws.State.scopeIds state →
    Laws.Flow.EntrySource state element parent none → Laws.Flow.Anchored inv program state element parent →
    inv (state.enterScope element parent locals none).1 ∧
      (∀ id, settled state id → settled (state.enterScope element parent locals none).1 id) ∧
      Laws.State.ScopeFresh state (state.enterScope element parent locals none).1 (state.enterScope element parent locals none).2
  /-- A body's counters bound in a scope occurrence that stands, logging no write; none where the profile holds none. -/
  bind : ∀ state scope locals, inv state → scope ∈ Laws.State.scopeIds state →
    (program.options.multiInstanceCounters = .none → locals = []) →
    inv (state.bindLocals scope locals) ∧ ∀ id, settled state id → settled (state.bindLocals scope locals) id
  /-- An instance begun, whose request carries no writes and no offers: its element loops, so it is an Activity's or a Scope's. -/
  begin : ∀ state request, inv state → Laws.State.names request = [] → request.writes = [] ∧ request.offers = [] → request.scope ∈ Laws.State.scopeIds state →
    (∃ body, request.continuation = .multiInstance body ∧ settled state body) →
    (program.stagesInstances request.element = false) → (∃ loop, LoopOf program request.element loop) →
    Laws.Flow.BeginAnchored inv program state request →
    inv (state.signal (.begin request)) ∧ ∀ id, settled state id → settled (state.signal (.begin request)) id
  /-- Begins put on the closure's work stack, as only the depth-first schedule has a body do. -/
  defer : ∀ state requests, inv state → program.options.branchSchedule = .declarationDepthFirst →
    (∀ request ∈ requests, Laws.State.names request = [] ∧ request.scope ∈ Laws.State.scopeIds state ∧
      (∃ body, request.continuation = .multiInstance body ∧ settled state body) ∧
      BeginsInstance program request) →
    (∀ request ∈ requests, Laws.Flow.BeginAnchored inv program state request) →
    inv (state.deferBegins requests) ∧ ∀ id, settled state id → settled (state.deferBegins requests) id
  /-- An instance's end recorded: its scope occurrence left and its slot ended, completed with an output that fits or
  terminated, which keeps the body's occurrence settled, its scope occurrence standing and its instances placed. -/
  record : ∀ le state run index scope how results, inv state → run ∈ state.slots.multiInstances →
    run.instances[index]? = some (.active scope) → scope ∈ Laws.State.scopeIds state → OutputFits program run how →
    inv (leftWith le state scope (recorded run index how results)) ∧
      settled (leftWith le state scope (recorded run index how results)) run.occurrence ∧
      run.scope ∈ Laws.State.scopeIds (leftWith le state scope (recorded run index how results)) ∧
      Laws.State.Placed (leftWith le state scope (recorded run index how results)) (recorded run index how results)
  /-- A body's slot record set once its instances are entered: `next` opens `base`, which, unless every slot of it
  waits, is the body's record already held and opens by its element's loop, and which is any record held under the
  body's key; its element is anchored at its scope occurrence. -/
  runs : ∀ state base next loop, inv state → settled state next.occurrence → Laws.State.Placed state next →
    Laws.State.Coherent next → Opens state base next loop → Laws.Flow.Anchored inv program state next.element next.scope →
    ((∃ slot ∈ base.instances, slot ≠ .waiting) → base ∈ state.slots.multiInstances ∧ LoopOf program base.element loop) →
    (∃ entry ∈ state.scopes, entry.id = next.scope ∧ entry.parent = some next.occurrence.scope ∧
      entry.occurrence = some next.occurrence) →
    (∀ run ∈ state.slots.multiInstances, run.occurrence = next.occurrence → run = base) →
    inv (Feature.MultiInstance.setRun state next) ∧
      ∀ id, settled state id → settled (Feature.MultiInstance.setRun state next) id
  /-- A body's counters written, which every Conditional item is offered and the commit keeps. -/
  write : ∀ state scope writes writer, inv state → writer.offered = true ∧ writer.transients = [] → inv (state.signal (.write scope writes writer)) ∧
    ∀ id, settled state id → settled (state.signal (.write scope writes writer)) id
  /-- The journal facts of the locals a body or its instances were entered with. -/
  recordWrites : ∀ state facts, inv state → inv (state.recordWrites facts) ∧
    ∀ id, settled state id → settled (state.recordWrites facts) id

/-- What a body's own entry (`Feature.MultiInstance.enterBody`) needs beside what its instances do: the begun occurrence
held, or its scope occurrence entered, which binds nothing. Both change what may hang on the occurrence, so an invariant
that reads that proves them of the entry itself, and takes `MultiInstanceOps` alone for the rest. -/
structure BodyOps (program : Program) (inv : State → Prop) (settled : State → OccurrenceId → Prop) : Prop
    extends MultiInstanceOps program inv settled where
  hold : ∀ state held, inv state → held ∈ state.occurrences → held.begun = true → inv (state.hold held)
  enterBody : ∀ state occurrence, inv state → occurrence ∈ state.occurrences → occurrence.begun = true →
    Laws.Flow.OwnsNone state occurrence.id →
    inv (state.enterScope occurrence.element occurrence.scope [] (some occurrence.id)).1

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

/-- A request that names no occurrence names no reservation. -/
theorem unreserved_of_names {request : BeginRequest} (names : Laws.State.names request = []) : request.reserved = none := by
  cases named : request.reserved with
  | none => rfl
  | some id => simp [Laws.State.names, named] at names

/-- Queuing the instances' begins keeps what a body keeps while it enters. -/
theorem queueInstances_keeps {ctx : Ctx} (ops : MultiInstanceOps ctx.program inv settled)
    {mode : MultiInstanceMode} {run : MultiInstanceRun} {state : State} {instances : List Iteration}
    {requests : List BeginRequest}
    (unheld : ∀ request ∈ requests, ctx.program.stagesInstances request.element = false)
    (looped : ∀ request ∈ requests, ∃ loop, LoopOf ctx.program request.element loop)
    (light : ∀ request ∈ requests, request.writes = [] ∧ request.offers = [])
    (entering : Entering inv settled run state instances requests) :
    Entering inv settled run (Feature.MultiInstance.queueInstances ctx mode requests state) instances [] := by
  have empty : ∀ {current}, Entering inv settled run current instances requests →
      Entering inv settled run current instances [] := fun held =>
        ⟨held.1, held.2.1, held.2.2.1, held.2.2.2.1, by simp only [List.not_mem_nil, false_implies, implies_true], held.2.2.2.2.2⟩
  have signalled : Entering inv settled run
      (requests.foldl (fun state request => state.signal (.begin request)) state) instances requests := by
    refine Laws.State.foldl_keeps (fun state => Entering inv settled run state instances requests) _ requests state
      (fun current request member held => ?_) entering
    obtain ⟨begun, carry⟩ := ops.begin _ _ held.1 (held.2.2.2.2.1 request member).1 (light request member)
      (held.2.2.2.2.1 request member).2.1 ⟨_, (held.2.2.2.2.1 request member).2.2.2.1, held.2.1⟩
      (unheld request member) (looped request member) (held.begins member)
    exact held.frame begun (carry _ held.2.1) (by rw [Laws.State.signal_eq])
      (by rw [Laws.State.signal_eq]; exact .refl _) (by rw [Laws.State.signal_eq])
  unfold Feature.MultiInstance.queueInstances
  split
  · exact empty signalled
  · rename_i schedule
    split
    · obtain ⟨deferred, carry⟩ := ops.defer _ _ entering.1 schedule
        (fun request member => ⟨(entering.2.2.2.2.1 request member).1, (entering.2.2.2.2.1 request member).2.1,
          ⟨_, (entering.2.2.2.2.1 request member).2.2.2.1, entering.2.1⟩, unheld request member, looped request member, unreserved_of_names (entering.2.2.2.2.1 request member).1⟩)
        fun _ member => entering.begins member
      exact empty (entering.frame deferred (carry _ entering.2.1) (by rw [Laws.State.deferBegins_eq])
        (by rw [Laws.State.deferBegins_eq]; exact .refl _) (by rw [Laws.State.deferBegins_eq]))
    · exact empty signalled

/-- Under `cibLocals` and an item local not named `loopCounter`, the scope occurrence `scope` holds
`loopCounter = index` (CIB-INT-0018). -/
def CounterIn (ctx : Ctx) (loop : MultiInstance) (s : State) (index : Nat) (scope : ScopeOccurrenceId) : Prop :=
  ctx.program.options.multiInstanceCounters = .cibLocals → Feature.MultiInstance.itemName ctx loop ≠ some "loopCounter" →
    ∃ entries, s.variables[scope]? = some entries ∧ entries["loopCounter"]? = some (Value.int index .integer)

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
      entry.calledInstance = none ∧ entry.frame = false
  length : acc.2.1.length = run.instances.length
  untouched : ∀ index, index ∉ done → acc.2.1[index]? = run.instances[index]?
  entered : ∀ index ∈ done, ∃ scope, acc.2.1[index]? = some (.active scope) ∧
    (¬ Laws.State.ScopeIssued start scope ∧ Laws.State.ScopeIssued acc.1 scope) ∧ scope ∈ Laws.State.scopeIds acc.1 ∧
    CounterIn ctx loop acc.1 index scope
  apart : ∀ first ∈ done, ∀ (second : Nat) (scope : ScopeOccurrenceId), acc.2.1[first]? = some (.active scope) →
    acc.2.1[second]? = some (.active scope) → first = second
  requested : Requested run done acc.2.1 acc.2.2
  /-- Each scope occurrence new since `start` is an active slot's. -/
  covered : ∀ entry ∈ acc.1.scopes, entry ∈ start.scopes ∨ Iteration.active entry.id ∈ acc.2.1

/-- Staging no request leaves the state. -/
theorem stageRequests_nil (body : OccurrenceId) (priorities : List (Option Int)) (state : State) :
    Feature.MultiInstance.stageRequests body [] priorities state = state := by
  simp only [Feature.MultiInstance.stageRequests]

/-- Staging requests stages the first with the first priority, then the rest with the rest from the state it leaves. -/
theorem stageRequests_cons (body : OccurrenceId) (request : BeginRequest) (rest : List BeginRequest)
    (priorities : List (Option Int)) (state : State) :
    Feature.MultiInstance.stageRequests body (request :: rest) priorities state = Feature.MultiInstance.stageRequests body rest
      priorities.tail (state.openInstanceJob state.logicalTimeMs priorities.head?.join request.element request.scope body).1 := by
  rw [Feature.MultiInstance.stageRequests]

/-- Staging the instances' requests behind their jobs (R-01), for an element that stages them
(`Program.stagesInstances`), before their slots open, keeps what a body keeps while it enters. -/
theorem stageRequests_keeps (ops : MultiInstanceOps program inv settled)
    {run : MultiInstanceRun} {state : State} {instances : List Iteration} {requests : List BeginRequest}
    {priorities : List (Option Int)}
    (staged : ∀ request ∈ requests,
      program.stagesInstances request.element = true)
    (unslotted : ∀ request ∈ requests, ∀ other ∈ state.slots.multiInstances, Iteration.active request.scope ∉ other.instances)
    (entering : Entering inv settled run state instances requests) :
    Entering inv settled run (Feature.MultiInstance.stageRequests run.occurrence requests priorities state) instances [] := by
  have held : ∀ (rest : List BeginRequest) (priorities : List (Option Int)) (current : State),
      (∀ request ∈ rest, request ∈ requests) →
      Entering inv settled run current instances requests ∧ current.slots.multiInstances = state.slots.multiInstances →
      Entering inv settled run (Feature.MultiInstance.stageRequests run.occurrence rest priorities current) instances
        requests ∧ (Feature.MultiInstance.stageRequests run.occurrence rest priorities current).slots.multiInstances =
          state.slots.multiInstances := by
    intro rest
    induction rest with
    | nil => intro _ current _ held; rw [stageRequests_nil]; exact held
    | cons request rest ih =>
    intro priorities current within held
    rw [stageRequests_cons]
    have member := within request (List.mem_cons.mpr (.inl rfl))
    refine ih _ _ (fun other inside => within other (List.mem_cons.mpr (.inr inside))) ?_
    obtain ⟨held, runs⟩ := held
    have facts := held.2.2.2.2.1 request member
    obtain ⟨kept, carry, grows⟩ := ops.stage current request.element request.scope run.occurrence current.logicalTimeMs
      priorities.head?.join held.1 facts.2.1 (fun other inside => unslotted request member other (runs ▸ inside)) held.2.1
      (staged request member) (held.begins member).1
    have frame := Laws.State.openInstanceJob_frame current current.logicalTimeMs priorities.head?.join request.element
      request.scope run.occurrence
    have same := congrArg (·.multiInstances) frame.2.1
    exact ⟨held.frame kept (carry _ held.2.1) frame.1 grows same, same.trans runs⟩
  obtain ⟨held, -⟩ := held requests priorities state (fun _ inside => inside) ⟨entering, rfl⟩
  exact ⟨held.1, held.2.1, held.2.2.1, held.2.2.2.1, by simp only [List.not_mem_nil, false_implies, implies_true],
    held.2.2.2.2.2⟩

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
  have source := entering.source
  obtain ⟨holds, carried, stands, rest⟩ := entering
  obtain ⟨placed, queued, held⟩ := rest
  obtain ⟨entered, carry, fresh⟩ := ops.enter state run.element run.scope locals holds stands source anchored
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
        simp only [State.ScopeOccurrence.parent_eq, State.ScopeOccurrenceId.parent?_child, and_self]
  · rcases List.mem_append.mp inside with old | new
    · obtain ⟨bare, standing, rest⟩ := queued request old
      obtain ⟨incoming, continued, entry, ⟨member, facts⟩⟩ := rest
      exact ⟨bare, Laws.State.mem_keys_insert_of scopesKeyed standing apart, incoming, continued, entry,
        Laws.State.mem_scopeList_insert_of scopesKeyed member (apart entry member), facts⟩
    · rw [List.mem_singleton.mp new]
      exact ⟨by simp only [State.names, Option.toList_none, List.append_nil], List.mem_map_of_mem Laws.State.mem_scopeList_insert_self, rfl, rfl, _,
        Laws.State.mem_scopeList_insert_self, rfl, rfl, rfl, rfl⟩

/-- Entering the waiting slot `index` extends what entering the instances keeps and records. -/
theorem enterInstance_opening (ops : MultiInstanceOps program inv settled) {ctx : Ctx} {loop : MultiInstance}
    {start : State} {run : MultiInstanceRun} {s : State} {instances : List Iteration} {requests : List BeginRequest}
    {done : List Nat} (opening : Opening inv settled ctx loop start run (s, instances, requests) done) (index : Nat)
    (fresh : index ∉ done) (waiting : run.instances[index]? = some .waiting)
    (placedStart : ∀ scope, Iteration.active scope ∈ run.instances → Laws.State.ScopeIssued start scope)
    (locals : List (String × Value))
    (counted : ctx.program.options.multiInstanceCounters = .cibLocals →
      Feature.MultiInstance.itemName ctx loop ≠ some "loopCounter" → ∃ earlier later,
        locals = earlier ++ ("loopCounter", Value.int index .integer) :: later ∧ ∀ other ∈ later, other.1 ≠ "loopCounter") :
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
    ?_, fun entry member => ?_⟩
  · rcases Laws.State.mem_scopeList_insert_cases member with old | new
    · exact opening.scopes entry old
    · rw [new]
      exact .inr ⟨unissuedStart, Kernel.Laws.State.ScopeOccurrenceId.parent?_child _ _ _, rfl, rfl, rfl⟩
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
  · rcases Laws.State.mem_scopeList_insert_cases member with old | new
    · refine (opening.covered entry old).imp_right fun active => ?_
      obtain ⟨slot, found⟩ := List.mem_iff_getElem?.mp active
      have differs : index ≠ slot := fun same => by
        rw [← same, untouched index fresh, waiting] at found
        cases found
      exact List.mem_of_getElem? (i := slot) (by rw [List.getElem?_set_ne differs]; exact found)
    · rw [new]
      exact .inr (List.mem_of_getElem? (i := index) (List.getElem?_set_self below))

/-- The locals an instance is entered with hold its `loopCounter` last under `cibLocals` and an item local not named
`loopCounter`. -/
theorem instanceLocals_counted (ctx : Ctx) (loop : MultiInstance) (index : Nat) (item : List (String × Value))
    (named : ∀ other ∈ item, ∃ name, Feature.MultiInstance.itemName ctx loop = some name ∧ other.1 = name) :
    ctx.program.options.multiInstanceCounters = .cibLocals →
      Feature.MultiInstance.itemName ctx loop ≠ some "loopCounter" → ∃ earlier later,
        Feature.MultiInstance.counterLocals ctx (Feature.MultiInstance.instanceCounts index) ++ item =
          earlier ++ ("loopCounter", Value.int index .integer) :: later ∧ ∀ other ∈ later, other.1 ≠ "loopCounter" := by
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

/-- `Placed` reads only a run's list view, scope occurrence and element. -/
theorem _root_.Kernel.Laws.State.Placed.of_instances {s : State} {run next : MultiInstanceRun}
    (placed : Laws.State.Placed s run) (same : next.instances = run.instances) (scope : next.scope = run.scope)
    (element : next.element = run.element := by rfl) :
    Laws.State.Placed s next := by
  intro active member
  rw [same] at member
  rw [scope, element]
  exact placed active member

/-- What a body keeps while it enters, stated over its own list view. -/
theorem Entering.view {run : MultiInstanceRun} {state : State} {instances : List Iteration}
    {requests : List BeginRequest} (entering : Entering inv settled run state instances requests)
    (view : run.instances = instances) : Entering inv settled run state run.instances requests :=
  view ▸ entering

@[simp] theorem begunRun_instances (run : MultiInstanceRun) (instances : List Iteration) (count : Nat)
    (active : ActiveIndex) : (begunRun run instances count active).instances = instances :=
  Laws.State.instances_mk_slotsOf

/-- The shape generating a body's instances, from `state`, leaves in the state `queued` it sets the body's slot record in,
to `run` with the slots `instances`, whether it begins or stages them (R-01): slots that open `run` by the loop's mode,
the feature slots and scope occurrences of `state` and others issued since, each slot active anew in a scope occurrence
issued since `state` that, under `cibLocals`, holds its counter, scope occurrences new since `state` of no called
instance, and the keyed queues. -/
structure Shaped (ctx : Ctx) (loop : MultiInstance) (state : State) (run : MultiInstanceRun) (queued : State)
    (instances : List Iteration) (count : Nat) (active : ActiveIndex) : Prop where
  opens : Opens queued run (begunRun run instances count active) loop
  /-- The run it sets is coherent. -/
  coherent : Laws.State.Coherent (begunRun run instances count active)
  slots : queued.slots = state.slots
  kept : ∀ entry ∈ state.scopes, entry ∈ queued.scopes
  scopes : ∀ entry ∈ queued.scopes, entry ∈ state.scopes ∨ ¬ Laws.State.ScopeIssued state entry.id
  counted : ∀ index scope, instances[index]? = some (.active scope) → run.instances[index]? = some (.active scope) ∨
    ¬ Laws.State.ScopeIssued state scope ∧ CounterIn ctx loop queued index scope
  uncalled : ∀ entry ∈ queued.scopes, entry ∉ state.scopes → entry.calledInstance = none
  /-- It queues into the running batch only, so the keyed queues stay. -/
  keyed : queued.queuedSignals = state.queuedSignals ∧ queued.queuedTokens = state.queuedTokens
  /-- Each scope occurrence new since `state` is an active slot's (`Opening.covered`). -/
  covered : ∀ entry ∈ queued.scopes, entry ∈ state.scopes ∨ Iteration.active entry.id ∈ instances

/-- What generating a body's instances, from `state`, leaves in the state `queued` it sets the body's slot record in, to
`run` with the slots `instances`, whether it begins or stages them (R-01): its shape (`Shaped`) and what the body keeps
while it enters. -/
structure Opened (inv : State → Prop) (settled : State → OccurrenceId → Prop) (ctx : Ctx) (loop : MultiInstance)
    (state : State) (run : MultiInstanceRun) (queued : State) (instances : List Iteration) (count : Nat)
    (active : ActiveIndex) : Prop extends Shaped ctx loop state run queued instances count active where
  entering : Entering inv settled run queued instances []

/-- What beginning a body's instances, from `state`, leaves in the state `queued` it sets the body's slot record in, to
`run` with the slots `instances`: what the body keeps while it enters, slots that open `run` by the loop's mode, the
feature slots and occurrences of `state`, its scope occurrences and others issued since, its occurrence
counters, each slot active anew in a scope occurrence issued since `state` that, under `cibLocals`, holds its counter, the
begins of the opened slots, in index order, queued as the loop's mode and the branch schedule say, and scope
occurrences new since `state` of no called instance, so that an instance shares its body's activation counter. -/
structure Begun (inv : State → Prop) (settled : State → OccurrenceId → Prop) (ctx : Ctx) (loop : MultiInstance) (state : State)
    (run : MultiInstanceRun) (queued : State) (instances : List Iteration) (count : Nat)
    (active : ActiveIndex) : Prop extends Opened inv settled ctx loop state run queued instances count active where
  occurrences : queued.occurrences = state.occurrences
  counters : queued.occurrenceOrdinals = state.occurrenceOrdinals
  queues : ∃ requests, Requested run (Feature.MultiInstance.opening loop.mode run) instances requests ∧
    QueuedAs ctx.program loop.mode state queued requests

/-- Entering the instances `MultiInstance.opening` names, from a state where a coherent body keeps what it keeps while
it enters, extends `Opening` over all of them: the fold `MultiInstance.enterInstances` runs, which beginning and staging
share. -/
theorem listFold_opening (ops : MultiInstanceOps program inv settled) {ctx : Ctx} {loop : MultiInstance}
    {items : Array Value} {run : MultiInstanceRun} {state : State} (coherent : Laws.State.Coherent run)
    (entering : Entering inv settled run state run.instances []) :
    Opening inv settled ctx loop state run (listFold ctx loop items run state) (Feature.MultiInstance.opening loop.mode run) := by
  have placedStart : ∀ scope, Iteration.active scope ∈ run.instances → Laws.State.ScopeIssued state scope :=
    fun scope active => (entering.2.2.2.1 scope (by simpa only [State.instances_mk_slotsOf] using active)).1
  have indexed := Coherent.indexed coherent
  unfold listFold enterAt requestOf
  refine foldl_prefix (fun pre acc => Opening inv settled ctx loop state run acc pre) _ _ _ [] _ (by simp only [List.nil_append])
    (fun pre index post acc whole held => ?_)
    ⟨entering, rfl, .refl _, rfl, rfl, rfl, rfl, rfl, rfl, fun _ member => member, fun entry member => .inl member, rfl,
      fun _ _ => rfl, fun _ none => (by cases none), fun _ none => (by cases none),
      ⟨[], rfl, rfl, fun _ none => by cases none⟩, fun entry member => .inl member⟩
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

/-- A state that keeps the variables `Opening` left, after it entered every instance `MultiInstance.opening` names, holds
each entered slot's counter in its scope occurrence, issued since the start; every other slot is as `run` had it. -/
theorem opening_counted {ctx : Ctx} {loop : MultiInstance} {run : MultiInstanceRun} {state current queued : State}
    {instances : List Iteration} {requests : List BeginRequest}
    (opened : Opening inv settled ctx loop state run (current, instances, requests) (Feature.MultiInstance.opening loop.mode run))
    (variables : queued.variables = current.variables) :
    ∀ index scope, instances[index]? = some (.active scope) → run.instances[index]? = some (.active scope) ∨
      ¬ Laws.State.ScopeIssued state scope ∧ CounterIn ctx loop queued index scope := by
  intro index scope slot
  by_cases inside : index ∈ Feature.MultiInstance.opening loop.mode run
  · obtain ⟨found, slot', bounds, rest⟩ := opened.entered index inside
    rw [slot] at slot'
    obtain rfl := Iteration.active.inj (Option.some.inj slot')
    refine .inr ⟨bounds.1, fun cib named => ?_⟩
    obtain ⟨entries, present, entry⟩ := rest.2 cib named
    exact ⟨entries, variables ▸ present, entry⟩
  · rw [opened.untouched index inside] at slot
    exact .inl slot

/-- A state that keeps, after `Opening` entered every instance `MultiInstance.opening` names, the scope occurrences,
feature slots, variables and keyed queues, and keeps what the body keeps while it enters, with no begins left to queue,
has the shape generating the instances leaves (`Shaped`): beginning queues their begins (`beginInstances_spec`), staging
stages them (`stageInstances_spec`). -/
theorem opening_shaped (ops : MultiInstanceOps program inv settled) {ctx : Ctx} {loop : MultiInstance}
    {run : MultiInstanceRun} {state current queued : State} {instances : List Iteration} {requests : List BeginRequest}
    {count : Nat} {running : ActiveIndex} (coherent : Laws.State.Coherent run)
    (entering : Entering inv settled run state run.instances [])
    (opened : Opening inv settled ctx loop state run (current, instances, requests) (Feature.MultiInstance.opening loop.mode run))
    (keyed : Laws.State.Coherent (begunRun run instances count running)) (scopes : queued.scopes = current.scopes)
    (slots : queued.slots = current.slots) (variables : queued.variables = current.variables)
    (queuedSignals : queued.queuedSignals = current.queuedSignals)
    (queuedTokens : queued.queuedTokens = current.queuedTokens) :
    Shaped ctx loop state run queued instances count running := by
  have placedStart : ∀ scope, Iteration.active scope ∈ run.instances → Laws.State.ScopeIssued state scope :=
    fun scope active => (entering.2.2.2.1 scope (by simpa only [State.instances_mk_slotsOf] using active)).1
  have indexed := Coherent.indexed coherent
  have scopeIds : Laws.State.scopeIds queued = Laws.State.scopeIds current := by simp only [State.scopeIds, scopes]
  refine ⟨⟨rfl, by simpa only [State.instances_mk_slotsOf] using opened.length, fun index outside =>
    by simpa only [State.instances_mk_slotsOf] using opened.untouched index outside, fun index inside => ?_, fun first second scope inside one two =>
    opened.apart first inside second scope (by simpa only [State.instances_mk_slotsOf] using one) (by simpa only [State.instances_mk_slotsOf] using two),
    fun index inside => opening_waiting indexed inside⟩, keyed, slots.trans opened.slots,
    fun entry member => scopes ▸ opened.kept entry member, fun entry member => ?_, opening_counted opened variables,
    fun entry member outside => (opened.scopes entry (scopes ▸ member)).elim (fun old => absurd old outside)
      fun fresh => fresh.2.2.2.1, ⟨queuedSignals.trans opened.queuedSignals, queuedTokens.trans opened.queuedTokens⟩,
    fun entry member => opened.covered entry (scopes ▸ member)⟩
  · obtain ⟨scope, slot, bounds, rest⟩ := opened.entered index inside
    refine ⟨scope, by simpa only [State.instances_mk_slotsOf] using slot, scopeIds ▸ rest.1, fun entry member named => ?_, fun held => ?_, fun active => ?_⟩
    · rcases opened.scopes entry (scopes ▸ member) with old | new
      · have := ops.issued state entering.1 entry old
        rw [named] at this
        exact absurd this bounds.1
      · exact ⟨new.2.1, new.2.2.1⟩
    · exact absurd (ops.slotScopesIssued state entering.1 scope (.ofSlots (slots.trans opened.slots) held)) bounds.1
    · exact absurd (placedStart scope active) bounds.1
  · rcases opened.scopes entry (scopes ▸ member) with old | ⟨fresh, _⟩
    · exact .inl old
    · exact .inr fresh

/-- Beginning a coherent body's instances, from a state where it keeps what it keeps while it enters, leaves the shape
generating them leaves (`Shaped`), which reads no loop's `asyncBefore`. -/
theorem beginInstances_shape (ops : MultiInstanceOps program inv settled) {ctx : Ctx} {loop : MultiInstance}
    {items : Array Value} {run : MultiInstanceRun} {state : State} (coherent : Laws.State.Coherent run)
    (entering : Entering inv settled run state run.instances []) :
    ∃ queued instances count active, Feature.MultiInstance.beginInstances ctx loop items run state =
        Feature.MultiInstance.setRun queued (begunRun run instances count active) ∧
      Shaped ctx loop state run queued instances count active := by
  have dense := Laws.State.iterations_slotsOf coherent.dense
  have indexed := Coherent.indexed coherent
  have bounded : ∀ index ∈ Feature.MultiInstance.opening loop.mode run, index < run.instances.length :=
    fun index inside => (List.getElem?_eq_some_iff.mp (opening_waiting indexed inside)).1
  have eq := beginInstances_list ctx loop items run state dense bounded
  have keyed := keyedFold_coherent ctx loop items state coherent
  rw [keyedFold_run ctx loop items run state dense bounded] at keyed
  generalize (keyedFold ctx loop items run state).2.1.active = running at eq keyed
  generalize (keyedFold ctx loop items run state).2.1.begun = count at eq keyed
  have opened := listFold_opening (ctx := ctx) (loop := loop) (items := items) ops coherent entering
  rw [eq]
  generalize listFold ctx loop items run state = result at opened keyed
  obtain ⟨current, instances, requests⟩ := result
  obtain ⟨keeps, -⟩ := queueInstances_frame ctx loop.mode requests current
  exact ⟨_, instances, count, running, rfl, opening_shaped ops coherent entering opened keyed keeps.scopes keeps.slots
    keeps.variables keeps.queuedSignals keeps.queuedTokens⟩

/-- Beginning a body's instances, from a state where it keeps what it keeps while it enters, queues their begins in a
state it then sets the body's slot record in, as `Begun` says, for a coherent body. -/
theorem beginInstances_spec {ctx : Ctx} (ops : MultiInstanceOps ctx.program inv settled) {loop : MultiInstance}
    {items : Array Value} {run : MultiInstanceRun} {state : State} (coherent : Laws.State.Coherent run)
    (entering : Entering inv settled run state run.instances [])
    (unstaged : ctx.program.stagesInstances run.element = false) (looped : LoopOf ctx.program run.element loop) :
    ∃ queued instances count active, Feature.MultiInstance.beginInstances ctx loop items run state =
        Feature.MultiInstance.setRun queued (begunRun run instances count active) ∧
      Begun inv settled ctx loop state run queued instances count active := by
  have dense := Laws.State.iterations_slotsOf coherent.dense
  have indexed := Coherent.indexed coherent
  have bounded : ∀ index ∈ Feature.MultiInstance.opening loop.mode run, index < run.instances.length :=
    fun index inside => (List.getElem?_eq_some_iff.mp (opening_waiting indexed inside)).1
  have eq := beginInstances_list ctx loop items run state dense bounded
  have keyed := keyedFold_coherent ctx loop items state coherent
  rw [keyedFold_run ctx loop items run state dense bounded] at keyed
  generalize (keyedFold ctx loop items run state).2.1.active = running at eq keyed
  generalize (keyedFold ctx loop items run state).2.1.begun = count at eq keyed
  have opened := listFold_opening (ctx := ctx) (loop := loop) (items := items) ops coherent entering
  rw [eq]
  generalize listFold ctx loop items run state = result at opened keyed
  obtain ⟨current, instances, requests⟩ := result
  obtain ⟨keeps, queuedAs⟩ := queueInstances_frame ctx loop.mode requests current
  have named : ∀ request ∈ requests, request.element = run.element ∧ request.writes = [] ∧ request.offers = [] := by
    obtain ⟨slots, -, named, -⟩ := opened.requested
    intro request member
    simp only at named
    rw [named] at member
    obtain ⟨_, -, rfl⟩ := List.mem_map.mp member
    simp only [instanceRequest, and_self]
  have signals : current.batchSignals = state.batchSignals := opened.signals
  have tokens : current.batchTokens = state.batchTokens := opened.tokens
  refine ⟨_, instances, count, running, rfl,
    { toShaped := opening_shaped ops coherent entering opened keyed keeps.scopes keeps.slots keeps.variables
        keeps.queuedSignals keeps.queuedTokens
      entering := queueInstances_keeps ops (fun request member => (named request member).1 ▸ unstaged)
        (fun request member => ⟨loop, (named request member).1 ▸ looped⟩) (fun request member => (named request member).2) opened.entering
      occurrences := keeps.occurrences.trans opened.occurrences
      counters := keeps.occurrenceOrdinals.trans opened.counters
      queues := ⟨requests, opened.requested, ?_⟩ }⟩
  rcases queuedAs with ⟨queued, kept⟩ | ⟨schedule, parallel, queued, kept⟩
  · exact .inl ⟨signals ▸ queued, tokens ▸ kept⟩
  · exact .inr ⟨schedule, parallel, signals ▸ queued, tokens ▸ kept⟩

/-- Staging requests keeps the scope occurrences, the feature slots, the variables, the keyed queues and the running
batch's signals. -/
theorem stageRequests_frame (body : OccurrenceId) (requests : List BeginRequest) (priorities : List (Option Int))
    (state : State) :
    (Feature.MultiInstance.stageRequests body requests priorities state).scopes = state.scopes ∧
      (Feature.MultiInstance.stageRequests body requests priorities state).slots = state.slots ∧
      (Feature.MultiInstance.stageRequests body requests priorities state).variables = state.variables ∧
      (Feature.MultiInstance.stageRequests body requests priorities state).queuedSignals = state.queuedSignals ∧
      (Feature.MultiInstance.stageRequests body requests priorities state).queuedTokens = state.queuedTokens ∧
      (Feature.MultiInstance.stageRequests body requests priorities state).batchSignals = state.batchSignals := by
  induction requests generalizing priorities state with
  | nil => rw [stageRequests_nil]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | cons request rest ih =>
    rw [stageRequests_cons]
    obtain ⟨scopes, slots, variables, tail⟩ := ih priorities.tail (state.openInstanceJob state.logicalTimeMs priorities.head?.join request.element request.scope body).1
    obtain ⟨signals, tokens, batch⟩ := tail
    have frame := Laws.State.openInstanceJob_frame state state.logicalTimeMs priorities.head?.join request.element
      request.scope body
    have kept := Laws.State.openInstanceJob_kept state state.logicalTimeMs priorities.head?.join request.element
      request.scope body
    exact ⟨scopes.trans frame.1, slots.trans frame.2.1, variables.trans kept.1, signals.trans kept.2.1, tokens.trans kept.2.2.1,
      batch.trans kept.2.2.2⟩

/-- Staging requests keeps every occurrence. -/
theorem stageRequests_mem_of (body : OccurrenceId) (requests : List BeginRequest) (priorities : List (Option Int))
    (state : State) {o : Occurrence}
    (member : o ∈ state.occurrences) : o ∈ (Feature.MultiInstance.stageRequests body requests priorities state).occurrences := by
  induction requests generalizing priorities state with
  | nil => rw [stageRequests_nil]; exact member
  | cons request rest ih =>
    rw [stageRequests_cons]
    exact ih _ _ (Laws.State.openInstanceJob_mem_of state state.logicalTimeMs priorities.head?.join request.element
      request.scope body member)

/-- Staging requests keeps the running batch's tokens. -/
theorem stageRequests_batchTokens (body : OccurrenceId) (requests : List BeginRequest) (priorities : List (Option Int))
    (state : State) :
    (Feature.MultiInstance.stageRequests body requests priorities state).batchTokens = state.batchTokens := by
  induction requests generalizing priorities state with
  | nil => rw [stageRequests_nil]
  | cons request rest ih =>
    rw [stageRequests_cons]
    exact (ih _ _).trans (Laws.State.openInstanceJob_batchTokens state state.logicalTimeMs priorities.head?.join
      request.element request.scope body)

/-- Staging requests into `body` adds only reservations continuing into it, and queues nothing. -/
theorem stageRequests_moves (body : OccurrenceId) (requests : List BeginRequest) (priorities : List (Option Int))
    (state : State) :
    (∀ o ∈ (Feature.MultiInstance.stageRequests body requests priorities state).occurrences,
      o ∈ state.occurrences ∨ o.continuation = .multiInstance body) ∧
      ∀ request, Laws.State.Queued (Feature.MultiInstance.stageRequests body requests priorities state) request →
        Laws.State.Queued state request := by
  induction requests generalizing priorities state with
  | nil => rw [stageRequests_nil]; exact ⟨fun _ present => .inl present, fun _ queued => queued⟩
  | cons request rest ih =>
    rw [stageRequests_cons]
    obtain ⟨occurrences, queued⟩ := ih priorities.tail (state.openInstanceJob state.logicalTimeMs priorities.head?.join request.element request.scope body).1
    obtain ⟨added, signals, tokens⟩ :=
      Laws.State.openInstanceJob_moves state state.logicalTimeMs priorities.head?.join request.element request.scope body
    exact ⟨fun o present => (occurrences o present).elim (added o) .inr, fun request inside =>
      (queued request inside).imp (signals ▸ ·) (tokens ▸ ·)⟩

/-- Where the body's element stages its instances (`Program.stagesInstances`), generating them stages the requests
`keyedFold` leaves, oldest first, in its state, and sets its run. -/
theorem generate_staged_eq (ctx : Ctx) (loop : MultiInstance) (items : Array Value) (run : MultiInstanceRun)
    (priorities : List (Option Int)) (state : State) (staged : ctx.program.stagesInstances run.element = true) :
    Feature.MultiInstance.generate ctx loop items run priorities state =
      Feature.MultiInstance.setRun (Feature.MultiInstance.stageRequests run.occurrence
        (keyedFold ctx loop items run state).2.2.reverse priorities (keyedFold ctx loop items run state).1)
        (keyedFold ctx loop items run state).2.1 := by
  unfold Feature.MultiInstance.generate Feature.MultiInstance.enterInstances
  simp only [staged, ↓reduceIte]
  rfl

/-- Where the body's element stages its instances, generating a run's instances, whose instances are keyed from their
list view, sets a run whose instances are keyed from the list fold's list and stages the list fold's requests. -/
theorem stageInstances_list (ctx : Ctx) (loop : MultiInstance) (items : Array Value) (run : MultiInstanceRun)
    (priorities : List (Option Int)) (state : State) (staged : ctx.program.stagesInstances run.element = true)
    (slots : run.iterations = Iteration.slotsOf run.instances)
    (bounded : ∀ index ∈ Feature.MultiInstance.opening loop.mode run, index < run.instances.length) :
    Feature.MultiInstance.generate ctx loop items run priorities state =
      Feature.MultiInstance.setRun
        (Feature.MultiInstance.stageRequests run.occurrence (listFold ctx loop items run state).2.2 priorities
          (listFold ctx loop items run state).1)
        { run with iterations := Iteration.slotsOf (listFold ctx loop items run state).2.1,
                   begun := (keyedFold ctx loop items run state).2.1.begun,
                   active := (keyedFold ctx loop items run state).2.1.active } := by
  obtain ⟨first, second, third⟩ := enterFold_sim (enterAt ctx loop items run) (requestOf run)
    (Feature.MultiInstance.opening loop.mode run) state run.instances run [] slots bounded
  rw [List.reverse_nil] at first second third
  rw [generate_staged_eq ctx loop items run priorities state staged]
  unfold keyedFold listFold
  rw [first, second, third, List.reverse_reverse]

/-- Where the body's element does not stage its instances, generating them begins them. -/
theorem generate_begins (ctx : Ctx) (loop : MultiInstance) (items : Array Value) (run : MultiInstanceRun)
    (priorities : List (Option Int)) (state : State) (unstaged : ctx.program.stagesInstances run.element = false) :
    Feature.MultiInstance.generate ctx loop items run priorities state = Feature.MultiInstance.beginInstances ctx loop items run state := by
  unfold Feature.MultiInstance.generate
  simp only [unstaged, Bool.false_eq_true, ↓reduceIte]

/-- Where the body's element stages its instances, generating a coherent body's instances, from a state where it keeps
what it keeps while it enters, leaves the shape `Shaped` says, whatever the loop of the body's element (R-01). -/
theorem stageInstances_shape (ops : MultiInstanceOps program inv settled) {ctx : Ctx} {loop : MultiInstance}
    {items : Array Value} {run : MultiInstanceRun} {priorities : List (Option Int)} {state : State} (coherent : Laws.State.Coherent run)
    (entering : Entering inv settled run state run.instances []) (staged : ctx.program.stagesInstances run.element = true) :
    ∃ queued instances count active, Feature.MultiInstance.generate ctx loop items run priorities state =
        Feature.MultiInstance.setRun queued (begunRun run instances count active) ∧
      Shaped ctx loop state run queued instances count active := by
  have dense := Laws.State.iterations_slotsOf coherent.dense
  have indexed := Coherent.indexed coherent
  have bounded : ∀ index ∈ Feature.MultiInstance.opening loop.mode run, index < run.instances.length :=
    fun index inside => (List.getElem?_eq_some_iff.mp (opening_waiting indexed inside)).1
  have eq := stageInstances_list ctx loop items run priorities state staged dense bounded
  have keyed := keyedFold_coherent ctx loop items state coherent
  rw [keyedFold_run ctx loop items run state dense bounded] at keyed
  generalize (keyedFold ctx loop items run state).2.1.active = running at eq keyed
  generalize (keyedFold ctx loop items run state).2.1.begun = count at eq keyed
  have opened := listFold_opening (ctx := ctx) (loop := loop) (items := items) ops coherent entering
  rw [eq]
  generalize listFold ctx loop items run state = result at opened keyed
  obtain ⟨current, instances, requests⟩ := result
  obtain ⟨scopes, slots, variables, tail⟩ := stageRequests_frame run.occurrence requests priorities current
  obtain ⟨signals, tokens, -⟩ := tail
  exact ⟨_, instances, count, running, rfl, opening_shaped ops coherent entering opened keyed scopes slots variables
    signals tokens⟩

/-- Where the body's element stages its instances, generating a coherent body's instances, from a state where it keeps
what it keeps while it enters, stages them in a state it then sets the body's slot record in, as `Opened` says (R-01).
-/
theorem stageInstances_spec {ctx : Ctx} (ops : MultiInstanceOps ctx.program inv settled) {loop : MultiInstance}
    {items : Array Value} {run : MultiInstanceRun} {priorities : List (Option Int)} {state : State} (coherent : Laws.State.Coherent run)
    (entering : Entering inv settled run state run.instances [])
    (staged : ctx.program.stagesInstances run.element = true) :
    ∃ queued instances count active, Feature.MultiInstance.generate ctx loop items run priorities state =
        Feature.MultiInstance.setRun queued (begunRun run instances count active) ∧
      Opened inv settled ctx loop state run queued instances count active := by
  have dense := Laws.State.iterations_slotsOf coherent.dense
  have indexed := Coherent.indexed coherent
  have bounded : ∀ index ∈ Feature.MultiInstance.opening loop.mode run, index < run.instances.length :=
    fun index inside => (List.getElem?_eq_some_iff.mp (opening_waiting indexed inside)).1
  have eq := stageInstances_list ctx loop items run priorities state staged dense bounded
  have keyed := keyedFold_coherent ctx loop items state coherent
  rw [keyedFold_run ctx loop items run state dense bounded] at keyed
  generalize (keyedFold ctx loop items run state).2.1.active = running at eq keyed
  generalize (keyedFold ctx loop items run state).2.1.begun = count at eq keyed
  have opened := listFold_opening (ctx := ctx) (loop := loop) (items := items) ops coherent entering
  rw [eq]
  generalize listFold ctx loop items run state = result at opened keyed
  obtain ⟨current, instances, requests⟩ := result
  have async : ∀ request ∈ requests, ctx.program.stagesInstances request.element = true := by
    obtain ⟨slots, -, named, -⟩ := opened.requested
    intro request member
    simp only at named
    rw [named] at member
    obtain ⟨_, -, rfl⟩ := List.mem_map.mp member
    simpa only [instanceRequest] using staged
  -- each staged scope occurrence was issued after `state`, where every active slot's had been
  have unslotted : ∀ request ∈ requests, ∀ other ∈ current.slots.multiInstances,
      Iteration.active request.scope ∉ other.instances := by
    obtain ⟨picks, indices, named, active⟩ := opened.requested
    intro request member other inside slot
    simp only at named indices active
    rw [named] at member
    obtain ⟨pick, picked, rfl⟩ := List.mem_map.mp member
    obtain ⟨scope, at_, ⟨unissued, -⟩, -⟩ := opened.entered pick.1 (indices ▸ List.mem_map_of_mem picked)
    rw [active pick picked] at at_
    obtain rfl := Iteration.active.inj (Option.some.inj at_)
    have runs : current.slots = state.slots := opened.slots
    exact unissued ((ops.placed state other entering.1 (runs ▸ inside)) _ slot).1
  obtain ⟨scopes, slots, variables, tail⟩ := stageRequests_frame run.occurrence requests priorities current
  obtain ⟨signals, tokens, -⟩ := tail
  exact ⟨_, instances, count, running, rfl,
    { toShaped := opening_shaped ops coherent entering opened keyed scopes slots variables signals tokens
      entering := stageRequests_keeps ops async unslotted opened.entering }⟩

/-- What staging a body's instances (R-01), from `state`, leaves: the shape `Shaped` says of the state that stages the
begins `requests` of the opened slots, in index order, from a state `current` that entering them left with the
occurrences, the feature slots and the queues of `state`, where the body keeps what it keeps while it enters; each
request in a scope occurrence of its own issued since `state`, of the body's looping, unstarted element, which stages
its instances. -/
structure Staged (inv : State → Prop) (settled : State → OccurrenceId → Prop) (ctx : Ctx) (loop : MultiInstance)
    (state current : State) (run : MultiInstanceRun) (requests : List BeginRequest) (priorities : List (Option Int))
    (instances : List Iteration) (count : Nat) (active : ActiveIndex) : Prop where
  shaped : Shaped ctx loop state run (Feature.MultiInstance.stageRequests run.occurrence requests priorities current) instances
    count active
  requested : Requested run (Feature.MultiInstance.opening loop.mode run) instances requests
  occurrences : current.occurrences = state.occurrences
  slots : current.slots = state.slots
  signals : current.batchSignals = state.batchSignals
  tokens : current.batchTokens = state.batchTokens
  queuedSignals : current.queuedSignals = state.queuedSignals
  queuedTokens : current.queuedTokens = state.queuedTokens
  entering : Entering inv settled run current instances requests
  nodup : (requests.map (·.scope)).Nodup
  each : ∀ request ∈ requests, ¬ Laws.State.ScopeIssued state request.scope ∧ request.element = run.element ∧
    ctx.program.stagesInstances request.element = true ∧
    ((ctx.program.element? request.element).bind (·.start?)).isSome = false

/-- Where the body's element stages its instances, generating a coherent body's instances, from a state where it keeps
what it keeps while it enters, stages them as `Staged` says and sets the body's slot record (R-01). -/
theorem stageInstances_staged {ctx : Ctx} (ops : MultiInstanceOps ctx.program inv settled) {loop : MultiInstance}
    {items : Array Value} {run : MultiInstanceRun} {priorities : List (Option Int)} {state : State} (coherent : Laws.State.Coherent run)
    (entering : Entering inv settled run state run.instances [])
    (staged : ctx.program.stagesInstances run.element = true) :
    ∃ current requests instances count active, Feature.MultiInstance.generate ctx loop items run priorities state =
        Feature.MultiInstance.setRun (Feature.MultiInstance.stageRequests run.occurrence requests priorities current)
          (begunRun run instances count active) ∧
      Staged inv settled ctx loop state current run requests priorities instances count active := by
  have dense := Laws.State.iterations_slotsOf coherent.dense
  have indexed := Coherent.indexed coherent
  have bounded : ∀ index ∈ Feature.MultiInstance.opening loop.mode run, index < run.instances.length :=
    fun index inside => (List.getElem?_eq_some_iff.mp (opening_waiting indexed inside)).1
  have eq := stageInstances_list ctx loop items run priorities state staged dense bounded
  have keyed := keyedFold_coherent ctx loop items state coherent
  rw [keyedFold_run ctx loop items run state dense bounded] at keyed
  generalize (keyedFold ctx loop items run state).2.1.active = running at eq keyed
  generalize (keyedFold ctx loop items run state).2.1.begun = count at eq keyed
  have opened := listFold_opening (ctx := ctx) (loop := loop) (items := items) ops coherent entering
  rw [eq]
  generalize listFold ctx loop items run state = result at opened keyed
  obtain ⟨current, instances, requests⟩ := result
  obtain ⟨scopes, slots, variables, tail⟩ := stageRequests_frame run.occurrence requests priorities current
  obtain ⟨signals, tokens, -⟩ := tail
  obtain ⟨picked, indices, named, active⟩ := opened.requested
  have nodupSlots : picked.Nodup := List.Pairwise.of_map (·.1) (fun _ _ differs same => differs (congrArg _ same))
    (indices ▸ opening_nodup loop.mode run :)
  have each : ∀ request ∈ requests, ¬ Laws.State.ScopeIssued state request.scope ∧ request.element = run.element := by
    intro request member
    simp only at named
    rw [named] at member
    obtain ⟨slot, inside, rfl⟩ := List.mem_map.mp member
    obtain ⟨scope, at_, bounds, -⟩ := opened.entered slot.1 (indices ▸ List.mem_map_of_mem inside)
    have same : scope = slot.2 := Iteration.active.inj (Option.some.inj (at_.symm.trans (active slot inside)))
    exact ⟨same ▸ bounds.1, rfl⟩
  have scopesNodup : (requests.map (·.scope)).Nodup := by
    simp only at named
    rw [named, List.map_map]
    refine List.pairwise_map.mpr (nodupSlots.imp_of_mem fun {one two} oneIn twoIn differs same => differs ?_)
    have index := opened.apart one.1 (indices ▸ List.mem_map_of_mem oneIn) two.1 one.2 (active one oneIn)
      (by have := active two twoIn; simp only [Function.comp, instanceRequest] at same; rw [← same] at this; exact this)
    exact Prod.ext index (by simpa only [Function.comp, instanceRequest] using same)
  refine ⟨current, requests, instances, count, running, rfl,
    ⟨opening_shaped ops coherent entering opened keyed scopes slots variables signals tokens,
    ⟨picked, indices, named, active⟩, opened.occurrences, opened.slots, opened.signals, opened.tokens,
    opened.queuedSignals, opened.queuedTokens, opened.entering, scopesNodup, fun request member => ?_⟩⟩
  obtain ⟨fresh, element⟩ := each request member
  have async : ctx.program.stagesInstances request.element = true := element ▸ staged
  exact ⟨fresh, element, async, Laws.Step.looping_unstarted async⟩

/-- What a committed `Hooks.enterBody` did: an unavailable read held the begun occurrence, answering no scope
occurrence, or it entered the body's scope occurrence below the occurrence's own, which it owns, with no locals,
answering it. -/
theorem enterBody_spec {ctx : Ctx} {header : Header} {envelope : Envelope} {loop : MultiInstance}
    {occurrence : Occurrence} {state after : State} {result : Option ScopeOccurrenceId}
    (ran : Feature.MultiInstance.enterBody ctx header envelope loop occurrence state = .ok (after, result)) :
    (after = state.hold occurrence ∧ result = none) ∨
      (after = (state.enterScope header.id occurrence.scope [] (some occurrence.id)).1 ∧
        result = some (state.enterScope header.id occurrence.scope [] (some occurrence.id)).2) := by
  unfold Feature.MultiInstance.enterBody at ran
  simp only at ran
  repeat' split at ran
  all_goals first
    | (cases ran; exact .inl ⟨rfl, rfl⟩)
    | (cases ran; exact .inr ⟨rfl, rfl⟩)
    | cases ran

/-- A body's entry that proceeds found its count or collection available (`multiInstance-read-unavailable`), and entered
the body's scope occurrence below its own. -/
theorem enterBody_available {ctx : Ctx} {header : Header} {envelope : Envelope} {loop : MultiInstance}
    {occurrence : Occurrence} {state after : State} {scope : ScopeOccurrenceId}
    (ran : Feature.MultiInstance.enterBody ctx header envelope loop occurrence state = .ok (after, some scope)) :
    Feature.MultiInstance.entryRead ctx loop state occurrence.scope ≠ .ok none ∧
      after = (state.enterScope header.id occurrence.scope [] (some occurrence.id)).1 := by
  unfold Feature.MultiInstance.enterBody at ran
  simp only at ran
  split at ran
  · cases ran
  · rename_i proceeds
    cases ran
    refine ⟨fun unavailable => ?_, rfl⟩
    simp [unavailable] at proceeds

/-- What a body reads at its entry and its behaviour reads only the context of its scope occurrence. -/
theorem entryRead_congr {ctx : Ctx} {loop : MultiInstance} {before after : State} {scope : ScopeOccurrenceId}
    (context : after.evalContext ctx.program scope = before.evalContext ctx.program scope) :
    Feature.MultiInstance.entryRead ctx loop after scope = Feature.MultiInstance.entryRead ctx loop before scope := by
  simp only [Feature.MultiInstance.entryRead, Feature.MultiInstance.entryInput, context]

/-- What a committed `Hooks.behaveBody` did: an empty body completed at once, or the body's counters bound in the scope
occurrence `scope` and the instances of a run there of at least one instance, every slot waiting, generated. -/
theorem behaveBody_spec {ctx : Ctx} {header : Header} {envelope : Envelope} {loop : MultiInstance}
    {occurrence : Occurrence} {scope : ScopeOccurrenceId} {state after : State}
    (ran : Feature.MultiInstance.behaveBody ctx header envelope loop occurrence scope state = .ok after) :
    (∃ writes, after = state.signal (.complete occurrence.id .outgoing (.values writes) .outward)) ∨
      ∃ locals strings count items, (0 < count ∧ (ctx.program.options.multiInstanceCounters = .none → locals = [])) ∧ ∃ facts priorities,
        after = Feature.MultiInstance.generate ctx loop items
          { scope, element := header.id, occurrence := occurrence.id, members := items, strings,
            iterations := Iteration.slotsOf (List.replicate count .waiting) } priorities
          ((state.bindLocals scope locals).recordWrites facts) := by
  unfold Feature.MultiInstance.behaveBody at ran
  simp only [bind, Except.bind] at ran
  split at ran
  · cases ran
  · split at ran
    · cases ran
    · cases ran
      exact .inl ⟨_, rfl⟩
    · rename_i nonempty _
      split at ran
      · cases ran
      cases ran
      refine .inr ⟨_, _, _, _, ⟨Nat.pos_of_ne_zero fun empty => ?_, fun none_ => ?_⟩, _, _, by rw [← Laws.State.waitingFor_eq]⟩
      · subst empty
        exact nonempty rfl
      · unfold Feature.MultiInstance.counterLocals; rw [none_]

/-- What an instance submits fits the loop of its body's element and the input collection. -/
theorem submitted_fits {ctx : Ctx} {run : MultiInstanceRun} {loop : MultiInstance} {writes : List (String × Value)}
    {output : Option Value} (looped : Feature.MultiInstance.loopOf? ctx run = some loop)
    (ran : Feature.MultiInstance.submitted loop run writes = .ok output) :
    OutputFits ctx.program run (.completed output) := by
  intro _ same
  obtain rfl := Laws.State.InstanceEnd.completed.inj same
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

/-- What a committed `Hooks.instanceCompleted` or `Hooks.instanceEnded` did for the instance in `scope`, which ended as
`how` says: it found the body's record `run` and its loop, the slot `index` active in `scope` and, for an instance that
completed, an output that fits and the counters held (its `intact` check), recorded the slot (`recorded`), leaving
`scope`, wrote the body's counters or not, and completed the body or began the next instances, completing it whenever the
slot it recorded was the body's last one still to end (`exhausts`). -/
structure EndsInstance (ctx : Ctx) (body : OccurrenceId) (scope : ScopeOccurrenceId) (state after : State) (run : MultiInstanceRun)
    (loop : MultiInstance) (index : Nat) (how : Laws.State.InstanceEnd) : Prop where
  found : Feature.MultiInstance.runOf? state body = some run
  looped : LoopOf ctx.program run.element loop
  /-- The running-scope index reads the slot (`MultiInstanceRun.activeIndex`, `EndsInstance.slot`). -/
  named : run.activeIndex scope = some index
  fits : OutputFits ctx.program run how
  intact : (∃ output, how = .completed output) → Feature.MultiInstance.holdsCounts ctx (state.ownVariables run.scope)
      (Feature.MultiInstance.bodyCounts loop run.iterations.size run.completed) = true ∧
    Feature.MultiInstance.holdsCounts ctx (state.ownVariables scope) (Feature.MultiInstance.instanceCounts index) = true
  ends : ∃ results counted, Counted ctx.positionLe state scope (recorded run index how results) counted ∧
    (after = Feature.MultiInstance.finish ctx loop (recorded run index how results) counted ∨
      ∃ items priorities, after = Feature.MultiInstance.generate ctx loop items (recorded run index how results) priorities
        counted)
  /-- Read off the counts (`EndsInstance.exhausted`). -/
  exhausts : (Laws.State.endedBy run index how).allEnded = true →
    ∃ results counted, Counted ctx.positionLe state scope (recorded run index how results) counted ∧
      after = Feature.MultiInstance.finish ctx loop (recorded run index how results) counted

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
  exact Laws.IL.itemUnder_ne data named element

/-- A body's run, read off the slot, is the one `MultiInstance.runOf?` finds for its body occurrence. -/
theorem runOf?_of_mem {state : State} {run : MultiInstanceRun} (member : run ∈ state.slots.multiInstances) :
    Feature.MultiInstance.runOf? state run.occurrence = some run := by
  unfold Feature.MultiInstance.runOf?
  rw [Laws.State.mem_multiInstanceList.mp member, Option.map_some, State.run_record]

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

/-- A passed `MultiInstance.checkInstance` found the output its slot takes (`submitted`) and the counters held (its
`intact` check). -/
theorem checkInstance_ok {ctx : Ctx} {loop : MultiInstance} {run : MultiInstanceRun} {index : Nat} {scope : ScopeOccurrenceId}
    {writes : List (String × Value)} {results : List String} {state : State} {output : Option Value}
    (checked : Feature.MultiInstance.checkInstance ctx loop run index scope writes results state = .ok output) :
    Feature.MultiInstance.submitted loop run writes = .ok output ∧
      Feature.MultiInstance.holdsCounts ctx (state.ownVariables run.scope)
        (Feature.MultiInstance.bodyCounts loop run.iterations.size run.completed) = true ∧
      Feature.MultiInstance.holdsCounts ctx (state.ownVariables scope) (Feature.MultiInstance.instanceCounts index) = true := by
  unfold Feature.MultiInstance.checkInstance at checked
  simp only [bind, Except.bind] at checked
  split at checked
  · cases checked
  rename_i submittedOk
  split at checked
  · cases checked
  rename_i passed
  simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at passed
  cases checked
  exact ⟨submittedOk, Bool.and_eq_true _ _ ▸ passed.2⟩

/-- A committed `MultiInstance.countInstance` of the slot `index` the running-scope index reads for `scope`, in the
body's record `run` with its loop, did what `EndsInstance` says. -/
theorem count_completes {ctx : Ctx} {body : OccurrenceId} {scope : ScopeOccurrenceId} {writes : List (String × Value)}
    {state after : State} {run : MultiInstanceRun} {loop : MultiInstance} {index : Nat}
    (found : Feature.MultiInstance.runOf? state body = some run) (looped : Feature.MultiInstance.loopOf? ctx run = some loop)
    (indexed : run.activeIndex scope = some index)
    (ran : Feature.MultiInstance.countInstance ctx loop run index scope writes state = .ok after) :
    ∃ output, EndsInstance ctx body scope state after run loop index (.completed output) := by
  unfold Feature.MultiInstance.countInstance at ran
  simp only [bind, Except.bind] at ran
  split at ran
  · cases ran
  rename_i output checked
  obtain ⟨submittedOk, intact⟩ := checkInstance_ok checked
  refine ⟨output, found, looped, indexed, submitted_fits looped submittedOk, fun _ => intact, ?ends, fun filled => ?exhausts⟩
  case ends =>
    simp only [recorded_eq, Laws.State.endedBy]
    repeat' split at ran
    -- The split's hypothesis on the body's counter locals says which `Counted` case holds: a wrong guess fails only
    -- after unfolding both outcomes, about 0.3 s a goal (2026-12-02, profiled).
    all_goals first
      | (cases ran; done)
      | (have _ : Feature.MultiInstance.counterLocals ctx (Feature.MultiInstance.bodyCounts loop
            (run.fill index output).iterations.size (run.fill index output).completed) = [] := by assumption
         cases ran
         first | exact ⟨_, _, .left _ _ _ _, .inl rfl⟩ | exact ⟨_, _, ⟨_, .inl rfl⟩, .inr ⟨_, _, rfl⟩⟩)
      | (cases ran
         first | exact ⟨_, _, .wrote _ _ _ _ _ _ _ ⟨rfl, rfl⟩, .inl rfl⟩ | exact ⟨_, _, ⟨_, .inr ⟨_, _, _, ⟨rfl, rfl⟩, rfl⟩⟩, .inr ⟨_, _, rfl⟩⟩)
  case exhausts =>
    simp only [recorded_eq, Laws.State.endedBy]
    repeat' split at ran
    all_goals first
      | (cases ran; done)
      | (cases ran; exact ⟨_, _, .left _ _ _ _, rfl⟩)
      | (cases ran; exact ⟨_, _, .wrote _ _ _ _ _ _ _ ⟨rfl, rfl⟩, rfl⟩)
      | simp_all [Laws.State.endedBy]

/-- What a committed `Hooks.instanceCompleted` did when the instance in `scope` stood its `asyncAfter` job (R-04): it
found the body's record `run` and its loop and the slot `index` active in `scope`, and stood the job
(`MultiInstance.stand`), which counts nothing. -/
structure Stands (ctx : Ctx) (body : OccurrenceId) (scope : ScopeOccurrenceId) (state after : State)
    (run : MultiInstanceRun) (loop : MultiInstance) (index : Nat) : Prop where
  found : Feature.MultiInstance.runOf? state body = some run
  looped : LoopOf ctx.program run.element loop
  named : run.activeIndex scope = some index
  stood : ∃ writes priority, after = Feature.MultiInstance.stand run index scope writes priority state

/-- `MultiInstance.stand` sets the record whose slot keeps the writes, then opens the job's anchor. -/
theorem stand_eq (run : MultiInstanceRun) (index : Nat) (scope : ScopeOccurrenceId) (writes : List (String × Value))
    (priority : Option Int) (state : State) : Feature.MultiInstance.stand run index scope writes priority state =
      ((Feature.MultiInstance.setRun state { run with awaiting := run.awaiting.insert index writes }).openInstanceAfterJob
        state.logicalTimeMs priority run.element scope run.occurrence).1 := by
  unfold Feature.MultiInstance.stand
  rfl

/-- A committed `Hooks.instanceCompleted` counted its instance (`EndsInstance`), at once or, for an `asyncAfter` job's
anchor (R-04), with the writes the slot kept, or stood the instance's `asyncAfter` job (`Stands`). -/
theorem instanceCompleted_spec {ctx : Ctx} {body : OccurrenceId} {occurrence : Occurrence} {writes : List (String × Value)}
    {state after : State} (ran : Feature.MultiInstance.instanceCompleted ctx body occurrence writes .counted state = .ok after) :
    (∃ run loop index output, EndsInstance ctx body occurrence.scope state after run loop index (.completed output)) ∨
      ∃ run loop index, Stands ctx body occurrence.scope state after run loop index := by
  unfold Feature.MultiInstance.instanceCompleted at ran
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
  cases job : occurrence.role.isJob
  · cases after_ : loop.asyncAfter
    · simp only [job, after_, Bool.false_eq_true, ↓reduceIte, Feature.MultiInstance.countOrCheck] at ran
      exact .inl ⟨run, loop, index, count_completes found looped indexed ran⟩
    · simp only [job, after_, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at ran
      split at ran
      · cases ran
      cases ran
      exact .inr ⟨run, loop, index, found, looped, indexed, _, _, rfl⟩
  · simp only [job, ↓reduceIte] at ran
    cases kept : run.awaiting[index]? with
    | none => simp only [kept] at ran; cases ran
    | some _ =>
      simp only [kept, Feature.MultiInstance.countOrCheck] at ran
      exact .inl ⟨run, loop, index, count_completes found looped indexed ran⟩

/-- What a committed `Hooks.instanceCompleted` or `Hooks.instanceEnded` did: it ended the instance (`EndsInstance`) or
stood its `asyncAfter` job (`Stands`). What both hooks keep is stated of it, once. -/
def InstanceLeft (ctx : Ctx) (body : OccurrenceId) (scope : ScopeOccurrenceId) (state after : State) : Prop :=
  (∃ run loop index how, EndsInstance ctx body scope state after run loop index how) ∨
    ∃ run loop index, Stands ctx body scope state after run loop index

theorem instanceCompleted_left {ctx : Ctx} {body : OccurrenceId} {occurrence : Occurrence} {writes : List (String × Value)}
    {state after : State} (ran : Feature.MultiInstance.instanceCompleted ctx body occurrence writes .counted state = .ok after) :
    InstanceLeft ctx body occurrence.scope state after :=
  (instanceCompleted_spec ran).imp
    (fun ⟨run, loop, index, found⟩ => let ⟨output, done⟩ := found; ⟨run, loop, index, .completed output, done⟩) id

/-- A committed `Hooks.instanceEnded` terminated its instance. -/
theorem instanceEnded_spec {ctx : Ctx} {body : OccurrenceId} {occurrence : Occurrence} {state after : State}
    (ran : Feature.MultiInstance.instanceEnded ctx body occurrence state = .ok after) :
    ∃ run loop index, EndsInstance ctx body occurrence.scope state after run loop index .terminated := by
  unfold Feature.MultiInstance.instanceEnded at ran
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
  have recordedRun : recorded run index .terminated run.results = run.terminate index := by
    rw [recorded, show run.terminate index = Laws.State.endedBy run index .terminated from rfl, Laws.State.endedBy_def]
  rw [← recordedRun] at ran
  refine ⟨run, loop, index, found, looped, indexed, nofun, nofun, ?_, fun all => ?_⟩
  · split at ran
    · cases ran
      exact ⟨run.results, _, .left _ _ _ _, .inl rfl⟩
    · simp only [bind, Except.bind] at ran
      split at ran
      · cases ran
      · split at ran
        · cases ran
        cases ran
        exact ⟨run.results, _, ⟨_, .inl rfl⟩, .inr ⟨_, _, rfl⟩⟩
  · refine ⟨run.results, _, .left _ _ _ _, ?_⟩
    rw [ite_eq_left (show (recorded run index .terminated run.results).allEnded = true from recordedRun ▸ all)] at ran
    cases ran
    rfl

theorem instanceEnded_left {ctx : Ctx} {body : OccurrenceId} {occurrence : Occurrence} {state after : State}
    (ran : Feature.MultiInstance.instanceEnded ctx body occurrence state = .ok after) :
    InstanceLeft ctx body occurrence.scope state after :=
  let ⟨run, loop, index, done⟩ := instanceEnded_spec ran
  .inl ⟨run, loop, index, .terminated, done⟩

/-- An `asyncAfter` job's anchor (R-04) whose instance awaits it, as `stand` leaves it (`stand_awaits`), counts the
instance with the writes its record kept beside its activation, or, its offer interrupting the body, checks them
(`countOrCheck`), never failing as `instance-anchor-not-awaiting`. `State.openInstanceAfterJob`
is the one opener that sets a body continuation on the job role, and only `stand` calls it, after keeping the writes.
That the anchor's instance still awaits it at its completion is Multi-Instance's anchors invariant (`AnchorsAwait`),
from which `Proofs.MultiInstance.registered_anchor_counts` discharges this lemma's premises for a completion from a
well-formed state keeping it, which every registered step keeps (`Proofs.MultiInstance.registered_anchorsAwait`). -/
theorem instanceCompleted_awaited {ctx : Ctx} {body : OccurrenceId} {occurrence : Occurrence}
    {writes : List (String × Value)} {kept : List (String × Value)} {completion : InstanceCompletion} {state : State} {run : MultiInstanceRun}
    {loop : MultiInstance} {index : Nat} (job : occurrence.role = .job) (found : Feature.MultiInstance.runOf? state body = some run)
    (looped : Feature.MultiInstance.loopOf? ctx run = some loop)
    (indexed : run.activeIndex occurrence.scope = some index) (awaited : run.awaiting[index]? = some kept) :
    Feature.MultiInstance.instanceCompleted ctx body occurrence writes completion state =
      Feature.MultiInstance.countOrCheck ctx loop run index occurrence.scope kept completion state := by
  unfold Feature.MultiInstance.instanceCompleted
  simp only [found, looped, indexed, job, Laws.State.ActivationRole.isJob_job, ↓reduceIte, awaited]

/-- The slot of a coherent body's run that its running-scope index reads for a completing instance is active in that
instance's scope occurrence. -/
theorem EndsInstance.slot {ctx : Ctx} {body : OccurrenceId} {scope : ScopeOccurrenceId} {state after : State}
    {run : MultiInstanceRun} {loop : MultiInstance} {index : Nat} {how : Laws.State.InstanceEnd}
    (done : EndsInstance ctx body scope state after run loop index how) (coherent : Laws.State.Coherent run) :
    run.instances[index]? = some (.active scope) :=
  coherent.slot_of done.named

/-- An ending instance of a coherent body's run whose slot is the body's last one still to end completes the body. -/
theorem EndsInstance.exhausted {ctx : Ctx} {body : OccurrenceId} {scope : ScopeOccurrenceId} {state after : State}
    {run : MultiInstanceRun} {loop : MultiInstance} {index : Nat} {how : Laws.State.InstanceEnd}
    (done : EndsInstance ctx body scope state after run loop index how) (coherent : Laws.State.Coherent run)
    (ended : ∀ slot ∈ run.instances.set index how.slot, ∃ other : Laws.State.InstanceEnd, slot = other.slot) :
    ∃ results counted, Counted ctx.positionLe state scope (recorded run index how results) counted ∧
      after = Feature.MultiInstance.finish ctx loop (recorded run index how results) counted := by
  have held := coherent.held_of done.named
  have below : index < run.iterations.size :=
    (coherent.dense index).mp (Std.ExtTreeMap.isSome_getElem?_iff_mem.mp (by simp only [held, Option.isSome_some]))
  exact done.exhausts ((Laws.State.Coherent.full (Laws.State.endedBy_coherent coherent held how)).mpr
    (by rw [Laws.State.endedBy_instances coherent below]; exact ended))

/-- The run an ending instance of a coherent body's run records lists that instance ended. -/
theorem EndsInstance.recorded_instances {ctx : Ctx} {body : OccurrenceId} {scope : ScopeOccurrenceId} {state after : State}
    {run : MultiInstanceRun} {loop : MultiInstance} {index : Nat} {how : Laws.State.InstanceEnd}
    (done : EndsInstance ctx body scope state after run loop index how) (coherent : Laws.State.Coherent run)
    (results : List String) : (recorded run index how results).instances = run.instances.set index how.slot := by
  have held := coherent.held_of done.named
  have below : index < run.iterations.size :=
    (coherent.dense index).mp (Std.ExtTreeMap.isSome_getElem?_iff_mem.mp (by simp only [held, Option.isSome_some]))
  exact (Laws.State.instances_congr (run := recorded run index how results) (other := Laws.State.endedBy run index how) rfl).trans
    (Laws.State.endedBy_instances coherent below how)

/-- A run `endedBy` leaves coherent is coherent with any result names recorded. -/
theorem coherent_recorded {run : MultiInstanceRun} {index : Nat} {how : Laws.State.InstanceEnd}
    (ended : Laws.State.Coherent (Laws.State.endedBy run index how)) (results : List String) :
    Laws.State.Coherent (recorded run index how results) := by
  rw [recorded_eq]
  have view : ({ Laws.State.endedBy run index how with results } : MultiInstanceRun).instances =
      (Laws.State.endedBy run index how).instances :=
    Laws.State.instances_congr rfl
  exact ⟨ended.dense, ended.waiting, ended.running, ended.compact, view ▸ ended.counted, view ▸ ended.ended,
    view ▸ ended.begun, ended.under, ended.awaits⟩

/-- The run an ending instance of a coherent body's run records is coherent. -/
theorem EndsInstance.recorded_coherent {ctx : Ctx} {body : OccurrenceId} {scope : ScopeOccurrenceId} {state after : State}
    {run : MultiInstanceRun} {loop : MultiInstance} {index : Nat} {how : Laws.State.InstanceEnd}
    (done : EndsInstance ctx body scope state after run loop index how) (coherent : Laws.State.Coherent run)
    (results : List String) : Laws.State.Coherent (recorded run index how results) := by
  exact coherent_recorded (Laws.State.endedBy_coherent coherent (coherent.held_of done.named) how) results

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
      state.signal (.complete run.occurrence .outgoing (.values writes) .outward) ∧ WritesCollection ctx.program loop run writes := by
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
      state.signal (.complete run.occurrence .outgoing (.values writes) .outward) ∧ (name, value) ∈ writes := by
  refine ⟨_, Feature.MultiInstance.outputCollection run.strings (run.instances.filterMap Feature.MultiInstance.output?),
    rfl, ?_⟩
  rw [ite_eq_left_of_eq_true _ _ (eq_true (filled_all filled))]
  unfold Feature.MultiInstance.written
  rw [aggregates, named]
  exact List.mem_singleton_self _

/-- The fold `MultiInstance.enterInstances` runs keeps the running batch's signals and the keyed ones, and collects
instance begins. -/
theorem keyedFold_signals (ctx : Ctx) (loop : MultiInstance) (items : Array Value) (run : MultiInstanceRun)
    (state : State) : (keyedFold ctx loop items run state).1.batchSignals = state.batchSignals ∧
      (keyedFold ctx loop items run state).1.queuedSignals = state.queuedSignals ∧
      ∀ request ∈ (keyedFold ctx loop items run state).2.2, ∃ scope, request = instanceRequest run scope := by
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

/-- The fold `MultiInstance.enterInstances` runs keeps the occurrences and queues nothing. -/
theorem keyedFold_frame (ctx : Ctx) (loop : MultiInstance) (items : Array Value) (run : MultiInstanceRun)
    (state : State) : (keyedFold ctx loop items run state).1.occurrences = state.occurrences ∧
      ∀ request, Laws.State.Queued (keyedFold ctx loop items run state).1 request → Laws.State.Queued state request := by
  have kept : (keyedFold ctx loop items run state).1.occurrences = state.occurrences ∧
      Laws.State.allSignals (keyedFold ctx loop items run state).1 = Laws.State.allSignals state ∧
      Laws.State.allQueuedTokens (keyedFold ctx loop items run state).1 = Laws.State.allQueuedTokens state := by
    unfold keyedFold
    refine Laws.State.foldl_keeps (fun acc : State × MultiInstanceRun × List BeginRequest =>
      acc.1.occurrences = state.occurrences ∧ Laws.State.allSignals acc.1 = Laws.State.allSignals state ∧
        Laws.State.allQueuedTokens acc.1 = Laws.State.allQueuedTokens state) _ _ _
      (fun acc _ _ held => ?_) ⟨rfl, rfl, rfl⟩
    obtain ⟨s, _, _⟩ := acc
    dsimp only [enterAt] at held ⊢
    rw [Laws.State.enterScope_eq]
    exact held
  exact ⟨kept.1, fun request inside => inside.imp (kept.2.1 ▸ ·) (kept.2.2 ▸ ·)⟩

/-- Beginning a body's instances queues only signals that begin its instances (`instanceRequest`). -/
theorem beginInstances_signals (ctx : Ctx) (loop : MultiInstance) (items : Array Value) (run : MultiInstanceRun)
    (state : State) : ∃ begins : List BeginRequest,
      (Feature.MultiInstance.beginInstances ctx loop items run state).batchSignals = state.batchSignals ++ begins.map .begin ∧
        (Feature.MultiInstance.beginInstances ctx loop items run state).queuedSignals = state.queuedSignals ∧
        ∀ request ∈ begins, ∃ scope, request = instanceRequest run scope := by
  rw [beginInstances_eq]
  have kept := keyedFold_signals ctx loop items run state
  generalize keyedFold ctx loop items run state = folded at kept
  obtain ⟨current, begun, requests⟩ := folded
  dsimp only at kept ⊢
  obtain ⟨keeps, queuedAs⟩ := queueInstances_frame ctx loop.mode requests.reverse current
  rw [setRun_eq]
  rcases queuedAs with ⟨queued, _⟩ | ⟨_, _, queued, _⟩
  · exact ⟨requests.reverse, queued.trans (by rw [kept.1]), keeps.queuedSignals.trans kept.2.1,
      fun request inside => kept.2.2 request (List.mem_reverse.mp inside)⟩
  · exact ⟨[], queued.trans (by rw [kept.1]; simp only [List.map_nil, List.append_nil]), keeps.queuedSignals.trans kept.2.1, fun _ none => by cases none⟩

/-- Generating a body's instances queues the begins of the instances it begins, in the running batch, and none when it
stages them (R-01). -/
theorem generate_signals (ctx : Ctx) (loop : MultiInstance) (items : Array Value) (run : MultiInstanceRun)
    (priorities : List (Option Int)) (state : State) : ∃ begins : List BeginRequest,
      (Feature.MultiInstance.generate ctx loop items run priorities state).batchSignals = state.batchSignals ++ begins.map .begin ∧
        (Feature.MultiInstance.generate ctx loop items run priorities state).queuedSignals = state.queuedSignals ∧
        ∀ request ∈ begins, ∃ scope, request = instanceRequest run scope := by
  cases staged : ctx.program.stagesInstances run.element
  · rw [generate_begins ctx loop items run priorities state staged]
    exact beginInstances_signals ctx loop items run state
  · rw [generate_staged_eq ctx loop items run priorities state staged]
    have folded := keyedFold_signals ctx loop items run state
    generalize keyedFold ctx loop items run state = result at folded
    obtain ⟨current, begun, requests⟩ := result
    obtain ⟨-, -, -, tail⟩ := stageRequests_frame run.occurrence requests.reverse priorities current
    obtain ⟨signals, -, batch⟩ := tail
    refine ⟨[], ?_, ?_, fun _ none => by cases none⟩
    · rw [setRun_eq]
      exact batch.trans (folded.1.trans (List.append_nil _).symm)
    · rw [setRun_eq]
      exact signals.trans folded.2.1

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

/-- `MultiInstance.holdsCounts` holding a count binds its counter local to it, a Java `Integer`. -/
theorem holdsCounts_lookup {ctx : Ctx} {variables : List (String × Value)} {name : String} {count : Nat}
    {counts : List (String × Nat)} (cib : ctx.program.options.multiInstanceCounters = .cibLocals)
    (held : Feature.MultiInstance.holdsCounts ctx variables counts = true)
    (listed : (name, count) ∈ counts) : variables.lookup name = some (.int count .integer) := by
  unfold Feature.MultiInstance.holdsCounts Feature.MultiInstance.counterLocals at held
  rw [cib] at held
  have each := List.all_eq_true.mp held (name, .int count .integer) (List.mem_map.mpr ⟨(name, count), listed, rfl⟩)
  dsimp only at each
  split at each
  · rename_i actual found
    rw [found]
    cases actual <;> first
      | exact absurd each Bool.false_ne_true
      | (simp only [Bool.and_eq_true, beq_iff_eq] at each
         obtain ⟨rfl, rfl⟩ := each
         rfl)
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
