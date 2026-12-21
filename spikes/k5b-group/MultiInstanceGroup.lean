module

public import Kernel.Laws.State
public import Kernel.Laws.State.Issue
public import Kernel.Laws.Step.Finish
public import Kernel.Feature.MultiInstance
public import Kernel.Laws.AdmissionRegistry
import all Kernel.State.MultiInstanceRun
import all Kernel.State.Issue
import all Kernel.Feature.MultiInstance
import all Kernel.Step.Finish
import all Kernel.State
import all Kernel.Feature.MultiInstance.Opening
import all Kernel.Laws.Admission.Profile

/-! Scratch (K5b group gate, review row 1): the Multi-Instance group square's owner facts, for review CE2's pair, two idle
checks of instances of one body. Each runs `countInstance`, which fills the instance's slot in the shared run entry
(`Cell.body`) and, where that ends the last instance, queues the body's finish, which `Step.finishKey?` keys under the
body's finish root at its least free ordinal. The square is up to the group root: in either order the run entry ends
the same (`fill_comm`), exactly the second unit finishes (`last_member`), the finish carries the same signal
(`finish_signal_eq`) under the same key whichever unit runs last (`finishOrdinal_eq_of_idle`, idle keys being no finish
roots), and the queue changes only at the unit's own keys and the grouped root (`queueBatch_frame`). Every fact is the
owner's: `MultiInstanceRun` (State), `Feature.MultiInstance.finish`, `Step.freeOrdinal` and `State.queueBatch`. -/

@[expose] public section

namespace K5bGroup.MultiInstanceGroup

open Kernel

/-! ## The run entry: two slots filled in either order -/

/-- What `activeDrop` leaves under one scope occurrence: the dropped set, unless empty, there; the rest as it was. -/
theorem getElem?_activeDrop (index : ActiveIndex) (scope : ScopeOccurrenceId) (item : Nat) (k : ScopeOccurrenceId) :
    (activeDrop index scope item)[k]? =
      if k = scope then (if ((index.getD scope ∅).erase item).isEmpty then none else some ((index.getD scope ∅).erase item))
      else index[k]? := by
  unfold activeDrop
  dsimp only
  by_cases same : k = scope
  · subst same
    split
    · rename_i empty; simp [empty]
    · rename_i full; simp [full]
  · have ne : compare scope k ≠ .eq := fun h => same (Std.LawfulEqCmp.compare_eq_iff_eq.mp h).symm
    rw [if_neg same]
    split
    · rw [Std.ExtTreeMap.getElem?_erase, if_neg ne]
    · rw [Std.ExtTreeMap.getElem?_insert, if_neg ne]

/-- An empty set, read back, is the empty set: `activeDrop` erasing a scope occurrence and keeping an empty set agree on
`getD`. -/
theorem getD_activeDrop (index : ActiveIndex) (scope : ScopeOccurrenceId) (item : Nat) (k : ScopeOccurrenceId) :
    (activeDrop index scope item).getD k ∅ = if k = scope then (index.getD scope ∅).erase item else index.getD k ∅ := by
  rw [Std.ExtTreeMap.getD_eq_getD_getElem?, getElem?_activeDrop]
  by_cases same : k = scope
  · rw [if_pos same, if_pos same]
    split
    · rename_i empty; exact (Std.ExtTreeMap.isEmpty_iff.mp empty).symm
    · rfl
  · rw [if_neg same, if_neg same, Std.ExtTreeMap.getD_eq_getD_getElem?]

theorem erase_erase_comm (t : Std.ExtTreeMap Nat Unit compare) (i j : Nat) : (t.erase i).erase j = (t.erase j).erase i := by
  apply Std.ExtTreeMap.ext_getElem?
  intro k
  simp only [Std.ExtTreeMap.getElem?_erase]
  split <;> split <;> rfl

/-- **Two items dropped from the running-scope index, in either order**, whether they ran in one scope occurrence or
two. -/
theorem activeDrop_comm (index : ActiveIndex) (s₁ s₂ : ScopeOccurrenceId) {i j : Nat} (apart : s₁ ≠ s₂ ∨ i ≠ j) :
    activeDrop (activeDrop index s₁ i) s₂ j = activeDrop (activeDrop index s₂ j) s₁ i := by
  apply Std.ExtTreeMap.ext_getElem?
  intro k
  simp only [getElem?_activeDrop, getD_activeDrop]
  by_cases one : k = s₁ <;> by_cases two : k = s₂
  · subst one; subst two
    simp only [if_true]
    rw [erase_erase_comm]
  · subst one
    simp [two, Ne.symm two]
  · subst two
    simp [one, Ne.symm one]
  · simp [one, two]

/-- **Two slots filled in either order give one run** (`MultiInstanceRun.fill`): the slots, the counts, the running-scope
index and the awaited jobs commute for two distinct items. -/
theorem fill_comm (run : MultiInstanceRun) {i j : Nat} (distinct : i ≠ j) (a b : Option Value) :
    (run.fill i a).fill j b = (run.fill j b).fill i a := by
  have ij : compare i j ≠ .eq := fun h => distinct (Std.LawfulEqCmp.compare_eq_iff_eq.mp h)
  have ji : compare j i ≠ .eq := fun h => distinct (Std.LawfulEqCmp.compare_eq_iff_eq.mp h).symm
  have slotJ : (run.iterations.insert i (.completed a))[j]? = run.iterations[j]? := by
    rw [Std.ExtTreeMap.getElem?_insert]; simp [ij]
  have slotI : (run.iterations.insert j (.completed b))[i]? = run.iterations[i]? := by
    rw [Std.ExtTreeMap.getElem?_insert]; simp [ji]
  simp only [MultiInstanceRun.fill, MultiInstanceRun.endSlot, slotJ, slotI]
  congr 1
  case e_iterations =>
    apply Std.ExtTreeMap.ext_getElem?
    intro k
    simp only [Std.ExtTreeMap.getElem?_insert]
    by_cases hj : k = j <;> by_cases hi : k = i
    · exact absurd (hi.symm.trans hj) distinct
    · subst hj; simp [hi]; exact fun h => absurd h.symm hi
    · subst hi; simp [hj]; exact fun h => absurd h.symm hj
    · have : compare j k ≠ .eq := fun h => hj (Std.LawfulEqCmp.compare_eq_iff_eq.mp h).symm
      have : compare i k ≠ .eq := fun h => hi (Std.LawfulEqCmp.compare_eq_iff_eq.mp h).symm
      simp_all
  case e_active =>
    cases si : run.iterations[i]? with
    | none => cases sj : run.iterations[j]? <;> rfl
    | some slot =>
      cases sj : run.iterations[j]? with
      | none => cases slot <;> rfl
      | some slot' =>
        cases slot <;> cases slot' <;> try rfl
        all_goals exact activeDrop_comm _ _ _ (.inr distinct)
  case e_awaiting =>
    apply Std.ExtTreeMap.ext_getElem?
    intro k
    simp only [Std.ExtTreeMap.getElem?_erase]
    split <;> split <;> rfl

/-! ## The last member -/

theorem fill_allEnded (run : MultiInstanceRun) (i : Nat) (a : Option Value) :
    (run.fill i a).allEnded = (run.completed + 1 + run.terminated == (run.fill i a).iterations.size) := by
  simp [MultiInstanceRun.allEnded, MultiInstanceRun.fill, MultiInstanceRun.endSlot]

/-- Filling a slot that was already there keeps the slot count. -/
theorem fill_size (run : MultiInstanceRun) {i : Nat} (present : i ∈ run.iterations) (a : Option Value) :
    (run.fill i a).iterations.size = run.iterations.size := by
  simp only [MultiInstanceRun.fill, MultiInstanceRun.endSlot]
  rw [Std.ExtTreeMap.size_insert, if_pos (Std.ExtTreeMap.mem_iff_contains.mp present)]

/-- **Exactly the second of two last members finishes the body**: with two instances short of every one ended, neither
order's first fill ends the run, and both orders' second does. -/
theorem last_member (run : MultiInstanceRun) {i j : Nat} (hi : i ∈ run.iterations) (hj : j ∈ run.iterations)
    (two : run.completed + run.terminated + 2 = run.iterations.size) (a b : Option Value) :
    (run.fill i a).allEnded = false ∧ (run.fill j b).allEnded = false ∧ ((run.fill i a).fill j b).allEnded = true ∧
      ((run.fill j b).fill i a).allEnded = true := by
  have hj' : j ∈ (run.fill i a).iterations := by
    simp only [MultiInstanceRun.fill, MultiInstanceRun.endSlot]; exact Std.ExtTreeMap.mem_insert.mpr (.inr hj)
  have hi' : i ∈ (run.fill j b).iterations := by
    simp only [MultiInstanceRun.fill, MultiInstanceRun.endSlot]; exact Std.ExtTreeMap.mem_insert.mpr (.inr hi)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [fill_allEnded, fill_size run hi]; simp [MultiInstanceRun.fill, MultiInstanceRun.endSlot]; omega
  · rw [fill_allEnded, fill_size run hj]; simp [MultiInstanceRun.fill, MultiInstanceRun.endSlot]; omega
  · rw [fill_allEnded, fill_size _ hj', fill_size run hi]; simp [MultiInstanceRun.fill, MultiInstanceRun.endSlot]; omega
  · rw [fill_allEnded, fill_size _ hi', fill_size run hj]; simp [MultiInstanceRun.fill, MultiInstanceRun.endSlot]; omega

/-! ## The finish: one signal, whichever member is last -/

/-- The signal `Feature.MultiInstance.finish` queues for `run`: a function of the run alone. -/
def finishSignal (ctx : Ctx) (loop : MultiInstance) (run : MultiInstanceRun) : Signal :=
  let writes := if run.instances.all Feature.MultiInstance.slotFilled then
    Feature.MultiInstance.written ctx loop run.strings (run.instances.filterMap Feature.MultiInstance.output?) else []
  .complete run.occurrence .outgoing (.values writes) .outward

theorem finish_eq (ctx : Ctx) (loop : MultiInstance) (run : MultiInstanceRun) (state : State) :
    Feature.MultiInstance.finish ctx loop run state = { state with batchSignals := state.batchSignals ++ [finishSignal ctx loop run] } := by
  unfold Feature.MultiInstance.finish finishSignal
  rw [Laws.State.signal_eq]

/-- **The finish carries one signal whichever member ran last.** -/
theorem finishSignal_comm (ctx : Ctx) (loop : MultiInstance) (run : MultiInstanceRun) {i j : Nat} (distinct : i ≠ j)
    (a b : Option Value) : finishSignal ctx loop ((run.fill i a).fill j b) = finishSignal ctx loop ((run.fill j b).fill i a) := by
  rw [fill_comm run distinct]

/-- The body's run entry (`Cell.body`) after two `setRun`s holds the second. -/
theorem setRun_setRun (state : State) {r₁ r₂ : MultiInstanceRun} (same : r₁.occurrence = r₂.occurrence) :
    (Feature.MultiInstance.setRun (Feature.MultiInstance.setRun state r₁) r₂).slots.multiInstanceMap =
      (Feature.MultiInstance.setRun state r₂).slots.multiInstanceMap := by
  simp only [Feature.MultiInstance.setRun, same]
  apply Std.ExtTreeMap.ext_getElem?
  intro k
  simp only [Std.ExtTreeMap.getElem?_insert]
  split <;> rfl

/-! ## The group cells: the run entry and the group root's queue slot -/

/-- What one member's count does to the group's cells, the body's run entry and the queue slot of the body's finish root
(`Feature.MultiInstance.countInstance` under `multiInstanceCounters = none` and no completion condition, in parallel
mode, whose `results` stay empty): fill the member's slot; where that ends the run, queue the finish there. -/
def countGroup (ctx : Ctx) (loop : MultiInstance) (i : Nat) (a : Option Value) (cells : MultiInstanceRun × Option Signal) :
    MultiInstanceRun × Option Signal :=
  let run := cells.1.fill i a
  (run, if run.allEnded then some (finishSignal ctx loop run) else cells.2)

/-- **The group square on the group's cells**: two last members counted in either order leave one run entry and one
finish at the group root, queued by whichever ran second, and neither order's first count queues it. -/
theorem group_square (ctx : Ctx) (loop : MultiInstance) (run : MultiInstanceRun) {i j : Nat} (distinct : i ≠ j)
    (hi : i ∈ run.iterations) (hj : j ∈ run.iterations) (two : run.completed + run.terminated + 2 = run.iterations.size)
    (a b : Option Value) (slot : Option Signal) :
    countGroup ctx loop j b (countGroup ctx loop i a (run, slot)) = countGroup ctx loop i a (countGroup ctx loop j b (run, slot)) ∧
      (countGroup ctx loop i a (run, slot)).2 = slot ∧ (countGroup ctx loop j b (run, slot)).2 = slot ∧
      (countGroup ctx loop j b (countGroup ctx loop i a (run, slot))).2 = some (finishSignal ctx loop ((run.fill i a).fill j b)) := by
  obtain ⟨ni, nj, ij, ji⟩ := last_member run hi hj two a b
  simp only [countGroup, ni, nj, ij, ji, if_true, Bool.false_eq_true, if_false, fill_comm run distinct a b]
  exact ⟨trivial, trivial, trivial, trivial⟩

/-! ## The finish key: the same root whichever member ran last -/

/-- Whether `freeOrdinal`'s search finds the root at `p` taken. -/
def Taken (state : State) (key : Nat → Option UnitKey) (p : Nat) : Bool :=
  (key p).any fun k => state.queuedSignals.contains k || state.transitions.contains k

/-- `Step.freeOrdinal`'s search unfolds by definition; its equation lemmas are private to `Kernel.Step.Finish`. -/
private theorem least_zero (taken : Nat → Bool) (ordinal : Nat) : Kernel.Step.freeOrdinal.least taken 0 ordinal = ordinal := rfl

private theorem least_succ (taken : Nat → Bool) (fuel ordinal : Nat) :
    Kernel.Step.freeOrdinal.least taken (fuel + 1) ordinal =
      if taken ordinal then Kernel.Step.freeOrdinal.least taken fuel (ordinal + 1) else ordinal := rfl

/-- Every ordinal `Step.freeOrdinal`'s search passes is taken (`Laws.Step.Finish`'s private `least_spec`, first half). -/
private theorem least_below (taken : Nat → Bool) : ∀ (fuel ordinal p : Nat),
    ordinal ≤ p → p < Kernel.Step.freeOrdinal.least taken fuel ordinal → taken p = true
  | 0, ordinal, p, low, high => by rw [least_zero] at high; omega
  | fuel + 1, ordinal, p, low, high => by
    rw [least_succ] at high
    split at high
    · rename_i here
      rcases Nat.eq_or_lt_of_le low with rfl | later
      · exact here
      · exact least_below taken fuel (ordinal + 1) p later high
    · omega

/-- **The least free ordinal is a function of which roots are taken**: two states whose queues and closures hold the same
roots of the family give the same ordinal, whatever else they hold, the fuel included. -/
theorem freeOrdinal_congr {s t : State} {key : Nat → Option UnitKey}
    (apart : ∀ i j k, key i = some k → key j = some k → i = j) (same : ∀ p, Taken s key p = Taken t key p) :
    Step.freeOrdinal s key = Step.freeOrdinal t key := by
  have freeS := Laws.Step.freeOrdinal_free (state := s) apart
  have freeT := Laws.Step.freeOrdinal_free (state := t) apart
  have belowS : ∀ p, p < Step.freeOrdinal s key → Taken s key p = true := fun p high =>
    least_below (Taken s key) (s.queuedSignals.size + s.transitions.size) 0 p (Nat.zero_le p) high
  have belowT : ∀ p, p < Step.freeOrdinal t key → Taken t key p = true := fun p high =>
    least_below (Taken t key) (t.queuedSignals.size + t.transitions.size) 0 p (Nat.zero_le p) high
  rcases Nat.lt_trichotomy (Step.freeOrdinal s key) (Step.freeOrdinal t key) with lt | eq | gt
  · have := belowT _ lt; rw [← same] at this; simp only [Taken] at this; rw [freeS] at this; cases this
  · exact eq
  · have := belowS _ gt; rw [same] at this; simp only [Taken] at this; rw [freeT] at this; cases this

/-- An idle check's key is no finish root: they differ in their step below an issuer, or in their root. -/
theorem idle_ne_finish {scope idleScope : ScopeOccurrenceId} {element : ElementId} {ordinal : Nat} {key u : UnitKey}
    (finish : UnitKey.finishUnit? scope element ordinal = some key) (idle : UnitKey.idleUnit? idleScope = some u) : key ≠ u := by
  rintro rfl
  rcases Laws.State.finishUnit_shape finish with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;>
    unfold UnitKey.idleUnit? at idle <;> (repeat' split at idle) <;>
    simp_all [Laws.State.UnitKey.push_ne_ofRoot, Option.map_eq_some_iff]
  all_goals first
    | exact absurd idle.symm (Laws.State.UnitKey.push_ne_ofRoot _ _ _)
    | (obtain ⟨_, _, same⟩ := idle; exact absurd same.symm (Laws.State.UnitKey.push_ne_ofRoot _ _ _))
    | skip

/-- **Two members' units leave the finish family where it was**: inserting idle checks' transitions, in either order,
changes no root of a body's finish family, so the key `Step.finishKey?` gives the finish is the same whichever member ran
last. -/
theorem finishOrdinal_eq_of_idle (s : State) (scope : ScopeOccurrenceId) (element : ElementId) {x y : UnitKey} {sx sy : ScopeOccurrenceId}
    (keyX : UnitKey.idleUnit? sx = some x) (keyY : UnitKey.idleUnit? sy = some y) (vx vy : Transition) :
    Step.finishOrdinal { s with transitions := (s.transitions.insert x vx).insert y vy } scope element =
      Step.finishOrdinal { s with transitions := (s.transitions.insert y vy).insert x vx } scope element := by
  unfold Step.finishOrdinal
  refine freeOrdinal_congr (fun i j k one two => Laws.State.finishUnit_ordinal one two) fun p => ?_
  simp only [Taken]
  cases found : UnitKey.finishUnit? scope element p with
  | none => rfl
  | some k =>
    have nx := idle_ne_finish found keyX
    have ny := idle_ne_finish found keyY
    simp only [Option.any_some, Std.ExtTreeMap.contains_insert]
    have hx : compare x k ≠ .eq := fun h => nx (Std.LawfulEqCmp.compare_eq_iff_eq.mp h).symm
    have hy : compare y k ≠ .eq := fun h => ny (Std.LawfulEqCmp.compare_eq_iff_eq.mp h).symm
    have hx' : (compare x k == Ordering.eq) = false := Bool.eq_false_iff.mpr fun h => hx (beq_iff_eq.mp h)
    have hy' : (compare y k == Ordering.eq) = false := Bool.eq_false_iff.mpr fun h => hy (beq_iff_eq.mp h)
    rw [hx', hy']

/-! ## The queue frame: the unit's own keys and the group root -/

/-- **`State.queueBatch` changes the signal queue only at the batch's keys** (`batchKey`): the unit's own signal steps and
the group roots `grouped` names, a third owner beside the unit and its signals' children. -/
theorem queueBatch_frame (state : State) (unit : UnitKey) (grouped : Nat → Option UnitKey) {k : UnitKey}
    (apart : ∀ index, Laws.State.batchKey unit grouped index ≠ k) :
    (state.queueBatch unit grouped).queuedSignals[k]? = state.queuedSignals[k]? := by
  rw [Laws.State.queueBatch_grouped_eq]
  dsimp only
  generalize state.batchSignals.zipIdx = entries
  induction entries generalizing state with
  | nil => rfl
  | cons entry rest ih =>
    simp only [List.foldl_cons]
    rw [ih { state with queuedSignals := state.queuedSignals.insert (Laws.State.batchKey unit grouped entry.2) entry.1 }]
    rw [Std.ExtTreeMap.getElem?_insert]
    have : compare (Laws.State.batchKey unit grouped entry.2) k ≠ .eq := fun h => apart entry.2 (Std.LawfulEqCmp.compare_eq_iff_eq.mp h)
    simp [this]

/-! ## The real hook: `countInstance` in the admitted parallel domain -/

/-- The run a parallel count leaves: the slot filled, no result names kept. -/
def countRun (run : MultiInstanceRun) (i : Nat) : MultiInstanceRun := { run.fill i none with results := [] }

theorem countRun_comm (run : MultiInstanceRun) {i j : Nat} (distinct : i ≠ j) :
    countRun (countRun run i) j = countRun (countRun run j) i := by
  have := fill_comm run distinct none none
  simp only [countRun, MultiInstanceRun.fill, MultiInstanceRun.endSlot] at this ⊢
  simp only [MultiInstanceRun.mk.injEq] at this ⊢
  exact this

theorem countRun_allEnded (run : MultiInstanceRun) (i : Nat) : (countRun run i).allEnded = (run.fill i none).allEnded := by
  simp [countRun, MultiInstanceRun.allEnded]

theorem setRun_idem (state : State) (run : MultiInstanceRun) :
    Feature.MultiInstance.setRun (Feature.MultiInstance.setRun state run) run = Feature.MultiInstance.setRun state run := by
  simp only [Feature.MultiInstance.setRun]
  congr 2
  · apply Std.ExtTreeMap.ext_getElem?; intro k; simp only [Std.ExtTreeMap.getElem?_insert]; split <;> rfl
  · apply Std.ExtTreeMap.ext_getElem?; intro k; simp only [Std.ExtTreeMap.getElem?_insert]; split <;> rfl

theorem recordWrites_nil (state : State) : state.recordWrites [] = state := by
  simp only [State.recordWrites, List.append_nil]

/-- **`countInstance` in the admitted parallel domain**: no counter locals (`multiInstanceCounters = none`, which
admission requires under `orderInvariant`), no completion condition or output data item, every instance begun, a member
completing with no writes. It leaves the instance's scope occurrence and stores `countRun`; where that ends the run it
queues the finish, else it changes nothing more: `generate` opens no instance. -/
theorem countInstance_parallel (ctx : Ctx) (loop : MultiInstance) (run : MultiInstanceRun) (index : Nat)
    (scope : ScopeOccurrenceId) (state : State)
    (counters : ctx.program.options.multiInstanceCounters = .none) (noCond : loop.completionCondition = none)
    (parallel : loop.mode = .parallel) (noOut : loop.outputDataItem = none) (present : index ∈ run.iterations)
    (begunAll : run.begun = run.iterations.size) (orderInvariant : ctx.program.options.branchSchedule = .orderInvariant) :
    Feature.MultiInstance.countInstance ctx loop run index scope [] state =
      .ok (let left := Feature.MultiInstance.setRun (state.leaveScope ctx.positionLe scope) (countRun run index)
        if (countRun run index).allEnded then Feature.MultiInstance.finish ctx loop (countRun run index) left else left) := by
  have noCounters : ∀ counts, Feature.MultiInstance.counterLocals ctx counts = [] := fun counts => by
    unfold Feature.MultiInstance.counterLocals; rw [counters]
  have noOpening : Feature.MultiInstance.opening loop.mode (countRun run index) = [] := by
    simp only [Feature.MultiInstance.opening, parallel, countRun, MultiInstanceRun.fill, MultiInstanceRun.endSlot]
    rw [Std.ExtTreeMap.size_insert, if_pos (Std.ExtTreeMap.mem_iff_contains.mp present)]
    simp [begunAll]
  have noReread : Feature.MultiInstance.rereadCollection ctx loop = none := by
    unfold Feature.MultiInstance.rereadCollection
    split <;> simp_all
  have facts : Feature.MultiInstance.openingFacts ctx loop run.members (countRun run index)
      (Feature.MultiInstance.setRun (state.leaveScope ctx.positionLe scope) (countRun run index)) = [] := by
    unfold Feature.MultiInstance.openingFacts; split <;> simp [noOpening]
  have priorities : ∀ st, Feature.MultiInstance.instancePriorities ctx loop run.members (countRun run index) st = .ok [] := by
    intro st
    unfold Feature.MultiInstance.instancePriorities Feature.MultiInstance.enterInstances
    split <;> simp [noOpening] <;> rfl
  have generated : ∀ st, Feature.MultiInstance.generate ctx loop run.members (countRun run index) [] st =
      Feature.MultiInstance.setRun st (countRun run index) := by
    intro st
    unfold Feature.MultiInstance.generate Feature.MultiInstance.beginInstances Feature.MultiInstance.enterInstances
      Feature.MultiInstance.queueInstances
    split <;> simp [noOpening, Feature.MultiInstance.stageRequests, orderInvariant]
  have next : ∀ st, Feature.MultiInstance.nextItems ctx loop (countRun run index) (index + 1) scope [] st = .ok run.members := by
    intro st; unfold Feature.MultiInstance.nextItems; rw [noReread]; rfl
  unfold Feature.MultiInstance.countInstance
  simp only [countRun] at facts priorities generated next ⊢
  cases hE : (run.fill index none).allEnded <;> simp only [MultiInstanceRun.allEnded] at hE <;>
    simp [MultiInstanceRun.allEnded, Feature.MultiInstance.checkInstance, Feature.MultiInstance.submitted, noOut, Feature.MultiInstance.resultNames, Feature.MultiInstance.holdsCounts, noCounters,
      Feature.MultiInstance.stops, noCond, parallel, hE, facts, priorities, generated, next, recordWrites_nil, setRun_idem,
      bind, Except.bind, pure, Except.pure]

/-- Admission's profile premise gives the counter-free reading under `orderInvariant` (`Laws.AdmissionRegistry.standards_of_admit`):
an admission fact at the outer theorem, no per-feature field. -/
theorem counters_of_admit {program : Program} (admitted : AdmissionRegistry.admit program = none)
    (invariant : program.options.branchSchedule = .orderInvariant) : program.options.multiInstanceCounters = .none := by
  rw [Laws.AdmissionRegistry.standards_of_admit admitted invariant]; rfl

theorem asRun_asRecord (run : MultiInstanceRun) : run.asRecord.asRun run.occurrence = run := by
  cases run; rfl

/-- The run a state holds for a body, after `setRun`: the one set. -/
theorem runOf_setRun (state : State) (run : MultiInstanceRun) :
    Feature.MultiInstance.runOf? (Feature.MultiInstance.setRun state run) run.occurrence = some run := by
  simp [Feature.MultiInstance.runOf?, Feature.MultiInstance.setRun]

theorem countRun_mem (run : MultiInstanceRun) (i : Nat) {j : Nat} (present : j ∈ run.iterations) :
    j ∈ (countRun run i).iterations := by
  simp only [countRun, MultiInstanceRun.fill, MultiInstanceRun.endSlot]; exact Std.ExtTreeMap.mem_insert.mpr (.inr present)

theorem countRun_begun (run : MultiInstanceRun) {i : Nat} (present : i ∈ run.iterations) :
    (countRun run i).begun = run.begun ∧ (countRun run i).iterations.size = run.iterations.size := by
  refine ⟨rfl, ?_⟩
  simp only [countRun, MultiInstanceRun.fill, MultiInstanceRun.endSlot]
  rw [Std.ExtTreeMap.size_insert, if_pos (Std.ExtTreeMap.mem_iff_contains.mp present)]

theorem countRun_occurrence (run : MultiInstanceRun) (i : Nat) : (countRun run i).occurrence = run.occurrence := by
  simp [countRun, MultiInstanceRun.fill, MultiInstanceRun.endSlot]

/-- **The Multi-Instance group square at the real hook** (review CE2): two last members `i` and `j` of one parallel
body, counted by `countInstance` in either order, each reading the run the state then holds. The first count of either
order only leaves its instance's scope occurrence and stores its run; the second also queues the finish; both orders
store one run `R` and queue one finish signal, so the group cells (`Cell.body`, the finish) agree, and what is left of
each unit is the ordinary removal of its own instance scope occurrence. The finish key is `finishOrdinal_eq_of_idle`'s,
the queue frame `queueBatch_frame`'s. -/
theorem hook_square (ctx : Ctx) (loop : MultiInstance) (run : MultiInstanceRun) {i j : Nat} (si sj : ScopeOccurrenceId)
    (state : State) (admitted : AdmissionRegistry.admit ctx.program = none)
    (orderInvariant : ctx.program.options.branchSchedule = .orderInvariant)
    (noCond : loop.completionCondition = none) (parallel : loop.mode = .parallel) (noOut : loop.outputDataItem = none)
    (distinct : i ≠ j) (hi : i ∈ run.iterations) (hj : j ∈ run.iterations)
    (two : run.completed + run.terminated + 2 = run.iterations.size) (begunAll : run.begun = run.iterations.size) :
    let R := countRun (countRun run i) j
    Feature.MultiInstance.countInstance ctx loop run i si [] state =
        .ok (Feature.MultiInstance.setRun (state.leaveScope ctx.positionLe si) (countRun run i)) ∧
      Feature.MultiInstance.countInstance ctx loop run j sj [] state =
        .ok (Feature.MultiInstance.setRun (state.leaveScope ctx.positionLe sj) (countRun run j)) ∧
      (∀ t, Feature.MultiInstance.countInstance ctx loop (countRun run i) j sj [] t =
        .ok { Feature.MultiInstance.setRun (t.leaveScope ctx.positionLe sj) R with
          batchSignals := (Feature.MultiInstance.setRun (t.leaveScope ctx.positionLe sj) R).batchSignals ++ [finishSignal ctx loop R] }) ∧
      (∀ t, Feature.MultiInstance.countInstance ctx loop (countRun run j) i si [] t =
        .ok { Feature.MultiInstance.setRun (t.leaveScope ctx.positionLe si) R with
          batchSignals := (Feature.MultiInstance.setRun (t.leaveScope ctx.positionLe si) R).batchSignals ++ [finishSignal ctx loop R] }) ∧
      Feature.MultiInstance.runOf? (Feature.MultiInstance.setRun state (countRun run i)) run.occurrence = some (countRun run i) ∧
      Feature.MultiInstance.runOf? (Feature.MultiInstance.setRun state (countRun run j)) run.occurrence = some (countRun run j) := by
  intro R
  have counters := counters_of_admit admitted orderInvariant
  obtain ⟨ni, nj, ij, ji⟩ := last_member run hi hj two none none
  have begunI := countRun_begun run hi
  have begunJ := countRun_begun run hj
  have hR : countRun (countRun run j) i = R := (countRun_comm run distinct).symm
  refine ⟨?_, ?_, fun t => ?_, fun t => ?_, ?_, ?_⟩
  · rw [countInstance_parallel ctx loop run i si state counters noCond parallel noOut hi begunAll orderInvariant]
    simp [countRun_allEnded, ni]
  · rw [countInstance_parallel ctx loop run j sj state counters noCond parallel noOut hj begunAll orderInvariant]
    simp [countRun_allEnded, nj]
  · rw [countInstance_parallel ctx loop (countRun run i) j sj t counters noCond parallel noOut (countRun_mem run i hj)
      (by rw [begunI.1, begunI.2, begunAll]) orderInvariant]
    have done : (countRun (countRun run i) j).allEnded = true := by
      rw [countRun_allEnded]
      have := ij
      simp only [countRun, MultiInstanceRun.fill, MultiInstanceRun.endSlot, MultiInstanceRun.allEnded] at this ⊢
      exact this
    simp only [done, if_true, finish_eq]; rfl
  · rw [countInstance_parallel ctx loop (countRun run j) i si t counters noCond parallel noOut (countRun_mem run j hi)
      (by rw [begunJ.1, begunJ.2, begunAll]) orderInvariant]
    have done : (countRun (countRun run j) i).allEnded = true := by
      rw [countRun_allEnded]
      have := ji
      simp only [countRun, MultiInstanceRun.fill, MultiInstanceRun.endSlot, MultiInstanceRun.allEnded] at this ⊢
      exact this
    rw [hR] at done
    simp only [hR, done, if_true, finish_eq]
  · rw [← countRun_occurrence run i]; exact runOf_setRun state _
  · rw [← countRun_occurrence run j]; exact runOf_setRun state _

/-! ## C9: the lemmas applied on the CE2 witness's shape

The review's CE2 (`review-c/group/ce2.log`): a parallel Multi-Instance body entered by unit `input/token0` at its
second issue, two instances entered by its signals `0` and `1`, both active, nothing completed; the two idle checks
`input/token0/signal0/idle2` and `input/token0/signal1/idle2` are offered together, and either order queues
`complete@input/token0/finish2.0`. Here the unit `u` is any unit (`input/token0` in the run), the parent scope
occurrence `p`, body element `e` and body occurrence `o` any, and every risk-bearing premise is discharged on that
shape. -/

section CE2
variable (u : UnitKey) (p : ScopeOccurrenceId) (e : ElementId) (o : OccurrenceId)

/-- The body's scope occurrence, issued by `u` at its second issue. -/
abbrev bodyScope : ScopeOccurrenceId := p.child e (.fresh u 2)
/-- Instance `n`'s scope occurrence, issued by `u`'s signal `n` at its second issue. -/
abbrev instScope (n : Nat) : ScopeOccurrenceId := (bodyScope u p e).child e (.fresh (u.push (.signal n)) 2)

/-- The members' idle keys and the finish key the run shows: `…/signal0/idle2`, `…/signal1/idle2`, `…/finish2.0`. -/
abbrev xKey : UnitKey := (u.push (.signal 0)).push (.idle 2)
abbrev yKey : UnitKey := (u.push (.signal 1)).push (.idle 2)
abbrev fKey : UnitKey := u.push (.finish 2 0)

/-- The two idle keys and the finish key are the run's: `…/signal0/idle2`, `…/signal1/idle2`, `…/finish2.0`. -/
theorem ce2_keys :
    UnitKey.idleUnit? (instScope u p e 0) = some ((u.push (.signal 0)).push (.idle 2)) ∧
      UnitKey.idleUnit? (instScope u p e 1) = some ((u.push (.signal 1)).push (.idle 2)) ∧
      UnitKey.finishUnit? (bodyScope u p e) e 0 = some (u.push (.finish 2 0)) :=
  ⟨rfl, rfl, rfl⟩

/-- `idle_ne_finish` on CE2's keys. -/
theorem ce2_idle_ne_finish (p : ScopeOccurrenceId) (e : ElementId) : fKey u ≠ xKey u :=
  idle_ne_finish (ce2_keys u p e).2.2 (ce2_keys u p e).1

/-- `finishOrdinal_eq_of_idle` on CE2's two idle keys: either member's transition last, the same finish ordinal. -/
theorem ce2_finishOrdinal (s : State) (vx vy : Transition) :
    Step.finishOrdinal { s with transitions := (s.transitions.insert (xKey u) vx).insert (yKey u) vy } (bodyScope u p e) e =
      Step.finishOrdinal { s with transitions := (s.transitions.insert (yKey u) vy).insert (xKey u) vx } (bodyScope u p e) e :=
  finishOrdinal_eq_of_idle s (bodyScope u p e) e (ce2_keys u p e).1 (ce2_keys u p e).2.1 vx vy

/-- CE2's run: two instances, both begun and active, none ended. -/
def ce2Run : MultiInstanceRun where
  scope := bodyScope u p e
  element := e
  occurrence := o
  members := #[]
  strings := false
  iterations := ((∅ : TreeMap Nat Iteration compare).insert 0 (.active (instScope u p e 0))).insert 1 (.active (instScope u p e 1))
  begun := 2
  active := ((∅ : ActiveIndex).insert (instScope u p e 0) ((∅ : TreeMap Nat Unit compare).insert 0 ())).insert
    (instScope u p e 1) ((∅ : TreeMap Nat Unit compare).insert 1 ())

theorem ce2_mem0 : 0 ∈ (ce2Run u p e o).iterations := by simp [ce2Run]
theorem ce2_mem1 : 1 ∈ (ce2Run u p e o).iterations := by simp [ce2Run]
theorem ce2_size : (ce2Run u p e o).iterations.size = 2 := by
  simp only [ce2Run]
  rw [Std.ExtTreeMap.size_insert, Std.ExtTreeMap.size_insert]
  simp
theorem ce2_two : (ce2Run u p e o).completed + (ce2Run u p e o).terminated + 2 = (ce2Run u p e o).iterations.size := by
  rw [ce2_size]; rfl
theorem ce2_begunAll : (ce2Run u p e o).begun = (ce2Run u p e o).iterations.size := by rw [ce2_size]; rfl

/-- `last_member` on CE2's run: each member's count alone leaves the run open, both orders end it. -/
theorem ce2_last_member (a b : Option Value) :
    ((ce2Run u p e o).fill 0 a).allEnded = false ∧ ((ce2Run u p e o).fill 1 b).allEnded = false ∧
      (((ce2Run u p e o).fill 0 a).fill 1 b).allEnded = true ∧ (((ce2Run u p e o).fill 1 b).fill 0 a).allEnded = true :=
  last_member _ (ce2_mem0 u p e o) (ce2_mem1 u p e o) (ce2_two u p e o) a b

/-- `fill_comm` on CE2's run (the body cell, `Cell.body`): one run whichever member is counted first. -/
theorem ce2_fill_comm (a b : Option Value) :
    ((ce2Run u p e o).fill 0 a).fill 1 b = ((ce2Run u p e o).fill 1 b).fill 0 a :=
  fill_comm _ (by decide) a b

/-- `hook_square` on CE2's run: the real `countInstance` in both orders, every run premise discharged; the admission
premise is the program's (`AdmissionRegistry.admit`), which the outer theorem carries. -/
theorem ce2_hook_square (u : UnitKey) (p : ScopeOccurrenceId) (e : ElementId) (o : OccurrenceId) (ctx : Ctx)
    (loop : MultiInstance) (state : State) (admitted : AdmissionRegistry.admit ctx.program = none)
    (orderInvariant : ctx.program.options.branchSchedule = .orderInvariant)
    (noCond : loop.completionCondition = none) (parallel : loop.mode = .parallel) (noOut : loop.outputDataItem = none) :
    type_of% (@hook_square ctx loop (ce2Run u p e o) 0 1 (instScope u p e 0) (instScope u p e 1) state admitted orderInvariant
      noCond parallel noOut (by decide) (ce2_mem0 u p e o) (ce2_mem1 u p e o) (ce2_two u p e o) (ce2_begunAll u p e o)) :=
  @hook_square ctx loop (ce2Run u p e o) 0 1 (instScope u p e 0) (instScope u p e 1) state admitted orderInvariant noCond
    parallel noOut (by decide) (ce2_mem0 u p e o) (ce2_mem1 u p e o) (ce2_two u p e o) (ce2_begunAll u p e o)

/-- CE2's loop: parallel over the variable `items`, no completion condition, no output data item. -/
def ce2Loop : MultiInstance := { mode := .parallel, count := .collection (.variable "items") }

/-- `hook_square` on CE2's run and loop: every premise but the program's admission discharged. -/
theorem ce2_hook_square_loop (u : UnitKey) (p : ScopeOccurrenceId) (e : ElementId) (o : OccurrenceId) (ctx : Ctx)
    (state : State) (admitted : AdmissionRegistry.admit ctx.program = none)
    (orderInvariant : ctx.program.options.branchSchedule = .orderInvariant) :
    type_of% (ce2_hook_square u p e o ctx ce2Loop state admitted orderInvariant rfl rfl rfl) :=
  ce2_hook_square u p e o ctx ce2Loop state admitted orderInvariant rfl rfl rfl

/-- `queueBatch_frame` on CE2's first member: `…/signal0/idle2` queuing the finish as its batch's group root (`grouped 0`)
leaves every key of the other member's own signals where it was. -/
theorem ce2_frame (state : State) (n : Nat) :
    (state.queueBatch (xKey u) (fun i => if i = 0 then some (fKey u) else none)).queuedSignals[(yKey u).signalUnit n]? =
      state.queuedSignals[(yKey u).signalUnit n]? := by
  refine queueBatch_frame state _ _ fun index same => ?_
  simp only [Laws.State.batchKey, UnitKey.signalUnit, xKey, yKey, fKey] at same
  split at same
  · simp only [Option.getD_some, Laws.State.UnitKey.push_inj] at same
    obtain ⟨same, _⟩ := same
    have := congrArg (·.path.length) same
    simp at this; omega
  · simp only [Option.getD_none, Laws.State.UnitKey.push_inj, UnitStep.signal.injEq] at same
    obtain ⟨⟨⟨_, different⟩, _⟩, _⟩ := same
    exact absurd different (by decide)

end CE2

end K5bGroup.MultiInstanceGroup
