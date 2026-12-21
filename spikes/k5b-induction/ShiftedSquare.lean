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
import all Kernel.State.Removal
import all Kernel.State.Tree
import all Kernel.State.Range
import all Kernel.Feature.MultiInstance.Opening
import all Kernel.Laws.Admission.Profile

/-! Scratch (K5b gate 2, C9(b)): the shifted square of m12-two's one-sided pair at the real hook.

m12-two (`review-c/group/models/m12-two`) runs two parallel Multi-Instance Sub-Processes `A` and `B`. Its one-sided pair:
`x`, the idle check of `A`'s last member, and `y`, the idle check of a member of `B` that is not its last, are offered
together; `x` queues `A`'s finish as a group root, and signals go first, so `y` is not offered after `x`: `x;y` is no
run. The induction's `SquareAt.ofShifted` asks for `x;r;y ≡ y;x;r`, `r` the finish. At the hook it splits in two:

* `x` and `y` commute as state transformers (`counts_commute`), though `x;y` is no run, and
* `r` commutes with `y` (premise `RootY`, the root's completion pipeline against `y`; open).

`counts_commute` reads each count's run where it then stands (`runOf?`) and proves every owner fact it needs but the
removal of an instance scope occurrence (`State.leaveScope`), whose commutation with the other count's writes it takes
as the named premises `LeaveFacts`: open, and priced in the report. The facts of the Multi-Instance run, the setter
(`setRun`), the finish signal and its key are the owners' (`MultiInstanceRun`, `Feature.MultiInstance`, `Step.Finish`).
The count lemmas `countInstance_parallel` and the finish-key lemmas are gate 1's (`spikes/k5b-group/MultiInstanceGroup`),
repeated here because a spike is not importable. -/

namespace K5bInd.Shifted

open Kernel

/-! ## Gate 1's count, repeated -/

theorem fill_allEnded (run : MultiInstanceRun) (i : Nat) (a : Option Value) :
    (run.fill i a).allEnded = (run.completed + 1 + run.terminated == (run.fill i a).iterations.size) := by
  simp [MultiInstanceRun.allEnded, MultiInstanceRun.fill, MultiInstanceRun.endSlot]

theorem fill_size (run : MultiInstanceRun) {i : Nat} (present : i ∈ run.iterations) (a : Option Value) :
    (run.fill i a).iterations.size = run.iterations.size := by
  simp only [MultiInstanceRun.fill, MultiInstanceRun.endSlot]
  rw [Std.ExtTreeMap.size_insert, if_pos (Std.ExtTreeMap.mem_iff_contains.mp present)]

def finishSignal (ctx : Ctx) (loop : MultiInstance) (run : MultiInstanceRun) : Signal :=
  let writes := if run.instances.all Feature.MultiInstance.slotFilled then
    Feature.MultiInstance.written ctx loop run.strings (run.instances.filterMap Feature.MultiInstance.output?) else []
  .complete run.occurrence .outgoing (.values writes) .outward

theorem finish_eq (ctx : Ctx) (loop : MultiInstance) (run : MultiInstanceRun) (state : State) :
    Feature.MultiInstance.finish ctx loop run state = { state with batchSignals := state.batchSignals ++ [finishSignal ctx loop run] } := by
  unfold Feature.MultiInstance.finish finishSignal
  rw [Laws.State.signal_eq]

def countRun (run : MultiInstanceRun) (i : Nat) : MultiInstanceRun := { run.fill i none with results := [] }

theorem countRun_allEnded (run : MultiInstanceRun) (i : Nat) : (countRun run i).allEnded = (run.fill i none).allEnded := by
  simp [countRun, MultiInstanceRun.allEnded]

theorem countRun_occurrence (run : MultiInstanceRun) (i : Nat) : (countRun run i).occurrence = run.occurrence := by
  simp [countRun, MultiInstanceRun.fill, MultiInstanceRun.endSlot]

theorem setRun_idem (state : State) (run : MultiInstanceRun) :
    Feature.MultiInstance.setRun (Feature.MultiInstance.setRun state run) run = Feature.MultiInstance.setRun state run := by
  simp only [Feature.MultiInstance.setRun]
  congr 2
  · apply Std.ExtTreeMap.ext_getElem?; intro k; simp only [Std.ExtTreeMap.getElem?_insert]; split <;> rfl
  · apply Std.ExtTreeMap.ext_getElem?; intro k; simp only [Std.ExtTreeMap.getElem?_insert]; split <;> rfl

theorem recordWrites_nil (state : State) : state.recordWrites [] = state := by
  simp only [State.recordWrites, List.append_nil]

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

theorem counters_of_admit {program : Program} (admitted : AdmissionRegistry.admit program = none)
    (invariant : program.options.branchSchedule = .orderInvariant) : program.options.multiInstanceCounters = .none := by
  rw [Laws.AdmissionRegistry.standards_of_admit admitted invariant]; rfl

/-! ## The two counts of the one-sided pair -/

/-- The loop and run premises gate 1's count needs, for one body. -/
structure Counted (ctx : Ctx) (loop : MultiInstance) (run : MultiInstanceRun) (i : Nat) : Prop where
  noCond : loop.completionCondition = none
  parallel : loop.mode = .parallel
  noOut : loop.outputDataItem = none
  present : i ∈ run.iterations
  begunAll : run.begun = run.iterations.size

/-- A state with `g` appended to the running batch's signals (`State.signal`). -/
def withFinish (t : State) (g : Signal) : State := { t with batchSignals := t.batchSignals ++ [g] }

/-- What the last member's count leaves: its instance left, its run stored, the finish queued. -/
def lastResult (ctx : Ctx) (loop : MultiInstance) (run : MultiInstanceRun) (i : Nat) (scope : ScopeOccurrenceId)
    (t : State) : State :=
  withFinish (Feature.MultiInstance.setRun (t.leaveScope ctx.positionLe scope) (countRun run i))
    (finishSignal ctx loop (countRun run i))

/-- **`x`: the last member's count** leaves its instance, stores its run and queues the finish, at any state. -/
theorem count_last {ctx : Ctx} {loop : MultiInstance} {run : MultiInstanceRun} {i : Nat} (scope : ScopeOccurrenceId)
    (t : State) (admitted : AdmissionRegistry.admit ctx.program = none)
    (invariant : ctx.program.options.branchSchedule = .orderInvariant) (c : Counted ctx loop run i)
    (last : run.completed + run.terminated + 1 = run.iterations.size) :
    Feature.MultiInstance.countInstance ctx loop run i scope [] t = .ok (lastResult ctx loop run i scope t) := by
  rw [countInstance_parallel ctx loop run i scope t (counters_of_admit admitted invariant) c.noCond c.parallel c.noOut
    c.present c.begunAll invariant]
  have done : (countRun run i).allEnded = true := by
    rw [countRun_allEnded, fill_allEnded, fill_size run c.present]
    simp only [MultiInstanceRun.fill, MultiInstanceRun.endSlot, beq_iff_eq]; omega
  simp only [done, if_true, finish_eq]; rfl

/-- **`y`: a member's count that is not the last** leaves its instance and stores its run, at any state. -/
theorem count_member {ctx : Ctx} {loop : MultiInstance} {run : MultiInstanceRun} {i : Nat} (scope : ScopeOccurrenceId)
    (t : State) (admitted : AdmissionRegistry.admit ctx.program = none)
    (invariant : ctx.program.options.branchSchedule = .orderInvariant) (c : Counted ctx loop run i)
    (notLast : run.completed + run.terminated + 2 ≤ run.iterations.size) :
    Feature.MultiInstance.countInstance ctx loop run i scope [] t =
      .ok (Feature.MultiInstance.setRun (t.leaveScope ctx.positionLe scope) (countRun run i)) := by
  rw [countInstance_parallel ctx loop run i scope t (counters_of_admit admitted invariant) c.noCond c.parallel c.noOut
    c.present c.begunAll invariant]
  have open_ : (countRun run i).allEnded = false := by
    rw [countRun_allEnded, fill_allEnded, fill_size run c.present]
    simp only [MultiInstanceRun.fill, MultiInstanceRun.endSlot, beq_eq_false_iff_ne, ne_eq]; omega
  simp only [open_, Bool.false_eq_true, if_false]

/-- **`y` queues nothing**: its count leaves the signal queue and the running batch's signals as they were, so after
`y` no signal is queued that was not, and `x` is offered again (`SquareAt.ofShifted`'s `y;x`). -/
theorem member_quiet (le : Issue → Issue → Bool) (t : State) (scope : ScopeOccurrenceId) (run : MultiInstanceRun) :
    (Feature.MultiInstance.setRun (t.leaveScope le scope) run).queuedSignals = t.queuedSignals ∧
      (Feature.MultiInstance.setRun (t.leaveScope le scope) run).batchSignals = t.batchSignals :=
  ⟨rfl, rfl⟩

/-! ## Two bodies' run entries -/

theorem setRun_comm (t : State) {r₁ r₂ : MultiInstanceRun} (apart : r₁.occurrence ≠ r₂.occurrence) :
    Feature.MultiInstance.setRun (Feature.MultiInstance.setRun t r₁) r₂ =
      Feature.MultiInstance.setRun (Feature.MultiInstance.setRun t r₂) r₁ := by
  have ne : ∀ k, compare r₂.occurrence k = .eq → compare r₁.occurrence k = .eq → False := fun k h₂ h₁ =>
    apart ((Std.LawfulEqCmp.compare_eq_iff_eq.mp h₁).trans (Std.LawfulEqCmp.compare_eq_iff_eq.mp h₂).symm)
  simp only [Feature.MultiInstance.setRun]
  congr 2
  · apply Std.ExtTreeMap.ext_getElem?; intro k; simp only [Std.ExtTreeMap.getElem?_insert]
    split <;> split <;> first | rfl | exact absurd ‹_› (fun h => ne k ‹_› h) | (exfalso; exact ne k ‹_› ‹_›)
  · apply Std.ExtTreeMap.ext_getElem?; intro k; simp only [Std.ExtTreeMap.getElem?_insert]
    split <;> split <;> first | rfl | (exfalso; exact ne k ‹_› ‹_›)

theorem runOf_setRun_ne (t : State) (run : MultiInstanceRun) {o : OccurrenceId} (apart : run.occurrence ≠ o) :
    Feature.MultiInstance.runOf? (Feature.MultiInstance.setRun t run) o = Feature.MultiInstance.runOf? t o := by
  have : compare run.occurrence o ≠ .eq := fun h => apart (Std.LawfulEqCmp.compare_eq_iff_eq.mp h)
  simp [Feature.MultiInstance.runOf?, Feature.MultiInstance.setRun, Std.ExtTreeMap.getElem?_insert, this]

theorem runOf_withFinish (t : State) (g : Signal) (o : OccurrenceId) :
    Feature.MultiInstance.runOf? (withFinish t g) o = Feature.MultiInstance.runOf? t o := rfl

theorem setRun_withFinish (t : State) (g : Signal) (run : MultiInstanceRun) :
    Feature.MultiInstance.setRun (withFinish t g) run = withFinish (Feature.MultiInstance.setRun t run) g := rfl

/-- `leaveScope` neither reads nor writes the running batch's signals: the removal law `counts_commute` takes as its
premise `LeaveBatch` (open; not definitional here, since the removal's sort, `List.mergeSort`, is not exposed). -/
def LeaveBatch (le : Issue → Issue → Bool) : Prop :=
  ∀ (t : State) (g : Signal) (scope : ScopeOccurrenceId), (withFinish t g).leaveScope le scope = withFinish (t.leaveScope le scope) g

/-! ## The square of the two counts -/

/-- A state without what a unit's micro-step keeps to itself: its draft, which the micro-step's conclusion records under
the unit's key and empties (`Step.Commit`), and its reach reports, which the closure takes after each unit. Two removals
back to back append their removed frames (`Draft.frames`) in their order, so the two orders differ there; within units,
each removal's frames go to its own unit's transition record. -/
def unitLocal (t : State) : State := { t with draft := {}, reporting := [] }

theorem unitLocal_setRun (t : State) (run : MultiInstanceRun) :
    unitLocal (Feature.MultiInstance.setRun t run) = Feature.MultiInstance.setRun (unitLocal t) run := rfl

theorem unitLocal_withFinish (t : State) (g : Signal) : unitLocal (withFinish t g) = withFinish (unitLocal t) g := rfl

/-- **The removal facts `counts_commute` takes as premises** (open): two instance scope occurrences of two bodies left in
either order leave one state, leaving one commutes with the other body's run store, and leaving one keeps the other
body's run entry. Each is a fact of `State.leaveScope` (owner: `Kernel.State.Removal`) at the two states of the pair. -/
structure LeaveFacts (le : Issue → Issue → Bool) (s : State) (si sj : ScopeOccurrenceId) (RA RB : MultiInstanceRun)
    (oA oB : OccurrenceId) : Prop where
  comm : unitLocal ((s.leaveScope le si).leaveScope le sj) = unitLocal ((s.leaveScope le sj).leaveScope le si)
  storeA : (Feature.MultiInstance.setRun (s.leaveScope le si) RA).leaveScope le sj =
    Feature.MultiInstance.setRun ((s.leaveScope le si).leaveScope le sj) RA
  storeB : (Feature.MultiInstance.setRun (s.leaveScope le sj) RB).leaveScope le si =
    Feature.MultiInstance.setRun ((s.leaveScope le sj).leaveScope le si) RB
  keepA : Feature.MultiInstance.runOf? (s.leaveScope le sj) oA = Feature.MultiInstance.runOf? s oA
  keepB : Feature.MultiInstance.runOf? (s.leaveScope le si) oB = Feature.MultiInstance.runOf? s oB

/-- The one-sided pair's two counts, each reading its body's run where the state then holds it (`instanceCompleted`'s
`runOf?`). -/
structure Pair (ctx : Ctx) (s : State) where
  loopA : MultiInstance
  loopB : MultiInstance
  runA : MultiInstanceRun
  runB : MultiInstanceRun
  i : Nat
  j : Nat
  si : ScopeOccurrenceId
  sj : ScopeOccurrenceId
  heldA : Feature.MultiInstance.runOf? s runA.occurrence = some runA
  heldB : Feature.MultiInstance.runOf? s runB.occurrence = some runB
  apart : runA.occurrence ≠ runB.occurrence
  countedA : Counted ctx loopA runA i
  countedB : Counted ctx loopB runB j
  last : runA.completed + runA.terminated + 1 = runA.iterations.size
  notLast : runB.completed + runB.terminated + 2 ≤ runB.iterations.size

/-- One count as `instanceCompleted` runs it: read the body's run, count the member. -/
def countAt (ctx : Ctx) (loop : MultiInstance) (o : OccurrenceId) (i : Nat) (scope : ScopeOccurrenceId) (t : State) :
    Except Failure State :=
  match Feature.MultiInstance.runOf? t o with
  | some run => Feature.MultiInstance.countInstance ctx loop run i scope [] t
  | none => .error (.semanticFailure .invariant "instance-without-multi-instance")

/-- **`x` and `y` commute at the hook** (`x;y` being no run, as transformers): the last member of `A` and a member of
`B` counted in either order, each reading its run where it then stands, leave one state up to what each unit keeps to
itself (`unitLocal`), with `A`'s finish queued; and `y` queues nothing, before or after `x`. Every fact is proved but the
removal's (`LeaveFacts`, `LeaveBatch`). -/
theorem counts_commute {ctx : Ctx} {s : State} (p : Pair ctx s) (admitted : AdmissionRegistry.admit ctx.program = none)
    (invariant : ctx.program.options.branchSchedule = .orderInvariant)
    (leave : LeaveFacts ctx.positionLe s p.si p.sj (countRun p.runA p.i) (countRun p.runB p.j) p.runA.occurrence
      p.runB.occurrence) (leaveBatch : LeaveBatch ctx.positionLe) :
    ∃ e e', ((countAt ctx p.loopA p.runA.occurrence p.i p.si s).bind (countAt ctx p.loopB p.runB.occurrence p.j p.sj) = .ok e ∧
      (countAt ctx p.loopB p.runB.occurrence p.j p.sj s).bind (countAt ctx p.loopA p.runA.occurrence p.i p.si) = .ok e') ∧
      unitLocal e = unitLocal e' ∧ e'.batchSignals = s.batchSignals ++ [finishSignal ctx p.loopA (countRun p.runA p.i)] := by
  let le := ctx.positionLe
  let RA := countRun p.runA p.i
  let RB := countRun p.runB p.j
  have occA : RA.occurrence = p.runA.occurrence := countRun_occurrence _ _
  have occB : RB.occurrence = p.runB.occurrence := countRun_occurrence _ _
  have apartR : RA.occurrence ≠ RB.occurrence := by rw [occA, occB]; exact p.apart
  -- x first, then y, which reads `B`'s run after `x`.
  have xFirst : countAt ctx p.loopA p.runA.occurrence p.i p.si s = .ok (lastResult ctx p.loopA p.runA p.i p.si s) := by
    unfold countAt; rw [p.heldA]; exact count_last p.si s admitted invariant p.countedA p.last
  have readB : Feature.MultiInstance.runOf? (lastResult ctx p.loopA p.runA p.i p.si s) p.runB.occurrence = some p.runB := by
    unfold lastResult
    rw [runOf_withFinish, runOf_setRun_ne _ _ (by rw [occA]; exact p.apart), leave.keepB, p.heldB]
  have xy : countAt ctx p.loopB p.runB.occurrence p.j p.sj (lastResult ctx p.loopA p.runA p.i p.si s) =
      .ok (Feature.MultiInstance.setRun ((lastResult ctx p.loopA p.runA p.i p.si s).leaveScope le p.sj) RB) := by
    unfold countAt; rw [readB]; exact count_member p.sj _ admitted invariant p.countedB p.notLast
  -- y first, then x, which reads `A`'s run after `y`.
  have yFirst : countAt ctx p.loopB p.runB.occurrence p.j p.sj s =
      .ok (Feature.MultiInstance.setRun (s.leaveScope le p.sj) RB) := by
    unfold countAt; rw [p.heldB]; exact count_member p.sj s admitted invariant p.countedB p.notLast
  have readA : Feature.MultiInstance.runOf? (Feature.MultiInstance.setRun (s.leaveScope le p.sj) RB) p.runA.occurrence =
      some p.runA := by
    rw [runOf_setRun_ne _ _ (by rw [occB]; exact p.apart.symm), leave.keepA, p.heldA]
  have yx : countAt ctx p.loopA p.runA.occurrence p.i p.si (Feature.MultiInstance.setRun (s.leaveScope le p.sj) RB) =
      .ok (lastResult ctx p.loopA p.runA p.i p.si (Feature.MultiInstance.setRun (s.leaveScope le p.sj) RB)) := by
    unfold countAt; rw [readA]; exact count_last p.si _ admitted invariant p.countedA p.last
  -- Both orders' states, up to what each unit keeps to itself.
  have same : unitLocal (Feature.MultiInstance.setRun ((lastResult ctx p.loopA p.runA p.i p.si s).leaveScope le p.sj) RB) =
      unitLocal (lastResult ctx p.loopA p.runA p.i p.si (Feature.MultiInstance.setRun (s.leaveScope le p.sj) RB)) := by
    unfold lastResult
    rw [leaveBatch, setRun_withFinish, unitLocal_withFinish, unitLocal_withFinish]
    refine congrArg (withFinish · _) ?_
    rw [leave.storeA, leave.storeB, setRun_comm _ apartR, unitLocal_setRun, unitLocal_setRun, unitLocal_setRun,
      unitLocal_setRun, leave.comm]
  refine ⟨_, lastResult ctx p.loopA p.runA p.i p.si (Feature.MultiInstance.setRun (s.leaveScope le p.sj) RB), ⟨?_, ?_⟩, same, ?_⟩
  · rw [xFirst]; exact xy
  · rw [yFirst]; exact yx
  · show (Feature.MultiInstance.setRun _ _).batchSignals ++ [_] = _
    exact congrArg (· ++ [_]) ((member_quiet ctx.positionLe _ p.si _).2.trans (member_quiet ctx.positionLe s p.sj _).2)

/-! ## The finish's key: the same before or after `y`

The finish `x` queues is keyed under `A`'s finish root at its least free ordinal (`Step.finishKey?`); in `y;x;r` it is
keyed with `y`'s transition recorded, in `x;r;y` without. An idle check's key is no finish root, so the ordinal is the
same. Gate 1's lemmas, repeated, and their one-insertion form. -/

def Taken (state : State) (key : Nat → Option UnitKey) (p : Nat) : Bool :=
  (key p).any fun k => state.queuedSignals.contains k || state.transitions.contains k

private theorem least_zero (taken : Nat → Bool) (ordinal : Nat) : Kernel.Step.freeOrdinal.least taken 0 ordinal = ordinal := rfl

private theorem least_succ (taken : Nat → Bool) (fuel ordinal : Nat) :
    Kernel.Step.freeOrdinal.least taken (fuel + 1) ordinal =
      if taken ordinal then Kernel.Step.freeOrdinal.least taken fuel (ordinal + 1) else ordinal := rfl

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

/-- **`y`'s transition leaves `A`'s finish key where it was**: an idle check's transition recorded or not, the finish
root's least free ordinal is the same. -/
theorem finishOrdinal_idle (s : State) (scope : ScopeOccurrenceId) (element : ElementId) {y : UnitKey} {sy : ScopeOccurrenceId}
    (keyY : UnitKey.idleUnit? sy = some y) (vy : Transition) :
    Step.finishOrdinal { s with transitions := s.transitions.insert y vy } scope element = Step.finishOrdinal s scope element := by
  unfold Step.finishOrdinal
  refine freeOrdinal_congr (fun i j k one two => Laws.State.finishUnit_ordinal one two) fun p => ?_
  simp only [Taken]
  cases found : UnitKey.finishUnit? scope element p with
  | none => rfl
  | some k =>
    have ny := idle_ne_finish found keyY
    simp only [Option.any_some, Std.ExtTreeMap.contains_insert]
    have hy : compare y k ≠ .eq := fun h => ny (Std.LawfulEqCmp.compare_eq_iff_eq.mp h).symm
    have hy' : (compare y k == Ordering.eq) = false := Bool.eq_false_iff.mpr fun h => hy (beq_iff_eq.mp h)
    rw [hy']; simp

/-! ## C9(b): the premises on m12-two's pair

m12-two (`review-c/group/pairs-m12-two.log`): bodies `A` and `B` (elements `A`, `B`) entered by units `input/token0/token0`
and `input/token0/token1`, each over `items = [0, 1]`; the one-sided pair is `A`'s second idle check after its first
instance completed, against one of `B`'s two active instances. The run shapes below are those, with the parent scope
occurrence `p`, issues and instance scope occurrences any; every run and loop premise of `Pair` is discharged on them
(`m12_pair`), and the idle key of `y` is the run's (`m12_idle`). What stays a premise is the state's holding the two runs
(`heldA`, `heldB`, read off the run) and `LeaveFacts`. -/

section M12
variable (p : ScopeOccurrenceId) (iA iB : Issue) (sA0 sA1 sB0 sB1 : ScopeOccurrenceId)

/-- m12-two's loop (`A` and `B` alike): parallel over `items`, item variable `item`, no condition, no output. -/
def m12Loop : MultiInstance := { mode := .parallel, count := .collection (.variable "items"), inputDataItem := some "item" }

def bodyA : OccurrenceId := { scope := p, element := ⟨"A"⟩, ordinal := iA }
def bodyB : OccurrenceId := { scope := p, element := ⟨"B"⟩, ordinal := iB }

/-- `A` after its first instance completed: instance `1` active in `sA1`. -/
def m12RunA : MultiInstanceRun where
  scope := p.child ⟨"A"⟩ iA
  element := ⟨"A"⟩
  occurrence := bodyA p iA
  members := #[]
  strings := false
  iterations := ((∅ : TreeMap Nat Iteration compare).insert 0 (.completed none)).insert 1 (.active sA1)
  begun := 2
  completed := 1
  active := (∅ : ActiveIndex).insert sA1 ((∅ : TreeMap Nat Unit compare).insert 1 ())

/-- `B` with both instances active, in `sB0` and `sB1`. -/
def m12RunB : MultiInstanceRun where
  scope := p.child ⟨"B"⟩ iB
  element := ⟨"B"⟩
  occurrence := bodyB p iB
  members := #[]
  strings := false
  iterations := ((∅ : TreeMap Nat Iteration compare).insert 0 (.active sB0)).insert 1 (.active sB1)
  begun := 2
  active := ((∅ : ActiveIndex).insert sB0 ((∅ : TreeMap Nat Unit compare).insert 0 ())).insert
    sB1 ((∅ : TreeMap Nat Unit compare).insert 1 ())

theorem m12_sizeA : (m12RunA p iA sA1).iterations.size = 2 := by
  simp only [m12RunA]; rw [Std.ExtTreeMap.size_insert, Std.ExtTreeMap.size_insert]; simp
theorem m12_sizeB : (m12RunB p iB sB0 sB1).iterations.size = 2 := by
  simp only [m12RunB]; rw [Std.ExtTreeMap.size_insert, Std.ExtTreeMap.size_insert]; simp

theorem m12_apart : (m12RunA p iA sA1).occurrence ≠ (m12RunB p iB sB0 sB1).occurrence := by
  simp [m12RunA, m12RunB, bodyA, bodyB]

/-- **`Pair` on m12-two's runs**: every premise but the state's holding them. -/
def m12_pair (ctx : Ctx) (s : State) (j : Nat) (sj : ScopeOccurrenceId) (member : j = 0 ∨ j = 1)
    (heldA : Feature.MultiInstance.runOf? s (m12RunA p iA sA1).occurrence = some (m12RunA p iA sA1))
    (heldB : Feature.MultiInstance.runOf? s (m12RunB p iB sB0 sB1).occurrence = some (m12RunB p iB sB0 sB1)) : Pair ctx s where
  loopA := m12Loop
  loopB := m12Loop
  runA := m12RunA p iA sA1
  runB := m12RunB p iB sB0 sB1
  i := 1
  j := j
  si := sA1
  sj := sj
  heldA := heldA
  heldB := heldB
  apart := m12_apart p iA iB sA1 sB0 sB1
  countedA := ⟨rfl, rfl, rfl, by simp [m12RunA], by rw [m12_sizeA]; rfl⟩
  countedB := ⟨rfl, rfl, rfl, by rcases member with rfl | rfl <;> simp [m12RunB], by rw [m12_sizeB]; rfl⟩
  last := by rw [m12_sizeA]; rfl
  notLast := by rw [m12_sizeB]; simp [m12RunB]

/-- The pair's keys as m12-two runs them: `y`, `input/token0/token1/signal<j>/idle2`, is an idle key, so
`finishOrdinal_idle` applies to it. -/
theorem m12_idle (u : UnitKey) (n : Nat) :
    UnitKey.idleUnit? (((p.child ⟨"B"⟩ iB)).child ⟨"B"⟩ (.fresh (u.push (.signal n)) 2)) =
      some ((u.push (.signal n)).push (.idle 2)) := rfl

/-- **The two counts commute on m12-two's pair**, the removal facts and the state's holding the runs being premises. -/
theorem m12_counts_commute (ctx : Ctx) (s : State) (j : Nat) (sj : ScopeOccurrenceId) (member : j = 0 ∨ j = 1)
    (heldA : Feature.MultiInstance.runOf? s (m12RunA p iA sA1).occurrence = some (m12RunA p iA sA1))
    (heldB : Feature.MultiInstance.runOf? s (m12RunB p iB sB0 sB1).occurrence = some (m12RunB p iB sB0 sB1))
    (admitted : AdmissionRegistry.admit ctx.program = none)
    (invariant : ctx.program.options.branchSchedule = .orderInvariant)
    (leave : LeaveFacts ctx.positionLe s sA1 sj (countRun (m12RunA p iA sA1) 1) (countRun (m12RunB p iB sB0 sB1) j)
      (m12RunA p iA sA1).occurrence (m12RunB p iB sB0 sB1).occurrence) (leaveBatch : LeaveBatch ctx.positionLe) :
    type_of% (counts_commute (m12_pair p iA iB sA1 sB0 sB1 ctx s j sj member heldA heldB) admitted invariant leave leaveBatch) :=
  counts_commute (m12_pair p iA iB sA1 sB0 sB1 ctx s j sj member heldA heldB) admitted invariant leave leaveBatch

end M12

end K5bInd.Shifted

#print axioms K5bInd.Shifted.counts_commute
#print axioms K5bInd.Shifted.finishOrdinal_idle
#print axioms K5bInd.Shifted.m12_counts_commute
#print axioms K5bInd.Shifted.member_quiet
