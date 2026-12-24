module

public import Raised
import all Kernel.State
import all Kernel.State.Summarized
import all Kernel.State.Slots
import all Kernel.Laws.Admission.Profile
import all Kernel.IL.Types.Options
import all Kernel.Hooks
import all Kernel.Laws.IL.Reads
import all Kernel.Laws.Flow.Walk
import all Kernel.Feature.Flow

/-! Scratch (K5b Q3, second half): an arrival at a join.

Under the order-invariant schedule an arrival at a join of several flows parks and does nothing else (DC16): it writes the entry under its
own key and its unit's report, and reads nothing of the arrivals beside it. So two arrivals at one join are two units with nothing in
common, and no clause on the pair is needed. A Gateway with one incoming flow passes its token on, a choice of flows as any other
(`K5bLeaves.Posts`). The firing of a join is no unit of a pair: a round's joins fire in one fixed order once nothing else is enabled
(`Step.readyJoins`), so what it reads of the arrivals is owed by no footprint. -/

@[expose] public section

namespace K5bParks

open Kernel Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge K5bOffered K5bWaking K5bQueues K5bLeaves K5bRaised
open Kernel.Laws.State hiding ordered HangsOn
open Kernel.Laws.Flow (WorkUnit Walked VisitRun Visit)
open Kernel.Laws.IL (SameAt)
open Kernel.Feature.Flow
open K5bAccuracy (Wired)

local instance : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s : State} {v : UnitKey}

/-- The unit's occurrence arrives: the unit runs, and nothing of its occurrence is parked. -/
structure Arriving (v : UnitKey) (occurrence : Occurrence) (s : State) : Prop where
  issuing : s.issuing = v
  unparked : s.slots.parkedMap[occurrence.id]? = none

/-- What parking the unit's own occurrence touches. -/
inductive ParkCells (occurrence : Occurrence) (v : UnitKey) : Cell → Prop where
  | running : ParkCells occurrence v .running
  | idled : ParkCells occurrence v (.idled v)
  | reported : ParkCells occurrence v (.parkedBy v)
  | parked : ParkCells occurrence v (.parked occurrence.id)

theorem ParkCells.owned {occurrence : Occurrence} (own : Of v occurrence.id.ordinal) {c : Cell} (touched : ParkCells occurrence v c) : Owns v c := by
  cases touched with
  | running => exact .running
  | idled => exact .idled
  | reported => exact .reported
  | parked => exact .parked own

theorem park_runs {occurrence : Occurrence} (flow : FlowId) (at_ : Arriving v occurrence s) :
    Runs (Arriving v occurrence) (lift fun u => .ok (u.park { occurrence := occurrence.id, flow })) ⟨ParkCells occurrence v, ParkCells occurrence v⟩ s := by
  refine ⟨LocalAt.step (fun c written _ => written) fun s' at' agree => ⟨rfl, fun c => ?_⟩, fun _ _ _ _ failed => by cases failed⟩
  have run := agree _ .running
  simp only [Cell.Agree, runningOf, Prod.mk.injEq] at run
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := run
  have report := agree _ .idled
  have parked := agree _ .reported
  simp only [Cell.Agree] at report parked
  have absent := at_.unparked
  have absent' := at'.unparked
  dsimp only
  rw [park_eq, park_eq, at_.issuing, at'.issuing]
  cases c
  case running => exact .inl ⟨.running, fun _ => by simp [Cell.Agree, runningOf, r2, r3, r4, r5, r6, r7, absent, absent']⟩
  case parked id =>
    by_cases same : occurrence.id = id
    · subst same; exact .inl ⟨.parked, fun _ => by simp [Cell.Agree]⟩
    · refine .inr ⟨?_, ?_⟩ <;> simp [Cell.Agree, Std.ExtTreeMap.getElem?_insert, same]
  case parkedBy unit =>
    by_cases same : v = unit
    · subst same
      refine .inl ⟨.reported, fun _ => ?_⟩
      simp only [Cell.Agree, absent, absent', parkedReport_def, Std.ExtTreeMap.getD_eq_getD_getElem?, parked]
      simp
    · refine .inr ⟨?_, ?_⟩ <;> simp [Cell.Agree, parkedReport_def, Std.ExtTreeMap.getElem?_insert, same]
  case idled unit =>
    by_cases same : v = unit
    · subst same; exact .inl ⟨.idled, fun _ => by simp only [Cell.Agree, absent, absent']; exact idleReport_congr _ report⟩
    · exact .inr ⟨idleReport_other _ _ same, idleReport_other _ _ same⟩
  all_goals exact .inr ⟨rfl, rfl⟩

/-- What an arrival at a join touches: the parked entry, and where the Gateway has one incoming flow what a choice reads. -/
def arrivalCells (occurrence : Occurrence) (v : UnitKey) (asked : NameSet) : Kernel.Proofs.Concurrency.Equal.Footprint :=
  ⟨fun c => ParkCells occurrence v c ∨ EvalAt occurrence.scope asked c, ParkCells occurrence v⟩

/-- An inclusive choice reads its candidates' conditions. -/
theorem choice_same (declared : Laws.Hooks.Declared ctx) {candidates outgoing : List FlowId} {default : Option FlowId} {noFlow : String} {context : EvalContext} {variables : List (String × Value)}
    (same : SameAt (conditionsOf ctx.program candidates) context.variables variables) :
    inclusiveChoice ctx { context with variables } candidates default outgoing noFlow = inclusiveChoice ctx context candidates default outgoing noFlow := by
  unfold inclusiveChoice
  rw [holding_same fun flow inside => condition_same declared same inside]

section Join

variable {occurrence : Occurrence} {incoming : List FlowId} {ready : State → Bool} {flows : State → Except Failure (List FlowId)} {asked : NameSet}

/-- **An arrival at a join**, in success and in failure: it parks, or passes on where the Gateway has one incoming flow. -/
theorem join_runs (parks : parksOnly ctx = true) (seen : incoming.length ≤ 1 → ∀ s s' : State, (∀ c, EvalAt occurrence.scope asked c → c.Agree s s') → flows s' = flows s)
    (at_ : Arriving v occurrence s) : Runs (Arriving v occurrence) (lift fun u => join ctx occurrence incoming u ready flows) (arrivalCells occurrence v asked) s := by
  have fails : ∀ failure : Failure, (∀ u, Arriving v occurrence u → join ctx occurrence incoming u ready flows = .error failure) →
      Runs (Arriving v occurrence) (lift fun u => join ctx occurrence incoming u ready flows) (arrivalCells occurrence v asked) s := fun failure always =>
    ⟨fun _ _ _ _ _ ran => (by unfold lift at ran; dsimp only at ran; rw [always _ at_] at ran; cases ran),
      fun _ at' _ _ _ => ⟨failure, by unfold lift; dsimp only; rw [always _ at']; rfl⟩⟩
  cases came : occurrence.incoming with
  | none => exact fails _ fun u _ => by unfold join; simp only [came]; rfl
  | some flow =>
    by_cases one : incoming.length ≤ 1
    · have posts : Posts (fun u => join ctx occurrence incoming u ready flows) (EvalAt occurrence.scope asked) fun u =>
          (flows u).map fun chosen => (·.signal (.complete occurrence.id (.flows chosen) (.values []) .outward)) := by
        refine ⟨fun u => ?_, fun u u' agree => by rw [seen one u u' agree], fun u g picked => ?_⟩
        · unfold join
          simp only [came, one, ite_true]
          cases flows u <;> rfl
        · cases chosen : flows u with
          | error => rw [chosen] at picked; cases picked
          | ok => rw [chosen] at picked; cases picked; exact batched_signal _
      exact (posts.runs_at _ s).widen (fun c read => read.elim (fun same => Or.inl (by cases (show c = .running from same); exact .running)) Or.inr)
        (fun c written => by cases (show c = .running from written); exact .running) fun c written _ => Or.inl written
    · by_cases targeted : ctx.program.target? flow = some occurrence.id.element
      · refine (runs_congr (park_runs flow at_) at_ fun u (at' : Arriving v occurrence u) => ?_).widen (fun _ => Or.inl) (fun _ written => written) fun _ written _ => Or.inl written
        unfold lift join
        have fresh : u.slots.parkedMap.contains occurrence.id = false := by
          rw [Std.ExtTreeMap.contains_eq_isSome_getElem?, at'.unparked]; rfl
        simp [came, one, targeted, fresh, parks]
      · refine fails (.semanticFailure .invariant "join-arrival-off-target") fun u at' => ?_
        have fresh : u.slots.parkedMap.contains occurrence.id = false := by
          rw [Std.ExtTreeMap.contains_eq_isSome_getElem?, at'.unparked]; rfl
        unfold join
        simp only [came, one, ite_false, fresh, Bool.not_false, Bool.true_and, bne_iff_ne, ne_eq, targeted, not_false_eq_true, ite_true]

end Join

/-! ## The registered hook -/

/-- The names an arrival at a Gateway of joins reads: an inclusive choice's, where it passes the one flow on. -/
def askedAt (program : Program) (payload : GatewayPayload) : NameSet :=
  if payload.incoming.length ≤ 1 then match payload.kind with
    | .inclusive candidates _ => conditionsOf program candidates
    | _ => {}
  else {}

/-- A Gateway that joins. -/
def Joins (payload : GatewayPayload) : Prop := payload.kind = .parallel ∨ ∃ candidates default, payload.kind = .inclusive candidates default

theorem arriveGateway_runs (wired : Wired ctx) (header : Header) {payload : GatewayPayload} {occurrence : Occurrence} (joins : Joins payload) (at_ : Arriving v occurrence s) :
    Runs (Arriving v occurrence) (lift (Registry.hooks.arriveGateway ctx header payload occurrence)) (arrivalCells occurrence v (askedAt ctx.program payload)) s := by
  have parks : parksOnly ctx = true := by
    unfold parksOnly
    rw [wired.stage.invariant]
  rw [Laws.Registry.hooks_arriveGateway]
  unfold arriveGateway gatewayRun
  rcases joins with kind | ⟨candidates, default, kind⟩
  · rw [kind]
    dsimp only [Option.getD_some]
    exact join_runs (flows := fun _ => .ok payload.outgoing) parks (fun _ _ _ _ => rfl) at_
  · rw [kind]
    dsimp only [Option.getD_some]
    refine join_runs (flows := inclusiveFlows ctx candidates default payload.outgoing occurrence.scope) parks (fun one s s' agree => ?_) at_
    unfold askedAt at agree
    rw [ite_eq_left one, kind] at agree
    obtain ⟨variables, same, reads⟩ := evalContext_sameAt (program := ctx.program) agree
    unfold inclusiveFlows
    rw [same, choice_same wired.declared reads]

/-- **The second half of Q3 for an arrival at a join**: the unit's own cells, and what its choice reads where it passes one flow on. -/
theorem arriveGateway_held (wired : Wired ctx) (header : Header) {payload : GatewayPayload} {occurrence : Occurrence} (joins : Joins payload) (at_ : Arriving v occurrence s)
    (own : Of v occurrence.id.ordinal) (stands : occurrence.scope ∈ s.scopeMap) {names : ElementId → String → Prop} :
    Runs (Arriving v occurrence) (lift (Registry.hooks.arriveGateway ctx header payload occurrence)) (arrivalCells occurrence v (askedAt ctx.program payload)) s ∧
      Told names ctx.program v s (choosingEffect ⟨occurrence.scope, occurrence.element⟩ (askedAt ctx.program payload)) (arrivalCells occurrence v (askedAt ctx.program payload)) ∧
      ∀ bounded unit, (∀ name, Laws.IL.Holds (askedAt ctx.program payload) name → Asks ctx.program unit name) →
        Kernel.Proofs.Concurrency.Bridge.Sound ctx.program bounded (unit.account ctx.program) (choosingEffect ⟨occurrence.scope, occurrence.element⟩ (askedAt ctx.program payload)) := by
  refine ⟨arriveGateway_runs wired header joins at_, ⟨fun c written => .own (ParkCells.owned own written), fun c read => read.elim (fun touched => .own (ParkCells.owned own touched)) fun read => ?_⟩,
    fun _ _ => choosing_sound⟩
  exact (choosing_told (place := ⟨occurrence.scope, occurrence.element⟩) stands (askedAt ctx.program payload) v).reads c (.inr read)

/-- **Where several flows join, the arrival reads no name at all.** -/
theorem askedAt_several {program : Program} {payload : GatewayPayload} (several : ¬ payload.incoming.length ≤ 1) : askedAt program payload = {} := ite_eq_right several

end K5bParks

#print axioms K5bParks.arriveGateway_held
