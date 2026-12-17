module

public import Kernel.Proofs.Concurrency.EqualUnits
public import Kernel.Laws.AdmissionRegistry
public import Kernel.Laws.Step.Elements
public import Kernel.Laws.Work
public import Kernel.Proofs.Frame.Alongside
import all Init.Util
import all Init.Data.List.Sort.Basic
import all Init.Data.Ord.String
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Decode
import all Init.Data.ByteArray.Basic
import all Init.Data.List.Lex
import all Init.Data.List.Basic
import all Kernel.Admission.Data
import all Kernel.Admission.Flow
import all Kernel.Admission.Flow.Check
import all Kernel.Admission.Flow.Closure
import all Kernel.Admission.Flow.Concurrency
import all Kernel.Admission.Flow.Level
import all Kernel.Admission.Flow.Order
import all Kernel.Admission.MultiInstance
import all Kernel.Admission.Profile
import all Kernel.Admission.Propagation
import all Kernel.Admission.Scopes
import all Kernel.Admission.Subscriptions
import all Kernel.Admission.Subscriptions.Starts
import all Kernel.Admission.Work
import all Kernel.Admission.Work.Decision
import all Kernel.AdmissionRegistry
import all Kernel.Feature.Compensation
import all Kernel.Feature.Compensation.Kept
import all Kernel.Feature.Correlation
import all Kernel.Feature.Data
import all Kernel.Feature.Data.Juel
import all Kernel.Feature.Data.Juel.Coercion
import all Kernel.Feature.Decision
import all Kernel.Feature.Flow
import all Kernel.Feature.Flow.Reach
import all Kernel.Feature.MultiInstance
import all Kernel.Feature.MultiInstance.Opening
import all Kernel.Feature.Propagation
import all Kernel.Feature.Propagation.Candidates
import all Kernel.Feature.Propagation.Throws
import all Kernel.Feature.Scopes
import all Kernel.Feature.Starts
import all Kernel.Feature.Subscriptions
import all Kernel.Feature.Subscriptions.Conditions
import all Kernel.Feature.Subscriptions.Delivery
import all Kernel.Feature.Work
import all Kernel.Feature.Work.Call
import all Kernel.Feature.Work.Submission
import all Kernel.Hooks
import all Kernel.IL.Codec
import all Kernel.IL.Codec.Decision
import all Kernel.IL.Codec.Stimulus
import all Kernel.IL.Codec.Value
import all Kernel.IL.Footprint
import all Kernel.IL.Paths
import all Kernel.IL.Reads
import all Kernel.IL.Timer
import all Kernel.IL.Types
import all Kernel.IL.Types.Decision
import all Kernel.IL.Types.Expression
import all Kernel.IL.Types.Jobs
import all Kernel.IL.Types.Juel
import all Kernel.IL.Types.Lexical
import all Kernel.IL.Types.Message
import all Kernel.IL.Types.MultiInstance
import all Kernel.IL.Types.Options
import all Kernel.IL.Types.Recurrence
import all Kernel.IL.Types.Reference
import all Kernel.IL.Types.Work
import all Kernel.Registry
import all Kernel.State
import all Kernel.State.Busy
import all Kernel.State.CallDepth
import all Kernel.State.Called
import all Kernel.State.Criteria
import all Kernel.State.Crossing
import all Kernel.State.Failure
import all Kernel.State.Input
import all Kernel.State.Issue
import all Kernel.State.Items
import all Kernel.State.Journal
import all Kernel.State.Key
import all Kernel.State.KeyOrder
import all Kernel.State.Map
import all Kernel.State.Occurrence
import all Kernel.State.ParkedOrder
import all Kernel.State.Raise
import all Kernel.State.Range
import all Kernel.State.Reach
import all Kernel.State.Removal
import all Kernel.State.Rename
import all Kernel.State.Request
import all Kernel.State.Root
import all Kernel.State.Slots
import all Kernel.State.Summarized
import all Kernel.State.Token
import all Kernel.State.Touched
import all Kernel.State.Tree
import all Kernel.State.Variables
import all Kernel.State.Wait
import all Kernel.Step
import all Kernel.Step.Begin
import all Kernel.Step.Commit
import all Kernel.Step.Context
import all Kernel.Step.Finish
import all Kernel.Step.Idle
import all Kernel.Step.Inputs
import all Kernel.Step.Jobs
import all Kernel.Step.Offer
import all Kernel.Step.OfferQueue
import all Kernel.Step.Order
import all Kernel.Step.Release
import all Kernel.Step.Stale
import all Kernel.Laws.IL.Reads
import all Kernel.Laws.Flow.Walk
import all Kernel.Laws.Flow.Concurrent

/-! # Spike: the premises of a pair hold at a reached state of an admitted program

The witness is the pair's theorem applied, without a hypothesis, at a state a run of the closure relation reaches from the
opening a start input attempts. The kernel computes a state whose only scope occurrence is the root; below it a key's
fingerprint hashes a string, which is opaque. -/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Equal.Witness

open Kernel Kernel.Step Kernel.Laws.State Kernel.Laws.Step
open Kernel.Laws.Flow (Forks Leaving Forking SplitClosing PathPair Walked Targets)

theorem apart_of_admit {program : Program} (admitted : AdmissionRegistry.admit program = none)
    (scheduled : program.options.branchSchedule = .orderInvariant) : Laws.Flow.Apart program :=
  Laws.AdmissionRegistry.apart_of_admit admitted
    (Laws.AdmissionRegistry.grounded_of_admit admitted (fun _ _ _ _ typed => Laws.Step.scope?_header typed)
      Laws.Step.activity?_some Laws.Work.work_call) scheduled

/-! ## Reading a computed result -/

def got {ε α : Type} : (r : Except ε α) → r.toOption.isSome = true → α
  | .ok a, _ => a
  | .error _, h => nomatch h

theorem got_ok {ε α : Type} : (r : Except ε α) → (h : r.toOption.isSome = true) → r = .ok (got r h)
  | .ok _, _ => rfl
  | .error _, h => nomatch h

theorem ok_of {ε α : Type} {r : Except ε α} {a : α} (h : r.toOption = some a) : r = .ok a := by
  cases r with
  | ok _ => cases h; rfl
  | error _ => cases h

def fired? {ε α : Type} (r : Option (Except ε α)) : Bool := (r.bind (·.toOption)).isSome

def hit {ε α : Type} : (r : Option (Except ε α)) → fired? r = true → α
  | some (.ok a), _ => a
  | some (.error _), h => nomatch h
  | none, h => nomatch h

theorem hit_ok {ε α : Type} : (r : Option (Except ε α)) → (h : fired? r = true) → r = some (.ok (hit r h))
  | some (.ok _), _ => rfl
  | some (.error _), h => nomatch h
  | none, h => nomatch h

/-- The parts of a state at rest, tested. -/
def idleParts (s : State) : Bool :=
  decide (s.issuing = .ofRoot .seed) && s.issueNext == 0 && s.batchTokens.isEmpty && s.batchSignals.isEmpty && s.batchIntents.isEmpty &&
    s.writes.isEmpty && s.draft.started.isEmpty && s.draft.ended.isEmpty && s.draft.cancelled.isEmpty && s.draft.ready.isEmpty &&
    s.draft.activated.isEmpty && s.draft.instances.isEmpty && s.draft.offered == 0

theorem running_of {s : State} (h : idleParts s = true) : runningOf s = (.ofRoot .seed, 0, [], [], [], [], {}) := by
  simp only [idleParts, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩, i⟩, j⟩, k⟩, l⟩, m⟩, n⟩ := h
  simp only [runningOf, a, b, c, d, e, f]
  rcases draft : s.draft with ⟨x1, x2, x3, x4, x5, x6, x7⟩
  rw [draft] at g i j k l m n
  simp only at g i j k l m n
  subst g i j k l m n
  rfl

section Maps
variable {κ β : Type} [Ord κ] [Std.TransOrd κ] [Std.LawfulEqOrd κ]

theorem found_all {m : TreeMap κ β compare} {p : β → Bool} (h : m.toList.all (p ·.2) = true) {k : κ} {v : β} (found : m[k]? = some v) : p v = true :=
  List.all_eq_true.mp h (k, v) (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr found)

end Maps

def compacted (s : State) : Bool :=
  s.busyCount.toList.all (·.2 != 0) && s.calledIn.toList.all (·.2 != 0) && s.offerRounds.toList.all (·.2 != 0) &&
    s.tokensIn.toList.all (!·.2.isEmpty) && s.reachIn.toList.all (!·.2.isEmpty) && s.slots.compensation.holders.isEmpty && s.slots.compensation.resumes.isEmpty &&
    s.slots.compensation.triggers.isEmpty && s.slots.compensation.retainedIn.isEmpty

theorem compact_of {s : State} (h : compacted s = true) : Compact s := by
  simp only [compacted, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩, i⟩, j⟩ := h
  have none_ : ∀ {κ ν : Type} [Ord κ] [Std.TransOrd κ] {m : TreeMap κ ν compare}, m.isEmpty = true → ∀ k : κ, m[k]? = none := fun empty k => by
    rw [Std.ExtTreeMap.isEmpty_iff.mp empty]; simp
  refine ⟨fun k found => ?_, fun k found => ?_, fun k found => ?_, fun k inner found none_ => ?_, fun k inner found none_ => ?_,
    fun k _ found => (by rw [none_ f k] at found; cases found), fun k _ found => (by rw [none_ g k] at found; cases found), fun k found => (by rw [none_ i k] at found; cases found),
    fun k _ found => (by rw [none_ j k] at found; cases found)⟩
  · simpa using found_all (p := (· != 0)) a found
  · simpa using found_all (p := (· != 0)) b found
  · simpa using found_all (p := (· != 0)) c found
  · subst none_; simpa using found_all (p := (!·.isEmpty)) d found
  · subst none_; simpa using found_all (p := (!·.isEmpty)) e found

theorem bound_of {s : State} (h : s.scopeMap.toList.all (fun x => s.variables.contains x.1) = true) : VarsBound s := fun scope stands => by
  obtain ⟨entry, found⟩ := Option.isSome_iff_exists.mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp stands)
  simpa using List.all_eq_true.mp h (scope, entry) (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr found)

/-- A state a run reaches is settled, once its indexes hold no empty entry and its scope occurrences their maps. -/
theorem settled_of {program : Program} {s : State} (formed : WellFormed program s ∧ Between s) (quiet : s.reporting.isEmpty = true)
    (idle : idleParts s = true) (compact : compacted s = true)
    (bound : s.scopeMap.toList.all (fun x => s.variables.contains x.1) = true) : Settled program s :=
  { formed := formed.1, compact := compact_of compact, quiet := List.isEmpty_iff.mp quiet, running := running_of idle,
    bound := bound_of bound, between := formed.2 }

def isFlow (f : FlowId) (σ : ScopeOccurrenceId) : Option Token → Bool
  | some (.flow g τ) => decide (g = f) && decide (τ = σ)
  | _ => false

theorem isFlow_eq {f : FlowId} {σ : ScopeOccurrenceId} {token : Option Token} (h : isFlow f σ token = true) : token = some (.flow f σ) := by
  unfold isFlow at h
  split at h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h; rw [h.1, h.2]
  · cases h

/-! ## The programs -/

def header (id type_ : String) (parent : Option ElementId := none) : Header := { id := ⟨id⟩, origin := { sourceId := id }, sourceType := type_, parent }
def flow (id a b : String) : Flow := { id := ⟨id⟩, source := ⟨a⟩, target := ⟨b⟩ }
def signal (n : String) : QName := { «namespace» := some "u", localName := n }
def heard : Subscription := { trigger := .signal { signalRef := some (signal "b"), name := some (.literal "b") } }
def thrown : SignalThrow := { signalRef := some (signal "a"), name := some (.literal "a") }
def catchHeader : Header := header "C" "bpmn:IntermediateCatchEvent"
def catchPayload : EventPayload := { role := .catch heard, placement := .intermediate, incoming := [⟨"c"⟩], outgoing := [⟨"c2"⟩] }
def throwHeader : Header := header "T" "bpmn:IntermediateThrowEvent"
def throwPayload : EventPayload := { role := .throw (.signal thrown), placement := .intermediate, incoming := [⟨"t"⟩], outgoing := [⟨"t2"⟩] }
def finish (id f : String) : Element := .event (header id "bpmn:EndEvent") { role := .throw .none, placement := .finish, incoming := [⟨f⟩] }
def startElement : Element := .start (header "A" "bpmn:StartEvent") { subscription := none, outgoing := [⟨"s"⟩] }
def splitElement : Element := .gateway (header "S" "bpmn:ParallelGateway") { kind := .parallel, incoming := [⟨"s"⟩], outgoing := [⟨"t"⟩, ⟨"c"⟩] }
def options : ProfileOptions := { branchSchedule := .orderInvariant, conditionOrder := .afterOutputs, abnormalScopeEnd := .completesNormally }
def identity : ProgramIdentity := { processId := "P", sourceSha256 := "", profile := "witness" }

/-- A split into a Signal throw of `a` and a catch of `b`. -/
def throwing : Program := {
  identity, options
  elements := [startElement, splitElement, .event throwHeader throwPayload, .event catchHeader catchPayload, finish "E1" "t2", finish "E2" "c2"]
  flows := [flow "s" "A" "S", flow "t" "S" "T", flow "c" "S" "C", flow "t2" "T" "E1", flow "c2" "C" "E2"] }

def given : StartInput := { instanceId := "i" }
def ctxOf (p : Program) : Ctx := inputCtx Registry.hooks p none (.start given)

theorem throwing_admitted : AdmissionRegistry.admit throwing = none := by decide +kernel

/-! ## Where a run opens -/

def firedOf (p : Program) (h : (Registry.hooks.startsFired (ctxOf p) given).toOption.isSome = true) : List ElementId := got _ h

/-- The start's begin, as `OpensAttempt` runs it. -/
def opening (p : Program) (start : ElementId) : Except Failure State :=
  microStep Registry.hooks (ctxOf p) (.ofRoot .input) (.input .start) (some start) State.root (beginRoot Registry.hooks (ctxOf p) start given.trigger)
    ((State.initial given.instanceId (startVariables p given) given.businessKey).queueBatch (.ofRoot .seed))

theorem opens_of {p : Program} {start : ElementId} {fired : List ElementId} {s : State}
    (starts : Registry.hooks.startsFired (ctxOf p) given = .ok fired) (chosen : chooseStart given.startEvent fired = .ok start)
    (ran : opening p start = .ok s) : OpensAttempt Registry.hooks p (.start given) s :=
  .inl ⟨given, fired, start, _, rfl, starts, chosen, rfl, ran⟩

theorem opens_formed {p : Program} {s : State} (opens : OpensAttempt Registry.hooks p (.start given) s) :
    WellFormed p { s with reporting := [] } ∧ Between { s with reporting := [] } := by
  have contract := Proofs.Step.registered_contract Proofs.Step.registeredOps_wellFormed Proofs.State.stateFacts
  obtain ⟨kept, beside⟩ := (opensAttempt_settles contract Proofs.Step.phases.toClosurePhases Proofs.State.stateFacts
    (complete_keeps contract Proofs.Step.bodyPhases Proofs.Step.pipelinePhases Proofs.State.stateFacts) Proofs.Step.registered_framing
    (fun _ run => Proofs.Step.committed_atRest run)
    (fun _ _ _ => ⟨Proofs.Step.initial_wellFormed p _ _ _, (Proofs.State.initial_between _ _ _).1⟩) opens).1
  exact ⟨Proofs.Step.phases.unreport _ _ kept, beside.untabled, beside.seed, beside.seeded⟩

/-! ## Pair 1 -/

def input0 : UnitKey := UnitKey.ofRoot .input
theorem t0 : (opening throwing ⟨"A"⟩).toOption.isSome = true := by decide +kernel
def s0 : State := { got _ t0 with reporting := [] }
def split0 : UnitKey := input0.tokenUnit 0
theorem t1 : fired? (fire Registry.hooks (ctxOf throwing) none (.token split0) s0) = true := by decide +kernel
def s1 : State := (hit _ t1).2
def throwUnit : UnitKey := split0.tokenUnit 0
def catchUnit : UnitKey := split0.tokenUnit 1
theorem throwQueued : s1.queuedTokens[throwUnit]? = some (.flow ⟨"t"⟩ State.root) := isFlow_eq (by decide +kernel)
theorem catchQueued : s1.queuedTokens[catchUnit]? = some (.flow ⟨"c"⟩ State.root) := isFlow_eq (by decide +kernel)

theorem stillRuns {status : InstanceStatus} (runs : status.isRunning = true) : status = .running := by cases status <;> first | rfl | cases runs

/-- The state stands where a run of the closure relation reached it, from the opening a start input attempts. -/
theorem reached1 : Concurrency.Reaches Registry.hooks (ctxOf throwing) none (RunLog.record {} input0) s0 none
    (recorded (RunLog.record {} input0) (hit _ t1).1) s1 :=
  .step (stillRuns (by decide +kernel)) (hit_ok _ t1) (.refl _ _ _)

theorem opened1 : OpensAttempt Registry.hooks throwing (.start given) (got _ t0) :=
  opens_of (fired := got _ (by decide +kernel : (Registry.hooks.startsFired (ctxOf throwing) given).toOption.isSome = true)) (got_ok _ _)
    (ok_of (by decide +kernel)) (got_ok _ _)

theorem settled1 : Settled throwing s1 :=
  have opened := opens_formed opened1
  settled_of (Proofs.Step.reaches_wellFormed reached1 opened.1 opened.2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem unmarked_of {p : Program} (admitted : AdmissionRegistry.admit p = none) (scheduled : p.options.branchSchedule = .orderInvariant) :
    Unmarked p :=
  Laws.AdmissionRegistry.unmarked_of_admit admitted scheduled Laws.Step.marks_of_event

theorem unconditional_of {p : Program}
    (bare : p.elements.all (fun e => ((e.envelope?.map (·.boundaries)).getD []).isEmpty) = true)
    (none_ : p.elements.all (fun e => (Feature.Subscriptions.conditionOf? (ctxOf p) e.header.id).isNone) = true) :
    ∀ id, Feature.Subscriptions.conditionOf? (ctxOf p) id = none := by
  intro id
  cases found : p.element? id with
  | some e =>
    have := List.all_eq_true.mp none_ e (Laws.IL.element?_mem found)
    rw [Laws.IL.element?_header found] at this
    simpa using this
  | none =>
    have unattached : p.boundary? id = none := by
      unfold Program.boundary?
      refine List.findSome?_eq_none_iff.mpr fun e member => ?_
      have empty := List.all_eq_true.mp bare e member
      cases enveloped : e.envelope? with
      | none => simp
      | some envelope => rw [enveloped] at empty; simp only [Option.map_some, Option.getD_some, List.isEmpty_iff] at empty; simp [empty]
    unfold Feature.Subscriptions.conditionOf? subscription?
    rw [show (ctxOf p).program = p from inputCtx_program, unattached, found]
    rfl

theorem tt : (tokenUnit Registry.hooks (ctxOf throwing) throwUnit (.flow ⟨"t"⟩ State.root) s1).toOption.isSome = true := by decide +kernel
theorem tc : (tokenUnit Registry.hooks (ctxOf throwing) catchUnit (.flow ⟨"c"⟩ State.root) s1).toOption.isSome = true := by decide +kernel

/-- Some closing is the split's. -/
theorem closing_of (p : Program) (source : ElementId) : ∃ closing, SplitClosing p source closing := by
  by_cases some_ : ∃ join regions, Laws.Flow.SplitCloses p source join regions
  · obtain ⟨join, regions, closes⟩ := some_
    exact ⟨some join, regions, closes⟩
  · exact ⟨none, fun join regions closes => some_ ⟨join, regions, closes⟩⟩

theorem forks : Forks throwing ⟨"S"⟩ := .inr ⟨splitElement, rfl, .inr ⟨_, _, rfl, .inl rfl⟩⟩

theorem throws : PlainThrow (ctxOf throwing) ⟨"t"⟩ ⟨"T"⟩ throwHeader throwPayload thrown ⟨"t2"⟩ where
  target := rfl
  found := rfl
  role := rfl
  placement := rfl
  before := rfl
  unframed := ⟨rfl, rfl⟩
  after := rfl
  outgoing := rfl
  flow := ⟨_, rfl, rfl⟩
  schedule := rfl
  order := rfl

theorem catches : PlainCatch (ctxOf throwing) ⟨"c"⟩ ⟨"C"⟩ catchHeader catchPayload heard where
  target := rfl
  found := rfl
  role := rfl
  unconditioned := rfl
  before := rfl
  unframed := ⟨rfl, rfl⟩

/-- **Every premise of `throw_catch_commute` holds** at a state a run of an admitted program reaches: the theorem, applied. -/
theorem throw_catch_witness : ∃ t t' x,
    tokenUnit Registry.hooks (ctxOf throwing) throwUnit (.flow ⟨"t"⟩ State.root) s1 = .ok t ∧
    tokenUnit Registry.hooks (ctxOf throwing) catchUnit (.flow ⟨"c"⟩ State.root) s1 = .ok t' ∧
    tokenUnit Registry.hooks (ctxOf throwing) catchUnit (.flow ⟨"c"⟩ State.root) t = .ok x ∧
    tokenUnit Registry.hooks (ctxOf throwing) throwUnit (.flow ⟨"t"⟩ State.root) t' = .ok x := by
  obtain ⟨closing, closes⟩ := closing_of throwing ⟨"S"⟩
  have concurrent : Laws.Flow.Concurrent throwing .split ((Laws.Flow.branch throwing ⟨"S"⟩ closing ⟨"t"⟩).account throwing)
      ((Laws.Flow.branch throwing ⟨"S"⟩ closing ⟨"c"⟩).account throwing) :=
    .split (flow := flow "t" "S" "T") (.tail _ (.head _)) forks (.inl ⟨splitElement, rfl, by decide +kernel⟩) (by decide +kernel) closes .paths
  have runs : ¬ Laws.Flow.Stops (Laws.Flow.branch throwing ⟨"S"⟩ closing ⟨"t"⟩).walk (.event throwHeader throwPayload) := by
    rintro ⟨stop, -⟩
    rcases stop with waits | joined
    · rcases waits with ⟨_, _, none_, _⟩ | ⟨_, _, _, same, caught⟩ | ⟨_, _, _, none_, _⟩
      · cases none_
      · cases same; cases caught
      · cases none_
    · subst joined
      obtain ⟨regions, ⟨_, _, _, depth, closed⟩ | ⟨none_, _⟩⟩ := closes
      · cases depth with
        | zero => exact closed
        | succ depth =>
          obtain ⟨join, header, payload, member, named, gateway, _⟩ := closed
          have none_ : ∀ e ∈ throwing.elements, e.header.id = throwHeader.id → e.gateway?.isNone = true := by decide +kernel
          have := none_ join member named
          rw [gateway] at this
          cases this
      · cases none_
  obtain ⟨-, x, one, other⟩ := throw_catch_commute (declared_input throwing none (.start given)) (apart_of_admit throwing_admitted rfl)
    (unmarked_of throwing_admitted rfl) (unconditional_of (by decide +kernel) (by decide +kernel)) concurrent throws catches
    (.start ⟨_, ⟨_, rfl, rfl⟩, rfl⟩) runs (.start ⟨_, ⟨_, rfl, rfl⟩, rfl⟩) rfl rfl settled1
    (by decide +kernel) throwQueued catchQueued (got_ok _ tt) (got_ok _ tc)
  exact ⟨_, _, x, got_ok _ tt, got_ok _ tc, one, other⟩

end Kernel.Proofs.Concurrency.Equal.Witness
