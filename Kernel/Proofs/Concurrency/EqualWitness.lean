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

/-! # Spike: the premises of the two pairs hold at reached states of admitted programs

Each witness is its pair's theorem applied, without a hypothesis, at a state a run of the closure relation reaches from the
opening a start input attempts. The kernel computes a state whose only scope occurrence is the root; below it a key's
fingerprint hashes a string, which is opaque, so the units that enter the Sub-Process and begin its start are stated by their
own characterisations. -/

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

/-! ## Pair 2 -/

def scopeHeader : Header := header "U" "bpmn:SubProcess"
def scopePayload : ScopePayload := { kind := .embedded, children := [⟨"B"⟩, ⟨"X"⟩], envelope := { incoming := [⟨"t"⟩], outgoing := [⟨"t2"⟩] } }
def innerStart : Element := .start (header "B" "bpmn:StartEvent" (some ⟨"U"⟩)) { subscription := none, outgoing := [⟨"x"⟩] }
def terminateHeader : Header := header "X" "bpmn:EndEvent" (some ⟨"U"⟩)
def terminatePayload : EventPayload := { role := .throw .terminate, placement := .finish, incoming := [⟨"x"⟩] }

def forkedStart : Element := .start (header "A" "bpmn:StartEvent") { subscription := none, outgoing := [⟨"t"⟩, ⟨"c"⟩] }

/-- A start Event that forks into a Sub-Process that ends on a Terminate End and a catch. -/
def terminating : Program := {
  identity, options
  elements := [forkedStart, .scope scopeHeader scopePayload, innerStart, .event terminateHeader terminatePayload,
    .event catchHeader catchPayload, finish "E1" "t2", finish "E2" "c2"]
  flows := [flow "t" "A" "U", flow "c" "A" "C", flow "t2" "U" "E1", flow "c2" "C" "E2", flow "x" "B" "X"] }

theorem terminating_admitted : AdmissionRegistry.admit terminating = none := by decide +kernel

theorem u0 : (opening terminating ⟨"A"⟩).toOption.isSome = true := by decide +kernel
def r0 : State := { got _ u0 with reporting := [] }
def enterUnit : UnitKey := input0.tokenUnit 0
def catchUnit' : UnitKey := input0.tokenUnit 1

/-! ### Entering the Sub-Process -/

abbrev ctx2 : Ctx := ctxOf terminating

theorem unmarked2 : Unmarked terminating := unmarked_of terminating_admitted rfl
theorem unoffered2 : Unoffered Registry.hooks ctx2 := unoffered_of (unconditional_of (by decide +kernel) (by decide +kernel))

/-- The scope occurrence the Sub-Process's begin enters. -/
def innerOf (v : UnitKey) : ScopeOccurrenceId := State.root.child ⟨"U"⟩ (.fresh v 2)

def enteredBody (v : UnitKey) (s : State) : State :=
  (((openedTask v ⟨"t"⟩ ⟨"U"⟩ State.root "bpmn:SubProcess" s).1.enterScope ⟨"U"⟩ State.root []
    (some (begunTask v ⟨"t"⟩ ⟨"U"⟩ State.root).id)).1).signal (.begin { element := ⟨"B"⟩, scope := innerOf v })

/-- The Sub-Process's begin enters its scope occurrence and queues its start's begin. -/
theorem dispatch_enterSub {t : State} {v : UnitKey} (entered : t.issuing = v) (next : t.issueNext = 2) (unwritten : t.writes = [])
    (offered : t.draft.offered = 0) :
    dispatch Registry.hooks ctx2 (begunTask v ⟨"t"⟩ ⟨"U"⟩ State.root) {} .none [] t =
      .ok ((t.enterScope ⟨"U"⟩ State.root [] (some (begunTask v ⟨"t"⟩ ⟨"U"⟩ State.root).id)).1.signal (.begin { element := ⟨"B"⟩, scope := innerOf v })) := by
  have program : ctx2.program = terminating := inputCtx_program
  have inside : (t.enterScope ⟨"U"⟩ State.root [] (some (begunTask v ⟨"t"⟩ ⟨"U"⟩ State.root).id)).2 = innerOf v := by
    simp [enterScope_eq, entered, next, innerOf]
  have placed : (t.enterScope ⟨"U"⟩ State.root [] (some (begunTask v ⟨"t"⟩ ⟨"U"⟩ State.root).id)).1.scopeOf? (innerOf v) =
      some { id := innerOf v, element := some ⟨"U"⟩, position := .fresh v 3, occurrence := some (begunTask v ⟨"t"⟩ ⟨"U"⟩ State.root).id } := by
    simp [enterScope_eq, State.scopeOf?, entered, next, innerOf]
  have draft' : (t.enterScope ⟨"U"⟩ State.root [] (some (begunTask v ⟨"t"⟩ ⟨"U"⟩ State.root).id)).1.draft.offered = 0 := by
    simp [enterScope_eq, offered]
  have writes'' : (t.enterScope ⟨"U"⟩ State.root [] (some (begunTask v ⟨"t"⟩ ⟨"U"⟩ State.root).id)).1.writes = [] := by
    simp [enterScope_eq, unwritten]
  generalize entry : t.enterScope ⟨"U"⟩ State.root [] (some (begunTask v ⟨"t"⟩ ⟨"U"⟩ State.root).id) = made at *
  obtain ⟨b, inner⟩ := made
  dsimp only at inside placed draft' writes''
  subst inside
  have same : ({ b with draft := { b.draft with offered := b.writes.length } } : State) = b := by
    have : b.draft = { b.draft with offered := 0 } := by rw [← draft']
    have len : b.writes.length = 0 := by rw [writes'']; rfl
    rw [len]
    show ({ b with draft := { b.draft with offered := 0 } } : State) = b
    rw [← this]
  have none_ : b.childrenOf terminating (innerOf v) = [innerStart, .event terminateHeader terminatePayload] := by
    unfold State.childrenOf
    simp only [placed, Option.bind_some]
    rfl
  have entering : Feature.Scopes.enterSubProcess ctx2 scopeHeader scopePayload (begunTask v ⟨"t"⟩ ⟨"U"⟩ State.root) {} t = .ok (b, some (innerOf v)) := by
    have mapped : ctx2.evaluateMappings (t.evalContext ctx2.program State.root) scopePayload.envelope.inputs = .ok (some []) := by
      simp [Ctx.evaluateMappings, Ctx.evaluateMappingsWith, scopePayload, pure, Except.pure, bind, Except.bind, lastWrites, keyed]
    simp only [Feature.Scopes.enterSubProcess, scopePayload, Feature.Scopes.enter] at mapped ⊢
    simp only [mapped, bind, Except.bind, scopeHeader, header, entry]
  have begun : Feature.Scopes.behaveSubProcess ctx2 scopeHeader scopePayload {} (innerOf v) b =
      .ok (b.signal (.begin { element := ⟨"B"⟩, scope := innerOf v })) := rfl
  have distinct : (innerOf v == State.root) = false := by
    refine beq_eq_false_iff_ne.mpr fun h => ?_
    have := congrArg ScopeOccurrenceId.segments h
    simp [innerOf, State.root, ScopeOccurrenceId.child, ScopeOccurrenceId.ofSegments] at this
  have opens : Feature.Subscriptions.openBegun ctx2 (begunTask v ⟨"t"⟩ ⟨"U"⟩ State.root) false (some (innerOf v)) b = .ok b := by
    simp only [Feature.Subscriptions.openBegun, Feature.Subscriptions.openHost, Bool.not_false, ite_true, bind, Except.bind, distinct, Bool.false_and,
      Bool.false_eq_true, ite_false, Feature.Subscriptions.openStarts, program, none_]
    rfl
  have evaluates : Feature.Subscriptions.evaluateBegun ctx2 (begunTask v ⟨"t"⟩ ⟨"U"⟩ State.root) false (some (innerOf v)) b = .ok (b, false) := by
    have standing : Feature.Subscriptions.standingStarts ctx2 b (innerOf v) = [] := by
      unfold Feature.Subscriptions.standingStarts; rw [program, none_]; rfl
    simp only [Feature.Subscriptions.evaluateBegun, Bool.false_eq_true, ite_false, Option.map_some, Option.getD_some, standing, List.append_nil]
    rfl
  have offers : offerBegun Registry.hooks ctx2 b = .ok b := by
    unfold offerBegun
    rw [show b.writes.drop b.draft.offered = [] by rw [writes'']; exact List.drop_nil, unoffered2 [] b]
    exact congrArg Except.ok same
  simp only [dispatch, runStages, entryOf, program, show terminating.element? ⟨"U"⟩ = some (.scope scopeHeader scopePayload) from rfl,
    show bodyLoop? (.scope scopeHeader scopePayload) (begunTask v ⟨"t"⟩ ⟨"U"⟩ State.root) = none from rfl, scopeEntry,
    Laws.Registry.hooks_enterSubProcess, entering, bind, Except.bind, writeStart, List.isEmpty_nil, ite_true, afterEntry,
    show opensBoundaries scopePayload.envelope = false from rfl, Option.isNone_some, Bool.and_false, Bool.false_eq_true, ite_false, offers,
    Laws.Registry.hooks_openBegun, opens, Laws.Registry.hooks_evaluateBegun, evaluates, Laws.Registry.hooks_behaveSubProcess, begun]

theorem tokenUnit_enterSub {s : State} (at_ : Resting terminating s) {v : UnitKey} (unseeded : v ≠ .ofRoot .seed)
    (fresh : s.transitions.contains v = false) (stands : s.stands State.root = true) :
    tokenUnit Registry.hooks ctx2 v (.flow ⟨"t"⟩ State.root) s =
      .ok { batchEnded v (.arrive ⟨"t"⟩) (some ⟨"U"⟩) State.root (enteredBody v s) with reporting := [] } := by
  have run := at_.running
  simp only [runningOf, Prod.mk.injEq] at run
  obtain ⟨_, _, _, signals, intents, unwritten, draft⟩ := run
  have program : ctx2.program = terminating := inputCtx_program
  have formed := at_.formed
  have named := openedTask_eq v ⟨"t"⟩ ⟨"U"⟩ State.root "bpmn:SubProcess" s
  obtain ⟨scopes, variables, clock, owners, items, attached, signals', intents', writes', cancelled, entered, slots, found⟩ :=
    openedTask_kept (u := v) (f := ⟨"t"⟩) (d := ⟨"U"⟩) (σ := State.root) (type_ := "bpmn:SubProcess") s
  have next : (openedTask v ⟨"t"⟩ ⟨"U"⟩ State.root "bpmn:SubProcess" s).1.issueNext = 2 := by simp [openedTask, beginOccurrence_eq]
  have stood : ({ s.takeToken v with issuing := v, issueNext := 0 } : State).stands State.root = true := by
    rw [← stands]; simp [State.stands, State.scopeOf?, takeToken_eq]
  unfold enteredBody
  have offered : (openedTask v ⟨"t"⟩ ⟨"U"⟩ State.root "bpmn:SubProcess" s).1.draft.offered = 0 := by
    simp [openedTask, beginOccurrence_eq, takeToken_eq, draft]
  generalize opened : openedTask v ⟨"t"⟩ ⟨"U"⟩ State.root "bpmn:SubProcess" s = begun at *
  obtain ⟨t, occurrence⟩ := begun
  dsimp only at scopes variables clock owners items attached signals' intents' writes' cancelled entered slots found named next offered
  subst named
  have opened' : ({ s.takeToken v with issuing := v, issueNext := 0 } : State).beginOccurrence (request ⟨"U"⟩ State.root ⟨"t"⟩) .element "bpmn:SubProcess" =
      (t, begunTask v ⟨"t"⟩ ⟨"U"⟩ State.root) := opened
  have writes'' : (t.enterScope ⟨"U"⟩ State.root [] (some (begunTask v ⟨"t"⟩ ⟨"U"⟩ State.root).id)).1.writes = [] := by
    simp [enterScope_eq, writes', unwritten]
  have signals'' : (t.enterScope ⟨"U"⟩ State.root [] (some (begunTask v ⟨"t"⟩ ⟨"U"⟩ State.root).id)).1.batchSignals = [] := by
    simp [enterScope_eq, signals', signals]
  have cancelled'' : (t.enterScope ⟨"U"⟩ State.root [] (some (begunTask v ⟨"t"⟩ ⟨"U"⟩ State.root).id)).1.draft.cancelled = [] := by
    simp [enterScope_eq, cancelled, draft]
  have ran : arrive Registry.hooks ctx2 ⟨"t"⟩ State.root { s.takeToken v with issuing := v, issueNext := 0 } =
      .ok ((t.enterScope ⟨"U"⟩ State.root [] (some (begunTask v ⟨"t"⟩ ⟨"U"⟩ State.root).id)).1.signal (.begin { element := ⟨"B"⟩, scope := innerOf v })) := by
    unfold arrive
    simp only [program, show terminating.target? ⟨"t"⟩ = some ⟨"U"⟩ from rfl,
      show terminating.element? ⟨"U"⟩ = some (.scope scopeHeader scopePayload) from rfl, Option.any_some,
      show (Element.scope scopeHeader scopePayload).jobBefore = false from rfl, Bool.false_eq_true, ite_false]
    unfold begin
    simp only [program, show terminating.sourceType? ⟨"U"⟩ = some "bpmn:SubProcess" from rfl, requireScope, stood, ite_true,
      show roleOf terminating (request ⟨"U"⟩ State.root ⟨"t"⟩) = .element from rfl, bind, Except.bind, opened', deferred_unmarked unmarked2]
    exact dispatch_enterSub entered next (writes'.trans unwritten) offered
  generalize (t.enterScope ⟨"U"⟩ State.root [] (some (begunTask v ⟨"t"⟩ ⟨"U"⟩ State.root).id)).1 = b at *
  have seed : (v == UnitKey.ofRoot .seed) = false := by simpa using unseeded
  have unrun : (s.takeToken v).transitions.contains v = false := by rw [← fresh]; simp [takeToken_eq]
  have empty : (s.takeToken v).batchSignals.length = 0 := by simp [takeToken_eq, signals]
  have queued : (b.signal (.begin { element := ⟨"B"⟩, scope := innerOf v })).batchSignals = [.begin { element := ⟨"B"⟩, scope := innerOf v }] := by
    simp [signal_eq, signals'']
  have stays : absorb Registry.hooks ctx2 0 (b.signal (.begin { element := ⟨"B"⟩, scope := innerOf v })) =
      .ok (b.signal (.begin { element := ⟨"B"⟩, scope := innerOf v })) := by
    unfold absorb
    rw [queued]
    rfl
  unfold tokenUnit moveToken microStep
  simp only [unrun, seed, Bool.or_self, Bool.false_eq_true, ite_false, bind, Except.bind, program, deferred_unmarked unmarked2, ran, empty, stays,
    show terminating.target? ⟨"t"⟩ = some ⟨"U"⟩ from rfl]
  rw [conclude_batched unoffered2 (by simp [signal_eq, writes'']) (by simp [signal_eq, cancelled'']) ?_]
  · rfl
  · intro signal inside
    rw [queued] at inside
    rw [List.mem_singleton.mp inside]
    rfl

/-! ### The inner start Event -/

def startRequest (σ : ScopeOccurrenceId) : BeginRequest := { element := ⟨"B"⟩, scope := σ }
def begunStart (w : UnitKey) (σ : ScopeOccurrenceId) : Occurrence :=
  ⟨⟨σ, ⟨"B"⟩, .fresh w 0⟩, ⟨"B"⟩, σ, .fresh w 1, .fresh w 0, .element, .flow, none, true⟩
def openedStart (w : UnitKey) (σ : ScopeOccurrenceId) (s : State) : State :=
  ({ s with queuedSignals := s.queuedSignals.erase w, issuing := w, issueNext := 0 } : State).beginOccurrence (startRequest σ) .element "bpmn:StartEvent" |>.1

theorem openedStart_kept {w : UnitKey} {σ : ScopeOccurrenceId} (s : State) :
    let t := openedStart w σ s
    t.scopeMap = s.scopeMap ∧ t.owners = s.owners ∧ t.openItems = s.openItems ∧ t.attached = s.attached ∧ t.batchSignals = s.batchSignals ∧
      t.writes = s.writes ∧ t.draft.cancelled = s.draft.cancelled ∧ t.issuing = w ∧ t.slots = s.slots ∧
      t.occurrenceMap[(⟨σ, ⟨"B"⟩, .fresh w 0⟩ : OccurrenceId)]? = some (begunStart w σ) := by
  simp [openedStart, beginOccurrence_eq, startRequest, begunStart]

theorem complete_start {s : State} (formed : WellFormed terminating s) {w : UnitKey} {σ : ScopeOccurrenceId}
    (absent : s.occurrenceMap[(⟨σ, ⟨"B"⟩, .fresh w 0⟩ : OccurrenceId)]? = none) {a : State}
    (found : a.occurrenceMap[(⟨σ, ⟨"B"⟩, .fresh w 0⟩ : OccurrenceId)]? = some (begunStart w σ)) (items : a.openItems = s.openItems)
    (attached : a.attached = s.attached) (owners : a.owners = s.owners) (scopes : a.scopeMap = s.scopeMap) :
    complete Registry.hooks ctx2 ⟨σ, ⟨"B"⟩, .fresh w 0⟩ .outgoing [] .outward a = .ok (leftTask (begunStart w σ) ⟨"x"⟩ a) := by
  have program : ctx2.program = terminating := inputCtx_program
  have seen : a.occurrence? ⟨σ, ⟨"B"⟩, .fresh w 0⟩ = some (begunStart w σ) := by simp [State.occurrence?, found, begunStart]
  have none_ : s.ownedBy ⟨σ, ⟨"B"⟩, .fresh w 0⟩ = [] := unowned formed absent
  have owned : ∀ t : State, t.owners = s.owners → t.scopeMap = s.scopeMap → t.ownedBy ⟨σ, ⟨"B"⟩, .fresh w 0⟩ = [] := fun t o c => by
    rw [← none_]; simp [State.ownedBy, o, c]
  have landed : Registry.hooks.writeOutputs ctx2 σ [] .outward a = .ok a := by rw [Laws.Registry.hooks_writeOutputs]; rfl
  have known : terminating.element? ⟨"B"⟩ = some innerStart := rfl
  have placed : Feature.Compensation.placement ctx2 (begunStart w σ) a = none ∨
      Feature.Compensation.placement ctx2 (begunStart w σ) a = some (none, σ) := by
    unfold Feature.Compensation.placement
    simp only [program, show terminating.element? (begunStart w σ).element = some innerStart from rfl, Option.bind_some,
      show innerStart.envelope? = none from rfl, show innerStart.scope? = none from rfl, Option.bind_none,
      Option.isSome_none, Bool.false_eq_true, ite_false, Bool.false_and]
    split
    · exact .inl rfl
    · split
      · exact .inl rfl
      · split
        · exact .inl rfl
        · exact .inr rfl
  have kept : Feature.Compensation.completed ctx2 (begunStart w σ) a = .ok a := by
    unfold Feature.Compensation.completed
    rcases placed with none_ | some_
    · rw [none_]
    · rw [some_]
      simp [Feature.Compensation.ownedScope?, program, show terminating.element? (begunStart w σ).element = some innerStart from rfl,
        show innerStart.scope? = none from rfl]
  have left : ∀ t : State, Feature.Flow.outflow ctx2 (begunStart w σ) .outgoing t = .ok (t.emit [⟨"x"⟩] σ) := by
    intro t
    have chosen : Feature.Flow.ownFlows ctx2 innerStart (t.evalContext terminating (begunStart w σ).scope) = .ok [⟨"x"⟩] := by
      simp [Feature.Flow.ownFlows, Feature.Flow.inclusiveChoice, Feature.Flow.holding, Feature.Flow.condition, show innerStart.outgoing = [⟨"x"⟩] from rfl,
        show innerStart.envelope? = none from rfl, program, show terminating.flow? ⟨"x"⟩ = some (flow "x" "B" "X") from rfl, flow, bind, Except.bind]
    have order : Feature.Flow.lastFirst (ctx2.takeOrder t (begunStart w σ).id) 1 = .ok false ∨
        Feature.Flow.lastFirst (ctx2.takeOrder t (begunStart w σ).id) 1 = .ok true := by
      cases ctx2.takeOrder t (begunStart w σ).id <;> simp [Feature.Flow.lastFirst]
    have jobs : Feature.Flow.leavesByJobs ctx2 (begunStart w σ) = false := rfl
    have schedule : terminating.options.branchSchedule = .orderInvariant := rfl
    unfold Feature.Flow.outflow
    simp only [program, show terminating.element? (begunStart w σ).element = some innerStart from rfl,
      show innerStart.outgoing = [⟨"x"⟩] from rfl, List.isEmpty_cons, Bool.false_and, Bool.false_eq_true, ite_false, chosen, bind, Except.bind]
    unfold Feature.Flow.leaveBy
    rcases order with order | order <;>
      simp only [List.length_singleton, order, jobs, Feature.Flow.queued, schedule, program, bind, Except.bind, Bool.false_eq_true, ite_false] <;> rfl
  have removed : a.removeOccurrence ctx2.positionLe ⟨σ, ⟨"B"⟩, .fresh w 0⟩ = a.withoutRecord ⟨σ, ⟨"B"⟩, .fresh w 0⟩ := by
    unfold State.removeOccurrence
    simp only [owned (a.withoutRecord ⟨σ, ⟨"B"⟩, .fresh w 0⟩) (by rw [withoutRecord_eq]; exact owners)
      (by rw [withoutRecord_eq]; exact scopes), List.mergeSort_nil, List.foldl_nil]
  unfold complete
  simp only [seen, program, show terminating.sourceType? (begunStart w σ).element = some "bpmn:StartEvent" from rfl, begunStart, State.startReserved, ite_true,
    Laws.Registry.hooks_leave, Feature.Subscriptions.leave,
    closeOwnItems_none formed absent items, disarm_none formed absent items attached, bind, Except.bind,
    Laws.Registry.hooks_select, Feature.Flow.select, landed, Laws.Registry.hooks_completed]
  rw [show terminating.sourceType? ⟨"B"⟩ = some "bpmn:StartEvent" from rfl]
  have conditionOrder : terminating.options.conditionOrder = .afterOutputs := rfl
  simp only [begunStart] at kept left
  simp only [conditionOrder, kept, removed, continueAfter, Laws.Registry.hooks_outflow, left, deferred_unmarked unmarked2, leftTask, Bool.false_eq_true, ite_false]

theorem signalUnit_start {s : State} (at_ : Resting terminating s) {w : UnitKey} (unseeded : w ≠ .ofRoot .seed) (absorbs : Absorbs ctx2 w)
    (fresh : s.transitions.contains w = false) {σ : ScopeOccurrenceId} {entry : ScopeOccurrence} (found : s.scopeOf? σ = some entry)
    (nested : startsInstance s σ = false) (stands : s.stands σ = true) :
    microStep Registry.hooks ctx2 w (.signal (signalName (.begin (startRequest σ)))) none State.root
        (dispatchSignal Registry.hooks ctx2 (.begin (startRequest σ))) { s with queuedSignals := s.queuedSignals.erase w } =
      .ok (batchEnded w (.signal (signalName (.begin (startRequest σ)))) none State.root (leftTask (begunStart w σ) ⟨"x"⟩ (openedStart w σ s))) := by
  have run := at_.running
  simp only [runningOf, Prod.mk.injEq] at run
  obtain ⟨issuing, _, _, signals, intents, unwritten, draft⟩ := run
  have program : ctx2.program = terminating := inputCtx_program
  have formed := at_.formed
  have absent := unissued_occurrence formed issuing fresh unseeded σ ⟨"B"⟩ 0
  have bodiless := unissued_body formed issuing fresh unseeded σ ⟨"B"⟩ 0
  obtain ⟨scopes, owners, items, attached, signals', writes', cancelled, entered, slots, held⟩ := openedStart_kept (w := w) (σ := σ) s
  have opened' : ({ s with queuedSignals := s.queuedSignals.erase w, issuing := w, issueNext := 0 } : State).beginOccurrence (startRequest σ) .element "bpmn:StartEvent" =
      (openedStart w σ s, begunStart w σ) := by
    rw [openedStart]; simp [beginOccurrence_eq, startRequest, begunStart]
  generalize openedStart w σ s = t at *
  have unstarted : startsInstance t σ = false := by rw [← nested]; simp [startsInstance, State.scopeOf?, scopes]
  have stood : ({ s with queuedSignals := s.queuedSignals.erase w, issuing := w, issueNext := 0 } : State).stands σ = true := by
    rw [← stands]; simp [State.stands, State.scopeOf?]
  have behaves : Feature.Starts.arriveStart Registry.startsHooks ctx2 innerStart.header { subscription := none, outgoing := [⟨"x"⟩] } .none (begunStart w σ) t =
      .ok (t.signal (.complete (begunStart w σ).id .outgoing [] .outward)) := rfl
  have ran : dispatchSignal Registry.hooks ctx2 (.begin (startRequest σ)) { s with queuedSignals := s.queuedSignals.erase w, issuing := w, issueNext := 0 } =
      .ok (t.signal (.complete (begunStart w σ).id .outgoing [] .outward)) := by
    unfold dispatchSignal
    rw [Laws.Step.perform_run (by simp [stale, signalWork, stood, startRequest, beginActs]) (by simp [gone, signalWork, startRequest, beginActs, Continuation.body?])]
    show begin Registry.hooks ctx2 (startRequest σ) _ = _
    unfold begin
    simp only [program, show terminating.sourceType? (startRequest σ).element = some "bpmn:StartEvent" from rfl, requireScope,
      show (startRequest σ).scope = σ from rfl, stood, ite_true,
      show roleOf terminating (startRequest σ) = .element from rfl, bind, Except.bind, opened', deferred_unmarked unmarked2]
    simp only [dispatch, runStages, entryOf, program, show terminating.element? (begunStart w σ).element = some innerStart from rfl,
      show bodyLoop? innerStart (begunStart w σ) = none from rfl]
    simp only [List.isEmpty_nil, ite_true, innerStart, startEntry, unstarted, show (begunStart w σ).scope = σ from rfl, Bool.false_eq_true, ite_false, afterEntry,
      Option.isNone_none, Bool.not_false, Bool.and_self, bind, Except.bind, show (begunStart w σ).incoming.isSome = false from rfl, Laws.Registry.hooks_arriveStart]
    exact behaves
  have unbatched : t.batchSignals = [] := signals'.trans signals
  have seed : (w == UnitKey.ofRoot .seed) = false := by simpa using unseeded
  have empty : s.batchSignals.length = 0 := by simp [signals]
  have seen : t.occurrence? ⟨σ, ⟨"B"⟩, .fresh w 0⟩ = some (begunStart w σ) := by simp [State.occurrence?, held, begunStart]
  have absorbed : absorb Registry.hooks ctx2 0 (t.signal (.complete (begunStart w σ).id .outgoing [] .outward)) = .ok (leftTask (begunStart w σ) ⟨"x"⟩ t) := by
    have back : ({ t.signal (.complete (begunStart w σ).id .outgoing [] .outward) with batchSignals := [] } : State) = t := by rw [signal_eq, ← unbatched]
    have none_ : t.slots.multiInstanceMap[(⟨σ, ⟨"B"⟩, .fresh w 0⟩ : OccurrenceId)]? = none := by rw [slots]; exact bodiless
    have quiet : offerFiring ctx2 (t.signal (.complete (begunStart w σ).id .outgoing [] .outward)) = false := absorbs _ (by rw [signal_eq]; exact entered)
    have schedule : ctx2.program.options.branchSchedule = .orderInvariant := rfl
    unfold absorb
    rw [signal_eq] at back quiet ⊢
    simp only [unbatched, List.nil_append, List.drop_zero, signalWork, finishOf?, schedule, begunStart, none_, Option.map_none,
      Option.isNone_none, Bool.true_and, List.take_zero] at back quiet ⊢
    simp only [quiet, Bool.not_false, ite_true]
    rw [back, Laws.Step.perform_run (by simp [stale]) (by simp [gone, seen])]
    exact complete_start formed absent held items attached owners scopes
  unfold microStep
  simp only [fresh, seed, Bool.or_self, Bool.false_eq_true, ite_false, bind, Except.bind, deferred_unmarked unmarked2, ran, program, empty, absorbed]
  exact conclude_batched unoffered2 (by simp [leftTask, recordEnd_eq, emit_eq, withoutRecord_eq, writes', unwritten])
    (by simp [leftTask, recordEnd_eq, emit_eq, withoutRecord_eq, cancelled, draft])
    (by rw [show (leftTask (begunStart w σ) ⟨"x"⟩ t).batchSignals = [] by simp [leftTask, recordEnd_eq, emit_eq, withoutRecord_eq, unbatched]]; exact fun _ h => nomatch h)

/-! ### The states reached -/

theorem fire_token {ctx : Ctx} {d : Option UnitKey} {key : UnitKey} {token : Token} {s after : State}
    (enabled : ((enabledUnits s d (idleChecks s)).find? (ClosureUnit.token key).names).isSome = true) (queued : s.queuedTokens[key]? = some token)
    (ran : tokenUnit Registry.hooks ctx key token s = .ok after) : fire Registry.hooks ctx d (.token key) s = some (.ok ([key], after)) := by
  obtain ⟨e, found⟩ := Option.isSome_iff_exists.mp enabled
  have member := List.mem_of_find?_eq_some found
  have names := List.find?_some found
  cases e with
  | signal => cases names
  | idle => cases names
  | token unit other =>
    obtain rfl : key = unit := by simpa [ClosureUnit.names] using names
    obtain rfl : token = other := Option.some.inj (queued.symm.trans (mem_enabledUnits member).1)
    unfold fire
    simp only [found, Option.map_some, runEnabled]
    unfold tokenUnit at ran
    cases moved : moveToken Registry.hooks ctx key token (s.takeToken key) with
    | error e => rw [moved] at ran; cases ran
    | ok left => rw [moved] at ran; cases ran; rfl

theorem fire_signal {ctx : Ctx} {d : Option UnitKey} {key : UnitKey} {next : Signal} {s after : State}
    (enabled : ((enabledUnits s d (idleChecks s)).find? (ClosureUnit.signal key).names).isSome = true) (queued : s.queuedSignals[key]? = some next)
    (ran : microStep Registry.hooks ctx key (.signal (signalName next)) none State.root (dispatchSignal Registry.hooks ctx next)
      { s with queuedSignals := s.queuedSignals.erase key } = .ok after) :
    fire Registry.hooks ctx d (.signal key) s = some (.ok ([key], { after with reporting := [] })) := by
  obtain ⟨e, found⟩ := Option.isSome_iff_exists.mp enabled
  have member := List.mem_of_find?_eq_some found
  have names := List.find?_some found
  cases e with
  | token => cases names
  | idle => cases names
  | signal unit other =>
    obtain rfl : key = unit := by simpa [ClosureUnit.names] using names
    obtain rfl : next = other := Option.some.inj (queued.symm.trans (mem_enabledUnits member))
    unfold fire
    simp only [found, Option.map_some, runEnabled, ran, bind, Except.bind, pure, Except.pure, Except.map]

theorem opened2 : OpensAttempt Registry.hooks terminating (.start given) (got _ u0) :=
  opens_of (fired := got _ (by decide +kernel : (Registry.hooks.startsFired ctx2 given).toOption.isSome = true)) (got_ok _ _)
    (ok_of (by decide +kernel)) (got_ok _ _)

theorem settled0 : Settled terminating r0 :=
  have opened := opens_formed opened2
  settled_of opened (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def r2 : State := { batchEnded enterUnit (.arrive ⟨"t"⟩) (some ⟨"U"⟩) State.root (enteredBody enterUnit r0) with reporting := [] }
theorem enterQueued : r0.queuedTokens[enterUnit]? = some (.flow ⟨"t"⟩ State.root) := isFlow_eq (by decide +kernel)
theorem fired2 : fire Registry.hooks ctx2 none (.token enterUnit) r0 = some (.ok ([enterUnit], r2)) :=
  fire_token (by decide +kernel) enterQueued (tokenUnit_enterSub settled0.toResting (by decide +kernel) (by decide +kernel) (by decide +kernel))

def σ : ScopeOccurrenceId := innerOf enterUnit
def beginUnit : UnitKey := enterUnit.signalUnit 0
theorem signals2 : r2.queuedSignals = (∅ : TreeMap UnitKey Signal compare).insert beginUnit (.begin (startRequest σ)) := by
  have base : r0.queuedSignals = ∅ := by
    have : r0.queuedSignals.isEmpty = true := by decide +kernel
    simpa using this
  have batch : (enteredBody enterUnit r0).batchSignals = [.begin (startRequest σ)] := by
    have run := settled0.running
    simp only [runningOf, Prod.mk.injEq] at run
    simp [enteredBody, openedTask, beginOccurrence_eq, takeToken_eq, enterScope_eq, signal_eq, run, startRequest, σ]
  have kept : (enteredBody enterUnit r0).queuedSignals = ∅ := by
    rw [← base]; simp [enteredBody, openedTask, beginOccurrence_eq, takeToken_eq, enterScope_eq, signal_eq]
  simp [r2, batchEnded, journalDraft_eq, State.queueBatch, batch, kept, beginUnit]
theorem beginQueued : r2.queuedSignals[beginUnit]? = some (.begin (startRequest σ)) := by rw [signals2]; exact Std.ExtTreeMap.getElem?_insert_self

def r3 : State := { batchEnded beginUnit (.signal (signalName (.begin (startRequest σ)))) none State.root
  (leftTask (begunStart beginUnit σ) ⟨"x"⟩ (openedStart beginUnit σ r2)) with reporting := [] }

theorem running_batchEnded (unit : UnitKey) (cause : Cause) (element : Option ElementId) (owner : ScopeOccurrenceId) (s : State) :
    runningOf { batchEnded unit cause element owner s with reporting := [] } = (.ofRoot .seed, 0, [], [], [], [], {}) := by
  simp [runningOf, batchEnded, queueBatch_grouped_eq, journalDraft_eq]

theorem batchEnded_indexes {s : State} (compact : Compact s) (bound : VarsBound s) (unit : UnitKey) (cause : Cause) (element : Option ElementId)
    (owner : ScopeOccurrenceId) : Compact { batchEnded unit cause element owner s with reporting := [] } ∧
      VarsBound { batchEnded unit cause element owner s with reporting := [] } :=
  ⟨((queueBatch_compact (journalDraft_compact compact unit cause element owner) unit fun _ => none).congr rfl rfl rfl rfl rfl :
      Compact (batchEnded unit cause element owner s)).congr rfl rfl rfl rfl rfl,
    bound.frame (by simp [batchEnded, queueBatch_grouped_eq, journalDraft_eq]) (by simp [batchEnded, queueBatch_grouped_eq, journalDraft_eq])⟩

theorem settled2 : Settled terminating r2 := by
  have formed := Proofs.Step.reaches_wellFormed (Concurrency.Reaches.step (log := RunLog.record {} input0) (stillRuns (by decide +kernel)) fired2 (.refl _ _ _)) settled0.formed settled0.between
  obtain ⟨scopes, variables, _⟩ := openedTask_kept (u := enterUnit) (f := ⟨"t"⟩) (d := ⟨"U"⟩) (σ := State.root) (type_ := "bpmn:SubProcess") r0
  have compact : Compact (enteredBody enterUnit r0) := by
    unfold enteredBody
    rw [signal_eq]
    exact (enterScope_compact (openedTask_compact settled0.compact enterUnit ⟨"t"⟩ ⟨"U"⟩ State.root "bpmn:SubProcess") ⟨"U"⟩ State.root []
      (some (begunTask enterUnit ⟨"t"⟩ ⟨"U"⟩ State.root).id)).congr rfl rfl rfl rfl rfl
  have bound : VarsBound (enteredBody enterUnit r0) :=
    (enterScope_bound (settled0.bound.frame scopes variables) ⟨"U"⟩ State.root [] (some (begunTask enterUnit ⟨"t"⟩ ⟨"U"⟩ State.root).id)).frame (by simp [enteredBody, signal_eq]) (by simp [enteredBody, signal_eq])
  have both := batchEnded_indexes compact bound enterUnit (.arrive ⟨"t"⟩) (some ⟨"U"⟩) State.root
  exact { formed := formed.1, between := formed.2, quiet := rfl, running := running_batchEnded _ _ _ _ _, compact := both.1, bound := both.2 }

def entryU : ScopeOccurrence :=
  { id := σ, element := some ⟨"U"⟩, position := .fresh enterUnit 3, occurrence := some (begunTask enterUnit ⟨"t"⟩ ⟨"U"⟩ State.root).id }

theorem scopes2 : r2.scopeMap = r0.scopeMap.insert σ entryU := by
  simp [r2, batchEnded, queueBatch_grouped_eq, journalDraft_eq, enteredBody, signal_eq, enterScope_eq, openedTask, beginOccurrence_eq, takeToken_eq, σ, innerOf, entryU]

theorem found2 : r2.scopeMap[σ]? = some entryU := by rw [scopes2]; exact Std.ExtTreeMap.getElem?_insert_self

theorem scopeOf2 : r2.scopeOf? σ = some entryU := by simp [State.scopeOf?, found2, entryU]

theorem inner_ne : σ ≠ State.root := fun h => by
  have := congrArg ScopeOccurrenceId.segments h
  simp [σ, innerOf, State.root, ScopeOccurrenceId.child, ScopeOccurrenceId.ofSegments] at this

theorem fired3 : fire Registry.hooks ctx2 none (.signal beginUnit) r2 = some (.ok ([beginUnit], r3)) :=
  fire_signal (by decide +kernel) beginQueued (signalUnit_start settled2.toResting (by decide +kernel) (fun t issuing => by unfold offerFiring; rw [issuing]; rfl) (by decide +kernel) scopeOf2
    (by simp [startsInstance, scopeOf2, entryU, inner_ne]) (by simp [State.stands, scopeOf2]))

theorem reached2 : Concurrency.Reaches Registry.hooks ctx2 none (RunLog.record {} input0) r0 (some (batchOf beginUnit))
    (recorded (recorded (RunLog.record {} input0) [enterUnit]) [beginUnit]) r3 :=
  .step (stillRuns (by decide +kernel)) fired2 (.step (stillRuns (by decide +kernel)) fired3 (.refl _ _ _))

theorem settled3 : Settled terminating r3 := by
  have formed := Proofs.Step.reaches_wellFormed reached2 settled0.formed settled0.between
  obtain ⟨scopes, _⟩ := openedStart_kept (w := beginUnit) (σ := σ) r2
  have opened : Compact (openedStart beginUnit σ r2) := by
    have base : Compact ({ r2 with queuedSignals := r2.queuedSignals.erase beginUnit, issuing := beginUnit, issueNext := 0 } : State) :=
      settled2.compact.congr rfl rfl rfl rfl rfl
    exact beginOccurrence_compact base (r := startRequest σ) rfl .element "bpmn:StartEvent"
  have variables : (openedStart beginUnit σ r2).variables = r2.variables := by simp [openedStart, beginOccurrence_eq, startRequest]
  have both := batchEnded_indexes (recordEnd_compact (emit_compact (withoutRecord_compact opened _) _ _) _ _ : Compact (leftTask (begunStart beginUnit σ) ⟨"x"⟩ _))
    ((settled2.bound.frame scopes variables).frame (by simp [leftTask, recordEnd_eq, emit_eq, withoutRecord_eq]) (by simp [leftTask, recordEnd_eq, emit_eq, withoutRecord_eq]))
    beginUnit (.signal (signalName (.begin (startRequest σ)))) none State.root
  exact { formed := formed.1, between := formed.2, quiet := rfl, running := running_batchEnded _ _ _ _ _, compact := both.1, bound := both.2 }

def innerUnit : UnitKey := beginUnit.tokenUnit 0

theorem tokens3 : r3.queuedTokens = r2.queuedTokens.insert innerUnit (.flow ⟨"x"⟩ σ) := by
  have run := settled2.running
  simp only [runningOf, Prod.mk.injEq] at run
  simp [r3, batchEnded, State.queueBatch, journalDraft_eq, leftTask, recordEnd_eq, emit_eq, withoutRecord_eq, openedStart, beginOccurrence_eq, run, startRequest,
    begunStart, innerUnit]

theorem found3 : r3.scopeMap[σ]? = some entryU := by
  rw [← found2]
  simp [r3, batchEnded, queueBatch_grouped_eq, journalDraft_eq, leftTask, recordEnd_eq, emit_eq, withoutRecord_eq, openedStart, beginOccurrence_eq, startRequest]

theorem tokens2 : r2.queuedTokens = r0.queuedTokens.erase enterUnit := by
  have run := settled0.running
  simp only [runningOf, Prod.mk.injEq] at run
  simp [r2, batchEnded, State.queueBatch, journalDraft_eq, enteredBody, signal_eq, enterScope_eq, openedTask, beginOccurrence_eq, takeToken_eq, run]

theorem terminateQueued : r3.queuedTokens[innerUnit]? = some (.flow ⟨"x"⟩ σ) := by rw [tokens3]; exact Std.ExtTreeMap.getElem?_insert_self
theorem catchQueued2 : r3.queuedTokens[catchUnit']? = some (.flow ⟨"c"⟩ State.root) := by
  rw [tokens3, Std.ExtTreeMap.getElem?_insert, ite_cond_eq_false _ _ (by decide +kernel), tokens2]
  exact isFlow_eq (by decide +kernel)

/-! ### The two units there -/

theorem terminates : PlainTerminate ctx2 ⟨"x"⟩ σ ⟨"X"⟩ terminateHeader terminatePayload where
  target := rfl
  found := rfl
  role := rfl
  before := rfl
  unframed := ⟨rfl, rfl⟩
  after := rfl
  outputs := rfl
  runsOn := by decide +kernel
  schedule := rfl
  order := rfl

theorem catches2 : PlainCatch ctx2 ⟨"c"⟩ ⟨"C"⟩ catchHeader catchPayload heard where
  target := rfl
  found := rfl
  role := rfl
  unconditioned := rfl
  before := rfl
  unframed := ⟨rfl, rfl⟩

theorem stood3 : r3.stands σ = true := stands_of settled3.formed (queued_stands settled3.formed terminateQueued)
theorem stoodRoot3 : r3.stands State.root = true := stands_of settled3.formed (queued_stands settled3.formed catchQueued2)

theorem transitions_batchEnded (unit : UnitKey) (cause : Cause) (element : Option ElementId) (owner : ScopeOccurrenceId) (s : State) (k : UnitKey) :
    ({ batchEnded unit cause element owner s with reporting := [] } : State).transitions.contains k = (compare unit k == .eq || s.transitions.contains k) := by
  simp [batchEnded, queueBatch_grouped_eq, journalDraft_eq]

theorem transitions3 : r3.transitions.contains innerUnit = false ∧ r3.transitions.contains catchUnit' = false := by
  have shape : ∀ k, r3.transitions.contains k = (compare beginUnit k == .eq || (compare enterUnit k == .eq || r0.transitions.contains k)) := by
    intro k
    have a : (leftTask (begunStart beginUnit σ) ⟨"x"⟩ (openedStart beginUnit σ r2)).transitions = r2.transitions := by
      simp [leftTask, recordEnd_eq, emit_eq, withoutRecord_eq, openedStart, beginOccurrence_eq, startRequest]
    have b : (enteredBody enterUnit r0).transitions = r0.transitions := by
      simp [enteredBody, signal_eq, enterScope_eq, openedTask, beginOccurrence_eq, takeToken_eq]
    have c := transitions_batchEnded beginUnit (.signal (signalName (.begin (startRequest σ)))) none State.root
      (leftTask (begunStart beginUnit σ) ⟨"x"⟩ (openedStart beginUnit σ r2)) k
    have d := transitions_batchEnded enterUnit (.arrive ⟨"t"⟩) (some ⟨"U"⟩) State.root (enteredBody enterUnit r0) k
    rw [a] at c
    rw [b] at d
    exact c.trans (congrArg (_ || ·) d)
  rw [shape, shape]
  constructor <;> decide +kernel

theorem ranTerminate : ∃ t, tokenUnit Registry.hooks ctx2 innerUnit (.flow ⟨"x"⟩ σ) r3 = .ok t := by
  have staged := tokenUnit_terminate settled3.toResting unmarked2 unoffered2 (by decide +kernel) transitions3.1 (absorbs_token ctx2 beginUnit 0) terminates
    (type_ := "bpmn:EndEvent") rfl stood3
  exact ⟨_, lift_ok.mp staged⟩

theorem ranCatch : ∃ t, tokenUnit Registry.hooks ctx2 catchUnit' (.flow ⟨"c"⟩ State.root) r3 = .ok t := by
  have staged := tokenUnit_catch registered_binds settled3.toResting unmarked2 unoffered2 (by decide +kernel) transitions3.2 catches2
    (type_ := "bpmn:IntermediateCatchEvent") rfl stoodRoot3
  exact ⟨_, lift_ok.mp staged⟩

theorem walked2 {closing : Option ElementId} (closes : SplitClosing terminating ⟨"A"⟩ closing) : Walked terminating (Laws.Flow.branch terminating ⟨"A"⟩ closing ⟨"t"⟩)
    (.enters (.event terminateHeader terminatePayload)) [] := by
  refine .enters (element := innerStart) (chain := []) (.enters (element := .scope scopeHeader scopePayload) (chain := []) (.start ⟨_, ⟨_, rfl, rfl⟩, rfl⟩)
    (.inl ⟨.child rfl ⟨(.head _ : innerStart ∈ [innerStart, .event terminateHeader terminatePayload]), .inl rfl⟩, rfl⟩)) (.inr (.inr ⟨?_, .inl (.blind (.next ⟨⟨"x"⟩, .inl (by decide +kernel), ⟨_, rfl, rfl⟩⟩))⟩))
  rintro ⟨stop, -⟩
  rcases stop with waits | joined
  · rcases waits with ⟨_, _, none_, _⟩ | ⟨_, _, _, none_, _⟩ | ⟨_, _, _, none_, _⟩ <;> cases none_
  · subst joined
    obtain ⟨regions, ⟨_, _, _, depth, closed⟩ | ⟨none_, _⟩⟩ := closes
    · cases depth with
      | zero => exact closed
      | succ depth =>
        obtain ⟨join, header, payload, member, named, gateway, _⟩ := closed
        have none_ : ∀ e ∈ terminating.elements, e.gateway?.isNone = true := by decide +kernel
        have := none_ join member
        rw [gateway] at this
        cases this
    · cases none_

theorem scopes3 : r3.scopeMap = r0.scopeMap.insert σ entryU := by
  rw [← scopes2]
  simp [r3, batchEnded, queueBatch_grouped_eq, journalDraft_eq, leftTask, recordEnd_eq, emit_eq, withoutRecord_eq, openedStart, beginOccurrence_eq, startRequest]

theorem occurrences3 (o : Occurrence) (inside : o ∈ r3.occurrences) : o = begunTask enterUnit ⟨"t"⟩ ⟨"U"⟩ State.root := by
  have none_ : r0.occurrenceMap = ∅ := by
    have : r0.occurrenceMap.isEmpty = true := by decide +kernel
    simpa using this
  have two : r2.occurrenceMap = r0.occurrenceMap.insert (begunTask enterUnit ⟨"t"⟩ ⟨"U"⟩ State.root).id (begunTask enterUnit ⟨"t"⟩ ⟨"U"⟩ State.root) := by
    simp [r2, batchEnded, queueBatch_grouped_eq, journalDraft_eq, enteredBody, signal_eq, enterScope_eq, openedTask, beginOccurrence_eq, takeToken_eq]
  have three : r3.occurrenceMap = (r2.occurrenceMap.insert (begunStart beginUnit σ).id (begunStart beginUnit σ)).erase (begunStart beginUnit σ).id := by
    simp [r3, batchEnded, queueBatch_grouped_eq, journalDraft_eq, leftTask, recordEnd_eq, emit_eq, withoutRecord_eq, openedStart, beginOccurrence_eq, startRequest, begunStart]
  rw [occurrences_eq] at inside
  obtain ⟨k, found⟩ := mem_occurrenceList.mp inside
  rw [three, Std.ExtTreeMap.getElem?_erase] at found
  split at found
  · cases found
  · rw [Std.ExtTreeMap.getElem?_insert] at found
    split at found
    · rename_i a b; exact absurd b a
    · rw [two, none_, Std.ExtTreeMap.getElem?_insert] at found
      split at found
      · exact (Option.some.inj found).symm
      · simp at found

theorem holders3 (holder : ScopeOccurrence) (inside : holder ∈ r3.scopes) :
    (holder.id = State.root ∧ holder.element = none) ∨ holder = entryU := by
  rw [scopes_eq] at inside
  obtain ⟨k, found⟩ := mem_scopeList.mp inside
  rw [scopes3, Std.ExtTreeMap.getElem?_insert] at found
  split at found
  · exact .inr (Option.some.inj found).symm
  · refine .inl ?_
    have all : r0.scopeMap.toList.all (fun x => decide (x.2.id = State.root) && x.2.element.isNone) = true := by decide +kernel
    have := List.all_eq_true.mp all (k, holder) (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr found)
    simpa using this

theorem placedRoot {id : ElementId} (top : ∃ element ∈ terminating.children none, element.header.id = id) : PlacedAt terminating r3 State.root id :=
  fun holder inside named => by
    rcases holders3 holder inside with ⟨_, none_⟩ | rfl
    · exact .lies (.top none_ top)
    · exact absurd named inner_ne

theorem signals3 : allSignals r3 = [] := by
  have run := settled3.running
  have run2 := settled2.running
  simp only [runningOf, Prod.mk.injEq] at run run2
  have empty : r3.queuedSignals = r2.queuedSignals.erase beginUnit := by
    simp [r3, batchEnded, State.queueBatch, journalDraft_eq, leftTask, recordEnd_eq, emit_eq, withoutRecord_eq, openedStart, beginOccurrence_eq, run2, startRequest]
  have none_ : r2.queuedSignals.erase beginUnit = ∅ := by
    rw [signals2]
    exact Std.ExtTreeMap.ext_getElem? fun k => by simp
  simp [allSignals, empty, none_, run]

theorem tokensAll3 (token : Token) (inside : token ∈ allQueuedTokens r3) :
    token = .flow ⟨"x"⟩ σ ∨ token = .flow ⟨"c"⟩ State.root := by
  have run := settled3.running
  simp only [runningOf, Prod.mk.injEq] at run
  simp only [allQueuedTokens, run, List.append_nil] at inside
  obtain ⟨⟨k, _⟩, member, rfl⟩ := List.mem_map.mp inside
  have found := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp member
  rw [tokens3, Std.ExtTreeMap.getElem?_insert] at found
  split at found
  · exact .inl (Option.some.inj found).symm
  · rw [tokens2, Std.ExtTreeMap.getElem?_erase] at found
    split at found
    · cases found
    · rename_i _ other
      have all : r0.queuedTokens.toList.all (fun x => decide (compare enterUnit x.1 = .eq) || isFlow ⟨"c"⟩ State.root (some x.2)) = true := by decide +kernel
      have := List.all_eq_true.mp all _ (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr found)
      rcases Bool.or_eq_true _ _ ▸ this with same | flows
      · exact absurd (of_decide_eq_true same) other
      · exact .inr (Option.some.inj (isFlow_eq flows))

theorem nests3 : Nests terminating r3 := by
  refine ⟨fun child inside holder held linked => ?_, ⟨fun holder inside named => ?_, fun o inside => ?_, fun f scope inside target found => ?_,
    fun request queued => ?_, fun element scope leave writes rule inside => ?_⟩⟩
  · rcases holders3 child inside with ⟨named, _⟩ | rfl
    · rw [ScopeOccurrence.parent, named] at linked; cases linked
    · refine ⟨rfl, rfl, ?_⟩
      have : holder.id = State.root := by
        have : entryU.parent = some State.root := rfl
        rw [this] at linked; exact (Option.some.inj linked).symm
      exact placedRoot ⟨.scope scopeHeader scopePayload, .tail _ (.head _), rfl⟩ holder held this
  · rcases holders3 holder inside with ⟨_, none_⟩ | rfl
    · exact none_
    · exact absurd named inner_ne
  · rw [occurrences3 o inside]
    exact placedRoot ⟨.scope scopeHeader scopePayload, .tail _ (.head _), rfl⟩
  · rcases tokensAll3 _ inside with same | same <;> cases same <;> cases found
    · intro holder member named
      rcases holders3 holder member with ⟨rooted, _⟩ | rfl
      · exact absurd (named.symm.trans rooted) inner_ne
      · exact .lies (.inside (x := ⟨"U"⟩) rfl rfl)
    · exact placedRoot ⟨.event catchHeader catchPayload, .tail _ (.tail _ (.head _)), rfl⟩
  · rcases queued with signal | token
    · rw [signals3] at signal; cases signal
    · rcases tokensAll3 _ token with same | same <;> cases same
  · rw [signals3] at inside; cases inside

/-- **Every premise of `terminate_catch_commute` holds** at a state a run of an admitted program reaches: the theorem, applied. -/
theorem terminate_catch_witness : ∃ t t' x,
    tokenUnit Registry.hooks ctx2 innerUnit (.flow ⟨"x"⟩ σ) r3 = .ok t ∧
    tokenUnit Registry.hooks ctx2 catchUnit' (.flow ⟨"c"⟩ State.root) r3 = .ok t' ∧
    tokenUnit Registry.hooks ctx2 catchUnit' (.flow ⟨"c"⟩ State.root) t = .ok x ∧
    tokenUnit Registry.hooks ctx2 innerUnit (.flow ⟨"x"⟩ σ) t' = .ok x := by
  obtain ⟨closing, closes⟩ := closing_of terminating ⟨"A"⟩
  have concurrent : Laws.Flow.Concurrent terminating .split ((Laws.Flow.branch terminating ⟨"A"⟩ closing ⟨"t"⟩).account terminating)
      ((Laws.Flow.branch terminating ⟨"A"⟩ closing ⟨"c"⟩).account terminating) :=
    .split (flow := flow "t" "A" "U") (.head _) (.inr ⟨forkedStart, rfl, .inl rfl⟩) (.inl ⟨forkedStart, rfl, by decide +kernel⟩) (by decide +kernel) closes .paths
  obtain ⟨t, ran⟩ := ranTerminate
  obtain ⟨t', ran'⟩ := ranCatch
  obtain ⟨-, x, one, other⟩ := terminate_catch_commute (declared_input terminating none (.start given)) (apart_of_admit terminating_admitted rfl)
    unmarked2 (unconditional_of (by decide +kernel) (by decide +kernel))
    (Laws.AdmissionRegistry.ilNested_of_admit terminating_admitted fun _ => Laws.Step.activity?_scope?) concurrent terminates catches2
    (walked2 closes) (.start ⟨_, ⟨_, rfl, rfl⟩, rfl⟩) (typeD := "bpmn:EndEvent") (typeE := "bpmn:IntermediateCatchEvent") rfl rfl settled3 nests3
    (p := beginUnit) (q := input0) (i := 0) (j := 1) (by decide +kernel) terminateQueued catchQueued2 found3
    (.root (root := ⟨"U"⟩) (element := .scope scopeHeader scopePayload) rfl rfl rfl fun _ => rfl) ran ran'
  exact ⟨t, t', x, ran, ran', one, other⟩

/-- **The provenance the hook laws hand over does not place work by element.** `Laws.Flow.Anchored` lets the Sub-Process that a
scope occurrence was entered for anchor there the target of a flow that leaves the Sub-Process, which lies one level out: at a
state a run reaches, a begin so anchored breaks `Nests`. The lane it was stated for reads processes only. -/
theorem anchored_unplaced : ¬ Proofs.Frame.FrameAlongside terminating (Nests terminating) := fun alongside => by
  have kept := alongside.signalBegin r3 { element := ⟨"E1"⟩, scope := σ } settled3.formed ?_ ⟨?_, ?_, ?_⟩ nests3
  · have queued : Queued (r3.signal (.begin { element := ⟨"E1"⟩, scope := σ })) { element := ⟨"E1"⟩, scope := σ } :=
      .inl (by rw [signal_eq]; simp [allSignals])
    have placed := (kept.2.queued _ queued).1 entryU (by rw [signal_eq]; exact (by rw [scopes_eq]; exact mem_scopeList.mpr ⟨_, found3⟩ : entryU ∈ r3.scopes)) rfl
    have outside : ilParent terminating ⟨"E1"⟩ = none := rfl
    rcases placed with lies | ⟨parent, _⟩
    · cases lies with
      | root none_ => cases none_
      | top none_ => cases none_
      | inside held parent => rw [outside] at parent; cases parent
      | self held => exact absurd held (by decide)
      | called instance_ => cases instance_
    · rw [outside] at parent; cases parent
  · exact .inl ⟨fun _ named => (by cases named), fun _ named => (by cases named)⟩
  · exact ⟨⟨"U"⟩, .inr (.inr (.inr (.inr (.inl ⟨⟨"t2"⟩, .inl ⟨_, rfl, .inl (.head _)⟩, rfl⟩)))), .inl (.inr (.inl ⟨entryU, by rw [scopes_eq]; exact mem_scopeList.mpr ⟨_, found3⟩, rfl, .inr ⟨rfl, rfl⟩⟩))⟩
  · intro o member named; cases named
  · intro f named; cases named

end Kernel.Proofs.Concurrency.Equal.Witness
