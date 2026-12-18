module

public import Kernel.Proofs.Concurrency.EqualDrains
public import Kernel.Proofs.Concurrency.EqualKind
public import Kernel.Proofs.Concurrency.EqualLawful
public import Kernel.Proofs.Concurrency.EqualWitness
import all Kernel.Proofs.Concurrency.EqualWitness
import all Kernel.Laws.Step.Ran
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

/-! # Spike: every hypothesis of the composition, at once, at a closure of an admitted program

A parallel split reaches two catches. The closure's states are computed, so nothing is assumed: the ghost rule's births, the split's
fan-out among them, the keys, and the catches as kinds hold together, and the closure's schedules agree. -/

namespace Kernel.Proofs.Concurrency.Equal.Witness

open Kernel Kernel.Step Kernel.Laws.State Kernel.Laws.Step Kernel.Proofs.Concurrency.Ghost Kernel.Proofs.Concurrency.Paired Kernel.Proofs.Concurrency.Bridge

@[expose] public section


def hears (n : String) : Subscription := { trigger := .signal { signalRef := some (signal n), name := some (.literal n) } }
def waitsOn (id f out n : String) : EventPayload := { role := .catch (hears n), placement := .intermediate, incoming := [⟨f⟩], outgoing := [⟨out⟩] }
def forkElement : Element := .gateway (header "S" "bpmn:ParallelGateway") { kind := .parallel, incoming := [⟨"s"⟩], outgoing := [⟨"c"⟩, ⟨"e"⟩] }
def firstHeader : Header := header "C" "bpmn:IntermediateCatchEvent"
def otherHeader : Header := header "D" "bpmn:IntermediateCatchEvent"
def firstPayload : EventPayload := waitsOn "C" "c" "c2" "a"
def otherPayload : EventPayload := waitsOn "D" "e" "e2" "b"

/-- A split into a catch of `a` and a catch of `b`. -/
def catching : Program := {
  identity, options
  elements := [startElement, forkElement, .event firstHeader firstPayload, .event otherHeader otherPayload, finish "E1" "c2", finish "E2" "e2"]
  flows := [flow "s" "A" "S", flow "c" "S" "C", flow "e" "S" "D", flow "c2" "C" "E1", flow "e2" "D" "E2"] }

theorem catching_admitted : AdmissionRegistry.admit catching = none := by decide +kernel

def ctx' : Ctx := ctxOf catching

/-! ## The closure's states -/

theorem opens : (opening catching ⟨"A"⟩).toOption.isSome = true := by decide +kernel
def q0 : State := { got _ opens with reporting := [] }
def key0 : UnitKey := input0.tokenUnit 0
def keyC : UnitKey := key0.tokenUnit 0
def keyD : UnitKey := key0.tokenUnit 1
def fireAt (key : UnitKey) (s : State) : Option (Except Failure (List UnitKey × State)) := fire Registry.hooks ctx' none (.token key) s
theorem splits : fired? (fireAt key0 q0) = true := by decide +kernel
def q1 : State := (hit _ splits).2
theorem catchesC : fired? (fireAt keyC q1) = true := by decide +kernel
def qC : State := (hit _ catchesC).2
theorem catchesD : fired? (fireAt keyD q1) = true := by decide +kernel
def qD : State := (hit _ catchesD).2
theorem catchesCD : fired? (fireAt keyD qC) = true := by decide +kernel
def qCD : State := (hit _ catchesCD).2
theorem catchesDC : fired? (fireAt keyC qD) = true := by decide +kernel
def qDC : State := (hit _ catchesDC).2

/-- Where the closure stands: before the split, at both catches, at one, or past both in either order. -/
inductive Stage where
  | start | both | afterC | afterD | afterCD | afterDC

def Stage.state : Stage → State
  | .start => q0 | .both => q1 | .afterC => qC | .afterD => qD | .afterCD => qCD | .afterDC => qDC

def Stage.todo : Stage → List (UnitKey × String)
  | .start => [(key0, "s")] | .both => [(keyC, "c"), (keyD, "e")] | .afterC => [(keyD, "e")] | .afterD => [(keyC, "c")] | .afterCD | .afterDC => []

inductive Next : Stage → UnitKey → Stage → Prop where
  | split : Next .start key0 .both
  | c : Next .both keyC .afterC
  | d : Next .both keyD .afterD
  | cd : Next .afterC keyD .afterCD
  | dc : Next .afterD keyC .afterDC

/-- The tokens a state holds, and no other work. -/
def holding (todo : List (UnitKey × String)) (s : State) : Bool :=
  s.queuedTokens.toList.all (fun x => todo.any fun y => decide (x.1 = y.1) && isFlow ⟨y.2⟩ State.root (some x.2)) &&
    todo.all (fun y => isFlow ⟨y.2⟩ State.root s.queuedTokens[y.1]?) && s.queuedSignals.isEmpty && (idleChecks s).isEmpty && s.status.isRunning &&
    (fire Registry.hooks ctx' none .finish s).isNone && s.slots.parkedIndex.isEmpty

/-- What every state of the closure holds that the composition asks. -/
def sound (s : State) : Bool :=
  idleParts s && compacted s && s.scopeMap.toList.all (fun x => s.variables.contains x.1) &&
    s.scopeMap.toList.all (fun x => decide (x.1 = State.root) && decide (x.2.id = State.root) && x.2.element.isNone) &&
    s.occurrenceMap.toList.all (fun x => decide (x.2.scope = State.root) && (catching.children none).any (fun e => decide (e.header.id = x.2.element))) &&
    s.queuedTokens.toList.all (fun x => !s.transitions.contains x.1 && decide (x.1 ≠ .ofRoot .seed)) && s.reporting.isEmpty

theorem holds_ (stage : Stage) : holding stage.todo stage.state = true := by cases stage <;> decide +kernel
theorem sound_ (stage : Stage) : sound stage.state = true := by cases stage <;> decide +kernel

/-! ## Its units -/

variable {stage next : Stage} {d : Option UnitKey} {unit : ClosureUnit} {keys : List UnitKey} {key : UnitKey} {after : State} {x y : Item}

theorem queues {token : Token} (queued : stage.state.queuedTokens[key]? = some token) : ∃ f, (key, f) ∈ stage.todo ∧ token = .flow ⟨f⟩ State.root := by
  have all := holds_ stage
  simp only [holding, Bool.and_eq_true] at all
  have := List.all_eq_true.mp all.1.1.1.1.1.1 (key, token) (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr queued)
  obtain ⟨⟨k, f⟩, member, both⟩ := List.any_eq_true.mp this
  simp only [Bool.and_eq_true, decide_eq_true_eq] at both
  exact ⟨f, both.1 ▸ member, Option.some.inj (isFlow_eq both.2)⟩

theorem queued_ {f : String} (member : (key, f) ∈ stage.todo) : stage.state.queuedTokens[key]? = some (.flow ⟨f⟩ State.root) := by
  have all := holds_ stage
  simp only [holding, Bool.and_eq_true] at all
  exact isFlow_eq (List.all_eq_true.mp all.1.1.1.1.1.2 _ member)

theorem unsignalled (stage : Stage) (key : UnitKey) : stage.state.queuedSignals[key]? = none := by
  have all := holds_ stage
  simp only [holding, Bool.and_eq_true] at all
  rw [Std.ExtTreeMap.isEmpty_iff.mp all.1.1.1.1.2]; simp

theorem unidle (stage : Stage) : idleChecks stage.state = [] := by
  have all := holds_ stage
  simp only [holding, Bool.and_eq_true] at all
  exact List.isEmpty_iff.mp all.1.1.1.2

theorem active_token (active : Active stage.state x) : ∃ key f, x = .token key ∧ (key, f) ∈ stage.todo := by
  cases x with
  | parked => exact active.elim
  | signal key => obtain ⟨_, queued⟩ := active; rw [unsignalled] at queued; cases queued
  | idle => obtain ⟨⟨_, listed, _⟩, -⟩ := active; rw [unidle] at listed; cases listed
  | token key => obtain ⟨_, queued⟩ := active; obtain ⟨f, member, _⟩ := queues queued; exact ⟨key, f, rfl, member⟩

theorem token_active {f : String} (member : (key, f) ∈ stage.todo) : Active stage.state (.token key) := ⟨_, queued_ member⟩

theorem ran_next {token : Token} (queued : stage.state.queuedTokens[key]? = some token) (ran : unitRun Registry.hooks ctx' (.token key token) stage.state = .ok after) :
    ∃ next : Stage, Next stage key next ∧ after = next.state := by
  have known : ∀ {token key s} (fires : fired? (fireAt key s) = true), s.queuedTokens[key]? = some token → unitRun Registry.hooks ctx' (.token key token) s = .ok (hit _ fires).2 := by
    intro token key s fires queued
    obtain ⟨work, enabled, named, ran⟩ := work_of_fire (hit_ok _ fires) rfl
    cases work with
    | signal | idle => cases named
    | token other found =>
      cases named
      obtain rfl := Option.some.inj ((mem_enabledUnits enabled).1.symm.trans queued)
      exact ran
  have done : ∀ {next : Stage}, Next stage key next → unitRun Registry.hooks ctx' (.token key token) stage.state = .ok next.state → ∃ next : Stage, Next stage key next ∧ after = next.state :=
    fun goes found => ⟨_, goes, Except.ok.inj (ran.symm.trans found)⟩
  obtain ⟨f, member, rfl⟩ := queues queued
  cases stage <;> simp only [Stage.todo, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at member
  · obtain ⟨rfl, rfl⟩ := member; exact done .split (known splits queued)
  · rcases member with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact done .c (known catchesC queued)
    · exact done .d (known catchesD queued)
  · obtain ⟨rfl, rfl⟩ := member; exact done .cd (known catchesCD queued)
  · obtain ⟨rfl, rfl⟩ := member; exact done .dc (known catchesDC queued)

theorem unrounded (stage : Stage) : fire Registry.hooks ctx' d .round stage.state = none := by
  have all := holds_ stage
  simp only [holding, Bool.and_eq_true] at all
  have empty : readyJoins Registry.hooks ctx' stage.state = .ok [] := by
    rw [readyJoins_def, offerKeys_invariant (by rfl), joinSlots_def, Std.ExtTreeMap.isEmpty_iff.mp all.2]
    simp [ParkedIndex.buckets, ParkedIndex.bucketsAbove, keepRuns, roundOf]
  simp [fire, empty]

theorem unfinished (stage : Stage) : fire Registry.hooks ctx' d .finish stage.state = none := by
  have all := holds_ stage
  simp only [holding, Bool.and_eq_true] at all
  have undrained : enabledUnits stage.state d (idleChecks stage.state) = enabledUnits stage.state none (idleChecks stage.state) := by
    have none_ : stage.state.queuedSignals = ∅ := Std.ExtTreeMap.isEmpty_iff.mp all.1.1.1.1.2
    cases d <;> simp [enabledUnits, none_]
  have := Option.isNone_iff_eq_none.mp all.1.2
  unfold fire at this ⊢
  rw [undrained]; exact this

/-- What the closure fires from a stage is a token, and leads to the next. -/
theorem fires_next (fired : fire Registry.hooks ctx' d unit stage.state = some (.ok (keys, after))) :
    ∃ key next, unit = .token key ∧ Next stage key next ∧ after = next.state := by
  cases unit with
  | round => rw [unrounded] at fired; cases fired
  | finish => rw [unfinished] at fired; cases fired
  | signal key => obtain ⟨_, queued⟩ := live_of_fire fired rfl; rw [unsignalled] at queued; cases queued
  | idle => obtain ⟨_, listed, _⟩ := live_of_fire fired rfl; rw [unidle] at listed; cases listed
  | token key =>
    obtain ⟨work, enabled, named, ran⟩ := work_of_fire fired rfl
    cases work with
    | signal | idle => cases named
    | token other found =>
      cases named
      obtain ⟨next, goes, same⟩ := ran_next (mem_enabledUnits enabled).1 ran
      exact ⟨_, next, rfl, goes, same⟩

/-- A state of the closure. -/
def Stands (s : State) : Prop := ∃ stage : Stage, s = stage.state

theorem reaches_stands {log log' : RunLog} {d d' : Option UnitKey} {s a : State} (stands : Stands s) (reach : Concurrency.Reaches Registry.hooks ctx' d log s d' log' a) : Stands a := by
  induction reach with
  | refl => exact stands
  | step _ fired _ ih =>
    obtain ⟨_, rfl⟩ := stands
    obtain ⟨_, next, _, _, same⟩ := fires_next fired
    exact ih ⟨next, same⟩

/-! ## What each state holds -/

theorem opened' : OpensAttempt Registry.hooks catching (.start given) (got _ opens) :=
  opens_of (fired := got _ (by decide +kernel : (Registry.hooks.startsFired (ctxOf catching) given).toOption.isSome = true)) (got_ok _ _)
    (ok_of (by decide +kernel)) (got_ok _ _)

theorem running (stage : Stage) : stage.state.status = .running := by
  have all := holds_ stage
  simp only [holding, Bool.and_eq_true] at all
  exact stillRuns all.1.1.2

theorem stage_reached (stage : Stage) : ∃ d log, Concurrency.Reaches Registry.hooks ctx' none (RunLog.record {} input0) q0 d log stage.state := by
  have goes : ∀ {stage : Stage} {key} (fires : fired? (fireAt key stage.state) = true), (∃ log, Concurrency.Reaches Registry.hooks ctx' none (RunLog.record {} input0) q0 none log stage.state) →
      ∃ log, Concurrency.Reaches Registry.hooks ctx' none (RunLog.record {} input0) q0 none log (hit _ fires).2 :=
    fun {stage _} fires ⟨_, reach⟩ => ⟨_, reaches_snoc reach (running stage) (hit_ok _ fires)⟩
  have start : ∃ log, Concurrency.Reaches Registry.hooks ctx' none (RunLog.record {} input0) q0 none log Stage.start.state := ⟨_, .refl _ _ _⟩
  have both := goes (stage := .start) splits start
  cases stage with
  | start => exact ⟨_, start⟩
  | both => exact ⟨_, both⟩
  | afterC => exact ⟨_, goes (stage := .both) catchesC both⟩
  | afterD => exact ⟨_, goes (stage := .both) catchesD both⟩
  | afterCD => exact ⟨_, goes (stage := .afterC) catchesCD (goes (stage := .both) catchesC both)⟩
  | afterDC => exact ⟨_, goes (stage := .afterD) catchesDC (goes (stage := .both) catchesD both)⟩

theorem settled_ (stage : Stage) : Settled catching stage.state := by
  have opened := opens_formed opened'
  obtain ⟨_, _, reach⟩ := stage_reached stage
  have all := sound_ stage
  simp only [sound, Bool.and_eq_true] at all
  exact settled_of (Proofs.Step.reaches_wellFormed reach opened.1 opened.2) all.2 all.1.1.1.1.1.1 all.1.1.1.1.1.2 all.1.1.1.1.2

theorem holders_ {scope : ScopeOccurrenceId} {holder : ScopeOccurrence} (found : stage.state.scopeMap[scope]? = some holder) :
    scope = State.root ∧ holder.id = State.root ∧ holder.element = none := by
  have all := sound_ stage
  simp only [sound, Bool.and_eq_true] at all
  have := List.all_eq_true.mp all.1.1.1.2 (scope, holder) (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr found)
  simpa [and_assoc] using this

theorem nests_ (stage : Stage) : Nests catching stage.state := by
  have holder_ : ∀ holder ∈ stage.state.scopes, holder.id = State.root ∧ holder.element = none := fun holder inside => by
    rw [scopes_eq] at inside
    obtain ⟨_, found⟩ := mem_scopeList.mp inside
    exact (holders_ found).2
  have placed : ∀ {id : ElementId}, (∃ element ∈ catching.children none, element.header.id = id) → PlacedAt catching stage.state State.root id :=
    fun top holder inside _ => .lies (.top (holder_ holder inside).2 top)
  have run := (settled_ stage).running
  simp only [runningOf, Prod.mk.injEq] at run
  have signals : allSignals stage.state = [] := by
    have all := holds_ stage
    simp only [holding, Bool.and_eq_true] at all
    simp [allSignals, run, Std.ExtTreeMap.isEmpty_iff.mp all.1.1.1.1.2]
  have tokens : ∀ token ∈ allQueuedTokens stage.state, ∃ key f, (key, f) ∈ stage.todo ∧ token = .flow ⟨f⟩ State.root := by
    intro token inside
    simp only [allQueuedTokens, run, List.append_nil] at inside
    obtain ⟨x, member, rfl⟩ := List.mem_map.mp inside
    obtain ⟨f, member, same⟩ := queues (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp member)
    exact ⟨_, f, member, same⟩
  refine ⟨fun child inside holder held linked => ?_, ⟨fun holder inside named => (holder_ holder inside).2, fun o inside => ?_,
    fun f scope inside target found => ?_, fun request queued => ?_, fun element scope leave writes rule inside => ?_⟩⟩
  · rw [ScopeOccurrence.parent, (holder_ child inside).1] at linked; cases linked
  · rw [occurrences_eq] at inside
    obtain ⟨_, found⟩ := mem_occurrenceList.mp inside
    have all := sound_ stage
    simp only [sound, Bool.and_eq_true] at all
    have := List.all_eq_true.mp all.1.1.2 (_, o) (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr found)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    rw [this.1]
    obtain ⟨e, member, same⟩ := List.any_eq_true.mp this.2
    exact placed ⟨e, member, of_decide_eq_true same⟩
  · obtain ⟨_, f, member, same⟩ := tokens _ inside
    cases same
    have flows : f = "s" ∨ f = "c" ∨ f = "e" := by
      cases stage <;> simp only [Stage.todo, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at member <;>
        first | exact .inl member.2 | exact .inr (.inl member.2) | exact .inr (.inr member.2) | exact member.elim (fun h => .inr (.inl h.2)) fun h => .inr (.inr h.2)
    rcases flows with rfl | rfl | rfl <;> cases found
    · exact placed ⟨forkElement, .tail _ (.head _), rfl⟩
    · exact placed ⟨.event firstHeader firstPayload, .tail _ (.tail _ (.head _)), rfl⟩
    · exact placed ⟨.event otherHeader otherPayload, .tail _ (.tail _ (.tail _ (.head _))), rfl⟩
  · rcases queued with signal | token
    · rw [signals] at signal; cases signal
    · obtain ⟨_, _, _, same⟩ := tokens _ token; cases same
  · rw [signals] at inside; cases inside

theorem fit_ (s : State) (stands : Stands s) : Fit ctx'.program s := by
  obtain ⟨stage, rfl⟩ := stands
  exact ⟨settled_ stage, (nests_ stage).1, fun _ _ _ _ _ one two _ _ => (holders_ one).1.trans (holders_ two).1.symm⟩

theorem kinds_ : UnitKind ctx' Stands (Catching ctx') := by
  refine catching_kind fit_ (declared_input catching none (.start given)) (unmarked_of catching_admitted rfl) (unoffered_of (unconditional_of (by decide +kernel) (by decide +kernel)))
    (fun _ ⟨stage, same⟩ => same ▸ nests_ stage) ?_ ?_
  · rintro _ ⟨stage, rfl⟩ key token queued
    have all := sound_ stage
    simp only [sound, Bool.and_eq_true] at all
    have := List.all_eq_true.mp all.1.2 (key, token) (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr queued)
    simpa using this
  · rintro _ t key token ⟨stage, rfl⟩ queued ran
    obtain ⟨next, _, same⟩ := ran_next queued ran
    exact ⟨next, same⟩

end

/-! ## The ghost: the split's fan-out -/

section Ghost

variable {stage next : Stage} {d : Option UnitKey} {unit : ClosureUnit} {keys : List UnitKey} {key : UnitKey} {after : State} {x y : Item}
variable {closing : Option ElementId} (closes : Laws.Flow.SplitClosing catching ⟨"S"⟩ closing)

theorem forks' : Laws.Flow.Forks catching ⟨"S"⟩ := .inr ⟨forkElement, rfl, .inr ⟨_, _, rfl, .inl rfl⟩⟩

theorem leaves (f : FlowId) : Laws.Flow.Leaving catching ⟨"S"⟩ f → ∃ flow ∈ catching.flows, flow.id = f ∧ flow.source = ⟨"S"⟩ := by
  rintro (⟨element, found, inside⟩ | ⟨none_, _⟩)
  · cases found
    cases inside with
    | head => exact ⟨flow "c" "S" "C", .tail _ (.head _), rfl, rfl⟩
    | tail _ inside =>
      cases inside with
      | head => exact ⟨flow "e" "S" "D", .tail _ (.tail _ (.head _)), rfl, rfl⟩
      | tail _ inside => cases inside
  · cases none_

def split' : FanOut ctx'.program := splitFan catching ⟨"S"⟩ closing forks' closes leaves
def branchC : Branch ctx'.program := { fan := split' closes, origin := key0, tag := .flow ⟨"c"⟩, queued := .inl ⟨forkElement, rfl, .head _⟩ }
def branchD : Branch ctx'.program := { fan := split' closes, origin := key0, tag := .flow ⟨"e"⟩, queued := .inl ⟨forkElement, rfl, .tail _ (.head _)⟩ }

open Classical in
/-- The two tokens the split queues are its two branches; nothing else fans out here. -/
noncomputable def fans' : Fans ctx'.program where
  ext _ unit _ _ y := if unit = .token key0 then (if y = .token keyC then [branchC closes] else if y = .token keyD then [branchD closes] else []) else []
  own _ _ _ _ tail := tail = []
  goes _ _ _ _ := ⟨[], rfl⟩

/-- No group stands: the closure enters no Scope and begins no instance or compensation. -/
def groupless : Groups := { owed := fun _ _ => False, within := fun _ _ _ => False, covers := fun _ _ _ => False }

/-- What the witness's rule starts from and does where a unit runs no item; `gathered` reads no birth of it. -/
def base' : Rule ctx'.program where
  start _ x l := x = .token key0 ∧ l = []
  birth _ _ _ _ _ := { born := fun _ => False, keep := fun _ _ => 0, ext := fun _ => [], rerooted := fun _ => False, roots := fun _ _ => False }
  rest _ _ _ g := g

noncomputable def rule' : Rule ctx'.program := gathered (fans' closes) base'
@[expose] public def log0 : RunLog := RunLog.record {} input0

theorem held_active {s : State} : groupless.Held s x ↔ Active s x := ⟨fun held => held.elim id False.elim, .inl⟩

theorem keys_apart : key0 ≠ keyC ∧ key0 ≠ keyD ∧ keyC ≠ keyD := by decide +kernel

theorem siblings : (branchC closes).Sibling (branchD closes) ∧ ¬ (branchC closes).Ordered (branchD closes) := ⟨⟨rfl, rfl, fun same => absurd (Tag.flow.inj (show (Tag.flow ⟨"c"⟩) = .flow ⟨"e"⟩ from same)) (by decide)⟩, fun ordered => ordered.elim id id⟩

theorem covers_ {f out n id : String} {header : Header} (queued : stage.state.queuedTokens[key]? = some (.flow ⟨f⟩ State.root)) (below : ∃ parent : UnitKey, ∃ index, key = parent.tokenUnit index)
    (plain : PlainCatch ctx' ⟨f⟩ ⟨id⟩ header (waitsOn id f out n) (hears n)) (typed : ctx'.program.sourceType? ⟨id⟩ = some header.sourceType)
    (found : catching.element? ⟨id⟩ = some (.event header (waitsOn id f out n))) (target : catching.target? ⟨f⟩ = some ⟨id⟩) (named : header.id = ⟨id⟩) :
    Covering (fun _ : Unit => Catching ctx') stage.state ((Laws.Flow.branch catching ⟨"S"⟩ closing ⟨f⟩).account catching) (.token key) := by
  obtain ⟨parent, index, rfl⟩ := below
  have walked : Laws.Flow.Walked catching (Laws.Flow.branch catching ⟨"S"⟩ closing ⟨f⟩) (.enters (.event header (waitsOn id f out n))) [] := .start ⟨_, ⟨_, target, found⟩, rfl⟩
  exact ⟨(), .token _ (.flow ⟨f⟩ State.root), _, rfl, parent, index, ⟨f⟩, State.root, ⟨id⟩, header, _, _, _, ⟨plain, typed⟩, ⟨rfl, rfl, queued⟩,
    fun _ => catch_sound plain.role walked named State.root, .inl ⟨.event header (waitsOn id f out n), named, walked⟩⟩

theorem coversC (queued : stage.state.queuedTokens[keyC]? = some (.flow ⟨"c"⟩ State.root)) :
    Covering (fun _ : Unit => Catching ctx') stage.state ((branchC closes).against (branchD closes)) (.token keyC) :=
  covers_ (id := "C") (header := firstHeader) (out := "c2") (n := "a") queued ⟨_, _, rfl⟩
    { target := rfl, found := rfl, role := rfl, unconditioned := rfl, before := rfl, unframed := ⟨rfl, rfl⟩ } rfl rfl rfl rfl

theorem coversD (queued : stage.state.queuedTokens[keyD]? = some (.flow ⟨"e"⟩ State.root)) :
    Covering (fun _ : Unit => Catching ctx') stage.state ((branchD closes).against (branchC closes)) (.token keyD) :=
  covers_ (id := "D") (header := otherHeader) (out := "e2") (n := "b") queued ⟨_, _, rfl⟩
    { target := rfl, found := rfl, role := rfl, unconditioned := rfl, before := rfl, unframed := ⟨rfl, rfl⟩ } rfl rfl rfl rfl

/-- The catches are sorted: one kind, whose work and key the state gives. -/
theorem sorted_ : Sorted fun _ : Unit => Catching ctx' := by
  rintro _ _ _ _ s _ _ _ _ ⟨_, _, _, _, _, _, _, _, _, _, ⟨rfl, rfl, queued⟩, _⟩ ⟨_, _, _, _, _, _, _, _, _, _, ⟨rfl, rfl, queued'⟩, _⟩ same
  simp only [itemAt, Item.token.injEq] at same
  rw [same] at queued ⊢
  cases Option.some.inj (queued.symm.trans queued')
  exact ⟨rfl, rfl, rfl⟩

theorem Next.consumed (goes : Next stage key next) : (∃ f, (key, f) ∈ stage.todo) ∧ ¬ ∃ f, (key, f) ∈ next.todo := by
  have := keys_apart
  cases goes <;> simp_all [Stage.todo, Ne.symm] <;> grind

theorem Next.new (goes : Next stage key next) {k : UnitKey} {f : String} (member : (k, f) ∈ next.todo) : (k, f) ∈ stage.todo ∨ (stage = .start ∧ key = key0 ∧ next = .both) := by
  cases goes <;> simp_all [Stage.todo]

theorem Next.later (goes : Next stage key next) : next ≠ .start := by cases goes <;> intro same <;> cases same

/-- The split's birth: it is spent, and its two tokens part at its fan-out. -/
theorem turn_ {g : Lineage ctx'.program} (goes : Next stage key next) : Turn groupless groupless (Covering fun _ : Unit => Catching ctx') (fans' closes) d (.token key) stage.state next.state (.token key) g where
  consumed := ⟨let ⟨_, member⟩ := goes.consumed.1; token_active member, fun held => by
    obtain ⟨k, f, same, member⟩ := active_token (held_active.mp held)
    cases same
    exact goes.consumed.2 ⟨f, member⟩⟩
  stays := fun _ _ held _ => held_active.mp held
  kept := by
    rintro x account held held' (⟨_, covered⟩ | ⟨not, _⟩)
    · refine .inl ⟨held_active.mp held', ?_⟩
      obtain ⟨_, _, _, rfl, parent, index, _, _, _, _, _, _, _, plain, ⟨rfl, rfl, queued⟩, rest⟩ := covered
      obtain ⟨token, queued'⟩ := held_active.mp held'
      obtain ⟨f, member, rfl⟩ := queues queued'
      rcases goes.new member with before | ⟨rfl, rfl, rfl⟩
      · cases Option.some.inj ((queued_ before).symm.trans queued)
        exact ⟨(), _, _, rfl, parent, index, _, _, _, _, _, _, _, plain, ⟨rfl, rfl, queued'⟩, rest⟩
      · obtain ⟨_, same, _⟩ := queues queued
        have := keys_apart
        simp_all [Stage.todo]
    · exact absurd (held_active.mp held) not
  lies := by
    rintro x account new held ⟨_, _, _, same, _, _, _, _, _, _, _, _, _, ⟨plain, _⟩, ⟨rfl, rfl, queued⟩, _⟩
    exfalso
    obtain ⟨k, f, rfl, member⟩ := active_token (held_active.mp held)
    rcases goes.new member with before | ⟨rfl, rfl, rfl⟩
    · exact new (held_active.mpr (token_active before))
    · simp only [itemAt, Item.token.injEq] at same
      rw [same] at queued
      obtain ⟨f, member, named⟩ := queues queued
      cases named
      simp only [Stage.todo, List.mem_singleton, Prod.mk.injEq] at member
      obtain ⟨_, rfl⟩ := member
      cases plain.target
      cases plain.found
  clear := fun _ _ _ _ _ _ clear => clear
  outside := fun x z new held was stays _ => by
    obtain ⟨k, f, rfl, member⟩ := active_token (held_active.mp held)
    rcases goes.new member with before | ⟨rfl, rfl, rfl⟩
    · exact absurd (held_active.mpr (token_active before)) new
    · obtain ⟨_, _, rfl, member⟩ := active_token (held_active.mp was)
      obtain ⟨_, _, same, member'⟩ := active_token (held_active.mp stays)
      cases same
      have := keys_apart
      simp_all [Stage.todo]
  mates := fun _ _ _ _ ⟨active, _, _, ⟨_, same, _⟩, _⟩ => by cases same
  forks := fun x y new held new' held' clear => by
    obtain ⟨k, f, rfl, member⟩ := active_token (held_active.mp held)
    obtain ⟨k', f', rfl, member'⟩ := active_token (held_active.mp held')
    rcases goes.new member with before | ⟨rfl, rfl, rfl⟩
    · exact absurd (held_active.mpr (token_active before)) new
    have tail : ∀ {k}, groupless.Held Stage.both.state (.token k) → ¬ groupless.Held Stage.start.state (.token k) →
        Tail (fans' closes) d (.token key0) Stage.start.state Stage.both.state (.token k) ((fans' closes).ext d (.token key0) Stage.start.state Stage.both.state (.token k)) :=
      fun held new => .queued (held_active.mp held) (fun was => new (held_active.mpr was)) id
    have extC : (fans' closes).ext d (.token key0) Stage.start.state Stage.both.state (.token keyC) = [branchC closes] := by simp [fans']
    have extD : (fans' closes).ext d (.token key0) Stage.start.state Stage.both.state (.token keyD) = [branchD closes] := by simp [fans', Ne.symm keys_apart.2.2]
    simp only [Stage.todo, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at member member'
    rcases member with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases member' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd rfl clear.1
    · exact ⟨_, _, [], [], extC ▸ tail held new, extD ▸ tail held' new', (siblings closes).1, fun ordered => absurd ordered (siblings closes).2,
        .inl ⟨held_active.mp held, coversC closes (queued_ (stage := .both) (.head _))⟩, .inl ⟨held_active.mp held', coversD closes (queued_ (stage := .both) (.tail _ (.head _)))⟩⟩
    · exact ⟨_, _, [], [], extD ▸ tail held new, extC ▸ tail held' new', (siblings closes).1.symm, fun ordered => absurd ordered ((siblings closes).1.unordered (siblings closes).2),
        .inl ⟨held_active.mp held, coversD closes (queued_ (stage := .both) (.tail _ (.head _)))⟩, .inl ⟨held_active.mp held', coversC closes (queued_ (stage := .both) (.head _))⟩⟩
    · exact absurd rfl clear.1

theorem derived_stands {d : Option UnitKey} {log : RunLog} {s : State} {g : Lineage ctx'.program}
    (derived : Derived Registry.hooks ctx' (rule' closes) none log0 { q0 with reporting := [] } ((rule' closes).start { q0 with reporting := [] }) d log s g) : Stands s :=
  reaches_stands ⟨.start, rfl⟩ derived.reaches

theorem turns_ : Turns ctx' (fun _ => groupless) (Covering fun _ : Unit => Catching ctx') (fans' closes) base' log0 { q0 with reporting := [] } where
  grouped := fun _ => ⟨fun _ owed => owed.elim, fun _ _ _ _ within => within⟩
  begins := by
    have only : ∀ {x}, Active q0 x → x = .token key0 := fun active => by
      obtain ⟨k, f, rfl, member⟩ := active_token (stage := .start) active
      simp only [Stage.todo, List.mem_singleton, Prod.mk.injEq] at member
      rw [member.1]
    exact ⟨fun x active => ⟨[], only active, rfl⟩, fun x y held held' clear => absurd ((only (held_active.mp held)).trans (only (held_active.mp held')).symm) clear.1⟩
  turn := fun derived _ fired named => by
    obtain ⟨_, rfl⟩ := derived_stands closes derived
    obtain ⟨_, next, rfl, goes, rfl⟩ := fires_next fired
    cases named
    exact turn_ closes goes
  rests := fun derived _ fired named => by
    obtain ⟨_, rfl⟩ := derived_stands closes derived
    obtain ⟨_, next, rfl, goes, rfl⟩ := fires_next fired
    cases named

/-- Past its start a trail stands past the split. -/
theorem trail_later {own : Item → Prop} {d d' : Option UnitKey} {log log' : RunLog} {s a : State} {g ga : Lineage ctx'.program} (stands : Stands s)
    (trail : Trail ctx' (rule' closes) own d log s g d' log' a ga) : Stands a ∧ (a = s ∨ ∃ stage : Stage, stage ≠ .start ∧ a = stage.state) := by
  induction trail with
  | refl => exact ⟨stands, .inl rfl⟩
  | snoc _ _ fired _ _ ih =>
    obtain ⟨_, rfl⟩ := ih.1
    obtain ⟨_, next, _, goes, same⟩ := fires_next fired
    exact ⟨⟨next, same⟩, .inr ⟨next, goes.later, same⟩⟩

theorem keys_ : Keys ctx' (fun _ => groupless) (rule' closes) log0 { q0 with reporting := [] } where
  child := fun derived fired _ _ held => by
    obtain ⟨_, rfl⟩ := derived_stands closes derived
    obtain ⟨_, next, _, _, rfl⟩ := fires_next fired
    obtain ⟨_, _, same, _⟩ := active_token (held_active.mp held)
    cases same
  unowed := fun derived _ _ _ _ held => by
    obtain ⟨_, rfl⟩ := derived_stands closes derived
    obtain ⟨_, _, same, _⟩ := active_token (held_active.mp held)
    cases same
  once := fun derived trail _ fired named was gone held => by
    obtain ⟨⟨stage, rfl⟩, where_⟩ := trail_later closes (derived_stands closes derived) trail
    obtain ⟨_, next, rfl, goes, rfl⟩ := fires_next fired
    obtain ⟨k, f, rfl, member⟩ := active_token (held_active.mp held)
    rcases goes.new member with before | ⟨rfl, rfl, rfl⟩
    · exact gone (held_active.mpr (token_active before))
    · rcases where_ with same | ⟨later, not, same⟩
      · exact gone (same ▸ was)
      · have active : Active later.state (.token key0) := same ▸ token_active (stage := .start) (f := "s") (.head _)
        obtain ⟨_, _, named, member⟩ := active_token active
        cases named
        have := keys_apart
        cases later <;> simp_all [Stage.todo]
  apart := fun derived active active' key key' => by
    obtain ⟨_, rfl⟩ := derived_stands closes derived
    obtain ⟨_, _, rfl, _⟩ := active_token active
    obtain ⟨_, _, rfl, _⟩ := active_token active'
    cases key; cases key'; rfl

/-- **Every hypothesis of the composition holds at once**, at the closure an admitted program's start opens, whose split begins two catches
that run in either order: so the schedules of the closure agree, and no premise is left. -/
public theorem fan_witness : Supplied ctx' log0 q0 := by
  obtain ⟨closing, closes⟩ := closing_of catching ⟨"S"⟩
  have lawful : Lawful ctx'.program := lawful_of_admit (program := catching) catching_admitted (apart_of_admit catching_admitted rfl)
  refine supplied_of_turns (G := fun _ => groupless) (K := fun _ : Unit => Catching ctx') lawful fit_ (fun _ => kinds_) sorted_ (fun _ _ ⟨_, reach⟩ => reaches_stands ⟨.start, rfl⟩ reach) (turns_ closes) (keys_ closes)
    (fun _ _ _ _ _ _ _ _ owed => owed.elim) (fun _ _ ⟨_, reach⟩ => by
      obtain ⟨stage, same⟩ := reaches_stands ⟨.start, rfl⟩ reach
      subst same
      exact fun _ member => by have listed := mem_enabledUnits member; dsimp only at listed; rw [unidle] at listed; cases listed) ?_
  intro d log s g own own' spot work work' derived apart enabled enabled' bursts bursts'
  obtain ⟨stage, rfl⟩ := derived_stands closes derived
  have lone : ∀ {work own g x}, actEnabled Registry.hooks ctx' d (.unit work) stage.state → Bursts stage.state (itemAt work) own → Comes ctx' (rule' closes) own d log stage.state g x → x = itemAt work := by
    intro work own g x enabled bursts ⟨mine, _, _, _, _, trail, active⟩
    obtain ⟨⟨_, rfl⟩, _⟩ := trail_later closes ⟨stage, rfl⟩ trail
    obtain ⟨_, _, rfl, _⟩ := active_token active
    rcases bursts.inside mine with same | ⟨_, same⟩
    · exact same
    · cases same
  have distinct := (fit_ _ ⟨stage, rfl⟩).settled.formed.distinct
  have items : itemAt work ≠ itemAt work' := fun same => apart (enabled_unique distinct enabled.2 enabled'.2 same)
  have tokened : ∀ {work}, actEnabled Registry.hooks ctx' d (.unit work) stage.state → ∃ key, itemAt work = .token key := fun enabled =>
    let ⟨key, _, same, _⟩ := active_token (active_of_enabled enabled fun _ member => by
      have listed := mem_enabledUnits member; dsimp only at listed; rw [unidle] at listed; cases listed); ⟨key, same⟩
  have keyed : ∀ {work work0 : Enabled} {k key}, Keyed work k → itemAt work = itemAt work0 → itemAt work0 = .token key → k = key := by
    intro work work0 k key keyed same named
    cases work <;> simp_all [itemAt, Keyed]
  have unbatched : ∀ {work own g} {k : UnitKey}, actEnabled Registry.hooks ctx' d (.unit work) stage.state → Bursts stage.state (itemAt work) own →
      ¬ ∃ key, Comes ctx' (rule' closes) own d log stage.state g (.signal key) ∧ batchOf key = k := by
    rintro work own g k enabled bursts ⟨_, comes, _⟩
    obtain ⟨_, same⟩ := tokened enabled
    cases (lone enabled bursts comes).trans same
  obtain ⟨one, named⟩ := tokened enabled
  obtain ⟨other, named'⟩ := tokened enabled'
  refine ⟨?_, fun _ mine => absurd mine (unbatched enabled bursts), fun _ _ => ⟨unbatched enabled' bursts', unbatched enabled' bursts'⟩, fun _ _ => ⟨unbatched enabled bursts, unbatched enabled bursts⟩⟩
  rintro k ⟨_, comes, is⟩ ⟨_, comes', is'⟩
  have first := keyed is (lone enabled bursts comes) named
  have second := keyed is' (lone enabled' bursts' comes') named'
  exact items (by rw [named, named', ← first, ← second])

end Ghost

/-- The closure of the started program commits or fails alike under every schedule. -/
public theorem fan_schedules {committed : State × RunLog} (run : Runs Registry.hooks ctx' log0 q0 (.ok committed)) {outcome : Except Failure (State × RunLog)} (other : Runs Registry.hooks ctx' log0 q0 outcome) :
    ∃ last, outcome = .ok (committed.1, last) := by
  obtain ⟨⟨_, _, _, fit, kinds, holds, paired⟩⟩ := fan_witness
  exact schedules_agree (lawful_of_admit (program := catching) catching_admitted (apart_of_admit catching_admitted rfl)) fit kinds holds paired run other

end Kernel.Proofs.Concurrency.Equal.Witness
