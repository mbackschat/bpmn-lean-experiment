module

public import Kernel.Step.Jobs

/-! # Step: queued work whose target is gone

What a queued signal does, the scope occurrences and occurrences it names, and the refusal of one an interruption
removed a target of before it ran (`stale`). `Kernel.Step` builds each signal's work in its one match on `Signal`;
none matches a guarded type here.
-/

public section

namespace Kernel.Step

/-- An occurrence begins only in a scope occurrence that stands: a begin into one that is gone is an invariant failure,
never a silent begin, since whatever removes a scope occurrence also drops what would begin in it (a run an
interrupting catcher removes, `Compensation.dropWithin`; a queued signal, `stale`). -/
def requireScope (state : State) (scope : ScopeOccurrenceId) : Except Failure Unit :=
  if state.stands scope then .ok () else .error (.semanticFailure .invariant "begin-into-missing-scope")

/-- Whether the scope occurrence key `scope` was issued, as far as the counters that remain can tell: the ordinal
below its deepest standing ancestor is below that ancestor's counter for its element. A counter goes with its scope
occurrence, so of a key below a removed subtree only this is known (KD1, `stale`). A segment issued in the closure in
progress was issued exactly when the issue table holds it, since nothing the closure issues leaves it before the commit
(DC12). -/
def scopeIssued (state : State) (scope : ScopeOccurrenceId) : Bool :=
  let rec go : (segments : List ScopeSegment) → (scope : ScopeOccurrenceId) → scope.segments = segments → Bool
    | [], _, _ => true
    | segment :: rest, scope, segments =>
      let parent := scope.up segments
      match segment.ordinal with
      | .fresh _ _ => state.issued.contains segment.ordinal
      | .committed ordinal =>
        if state.stands parent then ordinal < state.scopeOrdinals.getD { parent, element := segment.element } 0
        else go rest parent rfl
  go scope.segments scope rfl

/-- Whether the occurrence key `id` was issued, as far as the counters that remain can tell: its scope occurrence key was
issued (`scopeIssued`) and, while that scope occurrence stands, its ordinal is below the scope occurrence's counter for
its element. A counter goes with its scope occurrence, so of a key issued in a removed one only that is known (KD1). One
issued in the closure in progress was issued exactly when the issue table holds it (DC12). -/
def occurrenceIssued (state : State) (id : OccurrenceId) : Bool :=
  scopeIssued state id.scope && match id.ordinal with
    | .fresh _ _ => state.issued.contains id.ordinal
    | .committed ordinal => !state.stands id.scope ||
      decide (ordinal < state.occurrenceOrdinals.getD { parent := id.scope, element := id.element } 0)

/-- What a queued signal does, whether it is a completion, the one kind `absorb` runs inside the micro-step, the scope
occurrences and occurrences it does it in or on (`stale`), the scope occurrences it acts from and the occurrences it
acts on (`gone`), and the element it runs for, which a failure of it names (`locate`). -/
structure SignalWork where
  completion : Bool := false
  scopes : List ScopeOccurrenceId := []
  occurrences : List OccurrenceId := []
  requires : List ScopeOccurrenceId := []
  acts : List OccurrenceId := []
  /-- The key of the compensation run whose readiness work the signal is, its scope occurrence and trigger, and the
  work's ordinal in the run (DC30, `Step.readyKey?`). -/
  ready : Option (ScopeOccurrenceId × OccurrenceName × Nat) := none
  subject : State → Option ElementId := fun _ => none
  /-- Whether the signal changes variables, a write or a removal, which a Conditional hears (`writeAheadOfEnd`). -/
  changes : Bool := false
  /-- Whether the signal ends work a firing of a change queued ahead of it may still need standing: a raise, or a loop
  instance's completion, whose body outlives it (`writeAheadOfEnd`). -/
  ends : State → Bool := fun _ => false
  run : State → Outcome

/-- Whether `work` names a scope occurrence or an occurrence that was issued and has since been removed. Signals run
first in, first out, and an interruption removes in two steps: its firing withdraws the open items at once, its queued
cancellation or interrupting Event Sub-Process begin removes the occurrences and scope occurrences later. A signal a
micro-step between the two enqueued runs after the removal: the begin of what an earlier firing or the entry of a scope
occurrence queued, or the arrival of a token it moved. Only a begin and an `occur` name
targets. A scope occurrence key reads as issued by the counter of its deepest standing
ancestor (`scopeIssued`), and an occurrence key by its scope occurrence's (`occurrenceIssued`), so a key below a removed
subtree is only known to lie below an issued one, and reads as removed (KD1); only a key its standing counter has not
reached fails as never issued (`gone`, `requireScope`). A completion and a cancellation name the occurrence they act on, a
write, a removal, a compensation, a compensation's failure and a queued interruption the scope occurrence they act from (`gone`); a firing finds
no item (`Signal.fire`); a `raise` names its origin only as provenance and runs at the head of a queue a token emptied;
`endInstance` names nothing. -/
def stale (state : State) (work : SignalWork) : Bool :=
  work.scopes.any (fun scope => scopeIssued state scope && !state.stands scope) ||
    work.occurrences.any fun id => occurrenceIssued state id && (state.occurrence? id).isNone

/-- The invariant failure's code when a target `work` acts from or on is absent: a scope occurrence it acts from
(`queued-work-scope-gone`), else an occurrence it acts on (`queued-work-occurrence-gone`). A write, a removal, a
compensation and a compensation's failure are queued in the micro-step that queues their scope occurrence's removal, or
in one before it, so the closure order runs each before that removal (#121), as CIB writes an output before it destroys
the execution (`ExecutionEntity.java:518-528`). A completion is queued by its occurrence's own micro-step, and an
interrupting firing withdraws what it ends at once and queues the removal behind what is queued (#151). That alone does
not keep a cancellation's occurrence standing: work queued ahead of the cancellation may remove it first. A held
interrupting Event Sub-Process therefore drops its start's reservation itself (`Feature.Scopes.heldStart`). A write queued
ahead of its producer's raise or of a loop instance's continuation did, under `declarationDepthFirst`: its offer fired an
interrupting boundary whose cancellation the raise's catch or the body's finish then overtook. A raise therefore carries
its producer's writes to its catcher's begin (`Feature.Work.raiseFrom`, `State.raiseCarrying`), a loop instance's
producers write in place and its completion offers the writes before the loop goes on (`Step.continueAfter`), and
`Step.conclude` refuses any batch that still queues a change ahead of a raise or a loop instance's completion
(`writeAheadOfEnd`, `queued-write-ahead-of-end`). That check covers the queued shape only: that no other order lets work
overtake a cancellation is argued, not proved (INVARIANT-CHECK-REGISTER). One that runs after its target's removal, or
names one never issued, is a kernel defect: never a write that lands at the instance root or in a variable set of a removed scope
occurrence, never dropped, which would commit without a write or a continuation CIB makes, and never `unsupported`,
which would claim CIB-LIM-0055. -/
def gone (state : State) (work : SignalWork) : Option String :=
  if work.requires.any (fun scope => !state.stands scope) then some "queued-work-scope-gone"
  else if work.acts.any (fun id => (state.occurrence? id).isNone) then some "queued-work-occurrence-gone"
  else none

/-- Clear the scope occurrence `scope` its Event Sub-Process `element` interrupted, keeping the jobs that Event Sub-Process
stands there (`Ctx.interruptInside`; R-06). The firing queued this behind the work queued before it, whose occurrences
the clearing may end (#151). The jobs are read from the state: a later receiver of the same Signal that interrupts an
enclosing scope occurrence, a caller's say, has by then withdrawn the job this firing stood, and its own queued
interruption ends the rest. -/
def interruptBehind (ctx : Ctx) (scope : ScopeOccurrenceId) (element : ElementId) (state : State) : State :=
  ctx.interruptInside scope ((state.standingJobs element scope).map (·.id.occurrence)) none state

/-- Whether the batch `works` of one micro-step queues a variable change ahead of work that ends what the change's
Conditional firing may still need standing (`SignalWork.ends`): a raise, whose catch removes the scopes it leaves, or a
loop instance's completion, whose loop goes on in the body the firing claims. The change's own micro-step offers it and
queues the firing's cancellation behind that work, which then overtakes it: the cancellation's target is gone
(`gone`), or the loop runs on into a body the firing cancelled. No producer may queue the shape: a raise carries its
producer's writes (`State.raiseCarrying`), and a loop instance's producers, a delivery's locals included
(`Feature.Work.deliveryLocals`), write in place for its completion to offer (`Step.continueAfter`). A batch with it is
therefore an invariant failure (`queued-write-ahead-of-end`) whether or not a Conditional would hear the change, so the
check refuses such a producer on any model that runs it, not only where a firing would overtake the end. -/
def writeAheadOfEnd (state : State) : List SignalWork → Bool
  | [] => false
  | work :: rest => (work.changes && rest.any (·.ends state)) || writeAheadOfEnd state rest

/-- Run a queued signal's work, unless an interruption removed what it names first (`stale`): then work an earlier
firing of the input started never reaches its first wait, where CIB runs it there before the interruption
(CIB-LIM-0055), so the input is `unsupported` rather than committed without that work. Work a target of which is absent
is an invariant failure (`gone`). -/
def SignalWork.perform (work : SignalWork) (state : State) : Outcome :=
  -- dynamic-only(mechanism CIB-LIM-0055): whether an interruption overtakes queued work depends on the run's data and order
  if stale state work then .error (.unsupported "interrupted-before-wait")
  else match gone state work with
    | some code => .error (.semanticFailure .invariant code)
    | none => (work.run state).mapError (locate (work.subject state))

end Kernel.Step
