module

public import Kernel.IL.Double
public import Kernel.State
public import Kernel.State.Crossing
public import Kernel.State.Removal
public import Kernel.State.Summarized
public import Kernel.State.Values
public import Kernel.State.Views

/-! # Kernel hooks

The one seam between the generic step and the features. `Kernel.Step` dispatches on element, event role, input and
signal and calls the field for that case; `Kernel.Registry` fills the fields from the features. A lifecycle field a
registry leaves at its default refuses with `unsupported`, so an unregistered mechanism never silently drops a token;
the notification fields default to no-ops. The order in which `Step` calls hooks is semantic and owned by `Step`
alone.

Features never call each other. A feature that needs another feature's mechanism enqueues a `Signal`; the comment on
each field names the feature that owns it.
-/

public section

namespace Kernel

/-- An in-kernel evaluation. A failure is an absent reference (`unknown-variable`), which `Mapping.dialect` reads, or a
JUEL evaluation error (`juel.*`), which rolls the command back (CIB-OP-0004); `unsupported` is a value or Java
surface the kernel does not represent, never a semantic outcome
([expression semantics](../docs/kernel/semantics/EXPRESSION-SEMANTICS-SPEC.md#failure-semantics)). -/
inductive Evaluation where
  | value (result : Value)
  | failure (code : String)
  | unsupported (code : String)
  /-- A script value whose answer the input does not carry: the site ends the input in this request
  (`Halt.request`), which its host answers before it runs the input again. -/
  | request (request : HostRequest)

/-- Whether a scope occurrence is a Multi-Instance instance, a compensation handler's context or ordinary (`scopeRole`). -/
inductive ScopeRole where
  | ordinary
  | multiInstanceInstance
  | compensationHandler
  deriving DecidableEq

/-- What the scope occurrence `scope` is, for a search that must not treat it as ordinary. It speaks of the scope occurrence
and its own element only: an instance scope of a Multi-Instance Sub-Process, or the root a Multi-Instance Call's instance
calls, is `.multiInstanceInstance` while the elements running in it are instances of nothing, which `runsAsInstance`
answers. It is read from the slots, since the occurrences that ended there may be gone when an event arrives, and is a
function of the state, never a query of `Ctx`, so no law can meet a context that answers it otherwise. -/
def scopeRole (state : State) (scope : ScopeOccurrenceId) : ScopeRole :=
  let ownedByInstance := (((state.scopeOf? scope).bind (·.occurrence)).bind state.occurrence?).any fun owner =>
    owner.continuation.body?.isSome
  if state.slots.compensation.held scope then .compensationHandler
  else if ownedByInstance || instanceRunning (fun body => (state.scopeOf? body).bind (·.occurrence))
      state.slots.multiInstanceMap scope then .multiInstanceInstance
  else .ordinary

/-- The channel a Message trigger waits on: its Message's and Operation's identifiers, never its name (PC-MESSAGE-01). -/
def MessageTrigger.channel (trigger : MessageTrigger) : MessageChannel :=
  { messageId := trigger.messageRef, interfaceRef := trigger.interfaceRef, operationRef := trigger.operationRef }

def DeliveryTrigger.channel? : DeliveryTrigger → Option MessageChannel
  | .message channel => some channel
  | .signal _ _ => none

/-- The members of an input collection in order, `none` for a value that is not a collection; a String List's
members are Strings. -/
def collectionItems : Value → Option (List Value)
  | .stringList items => some (items.map .string)
  | .list items => some items
  | .null _ => none
  | .bool _ => none
  | .int _ _ => none
  | .decimal _ _ | .double _ | .date _ => none
  | .string _ => none
  | .opaque _ => none
  | .map _ => none

/-- The start Event a start input starts among the starts its trigger fired (`Hooks.startsFired`): the one it names,
else the only one; several unnamed are `start-ambiguous`, since one input starts one instance at one start. -/
def chooseStart (named : Option ElementId) (fired : List ElementId) : Except Failure ElementId :=
  match named, fired with
  | some id, _ => if fired.contains id then .ok id else .error (.rejected "no-start-event")
  | none, [only] => .ok only
  | none, [] => .error (.rejected "no-start-event")
  | none, _ :: _ :: _ => .error (.rejected "start-ambiguous")

/-- Hold an occurrence whose InputSet is unavailable (`FeatureSlots.held`), and record it in the micro-step's Ready
list: the one writer of `Transition.ready`, so the list names exactly the occurrences the micro-step holds. -/
def State.hold (state : State) (occurrence : Occurrence) : State :=
  { state.putHeld occurrence with draft := { state.draft with ready := state.draft.ready ++ [state.keyOf occurrence] } }

/-- What an expression evaluated from `scope` reads. -/
def State.evalContext (state : State) (program : Program) (scope : ScopeOccurrenceId) : EvalContext :=
  { variables := state.visible program scope, nowMs := state.logicalTimeMs, bounds := program.options.bounds }

/-- What an expression of a site that belongs to `element` but stands outside it reads from `scope`, the element's own
frame or its loop's (`State.visibleOutside`). -/
def State.outsideContext (state : State) (program : Program) (element : ElementId) (scope : ScopeOccurrenceId) : EvalContext :=
  { variables := state.visibleOutside program element scope, nowMs := state.logicalTimeMs, bounds := program.options.bounds }

/-- What the listeners of one site did (`Hooks.listen`): none ran, they ran through, or one raised, which is queued. -/
inductive Listened where
  | silent
  | ran
  | raised
  deriving DecidableEq

/-- How a Multi-Instance instance's completion ends (`Hooks.instanceCompleted`): `counted`, the loop goes on from it;
`interrupted`, its writes' offer interrupted the body, so the completion is only checked and the loop takes none of its
continuation (`Step.continueAfter`). -/
inductive InstanceCompletion where
  | counted
  | interrupted
  deriving DecidableEq

/-- How a catch trigger catches a raised event: its precedence, lower first, and the variables it writes. -/
structure Catch where
  rank : Nat
  writes : List (String × Value) := []

/-- The order a leave takes its flows in (CIB-EXT-0027, CIB-OP-0016): `declared`, as CIB takes them while a process
start, an element entry or a flow take of the innermost command runs beneath the take; `lastFirst`, as CIB takes them
when none does, because command code resumed a wait and its leave runs at the command's top
(`PvmAtomicOperationTransitionDestroyScope.java:128-134`, `CommandInvocationContext.java:93-136`); `undecided` where the
kernel cannot tell the two apart, which `Feature.Flow` refuses for a leave of two or more takes. `Ctx.takeOrder` answers
it; only `Feature.Flow` reads it. -/
inductive TakeOrder where
  | declared
  | lastFirst
  | undecided

/-- What every hook may read: the program, the evaluator the profile selects, and the cross-owner queries. A
feature that needs to inspect a guarded type it does not own asks that type's owner through one of these queries,
which `Step` fills from the `Hooks` field of the same name. -/
structure Ctx where
  program : Program
  evaluate : EvalContext → Expression → Evaluation
  /-- The value a structured mapping source builds from its node table (`MappingSource`), which `evaluateSource` reads;
  by default `unsupported` (`mapping.structuredParameter`), the answer of a registry that builds none. -/
  construct : EvalContext → List ParameterNode → Evaluation :=
    -- a registry that builds no structured value answers this for a source admission admitted.
    fun _ _ => .unsupported "mapping.structuredParameter"
  /-- Subscriptions: how a catch trigger catches a raised event (an exact Error or Escalation code before a catch-all),
  or `none` when it does not catch it. -/
  catches : Raised → Trigger → Option Catch
  /-- Scopes: the start subscription and interrupting flag of an Event Sub-Process, `none` for another scope. -/
  eventStart : ScopePayload → Option (Subscription × Bool)
  /-- `Step`: the running input's ranking of competing Conditional items (`ConditionChoice`), which only
  `Feature.Subscriptions` reads. -/
  conditionChoices : List ConditionChoice := []
  /-- `Step`: the running input's issuing user (`Input.issuer`), whose evaluator `evaluate` is
  (`Step.issuerContext`); an effect and a thrown Signal record it (`Ctx.recordedIssuer`). -/
  issuer : Option Issuer := none
  /-- `Step`: whether the input is an effect result, which carries no user (`issuer-not-admitted`) while CIB runs its
  continuation as a user: a synchronous delegate's in the command that reached the effect (CIB-OP-0002), an external
  task's in its worker's own command (`HandleExternalTaskCmd.java:21-23`). Set from the input alone, so the closure's
  context reads no before-state (`Laws.Step.inputCtx_orderInvariant`). Only `Feature.Work.Call` reads it, for a called
  instance's initiator (R-61, CIB-LIM-0187). -/
  userUnknown : Bool := false
  /-- `Step`: the running input's answers to host requests (`Input.answers`), which `Feature.Listeners` reads for a
  listener's (`Step.issuerContext`); the evaluator reads a script's through `EvalContext.answers`. -/
  answers : Answers := []
  /-- `Step`: the closure's order of units, which orders the pending positions its units issued (DC13, `Issue.notAfter`):
  breadth-first by default, the run log's under `declarationDepthFirst` (`unitCtx`). Read only through
  `positionLe`. -/
  issuerOrder : UnitKey → UnitKey → Ordering := UnitKey.breadth.val
  /-- `Step`: a fresh issue's place in the closure's run order (DC13): under `declarationDepthFirst` its `orderKey`,
  `(0, 0)` under `orderInvariant` and by default (`unitCtx`). A compensation record keeps its completion's
  (`Compensable.rank`), so its order outlives the commit's renaming. -/
  issueRank : Issue → Nat × Nat := fun _ => (0, 0)
  /-- `Step`: under `declarationDepthFirst`, the fresh arrivals parked before the running unit, each at its place by
  its issuing unit's run position (`Step.runsOf`, DC14), which only `Feature.Flow` and `Step.slotPick` read; empty under
  `orderInvariant` (`unitCtx`). A read checks each place against the parked map. -/
  parkedRuns : ParkedIndex := ∅
  /-- `Step`: whether `Ctx.provisional`'s numbers are the commit's: where the schedule fixes the order of the closure's
  units (`Step.oneAtATime`), no unit yet to run issues an activation before one already issued (`unitCtx`); not by
  default. Only `Ctx.nameFits` reads it. -/
  numbersExact : Bool := false
  /-- `Step`: the order in which the occurrence named leaves, read in the state its leave runs from (`TakeOrder`), which
  only `Feature.Flow` reads. Fixed for the input's closure by `Step.step` from the input and the state the input found
  (`Step.withTakeOrder`); `declared` by default, for a start and a cancellation, which CIB runs inside a loop, and as a
  population evaluation or a publication takes no flow. -/
  takeOrder : State → OccurrenceId → TakeOrder := fun _ _ => .declared

/-- The issuer an effect or a thrown Signal's intent records (`EffectDetail.issuer`, `BroadcastIntent.issuer`): the
running input's, or `none` when `behind` says its own unit runs past a transaction boundary (an `asyncBefore` on the
effect's Activity, an asynchronous Signal), as CIB's job executor runs a job unauthenticated
(`ExecuteJobsCmd.java:92-99`). Behind an earlier boundary the input crossed (`crossed`), CIB runs the unit in a job
when the boundary lies on its path and in the issuer's command when on a parallel one; the kernel does not track the
path, so an input carrying an issuer is `unsupported` there rather than recording either. -/
def Ctx.recordedIssuer (ctx : Ctx) (state : State) (behind : Bool) : Except Failure (Option Issuer) :=
  match ctx.issuer with
  | none => .ok none
  | some issuer =>
    if behind then .ok none
    -- dynamic-only(mechanism CIB-LIM-0091): whether a closure crossed a boundary before the unit depends on the run's data and order
    else if crossed ctx.program state then .error (.unsupported "issuer-after-async-boundary")
    else .ok (some issuer)

/-- The characters (Unicode code points) of a Message or Signal name, or a Signal reference's namespace, at most: CIB
persists a subscription's name in `ACT_RU_EVENT_SUBSCR.EVENT_NAME_`, varchar(255)
(`activiti.postgres.create.engine.sql:250`), which PostgreSQL counts in characters, and the Temporal host publishes every
name, bounding a literal one at deployment (`Host.publishedNames`, CIB-LIM-0142). A name an expression
evaluates to past it is `unsupported` where it is evaluated (`Feature.Subscriptions.resolveName`, `signalAddress`,
`Feature.Propagation.Throws.thrownAddress`). -/
def publishedNameCharacters : Nat := 255

/-- Whether the name `text` is within `publishedNameCharacters`; a `String`'s length counts its code points. -/
def nameWithinBound (text : String) : Bool := text.length ≤ publishedNameCharacters

/-- A user's or group's identifier or a business key a run computed, held to `Bounds.keyBytes`: `text` itself, or
`unsupported`. It is checked where the finished identifier stands, since the expression's own result check does not see a
variable read (`Expression.variable`), a List's member or an entry of a comma-separated text, and holds a text to
`Bounds.textBytes`. -/
def Ctx.identifier (ctx : Ctx) (text : String) : Except Failure String :=
  -- dynamic-only(capacity CIB-LIM-0198): a computed identifier's length is the run's data; admission holds a stated one
  if text.utf8ByteSize ≤ ctx.program.options.bounds.keyBytes then .ok text else .error (.unsupported "identifier-bound")

/-- The UTF-16 code units of an incident's cause at most: CIB keeps a failed job's or external task's message to its
first 666 Java `char`s (`StringUtil.java:47,178`, `JobEntity.java:523`, `ExternalTaskEntity.java:67,306`). -/
def incidentCauseUnits : Nat := 666

/-- The incident cause `text` cut as CIB cuts it, to the longest prefix of whole characters within `incidentCauseUnits`,
a character outside the Basic Multilingual Plane counting two UTF-16 units as Java's `String.length` does. Where CIB's
cut splits a surrogate pair, keeping its first unit, the kernel's text, which holds only whole characters, drops the
character (CIB-LIM-0171). -/
def cutCause (text : String) : String :=
  String.ofList (kept text.toList incidentCauseUnits)
where
  /-- The leading characters of `chars` whose UTF-16 units fit in `room`. -/
  kept : List Char → Nat → List Char
    | [], _ => []
    | char :: rest, room =>
      let width := if char.val < 0x10000 then 1 else 2
      if width ≤ room then char :: kept rest (room - width) else []

/-- One retry fewer than `retries`, the profile's `defaultJobRetries` before a first failure: what one failed run of a
job, a Timer or an effect's job leaves (`DefaultJobRetryCmd#executeStandardStrategy`), whose incident opens at none. -/
def lowered (defaultRetries : Nat) (retries : Option Nat) : Nat := retries.getD defaultRetries - 1

/-- The retry cycle of the job `item` stands for, the `camunda:failedJobRetryTimeCycle` CIB's
`DefaultFailedJobParseListener` sets on its activity (`DefaultFailedJobParseListener.java:158-203`): a boundary's own;
on a Multi-Instance element, an instance's on its loop characteristics and its body's on the element itself, as CIB
sets the element's own cycle on `<id>#multiInstanceBody`, which carries the element's marks
(`DefaultFailedJobParseListener.java:163-169`, `BpmnParse.java:2412-2426`); any other element's on itself. An item
stands for an instance where its anchor numbers on the element's own counter (`ItemSite.role`), an instance's effect,
or where it is an instance's `asyncAfter` job (`JobPhaseView.countsInstance`, R-04), CIB's at the inner activity; any other
job's anchor numbers on the job counter, and a looping element stands only its body's jobs there (`Element.jobBefore`,
`Element.jobAfter`). An absent or empty text reads the profile's `defaultRetryCycle`. An Activity without an
asynchronous mark, or an instance whose loop characteristics carry none, gets no cycle at all, not even the default, as
CIB sets one only on an asynchronous activity (`DefaultFailedJobParseListener.java:161-179`). Nor does a User Task's
timeout listener's Timer, whatever its task carries: CIB looks a cycle up for the handler types it lists only, which omit
`timer-task-listener` (`DefaultJobRetryCmd.java:47-53,63-67,126-142`), nor a Signal delivery job (R-35), whose type
`event` that list omits too (`SiteView.retryCycle`). `none` is CIB's standard strategy, also for a text outside the subset, which admission refuses (`job.retryCycle`).

An expression is evaluated as the run fails, in the scope occurrence the item stands in, as CIB evaluates it on the job's
execution (`DefaultJobRetryCmd.java:148-186`): a String value is read as a literal's text, and any other value or an
evaluation that fails gives the standard strategy, since CIB logs that failure and reads `null`. CIB evaluates a value
that is itself an expression again, which the kernel reads as a text outside the subset. Admission refuses every
expression (`job.retryCycleExpression`), so the evaluation is the shape a later admission widens into. -/
def retryCycleOf (ctx : Ctx) (state : State) (item : OpenItem) : Except Failure (Option Timer.RetryCycle) :=
  let program := ctx.program
  if !item.site.siteView.retryCycle then .ok none else
  -- `none`: CIB parses no cycle for the element.
  let texts : Option (List ValueSource) := match program.boundary? item.element with
    | some (_, boundary) => some boundary.envelope.retryCycles
    | none => match program.element? item.element with
      | none => some []
      | some found =>
        match found.envelope?, found.event?, found.gateway?, found.start? with
        | some envelope, _, _, _ =>
          match envelope.multiInstance.filter fun _ =>
              item.site.role.isElement || item.kind.view.job.any (·.phase.view.countsInstance) with
          | some loop => if loop.asyncBefore || loop.asyncAfter then some loop.retryCycles else none
          | none => if envelope.asyncBefore || envelope.asyncAfter then some envelope.retryCycles else none
        | none, some (_, payload), _, _ => some payload.envelope.retryCycles
        | none, none, some (_, payload), _ => some payload.envelope.retryCycles
        | none, none, none, some (_, payload) => some payload.envelope.retryCycles
        | none, none, none, none => some []
  let text : Except Failure (Option String) := match texts with
    | none => .ok none
    | some (.literal text :: _) => .ok (if text.isEmpty then program.options.defaultRetryCycle else some text)
    | some (.expression body :: _) =>
      match ctx.evaluate (state.evalContext program item.scope) body with
      | .value (.string text) => .ok (some text)
      | .value (.null _) | .value (.bool _) | .value (.int _ _) | .value (.decimal _ _) | .value (.double _)
      | .value (.date _) | .value (.stringList _) | .value (.list _) | .value (.map _) | .value (.opaque _)
      | .failure _ => .ok none
      | .unsupported code => .error (.unsupported code)
      | .request request => .error (.request request)
    | some [] => .ok program.options.defaultRetryCycle
  text.map (·.bind Timer.retryCycle)

/-- A job's or an external task's priority as CIB determines it when it creates one from `source`
(`JobDeclaration.java:145-156`) in `context`, the creating execution's: `none` without a source, CIB's default. A literal
is read as `Integer.parseInt` reads it (`BpmnParse.java:2446-2466`, `taskPriority?`); an expression's value must be an
integer of a class CIB keeps as a `long` (`DefaultPriorityProvider.java:69-89`), which every `IntClass` is: any other
value, `null` included, or an evaluation that fails throws `ProcessEngineException` and rolls the creating command back.
Admission refuses every source (`job.priority`, `work.taskPriority`), so the evaluation is the shape a later admission
widens into; the priority is stored and unpublished. -/
def jobPriority (ctx : Ctx) (context : EvalContext) : Option ValueSource → Except Failure (Option Int)
  | none => .ok none
  | some (.literal text) =>
    match taskPriority? text with
    | some value => .ok (some value)
    -- dynamic-only(mechanism PLAN:G): CIB refuses deploying such a text, and admission refuses every priority (`job.priority`)
    | none => .error (.unsupported "job-priority-text")
  | some (.expression body) =>
    match ctx.evaluate context body with
    | .value (.int value _) => .ok (some value)
    | .value (.null _) | .value (.bool _) | .value (.decimal _ _) | .value (.double _) | .value (.string _)
    | .value (.date _) | .value (.stringList _) | .value (.list _) | .value (.map _) | .value (.opaque _) =>
      .error (.rolledBack "job-priority-type")
    | .failure code => .error (.rolledBack code)
    | .unsupported code => .error (.unsupported code)
    | .request request => .error (.request request)

/-- What a failed run leaves its job, a Timer's or an effect's: the retries left and, under a retry cycle, the due time
of its next run, as CIB's `DefaultJobRetryCmd` (`DefaultJobRetryCmd.java:94-123`). Without a cycle the job loses one
retry and keeps its due time (`lowered`). With one, its first failure, where no run failed before (`retries = none`,
CIB's `isFirstJobExecution`), starts from the cycle's retries, and the next run waits `Timer.retryDue`; `none` when that
time is past `Timer.maxDeadlineMs`. -/
def failedRun (defaultRetries : Nat) (cycle : Option Timer.RetryCycle) (retries : Option Nat) (nowMs : Nat) :
    Option (Nat × Option Nat) :=
  match cycle with
  | none => some (lowered defaultRetries retries, none)
  | some cycle =>
    let left := retries.getD cycle.retries
    (Timer.retryDue cycle left nowMs).map fun dueMs => (left - 1, some dueMs)

/-- Whether the order position `a` comes no later than `b` in the closure in progress (DC13): every site that orders
open items or other positions reads this. -/
def Ctx.positionLe (ctx : Ctx) : Issue → Issue → Bool := Issue.notAfter ctx.issuerOrder

/-- A number for `activation` in the closure in progress: a pending activation's is its counter's count, which no step
of a closure writes (`Step.advanceCounters` does at commit), plus the issues `earlier` counts before it on its counter.
A committed activation is its number; a fresh issue tabled under another slot, which no well-formed issuer holds as an
activation (`Laws.State.IssuerFresh`), its index. -/
def State.pendingNumber (state : State) (earlier : Issue → ActivationSlot → Nat) : Issue → Nat
  | .committed ordinal => ordinal
  | activation@(.fresh _ index) =>
    match state.issued[activation]? with
    | some (.activation slot) => state.activationCount slot + earlier activation slot
    | some (.scope _) | some (.occurrence _) | some (.item _) | some .position | none => index

/-- The number the commit gives `activation` if no unit yet to run issues another of its counter before it: the
`pendingNumber` that counts the issues of its counter the closure made so far that `positionLe` places no later, itself
included. Exact under `declarationDepthFirst`, whose issue order is the run order; under `orderInvariant` a lower
bound, which a unit yet to run may raise. -/
def Ctx.provisional (ctx : Ctx) (state : State) : Issue → Nat :=
  state.pendingNumber fun activation slot => state.issued.foldl (init := 0) fun count issue claimed =>
    if claimed == .activation slot && ctx.positionLe issue activation then count + 1 else count

/-- A bound on `Ctx.provisional` read without its count: the `pendingNumber` that counts every issue of the closure
(`Laws.Hooks.provisional_le_ceiling`). -/
def State.numberCeiling (state : State) : Issue → Nat :=
  state.pendingNumber fun _ _ => state.issued.size

/-- The identifier `name` denotes in the closure in progress, its pending activations numbered `provisional`ly. -/
def Ctx.nameText (ctx : Ctx) (state : State) (name : InstanceName) : String := name.textWith (ctx.provisional state)

/-- Whether a name issued in the closure may stand against `bound` UTF-8 bytes while it runs. Where its numbers are not yet
the commit's (`Ctx.numbersExact`) any may: which activations were issued before it depends on the schedule, so the commit
alone judges it (`Step.boundIdentities`, `Laws.Hooks.nameFits_open`). Elsewhere `Ctx.nameText` must fit: an identifier
grows with its numbers, so the one `numberCeiling` gives decides it when that one fits, and the count `provisional` makes
runs only near the bound (`Laws.Hooks.nameFits_eq`). -/
def Ctx.nameFits (ctx : Ctx) (state : State) (name : InstanceName) (bound : Nat) : Bool :=
  !ctx.numbersExact || (name.textWith state.numberCeiling).utf8ByteSize ≤ bound || (ctx.nameText state name).utf8ByteSize ≤ bound

/-- Whether `element`, running in the scope occurrence `scope`, is an instance of its own Multi-Instance Activity:
`scope` is a Multi-Instance instance's and belongs to `element`. An element inside an instance of an enclosing
Multi-Instance Sub-Process, or inside a called instance of a Multi-Instance Call, runs in a scope of another element
(#116). The scope's element is asked first: one lookup rules out the scopes of other elements, nearly every scope,
before the role (`scopeRole`) may pass over the running Multi-Instance Activities. -/
def runsAsInstance (state : State) (element : ElementId) (scope : ScopeOccurrenceId) : Bool :=
  (state.scopeOf? scope).bind (·.element) == some element &&
    scopeRole state scope == .multiInstanceInstance

/-- Whether the occurrence `id`, running directly in `scope`, is the last path there: nothing would remain once it, its
items, what is attached to it and the scope occurrence it owns were gone (`State.idleWithout`), an `id` already gone
included. It is the kernel's reading of whether CIB runs that path on a concurrent execution
(`PvmAtomicOperationActivityEnd.java:75-88`): a queued token, a begun occurrence, a child scope occurrence, a non-passive
open item and an arrival parked or held at a join are each another path, as CIB keeps a concurrent execution for each,
an inactive one for an arrival waiting at a join. Every reader of that fact asks here: an instance end that reruns
output parameters (`rerunsOutputs`), a raise caught at a busy called root (`Feature.Propagation.passCallOutputs`), a
local value of an element without a frame (`Feature.Work.localPlace`) and a delivery's triggered-scope values at an
interrupting boundary (`Feature.Subscriptions.boundaryTargets`). -/
def Ctx.lastPath (ctx : Ctx) (state : State) (scope : ScopeOccurrenceId) (id : OccurrenceId) : Bool :=
  state.idleWithout ctx.positionLe scope id

/-- The frame of the receiving occurrence `owner` (`State.localScope?`) a delivery's local values land in
(`Ctx.frameWrite`), the one owner of that choice, of its refusal and of its invariant failure. -/
def Ctx.deliveryFrame (ctx : Ctx) (owner : OccurrenceId) (state : State) : Except Failure ScopeOccurrenceId :=
  match ctx.program.options.localValues with
  -- dynamic-only(mechanism CIB-EXT-0025): whether a delivery sets local values is its caller's
  | .outputSet => .error (.unsupported "delivery-variables-without-frame")
  | .activityLocals =>
    match state.localScope? owner with
    | some frame => .ok frame
    | none => .error (.semanticFailure .invariant "delivery-frame-gone")

/-- A delivery's values that CIB sets on its receiver's own execution (CIB-EXT-0025, `setVariablesLocal`), queued as a
write into the frame of the receiving occurrence `owner` (`Ctx.deliveryFrame`): CIB parses a catch outside an
Event-Based Gateway, a Receive Task with a Message and a boundary's host as a scope (R-49), so the values end with it, a
Multi-Instance host's in its body's scope occurrence. Under `LocalValues.outputSet` no receiver keeps a frame, so they
are refused, never moved outward. Under `activityLocals` every receiver given values is one of those, since a delivery
on the unspecified channel, the one an addressless Receive Task takes, carries none (`Feature.Subscriptions.delivered`),
so a receiver without its frame fails as an invariant: a begun receiver keeps its frame until its removal (R-49). -/
def Ctx.frameWrite (ctx : Ctx) (owner : OccurrenceId) (values : List (String × Value)) (state : State) :
    Except Failure State :=
  if values.isEmpty then .ok state else do
  let frame ← ctx.deliveryFrame owner state
  .ok (state.signal (.write frame values { rule := .own, source := state.occurrenceSource owner }))

/-- The check every site that writes from the frame of the occurrence `occurrence` of `element` runs first, where a
missing frame would send the values outside it (R-49): a framed element (`Program.framesElement`) whose frame does not
stand fails as an invariant, a begun occurrence of a framed element keeping its frame until its removal. An element
without a frame passes, since its enclosing scope occurrence is its own (clause 6). -/
def Ctx.requireFrame (ctx : Ctx) (state : State) (element : ElementId) (occurrence : OccurrenceId) : Except Failure Unit :=
  if (ctx.program.element? element).any ctx.program.framesElement && (state.localScope? occurrence).isNone then
    .error (.semanticFailure .invariant "own-frame-gone")
  else .ok ()

/-- Whether a Terminate End in `scope` ends the process instance abnormally (CIB-INT-0007): the instance's own root under
`AbnormalScopeEnd.withoutOutflow`, since "the entire Process is abnormally terminated" (BPMN 2.0.2 §13.5.6). CIB completes
the instance. -/
def Ctx.endsInstance (ctx : Ctx) (scope : ScopeOccurrenceId) : Bool :=
  match ctx.program.options.abnormalScopeEnd with
  | .withoutOutflow => scope == State.root
  | .completesNormally => false

/-- Whether a Sub-Process an interrupting Event Sub-Process interrupted ends terminated or failed once the handler ends
(`InterruptedScopeEnd.terminated`, CIB-INT-0007). -/
def Ctx.interruptedEnds (ctx : Ctx) : Bool := ctx.program.options.interruptedScopeEnd == .terminated

/-- Whether the end of an interrupting Event Sub-Process of `scope` ends the process instance abnormally: the instance's own
root under `InterruptedScopeEnd.terminated` (BPMN 2.0.2 §13.5.4). -/
def Ctx.interruptionEndsInstance (ctx : Ctx) (scope : ScopeOccurrenceId) : Bool := ctx.interruptedEnds && scope == State.root

/-- An interrupting Event Sub-Process's clearing of the scope occurrence `scope` it interrupts, keeping `keep`: the
boundaries of the Sub-Process it interrupts withdrawn (`State.withdrawHost`, CIB-INT-0044), the occurrence cleared, its
other Event Sub-Process starts included (BPMN 2.0.2 §13.5.4), marked where `interruptedEnds` holds, and the `handled`
Error recorded where the handler's end ends the instance. Its begin clears (`Scopes.enterSubProcess`), or, where it
stands its `asyncBefore` as a job (R-06), the step its firing queues does (`Signal.interrupt`). -/
def Ctx.interruptInside (ctx : Ctx) (scope : ScopeOccurrenceId) (keep : List OccurrenceId)
    (handled : Option InstanceFailure) (state : State) : State :=
  let cleared := (state.withdrawHost scope).clearInside ctx.positionLe scope keep
  let cleared := if ctx.interruptedEnds then cleared.interrupt scope else cleared
  if ctx.interruptionEndsInstance scope then cleared.handling handled else cleared

/-- Whether the flow node `element`, which leaves by no flow as the occurrence `id` in `scope`, ends its instance by a
command CIB rolls back (`RootOutputsRerun.rollsBack`, CIB-LIM-0006): it carries output parameters
(`Element.parameters`), it runs directly in its instance's root, a called one included, and its path is the last there
(`lastPath`). CIB ends such a path with `end(true)`, which destroys the node's scope execution, running its output
parameters once, and leaves the node set on the process-instance execution, whose destruction runs them again
(`PvmAtomicOperationActivityEnd.java:60-88`, `PvmAtomicOperationProcessEnd.java:83`, `ExecutionEntity.java:521-525`);
they write to its parent scope, which a process instance lacks (`IoParameter.java:50-51`, `OutputParameter.java:44-53`).
The leaves that reach it are an uncaught Error under `UnhandledError.endsThrowingPath` and a completion with no outgoing
flow (`Feature.Flow.outflow`), a Sub-Process's included. No Multi-Instance node reaches it: admission refuses its output
parameters (`multiInstance.mappings`), as CIB does at deployment (`BpmnParse.java:4854-4856`). An End Event's outputs
are refused at admission, as CIB refuses them (`:4851-4853`), and so is every Event's parameters (`event.inputOutput`),
which lifting widens this to an intermediate Event; a compensation handler completes into its run, never through a
leave with no flow. -/
def Ctx.rerunsOutputs (ctx : Ctx) (state : State) (element : ElementId) (scope : ScopeOccurrenceId) (id : OccurrenceId) :
    Bool :=
  match ctx.program.options.rootOutputsRerun with
  | .none => false
  | .rollsBack =>
    (ctx.program.element? element).any (fun node =>
      !node.parameters.2.isEmpty) &&
    state.instanceRoot scope == scope && ctx.lastPath state scope id

/-- `bindings` with only the last binding of each target, by target name: a target bound twice keeps the value written
last, as CIB's sequential writes do, and the bindings, one per target, then commute, so they are kept in the name order
a publication shows them in. -/
def lastWrites (bindings : List (String × Value)) : List (String × Value) :=
  (keyed bindings).mergeSort fun left right => decide (left.1 ≤ right.1)

/-- A mapping source's evaluation: an expression's by the profile's evaluator, a structured value's by `construct`. -/
def Ctx.evaluateSource (ctx : Ctx) (context : EvalContext) : MappingSource → Evaluation
  | .expression body => ctx.evaluate context body
  | .structured nodes => ctx.construct context nodes

/-- Evaluate each mapping's source in document order, as CIB runs a parameter list one at a time
(`IoMapping.java:38-48`), against `reads earlier`, the context given the bindings `earlier` the mappings before it
made. A failed source is read by the mapping's dialect: a Data Association's source is unavailable (`none`,
BPMN 2.0.2 §10.4.2, which the caller decides on) and the later sources are still evaluated, an `ioParameter`
source, an expression or a structured value, rolls the command back with the evaluation's own code (CIB-EXT-0024),
and a `callVariable` copy reads null (CIB-EXT-0021). The first rollback or `unsupported` ends the evaluation, so a later mapping is never reached, as in
CIB, where the first throwing parameter ends the command. A target bound twice keeps its last value (`lastWrites`).
Features share it here because they never import each other. -/
def Ctx.evaluateMappingsWith (ctx : Ctx) (reads : List (String × Value) → EvalContext) (mappings : List Mapping) :
    Except Failure (Option (List (String × Value))) := do
  let (made, available) ← mappings.foldlM (init := ([], true)) fun (made, available) mapping =>
    match ctx.evaluateSource (reads made) mapping.source with
    | .value value => .ok (made ++ [(mapping.target, value)], available)
    | .unsupported code => .error (.unsupported code)
    | .request request => .error (.request request)
    | .failure code =>
      match mapping.dialect with
      | .dataAssociation => .ok (made, false)
      | .ioParameter => .error (.rolledBack code)
      | .callVariable => .ok (made ++ [(mapping.target, .null .untyped)], available)
  return if available then some (lastWrites made) else none

/-- A CIB business key, a Signal throw's (CIB-EXT-0040) or a called instance's (`camunda:in businessKey`): a String,
`null` being none; another type is CIB's failed cast (`CallableElement.getBusinessKey`), which rolls back with
`castFailure`. A key is an identifier (`Ctx.identifier`). Features share it here because they never import each other. -/
def Ctx.evaluateBusinessKey (ctx : Ctx) (context : EvalContext) (castFailure : String) :
    Option Expression → Except Failure (Option String)
  | none => .ok none
  | some expression =>
    match ctx.evaluate context expression with
    | .value value => do
      match ← value.asText with
      | .text key => some <$> ctx.identifier key
      | .null => .ok none
      | .other => .error (.rolledBack castFailure)
    | .failure code => .error (.rolledBack code)
    | .unsupported code => .error (.unsupported code)
    | .request request => .error (.request request)

/-- `evaluateMappingsWith` where every mapping reads `context`, which no earlier mapping changes. -/
def Ctx.evaluateMappings (ctx : Ctx) (context : EvalContext) (mappings : List Mapping) :
    Except Failure (Option (List (String × Value))) :=
  ctx.evaluateMappingsWith (fun _ => context) mappings

/-- What an Activity's or a Scope's next output mapping reads, given the outputs `written` before it: `own`, the frame's
submitted values and own locals, `installed`, the values the frame set before its outputs run, then `outer`, the chain
the outputs are written into. Under `OutputContext.activityScope` the outputs read every name where CIB holds it when
the next parameter resolves in the frame. CIB writes each output parameter into the outer scope before it evaluates the
next one (`IoMapping.java:44-48`, `OutputParameter.java:44-52`), so the outputs already written stand behind `own`, the
latest first. An installed value went through `setVariable` on the frame's execution (`AbstractVariableScope.java:331-345`):
one of a name the frame holds is that local and shadows, any other reached its nearest owner or the root, where a
later write of the same name replaces it, so it stands behind the written outputs and ahead of the outer chain
(CIB-EXT-0031). -/
def Ctx.outputReads (ctx : Ctx) (nowMs : Nat) (own installed outer : List (String × Value))
    (written : List (String × Value)) : EvalContext :=
  match ctx.program.options.outputContext with
  | .submission => { variables := installed ++ own ++ outer, nowMs, bounds := ctx.program.options.bounds }
  | .activityScope =>
    let (held, outward) := installed.partition fun (name, _) => own.any (·.1 == name)
    { variables := held ++ own ++ written.reverse ++ outward ++ outer, nowMs, bounds := ctx.program.options.bounds }

/-- The bindings of `mappings` where an unavailable source has no state to wait in, a semantic failure. -/
def Ctx.requireMappingsWith (ctx : Ctx) (reads : List (String × Value) → EvalContext) (mappings : List Mapping) :
    Except Failure (List (String × Value)) := do
  match ← ctx.evaluateMappingsWith reads mappings with
  | some bindings => .ok bindings
  | none => .error (.semanticFailure .model "mapping-source-unavailable")

/-- A copy list's bindings in document order (CIB-EXT-0021, CIB-EXT-0040): each value copy evaluated against `context`
as `evaluateMappings` evaluates it, and each `variables="all"` entry copying `all scopeLocal`, innermost frame first, a
later target replacing an earlier (`CallableElement.java:127-135`, `VariableMap.put`, `putAll`). CIB collects an
all-entry's name from the nearest frame that holds it (`AbstractVariableScope.java:110-125`), so its bindings are
reversed: a shadowed name's innermost binding comes last and `lastWrites` keeps it. An unavailable source leaves the
later entries evaluated and the list unavailable (`none`). Features share it here because they never import each
other. -/
def Ctx.spliceCopies (ctx : Ctx) (context : EvalContext) (all : Bool → List (String × Value)) (copies : List VariableCopy) :
    Except Failure (Option (List (String × Value))) := do
  let (made, available) ← copies.foldlM (init := ([], true)) fun (made, available) entry =>
    match entry with
    | .copy mapping => do
      match ← ctx.evaluateMappings context [mapping] with
      | some bindings => .ok (made ++ bindings, available)
      | none => .ok (made, false)
    | .allVariables scopeLocal => .ok (made ++ (all scopeLocal).reverse, available)
  return if available then some (lastWrites made) else none

/-- `requireMappingsWith` where every mapping reads `context`. -/
def Ctx.requireMappings (ctx : Ctx) (context : EvalContext) (mappings : List Mapping) :
    Except Failure (List (String × Value)) :=
  ctx.requireMappingsWith (fun _ => context) mappings

/-- The frame the outputs of the Activity occurrence `occurrence` in `scope` read besides the submitted values: nothing
under the standards reading; under `OutputContext.activityScope` (CIB-EXT-0031) its own locals, the captured inputs,
and the chain from `scope`, into which the outputs are written, which `Ctx.outputReads` orders. -/
def Ctx.activityScope (ctx : Ctx) (state : State) (occurrence : OccurrenceId) (scope : ScopeOccurrenceId) :
    List (String × Value) × List (String × Value) :=
  match ctx.program.options.outputContext with
  | .submission => ([], [])
  | .activityScope => (((state.localScope? occurrence).map state.ownVariables).getD [], state.visible ctx.program scope)

/-- The outputs a completion writes, from the values it submits. The submission must be exactly the Activity's
OutputSet ([BPMN 2.0.2 §10.4.1](../../docs/reference/bpmn-2.0.2/README.md)): every output mapping evaluates against
the submitted values alone, no name is submitted twice, and no submitted value is superfluous (dropping it leaves
the outputs evaluable). Anything else is rejected, so a completion never commits a partial or unmediated write. Under
`LocalValues.activityLocals` a superfluous value is an Activity local that ends with the Activity, never written
(CIB-EXT-0015). The mappings also read `scope` behind the submitted values (`Ctx.activityScope`), and `installed`, the
values the completion set through the Activity's frame before its outputs run, where that write left them
(`Ctx.outputReads`); no name is installed twice either. -/
def Ctx.completionOutputs (ctx : Ctx) (nowMs : Nat) (unconsumed : LocalValues) (mappings : List Mapping)
    (scope : List (String × Value) × List (String × Value)) (installed values : List (String × Value)) :
    Except Failure (List (String × Value)) :=
  let evaluated (variables : List (String × Value)) :=
    ctx.evaluateMappingsWith (ctx.outputReads nowMs (variables ++ scope.1) installed scope.2) mappings
  let fills (variables : List (String × Value)) : Bool :=
    match evaluated variables with
    | .ok (some _) => true
    | .ok none => false
    | .error _ => false
  let names := values.map (·.1)
  let given := names ++ installed.map (·.1)
  if given.eraseDups.length != given.length then .error (.rejected "duplicate-output")
  else
    match evaluated values with
    | .error failure => .error failure
    | .ok none => .error (.rejected "output-unavailable")
    | .ok (some written) =>
      match unconsumed with
      | .activityLocals => .ok written
      | .outputSet =>
        if names.any (fun name => fills (values.filter (·.1 != name))) then .error (.rejected "undeclared-output")
        else .ok written


/-- The occurrences the reference `ref` may name, in key order: under the reference's public key, the one the
reference index holds (`State.refs`) for each element its public identifier names (`Program.publicNamed`), one lookup
each (DC21), never a pass over the occurrences. -/
def Ctx.refOccurrences (ctx : Ctx) (state : State) (ref : OccurrenceRef) : List Occurrence :=
  ((ctx.program.publicNamed ref.element).filterMap fun element =>
    (state.refs[({ processInstanceId := .named ref.processInstanceId, element, activation := .committed ref.activation
                   role := ref.role } : OccurrenceKey)]?).bind state.occurrence?).mergeSort fun a b => compare a.id b.id != .gt

/-- The open item with the public identity `occurrence` whose view has the detail `detail` reads, with that detail: the
first in the order the items opened (`inOpenOrder`) among the items of the occurrences the reference may name
(`Ctx.refOccurrences`), each read as its key range (`State.ownItems`), never a pass over the open items. -/
def itemDetail? {α : Type} (ctx : Ctx) (state : State) (occurrence : OccurrenceRef) (detail : WaitView → Option α) :
    Option (OpenItem × α) :=
  (inOpenOrder ctx.positionLe ((ctx.refOccurrences state occurrence).flatMap (state.ownItems ·.id))).findSome? fun item =>
    if ctx.program.publicId item.element == occurrence.element &&
        ((state.occurrence? item.id.occurrence).map (·.activation)) == some (.committed occurrence.activation) &&
        (state.instanceOf item.scope).text == occurrence.processInstanceId &&
        (state.occurrence? item.id.occurrence).any (·.role.sharesCounter occurrence.role)
    then (detail item.kind.view).map (item, ·) else none

/-- The open item with the public identity `occurrence` whose view has the detail `detail` reads. -/
def item? {α : Type} (ctx : Ctx) (state : State) (occurrence : OccurrenceRef) (detail : WaitView → Option α) :
    Option OpenItem :=
  (itemDetail? ctx state occurrence detail).map (·.1)

/-- The subscription `element` itself opens its item with: a catch Event's or an Event Sub-Process start's. An Activity's
own subscription (a Receive Task) is the work feature's. -/
def ownSubscription? (ctx : Ctx) (element : Element) : Option Subscription :=
  (element.event?.bind (·.2.catch?)) <|>
    ((element.start?.bind (·.1.parent)).bind ctx.program.element? |>.bind (·.scope?) |>.bind fun (_, payload) =>
      (ctx.eventStart payload).map (·.1))

/-- The subscription the element `id` opens its item with: a boundary's or its own (`ownSubscription?`). Subscriptions
and Correlation share it here because features never import each other; Subscriptions asks it of an open item's element
and of an element a ranking names. -/
def subscription? (ctx : Ctx) (id : ElementId) : Option Subscription :=
  match ctx.program.boundary? id with
  | some (_, boundary) => some boundary.subscription
  | none => (ctx.program.element? id).bind (ownSubscription? ctx)

/-- Every element of the program that opens an item with a subscription, with that subscription: all `subscription?`
finds (`Laws.Hooks.subscription?_listed`), in one pass over the program. -/
def subscribers (ctx : Ctx) : List (ElementId × Subscription) :=
  ctx.program.elements.flatMap fun element =>
    (((element.envelope?.map (·.boundaries)).getD []).map fun boundary => (boundary.id, boundary.subscription)) ++
      (ownSubscription? ctx element).toList.map (element.header.id, ·)

/-- The correlation keys a trigger models, which a publication is matched with: the one reading of them, which
`Hooks.correlates` asks of a waiting item and the commit of every subscriber (`Step.keyedElements`). -/
def Trigger.modeledKeys (trigger : Trigger) : List CorrelationCriterion :=
  (trigger.message?.map (·.correlation)).getD []

/-- The one way a boundary fires: an interrupting boundary first cancels the occurrence `host` it hangs on, if any; then
the boundary's occurrence, the reservation `reserved` or a fresh one, begins and leaves on its flows in `scope`
(BPMN 2.0.2 §13.5.3, §10.5.6). A fresh one's begin offers `offers`, a caught raise's (`Signal.occur`); a reservation is a
subscription's, whose firing carries none. -/
def Boundary.fire (boundary : Boundary) (host reserved : Option OccurrenceId) (scope : ScopeOccurrenceId)
    (writes : List (String × Value)) (offers : List WriteEvent) (state : State) : State :=
  let interrupted := match boundary.interrupting, host with
    | true, some owner => state.signal (.cancel owner)
    | true, none => state
    | false, _ => state
  let leave : Leave := .flows boundary.outgoing
  interrupted.signal <| match reserved with
    | some id => .complete id leave (.values writes) .outward
    | none => .occur boundary.id scope leave writes .outward offers

/-- What a Scope begins with besides its evaluated inputs. `inner` is the reservation of an Event Sub-Process's start
Event, when a subscription triggered it, `handled` the Error that began it, when one did, `locals` the values a
Message delivery sets on the triggered scope (`BeginRequest.locals`), and `offers` the writes a raise it caught left
unoffered (`BeginRequest.offers`), which its outer dispatch offers (`Step.Proceeds.carried`). -/
structure ScopeEntry where
  inner : Option OccurrenceId := none
  handled : Option InstanceFailure := none
  locals : List (String × Value) := []
  offers : List WriteEvent := []

/-- The default of every lifecycle hook: the mechanism is not registered, a wiring defect `Registry.hooks` excludes. -/
def refuse {α : Type} (code : String) : α → Outcome := fun _ => .error (.semanticFailure .invariant code)

structure Hooks where
  /-- Starts: a start Event's occurrence began; what its trigger carried is written already (`Step.beginRoot`). -/
  arriveStart : Ctx → Header → StartPayload → Occurrence → State → Outcome :=
    fun _ _ _ _ => refuse "start"
  /-- Starts: what a start Event's trigger writes, with the state at its logical time (`Feature.Starts.startValues`). -/
  startValues : Ctx → StartPayload → StartTrigger → State → Except Failure (State × List (String × Value)) :=
    fun _ _ _ _ => .error (.semanticFailure .invariant "startValues")
  /-- Work: an Activity occurrence's entry, the first stage of its begin (R-69, `Step.activityEntry`): its inputs
  evaluated and its local scope entered, or the occurrence held (`none`). -/
  enterActivity : Ctx → Header → ActivityPayload → Occurrence → State →
      Except Failure (State × Option (List (String × Value))) :=
    fun _ _ _ _ _ => .error (.semanticFailure .invariant "activity")
  /-- Work: an entered Activity's behaviour, its begin's last stage, given its inputs, the state its begin started from
  and the state its earlier stages left. -/
  behaveActivity : Ctx → Header → ActivityPayload → Occurrence → List (String × Value) → State → State → Outcome :=
    fun _ _ _ _ _ _ => refuse "activity"
  /-- MultiInstance: a body occurrence's entry (R-69): the body scope occurrence it enters, its counters unset, or the
  body held (`none`). -/
  enterBody : Ctx → Header → Envelope → MultiInstance → Occurrence → State →
      Except Failure (State × Option ScopeOccurrenceId) :=
    fun _ _ _ _ _ _ => .error (.semanticFailure .invariant "multiInstance")
  /-- MultiInstance: an entered body's behaviour in the scope occurrence its entry entered: its count read, then the
  body completed at once or its counters set and its instances begun or staged. -/
  behaveBody : Ctx → Header → Envelope → MultiInstance → Occurrence → ScopeOccurrenceId → State → Outcome :=
    fun _ _ _ _ _ _ => refuse "multiInstance"
  /-- Scopes: a Scope occurrence's entry (R-69): an interrupting Event Sub-Process's clearing and the scope occurrence it
  enters with its inputs, or the occurrence held (`none`). -/
  enterSubProcess : Ctx → Header → ScopePayload → Occurrence → ScopeEntry → State →
      Except Failure (State × Option ScopeOccurrenceId) :=
    fun _ _ _ _ _ _ => .error (.semanticFailure .invariant "scope")
  /-- Scopes: an entered Scope's behaviour, its start Event begun inside the scope occurrence it entered. -/
  behaveSubProcess : Ctx → Header → ScopePayload → ScopeEntry → ScopeOccurrenceId → State → Outcome :=
    fun _ _ _ _ _ => refuse "scope"
  /-- Flow: a Gateway occurrence's behaviour, its begin's last stage, and what a parked join's offer runs again
  (`Step.offerParked`), which is no begin. -/
  arriveGateway : Ctx → Header → GatewayPayload → Occurrence → State → Outcome :=
    fun _ _ _ _ => refuse "gateway"
  /-- Work: a catching or throwing Event's frame with its inputs (R-16), or the state unchanged where it has none. -/
  enterEvent : Ctx → Header → EventPayload → Occurrence → State → Outcome := fun _ _ _ _ => refuse "event"
  /-- Subscriptions: a catch Event's own opening (R-69's stage 2, D5): its subscription's item, unevaluated. -/
  openCatch : Ctx → Subscription → Occurrence → State → Outcome := fun _ _ _ => refuse "catchEvent"
  /-- Subscriptions: a catch Event's behaviour: its own item evaluated once where it is Conditional
  (`IntermediateConditionalEventBehavior.execute`), and fired when it holds. -/
  behaveCatch : Ctx → Occurrence → State → Outcome := fun _ _ => refuse "catchEvent"
  /-- Propagation. -/
  arriveThrow : Ctx → Header → EventPayload → Throw → Occurrence → State → Outcome :=
    fun _ _ _ _ _ => refuse "throwEvent"
  /-- Flow. -/
  arriveLink : Ctx → Header → EventPayload → Occurrence → State → Outcome := fun _ _ _ _ => refuse "linkEvent"
  /-- Scopes: the scope occurrence of a Scope element is idle. The last argument is its owning occurrence. -/
  completeScope : Ctx → Header → ScopePayload → ScopeOccurrence → Occurrence → State → Outcome :=
    fun _ _ _ _ _ => refuse "completeScope"
  /-- Work: the root of a called process instance is idle; the header and payload are its Call Activity's. -/
  completeCall : Ctx → Header → ActivityPayload → ScopeOccurrence → Occurrence → State → Outcome :=
    fun _ _ _ _ _ => refuse "completeCall"
  /-- MultiInstance: the scope occurrence of a Multi-Instance body is idle. -/
  completeBody : Ctx → Header → Envelope → MultiInstance → Occurrence → State → Outcome :=
    fun _ _ _ _ _ => refuse "completeBody"
  /-- Work: complete an open User Task with the submitted values. -/
  completeUserTask : Ctx → Header → ActivityPayload → OpenItem → List (String × Value) → State → Outcome :=
    fun _ _ _ _ _ => refuse "completeUserTask"
  /-- Work: change the open User Task item `OpenItem`, whose detail is given, as the host's update says. -/
  updateUserTask : Ctx → OpenItem → UserTaskDetail → UserTaskUpdate → State → Outcome :=
    fun _ _ _ _ => refuse "updateUserTask"
  /-- Work: the outcome of an open effect. -/
  effectResult : Ctx → OpenItem → EffectOutcome → State → Outcome := fun _ _ _ => refuse "effectResult"
  /-- Work: retry the open incident item `OpenItem`, whose detail is given; `Step.command` checked the generation. -/
  retryIncident : Ctx → OpenItem → IncidentDetail → State → Outcome := fun _ _ _ => refuse "retryIncident"
  /-- Work: end the instance as cancelled, for an open incident whose generation and cancellability `Step.command` checked,
  or for the general cancellation `Step.cancelInstance` admitted. -/
  cancelIncidentProcess : Ctx → State → Outcome := fun _ => refuse "cancelIncidentProcess"
  /-- Subscriptions: set the retries of the open job or Timer item, which a failed run lowers (`Step.jobFailure`) and a
  retry of its incident raises (`Step.command`), and the due time a retry cycle moves it to (`failedRun`). -/
  setJobRetries : Ctx → OpenItem → Nat → Option FailedRun → State → Outcome := fun _ _ _ _ => refuse "setJobRetries"
  /-- Work: a message or timer subscription an Activity opened itself (a Receive Task) fired. -/
  triggerActivity : Ctx → Header → ActivityPayload → OpenItem → Fired → State → Outcome :=
    fun _ _ _ _ _ => refuse "triggerActivity"
  /-- Subscriptions: any other message or timer subscription fired (catch Events, boundaries, Event Sub-Process
  starts, Event-Based Gateway arms). -/
  trigger : Ctx → OpenItem → Fired → State → Outcome := fun _ _ _ => refuse "trigger"
  /-- Subscriptions: open, inside a begin (R-69 stage 2), the begun occurrence's boundaries or arms when asked and the
  Event Sub-Process starts of the scope occurrence its entry opened, evaluating none. -/
  openBegun : Ctx → Occurrence → Bool → Option ScopeOccurrenceId → State → Outcome := fun _ _ _ _ => refuse "openBegun"
  /-- Work: open the Timers an Activity's begin opens itself, the last of R-69's stage 2: a User Task's timeouts. -/
  openTimers : Ctx → ActivityPayload → Occurrence → State → Outcome := fun _ _ _ => refuse "openTimers"
  /-- Subscriptions: a begin's outer dispatch of the writes given, after its start listeners, to the open items it did
  not open, then, unless a firing of that dispatch interrupts the begun occurrence, the first evaluation (R-69 stage 4b) of
  the Conditionals `openBegun` opened; and whether a firing either queued interrupts the begun occurrence, whose behaviour
  then does not run. -/
  evaluateBegun : Ctx → Occurrence → Bool → Option ScopeOccurrenceId → List WriteEvent → State →
      Except Failure (State × Bool) :=
    fun _ _ _ _ _ _ => .error (.semanticFailure .invariant "evaluateBegun")
  /-- Subscriptions: the offer of a take's listener writes to the open items, and whether a firing it queued removes
  the scope occurrence the flow lies in, whose target then does not begin. -/
  evaluateTaken : Ctx → ScopeOccurrenceId → List WriteEvent → State → Except Failure (State × Bool) :=
    fun _ _ _ _ => .error (.semanticFailure .invariant "evaluateTaken")
  /-- Subscriptions: the first evaluation of the Event Sub-Process starts of the instance root given, the root's or a called
  root's, before its start Event begins (`Step.openInstance`), offering no write: the start Event's begin offers the
  instance's delayed writes (`Step.offerDelayed`). The answer is whether a firing withdraws the instance's work, so the
  start Event does not begin. -/
  evaluateRoot : Ctx → ScopeOccurrenceId → State → Except Failure (State × Bool) :=
    fun _ _ _ => .error (.semanticFailure .invariant "evaluateRoot")
  /-- Subscriptions: open the root's Event Sub-Process starts, evaluating none, before a root start begins or stands as
  its job (`Step.openRootStart`); the instance-start unit evaluates them first (`evaluateRoot`, `Step.openInstance`). -/
  openRoot : Ctx → State → Outcome := fun _ => refuse "openRoot"
  /-- Propagation: `Signal.raise`, with whether a catcher it queued carries the raise's unoffered writes (`Origin.offers`)
  to its begin, which then offers them in the raise's place. -/
  raise : Ctx → Raised → Origin → State → Except Failure (State × Bool) :=
    fun _ _ _ _ => .error (.semanticFailure .invariant "raise")
  /-- Compensation: `Signal.compensate`. -/
  compensate : Ctx → ScopeOccurrenceId → Option ElementId → OccurrenceName → Option OccurrenceId → Option Resume → State → Outcome :=
    fun _ _ _ _ _ _ => refuse "compensate"
  /-- Compensation: `Signal.compensationReady`. -/
  compensationReady : Ctx → ScopeOccurrenceId → OccurrenceName → Nat → State → Outcome :=
    fun _ _ _ _ => refuse "compensationReady"
  -- The completion pipeline, in the order `Step` runs it
  /-- Subscriptions: disarm the items attached to the completing occurrence. -/
  leave : Ctx → Occurrence → State → Outcome := fun _ _ => refuse "leave"
  /-- Flow: resolve a completion's outgoing flows when the profile evaluates its conditions before its output writes
  (`ConditionOrder.beforeOutputs`); otherwise the leave is unchanged and `outflow` resolves it. -/
  select : Ctx → Occurrence → Leave → State → Except Failure Leave :=
    fun _ _ _ _ => .error (.semanticFailure .invariant "select") -- a registry without the hook
  /-- Listeners: run a begun occurrence's start listeners (`leave` none) or a completing one's end listeners in order,
  each asked of the host and its writes landing at once; a listener that throws a BPMN error queues its raise, carrying
  the given writes an earlier raise left unoffered (a begin's `Step.Proceeds.carried`) before the micro-step's own
  (`State.raiseCarrying`), and ends the run. A site that declares none answers `silent` and changes nothing. -/
  listen : Ctx → Occurrence → Option Leave → List WriteEvent → State → Except Failure (State × Listened) :=
    fun _ _ _ _ _ => .error (.semanticFailure .invariant "listen")
  /-- Listeners: run the take listeners of a flow whose token stands in the scope occurrence, left by the occurrence
  the token carries (`Token.flow`), as `listen` runs a site's. -/
  take : Ctx → FlowId → ScopeOccurrenceId → Option FlowSource → State → Except Failure (State × Listened) :=
    fun _ _ _ _ _ => .error (.semanticFailure .invariant "take")
  /-- Data: apply writes from a scope occurrence: a completion's, and `Signal.write`. -/
  writeOutputs : Ctx → ScopeOccurrenceId → List (String × Value) → Writer → State → Outcome :=
    fun _ _ _ _ => refuse "writeOutputs"
  /-- Data: `Signal.remove`. -/
  removeVariables : Ctx → ScopeOccurrenceId → List String → WriteSource → State → Outcome := fun _ _ _ _ => refuse "removeVariables"
  /-- Compensation: retain the completed occurrence when its element has a handler. -/
  completed : Ctx → Occurrence → State → Outcome := fun _ _ => refuse "completed"
  /-- Flow: leave through flows. -/
  outflow : Ctx → Occurrence → Leave → State → Outcome := fun _ _ _ => refuse "outflow"
  /-- Flow: `element` stands its `asyncBefore` as a job in the scope occurrence instead of beginning: a token taken on
  `incoming` reached it (`Element.jobBefore`), or no flow did, as for a start Event (`Program.standingStart?`). -/
  standBefore : Ctx → ElementId → Option FlowId → ScopeOccurrenceId → State → Outcome :=
    fun _ _ _ _ => refuse "standBefore"
  /-- MultiInstance: one instance of the body occurrence completed, ending as `InstanceCompletion` tells. -/
  instanceCompleted : Ctx → OccurrenceId → Occurrence → List (String × Value) → InstanceCompletion → State → Outcome :=
    fun _ _ _ _ _ => refuse "instanceCompleted"
  /-- MultiInstance: one instance of the body occurrence left without completing, raised away from a body that stays. -/
  instanceEnded : Ctx → OccurrenceId → Occurrence → State → Outcome := fun _ _ _ => refuse "instanceEnded"
  /-- Compensation: a compensation handler's occurrence completed. -/
  handlerCompleted : Ctx → Occurrence → State → Outcome :=
    fun _ _ => refuse "handlerCompleted"
  /-- Compensation: a compensation handler's occurrence left without completing, raised by an event. -/
  handlerEnded : Ctx → Occurrence → State → Outcome :=
    fun _ _ => refuse "handlerEnded"
  -- Notifications
  /-- A generic cancellation removed the occurrence; a feature that must react has this one place. -/
  cancelled : Ctx → Occurrence → State → Outcome := fun _ _ state => .ok state
  /-- Listeners: run the start listeners (`.start`) or end listeners (`.end cancelled`) of the process whose instance
  has the root given, the root's or a called root's, in order at that root, each asked of the host and its writes landing
  from the root; a raise rolls the input back, as CIB handles no BPMN error from a process listener
  (`AbstractPvmEventAtomicOperation.java:43,62`). -/
  processListen : Ctx → ListenerEvent → ScopeOccurrenceId → State → Outcome := fun _ _ _ state => .ok state
  /-- Subscriptions: variables were written (PC-CONDITION-01). -/
  written : Ctx → List WriteEvent → State → Outcome := fun _ _ state => .ok state
  -- Queries and the evaluator
  /-- The evaluator, given the running input's issuer (`Ctx.issuer`), which `Step` fixes for the input's closure as
  `Ctx.evaluate`. -/
  evaluate : Option Issuer → EvalContext → Expression → Evaluation := fun _ _ _ => .failure "no-evaluator"
  /-- `Ctx.construct`, given the issuer as `evaluate` is: a structured value's leaves are expressions, which read the
  authenticated user as any other expression does. -/
  construct : Option Issuer → EvalContext → List ParameterNode → Evaluation :=
    -- a registry that builds no structured value answers this for a source admission admitted.
    fun _ _ _ => .unsupported "mapping.structuredParameter"
  /-- Flow: whether a Gateway's begin opens its arms (an Event-Based Gateway's, R-69's stage 2). -/
  opensArms : Ctx → Header → GatewayPayload → Occurrence → Bool := fun _ _ _ _ => false
  /-- Subscriptions: `Ctx.catches`. -/
  catches : Raised → Trigger → Option Catch := fun _ _ => none
  /-- Scopes: `Ctx.eventStart`. -/
  eventStart : ScopePayload → Option (Subscription × Bool) := fun _ => none
  /-- Subscriptions: whether `element`, a public element identity, opens a Conditional item (a catch, an Event-Based
  Gateway arm, a boundary or an Event Sub-Process start, interrupting or not), so `Step` rejects a ranking that names
  anything else before the transition. -/
  competes : Ctx → ElementId → Bool := fun _ _ => false
  /-- Starts: the root start Events a start input's trigger fires, in document order; `chooseStart` picks the one
  the input starts. `Kernel.Population` asks it too, to start every fired start. -/
  startsFired : Ctx → StartInput → Except Failure (List ElementId) := fun _ _ => .ok []
  /-- Correlation: whether a publication on the channel with these criteria reaches the open item, read in the current
  state: a Message subscription, or a Receive Task's own wait under `MessageCorrelation.apiCriteria`; `false` for any
  other item. `Kernel.Population` asks it to find a publication's receivers. -/
  correlates : Ctx → OpenItem → MessageChannel → List CorrelationMatch → State → Except Failure Bool :=
    fun _ _ _ _ _ => .error (.semanticFailure .invariant "correlates") -- a registry without the hook
  /-- Subscriptions: the open item a `deliver` input fires, with its firing, or the delivery's refusal; `Kernel.Step`
  fires it. -/
  delivered : Ctx → DeliveryInput → State → Except Failure (OpenItem × Fired) :=
    fun _ _ _ => .error (.semanticFailure .invariant "delivered") -- a registry without the hook

/-- `hooks` whose writer is `mark`ed for each list of writes, which `Step`'s pipeline hands it as before: how the runner's
`transientWrites` fixture sets a variable for its transaction alone, since no input's marks reach the writer (R-41). -/
def Hooks.marking (hooks : Hooks) (mark : List (String × Value) → Writer → Writer) : Hooks :=
  { hooks with writeOutputs := fun ctx scope writes writer => hooks.writeOutputs ctx scope writes (mark writes writer) }

end Kernel
