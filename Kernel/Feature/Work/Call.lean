module

public import Kernel.Hooks
public import Kernel.State.Called

/-! # Work: Call Activities

A Call Activity starts an instance of a called process the program carries
([BPMN 2.0.2 §10.3.6](../../../docs/reference/bpmn-2.0.2/README.md)): a scope occurrence inside the Call's scope
occurrence that is the called instance's root, named by `State.calledInstanceId` and holding the Call's input
values as its only variables, so the caller's variables stay invisible in the called process. The called process's
none start Event emits inside it. When the root is idle, the Call's output mappings are evaluated against the
called root's variables, the called instance is left with everything in it, and the outputs are written outward
from the Call's scope occurrence before its outgoing flows receive tokens.
-/

public section

namespace Kernel.Feature.Work.Call

/-- The called process the Call on `header`'s element names, the one its selector admits at its caller's deployment
(`Program.calledProcessFor`, `Program.caller`). An expression-named called element, a call of the root process
and a selector admitting no process or several are refused at admission (`work.call.calledElementExpression`,
`work.call.rootProcess`, `work.call.calledProcessMissing`, `work.call.ambiguous`). -/
def calledProcess (ctx : Ctx) (header : Header) (work : CallWork) : Except Failure CalledProcess :=
  let resolution := ctx.program.options.calledElementResolution
  match work.calledElement with
  | .expression _ => .error (.unsupported "work-call-called-element-expression")
  | .literal _ =>
    if ctx.program.callsRoot resolution work then .error (.unsupported "work-call-root-process")
    else match ctx.program.calledProcessFor resolution (ctx.program.caller header) work with
      | [process] => .ok process
      | _ => .error (.semanticFailure .invariant "call-without-called-process")

/-- Whether the Call's copied input mappings (`copiedMappings work.inputs`) make its InputSet unavailable to the
occurrence `occurrence` in `state`: a Data Association's source is unavailable (BPMN 2.0.2 §10.4.2,
`Ctx.evaluateMappingsWith`). A held Activity is Ready, not Running, so `Feature.Work.enterActivity` decides this before
its begin opens anything (§13.5.4); the called instance is created at its release (§13.3.4). A semantic failure of the
evaluation is no unavailability: `invoke` raises it in the behaviour. `state` has the Call's frame entered, the one
`invoke` copies from (`State.ownScope`), so the hold and the copies read the same variables: read before the frame, a
copy of the Call's own input would hold although its invocation finds it (#373). -/
def inputsUnavailable (ctx : Ctx) (work : CallWork) (occurrence : Occurrence) (state : State) : Bool :=
  match ctx.evaluateMappings (state.evalContext ctx.program (state.ownScope occurrence.id occurrence.scope))
      (copiedMappings work.inputs) with
  | .ok none => true
  | _ => false

/-- The Call's input copies (`camunda:in`) evaluated on its own frame (`State.ownScope`), as CIB evaluates them on the
Call's execution (`CallableElementActivityBehavior.java:116`): a `variables="all"` entry copies every variable visible
from the frame, the nearest holder of each name, or with `local="true"` the frame's own variables
(`CallableElementParameter.java:54-60`, R-34). -/
def inputCopies (ctx : Ctx) (state : State) (occurrence : Occurrence) (work : CallWork) :
    Except Failure (Option (List (String × Value))) :=
  let frame := state.ownScope occurrence.id occurrence.scope
  ctx.spliceCopies (state.evalContext ctx.program frame)
    (fun scopeLocal => if scopeLocal then state.ownVariables frame else state.visible ctx.program frame) work.inputs

/-- Whether a copy entry is marked `local="true"`. -/
def copyLocal : VariableCopy → Bool
  | .copy mapping => mapping.scopeLocal
  | .allVariables scopeLocal => scopeLocal

/-- The Call's output copies (`camunda:out`) read from the called root `root`, as CIB passes them
(`CallableElementActivityBehavior.java:132-139`): the outward map, then the local one. A `variables="all"` entry copies
the called root's own variables, as the called process instance has no parent variable scope (R-34). CIB drops the
body's three counters from the outward map (`:48`, `:160-167`): for an all-entry that is part of what it copies, while a
value copy targeting one is refused (CIB-LIM-0004). `none` when a source is unavailable. -/
def outputCopies (ctx : Ctx) (state : State) (root : ScopeOccurrenceId) (copies : List VariableCopy) :
    Except Failure (Option (List (String × Value) × List (String × Value))) := do
  let reads := state.evalContext ctx.program root
  let held := state.ownVariables root
  let outward ← ctx.spliceCopies reads (fun _ => held) (copies.filter (!copyLocal ·))
  let own ← ctx.spliceCopies reads (fun _ => held) (copies.filter copyLocal)
  match outward, own with
  | some outward, some own => pure (some (outward.filter fun (name, _) => !multiInstanceCounterNames.tail.contains name, own))
  | _, _ => pure none

/-- The binding a called root begins with ahead of the Call's input copies (R-61): under `Initiator.installsActor` the
called process's initiator variable (`Program.initiatorOf`) bound to the user of the command that begins the Call, `null`
without one, so a copy of that name replaces it, as CIB sets it when the called instance's root execution initializes,
before the Call's input variables (`ExecutionEntity.java:400-406`, `PvmExecutionImpl.java:278-295`). The user is the one
an effect the Call opened would record (`Ctx.recordedIssuer`), none behind its own `asyncBefore`, whose job CIB runs
unauthenticated. -/
def calledInitiator (ctx : Ctx) (state : State) (occurrence : Occurrence) (process : CalledProcess) :
    Except Failure (List (String × Value)) :=
  if ctx.program.options.initiator == .installsActor then
    match ctx.program.initiatorOf (some process) with
    | none => .ok []
    | some name =>
      -- dynamic-only(mechanism CIB-LIM-0187): which user an effect's continuation runs as is the run's, not the model's
      if ctx.userUnknown then .error (.unsupported "call-initiator-after-effect")
      else (ctx.recordedIssuer state (behind ctx.program (state.keyOf occurrence))).map fun issuer =>
        [(name, (issuer.map (.string ·.userId)).getD (.null .untyped))]
  else .ok []

/-- Start the called instance: enter its root, open the called process's Event Sub-Process starts there (`openStarts`),
as CIB creates a starting instance's subscriptions before its `PROCESS_START` (`PvmExecutionImpl.java:278-295`), and
begin its none start, whose begin runs the instance-start unit (`Step.startEntry`): the called process's start listeners,
then those starts' first evaluation; the Call's begin opened its boundaries. A start marked `asyncBefore` stands its job
there instead (`stand`, `Program.startStands`, R-37), and the job's run begins it, running that unit then, as CIB's
`PROCESS_START` does. A called instance's
identifier embeds its caller's and the Call's activation (`State.calledInstanceId`), so a deep enough chain of Calls
outgrows `Bounds.instanceIdentityBytes` (OD14): under `declarationDepthFirst` it is refused before anything is evaluated,
by the identifier its activation's provisional number gives (`Ctx.nameFits`); under `orderInvariant`, where that number
depends on which units ran before, the commit alone refuses it (`Step.boundIdentities`). The Call's entry held it while
its InputSet was unavailable in this frame (`inputsUnavailable`), and the stages of its begin since keep what the copies
read where no start listener runs, which admission ensures by refusing every execution listener
(`listener.execution.profile`), so its inputs are available here (`Proofs.Step.registered_callInputsAvailable`); a
semantic failure of their evaluation follows the begin's first Conditional evaluation, as a Multi-Instance count's
does. -/
def invoke (ctx : Ctx) (header : Header) (work : CallWork) (occurrence : Occurrence)
    (openStarts : ScopeOccurrenceId → State → Outcome) (stand : ElementId → ScopeOccurrenceId → State → Outcome)
    (state : State) : Outcome := do
  let called := (state.instanceOf occurrence.scope).calledBy (ctx.program.publicId occurrence.element) occurrence.activation
  if !ctx.nameFits state called ctx.program.options.bounds.instanceIdentityBytes then
    .error (.unsupported "instance-identity-bound") -- dynamic-only(capacity): an identifier grows with its chain of Calls
  let process ← calledProcess ctx header work
  -- The Call's own frame, as CIB evaluates both on the Call's execution (`CallableElementActivityBehavior.java:116`, `:128`).
  let context := state.evalContext ctx.program (state.ownScope occurrence.id occurrence.scope)
  let some inputs ← inputCopies ctx state occurrence work
    | .error (.semanticFailure .invariant "call-inputs-unavailable")
  let businessKey ← ctx.evaluateBusinessKey context "call-business-key-type" work.businessKeys.getLast?
  match ctx.program.calledStart? process with
  | none => .error (.semanticFailure .invariant "called-process-without-none-start")
  | some start => do
    let initiator ← calledInitiator ctx state occurrence process
    let (state, root) := state.enterCalled ctx.program occurrence (initiator ++ inputs) process.definition businessKey
    let state ← openStarts root state
    if ctx.program.startStands start.id then stand start.id root state
    else .ok (state.signal (.begin { element := start.id, scope := root }))

/-- The body of `Hooks.completeCall`: return from the idle called instance whose root is `root`, once the called
process's end listeners ran there (`listen`), as CIB runs them before it passes the outputs
(`PvmAtomicOperationProcessEnd.java:37-61`). Its output copies are
written by signals of their own ahead of the completion, so the Call's outgoing conditions read them whatever the
condition order, as CIB passes them to the Call's execution before it leaves (`PvmAtomicOperationProcessEnd.java:61,90`,
`CallableElementActivityBehavior.java:132-159`): the outward ones first, then those marked local, which `locals` places
where the Call's own locals live (R-50), as CIB evaluates and sets the two lists in that order (`:135-139`). The Call
then completes with the empty submission, so its output parameters run as any Activity's do as it leaves (R-56,
CIB-EXT-0031, `ExecutionEntity.java:518-525`). A loop instance's copies apply at once through `write`
(`Data.writeOutputs`), its local ones too (`Feature.Work.completionLocals`), so its completion is the only signal and offers them
before the loop goes on (`Step.continueAfter`, CIB-INT-0042). -/
def returnFromCall (write : Ctx → ScopeOccurrenceId → List (String × Value) → Writer → State → Outcome) (ctx : Ctx)
    (header : Header) (_ : ActivityPayload) (work : CallWork) (root : ScopeOccurrence)
    (owner : Occurrence) (listen : CalledProcess → ListenerEvent → ScopeOccurrenceId → State → Outcome)
    (locals : List (String × Value) → State → Outcome) (state : State) : Outcome := do
  let state ← listen (← calledProcess ctx header work) (.end false) root.id state
  let some (outputs, own) ← outputCopies ctx state root.id work.outputs
    | .error (.semanticFailure .model "mapping-source-unavailable")
  let writer : Writer := { rule := .outward, source := .occurrence (state.keyOf owner) }
  let passed ← (if outputs.isEmpty then .ok state
    else if owner.continuation.body?.isSome then write ctx (state.ownScope owner.id owner.scope) outputs writer state
    else .ok (state.signal (.write (state.ownScope owner.id owner.scope) outputs writer)) : Outcome)
  let passed ← locals own passed
  .ok (passed.signal (.complete owner.id .outgoing (.activity .outputSet [] []) .outward))

/-- What `PropagationHooks.callOutputs` writes when a raised Error or Escalation reaches the called root `root`: its
Call's output mappings evaluated against the called instance, to be written outward from the Call's own frame
(`State.callerFrame`), as its normal return writes them, with the Call as the writer (CIB-EXT-0034; `tree/OutputVariablesPropagator.java:34-43`,
`CallableElementActivityBehavior.java:133-139`, `outputCopies`). Only its `camunda:out` entries pass: CIB reads no Call
Data Association (CIB-LIM-0013), and BPMN maps no output of a Call that ends abnormally. Only a Data Association's source
makes a set unavailable (`Ctx.evaluateMappingsWith`), so an unavailable one here is an invariant failure. The local map
comes apart, for `Feature.Work.raisedCallOutputs` to write where the Call's return writes it (R-50). Whether the profile
selects the pass is the search's to decide. -/
def raisedOutputs (ctx : Ctx) (root : ScopeOccurrence) (state : State) :
    Except Failure ((ScopeOccurrenceId × List (String × Value) × WriteSource) × List (String × Value)) := do
  let some work := ((root.element.bind ctx.program.element?).bind (·.activity?)).bind (·.2.work.call?)
    | .error (.semanticFailure .invariant "called-root-without-call")
  let some caller := root.parent | .error (.semanticFailure .invariant "called-root-without-caller")
  let passed := work.outputs.filter fun
    | .copy mapping => mapping.dialect != .dataAssociation
    | .allVariables _ => true
  match ← outputCopies ctx state root.id passed with
  | some (outward, own) =>
    .ok ((state.callerFrame root caller, outward,
      (root.occurrence.map state.occurrenceSource).getD (state.scopeSource caller)), own)
  | none => .error (.semanticFailure .invariant "raised-call-outputs-unavailable")

/-- The root-level names a User Task submission inside the called instance of `scope` may carry under the
scope-chain submission rule (`Kernel.Feature.Work.Submission`): its Call's input targets and the variables its
outputs read, since the called root's variables grow by output sources the callee has not set yet (CVM-TASK-01),
and with a `variables="all"` input entry the names the called root holds, which it copied in (R-34). Empty outside a
called instance. -/
def submissionNames (ctx : Ctx) (state : State) (scope : ScopeOccurrenceId) : List String :=
  let root := state.instanceRoot scope
  let work : Option CallWork :=
    ((state.scopeOf? root).filter (·.calledInstance.isSome)).bind
      fun occurrence => ((occurrence.element.bind ctx.program.element?).bind (·.activity?)).bind
        fun (_, payload) => payload.work.call?
  match work with
  | none => []
  | some work =>
    (if (allVariables work.inputs).isEmpty then [] else (state.ownVariables root).map (·.1)) ++
    (copiedMappings work.inputs).map (·.target) ++ (copiedMappings work.outputs).filterMap fun mapping =>
      mapping.source.expression?.bind fun
      | .variable name => some name
      | .literal _ => none
      | .simpleBoolean _ => none
      | .juel _ => none
      | .foreign _ _ => none
      | .unread _ => none
      | .script _ _ => none

end Kernel.Feature.Work.Call
