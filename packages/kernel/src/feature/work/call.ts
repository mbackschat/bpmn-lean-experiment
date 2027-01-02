/**
 * Work: Call Activities, transcribed from `Kernel/Feature/Work/Call.lean`.
 *
 * A Call Activity starts an instance of a called process the program carries (BPMN 2.0.2 §10.3.6): a scope occurrence
 * inside the Call's scope occurrence that is the called instance's root, named by `calledInstanceId` and holding the
 * Call's input values as its only variables, so the caller's variables stay invisible in the called process. The
 * called process's none start Event emits inside it. When the root is idle, the Call's output mappings are evaluated
 * against the called root's variables, the called instance is left with everything in it, and the outputs are written
 * outward from the Call's scope occurrence before its outgoing flows receive tokens.
 */
import {
  ExpressionTag,
  MappingDialect,
  ValueSourceTag,
  assertNever,
  elementActivity,
  programCalledProcessFor,
  programCaller,
  programCallsRoot,
  programElement,
  programInitiatorOf,
  programCalledStart,
  programPublicId,
  programStartStands,
  Initiator,
  untypedNull,
  ValueTag,
  workCall,
  LocalValues,
  multiInstanceCounterNames,
  type VariableCopy,
  VariableCopyTag,
  type ActivityPayload,
  type CallWork,
  type CalledProcess,
  type ElementId,
  type Header,
  allVariables,
  copiedMappings,
  mappingExpression,
} from "../../il/types.js";
import {
  scopeOccurrenceParent,
  FailureTag,
  SignalTag,
  WriteRule,
  WriteSourceTag,
  occurrenceSource,
  scopeSource,
  type WriteSource,
  beginRequest,
  committed,
  completeSignal,
  failed,
  instanceOf, calledBy, keyOf, ownScope, callerFrame, ownVariables, visible,
  instanceRoot,
  leaveOutgoing,
  signal,
  type Binding,
  type Occurrence,
  type Outcome,
  type Result,
  type ScopeOccurrence,
  type ScopeOccurrenceId,
  type State,
  type Writer,
  continuationBody,
  ListenerEvent,
  SemanticCause,
  semanticFailure,
  scopeOf,
  activityOutputs,
} from "../../state.js";
import { enterCalled } from "../../state/called.js";
import {
  behind, ctxEvaluateBusinessKey, ctxEvaluateMappings, ctxNameFits, ctxRecordedIssuer, ctxSpliceCopies, evalContext, type Ctx,
} from "../../hooks.js";

/**
 * The called process the Call on `header`'s element names, the one its selector admits at its caller's deployment
 * (`programCalledProcessFor`, `programCaller`). An expression-named called element, a call of the root
 * process and a selector admitting no process or several are refused at admission (`work.call.calledElementExpression`,
 * `work.call.rootProcess`, `work.call.calledProcessMissing`, `work.call.ambiguous`).
 */
export function calledProcess(ctx: Ctx, header: Header, work: CallWork): Result<CalledProcess> {
  const called = work.calledElement;
  const resolution = ctx.program.options.calledElementResolution;
  switch (called.tag) {
    case ValueSourceTag.Expression:
      return failed(FailureTag.Unsupported, "work-call-called-element-expression");
    case ValueSourceTag.Literal: {
      if (programCallsRoot(ctx.program, resolution, work)) return failed(FailureTag.Unsupported, "work-call-root-process");
      const [process, ...others] = programCalledProcessFor(ctx.program, resolution, programCaller(ctx.program, header), work);
      return process === undefined || others.length > 0
        ? semanticFailure(SemanticCause.Invariant, "call-without-called-process")
        : committed(process);
    }
  }
  return assertNever(called);
}

/**
 * Lean's `inputsUnavailable`: whether the Call's copied input mappings (`copiedMappings(work.inputs)`) make its
 * InputSet unavailable to the occurrence `occurrence` in `state`: a Data Association's source is unavailable (BPMN 2.0.2
 * §10.4.2, `ctxEvaluateMappingsWith`). A held Activity is Ready, not Running, so `feature/work.ts#enterActivity`
 * decides this before its begin opens anything (§13.5.4); the called instance is created at its release (§13.3.4). A
 * semantic failure of the evaluation is no unavailability: `invoke` raises it in the behaviour. `state` has the Call's
 * frame entered, the one `invoke` copies from (`ownScope`), so the hold and the copies read the same variables: read
 * before the frame, a copy of the Call's own input would hold although its invocation finds it (#373).
 */
export function inputsUnavailable(ctx: Ctx, work: CallWork, occurrence: Occurrence, state: State): boolean {
  const evaluated = ctxEvaluateMappings(ctx, evalContext(state, ctx.program, ownScope(state, occurrence.id, occurrence.scope)), copiedMappings(work.inputs));
  return evaluated.ok && evaluated.value === null;
}

/**
 * Start the called instance: enter its root and begin its none start, whose begin opens the called process's Event
 * Sub-Process starts (`step/begin.ts#startEntry`); the Call's begin opened its boundaries. A called instance's
 * identifier embeds its caller's and the Call's activation (`calledInstanceId`), so a deep enough chain of Calls
 * outgrows `Bounds.instanceIdentityBytes` (OD14): under `declarationDepthFirst` it is refused before anything is
 * evaluated, by the identifier its activation's provisional number gives (`ctxNameFits`); under `orderInvariant`, where
 * that number depends on which units ran before, the commit alone refuses it (`boundIdentities`). The Call's entry
 * held it while its InputSet was unavailable in this frame (`inputsUnavailable`), and no stage of its begin since
 * removes a variable, since admission refuses every execution listener (`listener.execution.profile`), so its inputs
 * are available here; a semantic failure of their evaluation follows the begin's first Conditional evaluation, as a
 * Multi-Instance count's does.
 */
/**
 * Lean's `inputCopies`: the Call's input copies (`camunda:in`) evaluated on its own frame (`ownScope`), as CIB evaluates
 * them on the Call's execution (`CallableElementActivityBehavior.java:116`): a `variables="all"` entry copies every
 * variable visible from the frame, the nearest holder of each name, or with `local="true"` the frame's own variables
 * (`CallableElementParameter.java:54-60`, R-34).
 */
export function inputCopies(ctx: Ctx, state: State, occurrence: Occurrence, work: CallWork): Result<readonly Binding[] | null> {
  const frame = ownScope(state, occurrence.id, occurrence.scope);
  return ctxSpliceCopies(ctx, evalContext(state, ctx.program, frame),
    (scopeLocal) => (scopeLocal ? ownVariables(state, frame) : visible(state, ctx.program, frame)), work.inputs);
}

/** Lean's `copyLocal`: whether a copy entry is marked `local="true"`. */
export function copyLocal(entry: VariableCopy): boolean {
  switch (entry.tag) {
    case VariableCopyTag.Copy:
      return entry.mapping.scopeLocal;
    case VariableCopyTag.AllVariables:
      return entry.scopeLocal;
  }
  return assertNever(entry);
}

/**
 * Lean's `outputCopies`: the Call's output copies (`camunda:out`) read from the called root `root`, as CIB passes them
 * (`CallableElementActivityBehavior.java:132-139`): the outward map, then the local one. A `variables="all"` entry copies
 * the called root's own variables, as the called process instance has no parent variable scope (R-34). CIB drops the
 * body's three counters from the outward map (`:48`, `:160-167`): for an all-entry that is part of what it copies, while
 * a value copy targeting one is refused (CIB-LIM-0004). `null` when a source is unavailable.
 */
export function outputCopies(
  ctx: Ctx, state: State, root: ScopeOccurrenceId, copies: readonly VariableCopy[],
): Result<readonly [readonly Binding[], readonly Binding[]] | null> {
  const reads = evalContext(state, ctx.program, root);
  const held = ownVariables(state, root);
  const outward = ctxSpliceCopies(ctx, reads, () => held, copies.filter((entry) => !copyLocal(entry)));
  if (!outward.ok) return outward;
  const own = ctxSpliceCopies(ctx, reads, () => held, copies.filter(copyLocal));
  if (!own.ok) return own;
  if (outward.value === null || own.value === null) return committed(null);
  const dropped = multiInstanceCounterNames.slice(1);
  return committed([outward.value.filter(([name]) => !dropped.includes(name)), own.value] as const);
}

/** Whether a copy entry passes on the raised path (`raisedOutputs`): every one but a Data Association's (CIB-LIM-0013). */
function raisedPasses(entry: VariableCopy): boolean {
  switch (entry.tag) {
    case VariableCopyTag.Copy:
      return entry.mapping.dialect !== MappingDialect.DataAssociation;
    case VariableCopyTag.AllVariables:
      return true;
  }
  return assertNever(entry);
}

/**
 * Lean's `calledInitiator`: the binding a called root begins with ahead of the Call's input copies (R-61): under
 * `Initiator.InstallsActor` the called process's initiator variable (`programInitiatorOf`) bound to the user of the
 * command that begins the Call, `null` without one, so a copy of that name replaces it, as CIB sets it when the called
 * instance's root execution initializes, before the Call's input variables (`ExecutionEntity.java:400-406`,
 * `PvmExecutionImpl.java:278-295`). The user is the one an effect the Call opened would record (`ctxRecordedIssuer`),
 * none behind its own `asyncBefore`, whose job CIB runs unauthenticated.
 */
export function calledInitiator(ctx: Ctx, state: State, occurrence: Occurrence, process: CalledProcess): Result<readonly Binding[]> {
  if (ctx.program.options.initiator !== Initiator.InstallsActor) return committed([]);
  const name = programInitiatorOf(ctx.program, process);
  if (name === null) return committed([]);
  // dynamic-only(mechanism CIB-LIM-0187): which user an effect's continuation runs as is the run's, not the model's
  if (ctx.userUnknown) return failed(FailureTag.Unsupported, "call-initiator-after-effect");
  const issuer = ctxRecordedIssuer(ctx, state, behind(ctx.program, keyOf(state, occurrence)));
  if (!issuer.ok) return issuer;
  return committed([[name, issuer.value === null ? untypedNull : { tag: ValueTag.String, value: issuer.value.userId }]]);
}

/**
 * Lean's `invoke`: start the called instance, entering its root, opening the called process's Event Sub-Process starts
 * there (`openStarts`), and beginning its none start, whose begin runs the instance-start unit (`step/begin.ts#startEntry`),
 * or, where it is marked `asyncBefore`, standing its job there (`stand`, `programStartStands`, R-37), whose run does.
 */
export function invoke(
  ctx: Ctx, header: Header, work: CallWork, occurrence: Occurrence,
  openStarts: (root: ScopeOccurrenceId, state: State) => Outcome,
  stand: (start: ElementId, root: ScopeOccurrenceId, state: State) => Outcome, state: State,
): Outcome {
  const called = calledBy(instanceOf(state, occurrence.scope), programPublicId(ctx.program, occurrence.element), occurrence.activation);
  if (!ctxNameFits(ctx, state, called, ctx.program.options.bounds.instanceIdentityBytes)) {
    return failed(FailureTag.Unsupported, "instance-identity-bound"); // dynamic-only(capacity): an identifier grows with its chain of Calls
  }
  const process = calledProcess(ctx, header, work);
  if (!process.ok) return process;
  // The Call's own frame, as CIB evaluates both on the Call's execution (`CallableElementActivityBehavior.java:116`, `:128`).
  const context = evalContext(state, ctx.program, ownScope(state, occurrence.id, occurrence.scope));
  const inputs = inputCopies(ctx, state, occurrence, work);
  if (!inputs.ok) return inputs;
  if (inputs.value === null) return semanticFailure(SemanticCause.Invariant, "call-inputs-unavailable");
  const businessKey = ctxEvaluateBusinessKey(ctx, context, "call-business-key-type", work.businessKeys.at(-1) ?? null);
  if (!businessKey.ok) return businessKey;
  const start = programCalledStart(ctx.program, process.value);
  if (start === null) return semanticFailure(SemanticCause.Invariant, "called-process-without-none-start");
  const initiator = calledInitiator(ctx, state, occurrence, process.value);
  if (!initiator.ok) return initiator;
  const [entered, root] = enterCalled(state, ctx.program, occurrence, [...initiator.value, ...inputs.value], process.value.definition, businessKey.value);
  const opened = openStarts(root, entered);
  if (!opened.ok) return opened;
  if (programStartStands(ctx.program, start.id)) return stand(start.id, root, opened.value);
  return committed(signal(opened.value, { tag: SignalTag.Begin, request: beginRequest({ element: start.id, scope: root }) }));
}

/**
 * The body of `Hooks.completeCall`: return from the idle called instance whose root is `root`, once the called
 * process's end listeners ran there (`listen`), as CIB runs them before it passes the outputs
 * (`PvmAtomicOperationProcessEnd.java:37-61`). Its output copies are
 * written by signals of their own ahead of the completion, so the Call's outgoing conditions read them whatever the
 * condition order, as CIB passes them to the Call's execution before it leaves (`PvmAtomicOperationProcessEnd.java:61,90`,
 * `CallableElementActivityBehavior.java:132-159`): the outward ones first, then those marked local, which `locals`
 * places where the Call's own locals live (R-50), as CIB evaluates and sets the two lists in that order (`:135-139`).
 * The Call then completes with the empty submission, so its output parameters run as any Activity's do as it leaves
 * (R-56, CIB-EXT-0031, `ExecutionEntity.java:518-525`). A loop instance's copies apply at once through `write`
 * (`Data.writeOutputs`), its local ones too (`completionLocals` in `work.ts`), so its completion is the only signal and
 * offers them before the loop goes on (`continueAfter` in `step.ts`, CIB-INT-0042).
 */
export function returnFromCall(
  write: (ctx: Ctx, scope: ScopeOccurrenceId, writes: readonly Binding[], writer: Writer, state: State) => Outcome,
  ctx: Ctx,
  header: Header,
  _payload: ActivityPayload,
  work: CallWork,
  root: ScopeOccurrence,
  owner: Occurrence,
  listen: (process: CalledProcess, event: ListenerEvent, at: ScopeOccurrenceId, state: State) => Outcome,
  locals: (own: readonly Binding[], state: State) => Outcome,
  ended: State,
): Outcome {
  const process = calledProcess(ctx, header, work);
  if (!process.ok) return process;
  const heard = listen(process.value, ListenerEvent.End, root.id, ended);
  if (!heard.ok) return heard;
  const state = heard.value;
  const copied = outputCopies(ctx, state, root.id, work.outputs);
  if (!copied.ok) return copied;
  if (copied.value === null) return semanticFailure(SemanticCause.Model, "mapping-source-unavailable");
  const [outputs, own] = copied.value;
  const writer: Writer = { rule: WriteRule.Outward, source: { tag: WriteSourceTag.Occurrence, key: keyOf(state, owner) } };
  const target = ownScope(state, owner.id, owner.scope);
  const outward = outputs.length === 0 ? committed(state)
    : continuationBody(owner.continuation) !== null ? write(ctx, target, outputs, writer, state)
    : committed(signal(state, { tag: SignalTag.Write, scope: target, writes: outputs, writer }));
  if (!outward.ok) return outward;
  const passed = locals(own, outward.value);
  if (!passed.ok) return passed;
  return committed(signal(passed.value, completeSignal(owner.id, leaveOutgoing, activityOutputs(LocalValues.OutputSet, [], []), WriteRule.Outward)));
}

/**
 * What `PropagationHooks.callOutputs` writes when a raised Error or Escalation reaches the called root `root`: its
 * Call's output mappings evaluated against the called instance, to be written outward from the Call's scope occurrence,
 * as its normal return writes them, with the Call as the writer (CIB-EXT-0034; `tree/OutputVariablesPropagator.java:34-43`,
 * `CallableElementActivityBehavior.java:133-139`). Only its `camunda:out` mappings pass: CIB reads no Call Data
 * Association (CIB-LIM-0013), and BPMN maps no output of a Call that ends abnormally. Only a Data Association's source
 * makes a set unavailable (`ctxEvaluateMappingsWith`), so an unavailable one here is an invariant failure. The local map
 * is written outward with the rest, the local one last, where CIB sets it on the Call's own execution (R-50). The writes
 * take effect before the search goes on, since an outer Call's outputs read what an inner pass wrote, so `registry.ts`
 * hands them to `Data.writeOutputs` instead of queueing a write signal. Whether the profile selects the pass is the
 * search's to decide.
 */
export function raisedOutputs(
  ctx: Ctx, root: ScopeOccurrence, state: State,
): Result<readonly [readonly [ScopeOccurrenceId, readonly Binding[], WriteSource], readonly Binding[]]> {
  const element = root.element === null ? null : programElement(ctx.program, root.element);
  const activity = element === null ? null : elementActivity(element);
  const work = activity === null ? null : workCall(activity[1].work);
  if (work === null) return semanticFailure(SemanticCause.Invariant, "called-root-without-call");
  const caller = scopeOccurrenceParent(root);
  if (caller === null) return semanticFailure(SemanticCause.Invariant, "called-root-without-caller");
  const passed = work.outputs.filter(raisedPasses);
  const outputs = outputCopies(ctx, state, root.id, passed);
  if (!outputs.ok) return outputs;
  if (outputs.value === null) return semanticFailure(SemanticCause.Invariant, "raised-call-outputs-unavailable");
  const source = root.occurrence === null ? scopeSource(state, caller) : occurrenceSource(state, root.occurrence);
  return committed([[callerFrame(state, root, caller), outputs.value[0], source] as const, outputs.value[1]] as const);
}

/**
 * The root-level names a User Task submission inside the called instance of `scope` may carry under the scope-chain
 * submission rule (`user-task.ts`): its Call's input targets and the variables its outputs read, since the called
 * root's variables grow by output sources the callee has not set yet (CVM-TASK-01). Empty outside a called instance.
 */
export function submissionNames(ctx: Ctx, state: State, scope: ScopeOccurrenceId): readonly string[] {
  const top = instanceRoot(state, scope);
  const found = scopeOf(state, top);
  const occurrence = found !== null && found.calledInstance !== null ? found : undefined;
  const element = occurrence?.element == null ? null : programElement(ctx.program, occurrence.element);
  const activity = element === null ? null : elementActivity(element);
  const work = activity === null ? null : workCall(activity[1].work);
  if (work === null) return [];
  return [
    ...(allVariables(work.inputs).length === 0 ? [] : ownVariables(state, top).map(([name]) => name)),
    ...copiedMappings(work.inputs).map((mapping) => mapping.target),
    ...copiedMappings(work.outputs).flatMap((mapping) => {
      const source = mappingExpression(mapping.source);
      if (source === null) return [];
      switch (source.tag) {
        case ExpressionTag.Variable:
          return [source.name];
        case ExpressionTag.Literal:
        case ExpressionTag.SimpleBoolean:
        case ExpressionTag.Juel:
        case ExpressionTag.Foreign:
        case ExpressionTag.Unread:
          return [];
        case ExpressionTag.Script:
          return [];
      }
      return assertNever(source);
    }),
  ];
}
