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
  elementStart,
  programCalledProcessFor,
  programCallerDeployment,
  programCallsRoot,
  programElement,
  programProcessChildren,
  programPublicId,
  workCall,
  type ActivityPayload,
  type CallWork,
  type CalledProcess,
  type Header,
  type VariableCopy,
  copiedMappings,
  mappingExpression,
} from "../../il/types.js";
import {
  scopeOccurrenceParent,
  FailureTag,
  SignalTag,
  WriteRule,
  beginRequest,
  committed,
  completeSignal,
  failed,
  instanceOf, calledBy,
  instanceRoot,
  leaveOutgoing,
  signal,
  type Binding,
  type EvalContext,
  type Occurrence,
  type Outcome,
  type Result,
  type ScopeOccurrence,
  type ScopeOccurrenceId,
  type State,
  SemanticCause,
  semanticFailure,
  scopeOf,
} from "../../state.js";
import { enterCalled } from "../../state/called.js";
import { ctxEvaluateBusinessKey, ctxEvaluateMappings, ctxNameFits, evalContext, type Ctx } from "../../hooks.js";

/**
 * Evaluate a Call's copy list against `variables`, each value copy by its dialect (`ctxEvaluateMappings`); its
 * `variables="all"` entries are refused at admission (`work.call.propagateAll`). A Data Association's unavailable source
 * makes the set unavailable, which the state cannot hold at a Call yet, so the step is refused as `unsupported` with
 * `unavailable` (dynamic-only, since whether a source variable is set depends on the run).
 */
function copy(ctx: Ctx, unavailable: string, context: EvalContext, copies: readonly VariableCopy[]): Result<readonly Binding[]> {
  const evaluated = ctxEvaluateMappings(ctx, context, copiedMappings(copies));
  if (!evaluated.ok) return evaluated;
  // dynamic-only(via copy): whether a source is set is the run's data
  return evaluated.value === null ? failed(FailureTag.Unsupported, unavailable) : committed(evaluated.value);
}

/**
 * The called process the Call on `header`'s element names, the one its selector admits at its caller's deployment
 * (`programCalledProcessFor`, `programCallerDeployment`). An expression-named called element, a call of the root
 * process and a selector admitting no process or several are refused at admission (`work.call.calledElementExpression`,
 * `work.call.rootProcess`, `work.call.calledProcessMissing`, `work.call.ambiguous`).
 */
function calledProcess(ctx: Ctx, header: Header, work: CallWork): Result<CalledProcess> {
  const called = work.calledElement;
  const resolution = ctx.program.options.calledElementResolution;
  switch (called.tag) {
    case ValueSourceTag.Expression:
      return failed(FailureTag.Unsupported, "work-call-called-element-expression");
    case ValueSourceTag.Literal: {
      if (programCallsRoot(ctx.program, resolution, work)) return failed(FailureTag.Unsupported, "work-call-root-process");
      const deployment = programCallerDeployment(ctx.program, header);
      const [process, ...others] = programCalledProcessFor(ctx.program, resolution, deployment, work);
      return process === undefined || others.length > 0
        ? semanticFailure(SemanticCause.Invariant, "call-without-called-process")
        : committed(process);
    }
  }
  return assertNever(called);
}

/**
 * Start the called instance: enter its root, arm the Call's boundaries and the called process's Event Sub-Process
 * starts (`Signal.armScope`, as `Scopes.enter` arms a Sub-Process), and begin its none start. A called instance's
 * identifier embeds its caller's and the Call's activation (`calledInstanceId`), so a deep enough chain of Calls
 * outgrows `Bounds.instanceIdentityBytes` (OD14) and is refused before anything is evaluated, by the identifier its
 * activation's provisional number gives (`ctxNameText`, measured by `ctxNameFits`): exact under `declarationDepthFirst`;
 * under `orderInvariant` the commit refuses what a higher number adds (`boundIdentities`).
 */
export function invoke(ctx: Ctx, header: Header, payload: ActivityPayload, work: CallWork, occurrence: Occurrence, state: State): Outcome {
  const called = calledBy(instanceOf(state, occurrence.scope), programPublicId(ctx.program, occurrence.element), occurrence.activation);
  if (!ctxNameFits(ctx, state, called, ctx.program.options.bounds.instanceIdentityBytes)) {
    return failed(FailureTag.Unsupported, "instance-identity-bound"); // dynamic-only(capacity): an identifier grows with its chain of Calls
  }
  const process = calledProcess(ctx, header, work);
  if (!process.ok) return process;
  const children = programProcessChildren(ctx.program, process.value);
  // dynamic-only(mechanism PLAN:A4): whether a source is set is the run's data
  const inputs = copy(ctx, "call-input-unavailable", evalContext(state, ctx.program, occurrence.scope), work.inputs);
  if (!inputs.ok) return inputs;
  const businessKey = ctxEvaluateBusinessKey(
    ctx, evalContext(state, ctx.program, occurrence.scope), "call-business-key-type", work.businessKeys.at(-1) ?? null);
  if (!businessKey.ok) return businessKey;
  const start = children.map(elementStart).find((entry) => entry !== null && entry[1].subscription === null) ?? null;
  if (start === null) return semanticFailure(SemanticCause.Invariant, "called-process-without-none-start");
  const [entered, root] = enterCalled(state, ctx.program, occurrence, inputs.value, process.value.definition, businessKey.value);
  const hosted = payload.envelope.boundaries.length === 0 || payload.envelope.multiInstance !== null
    ? entered
    : signal(entered, { tag: SignalTag.Arm, host: occurrence.id, element: header.id, scope: occurrence.scope });
  const armed = signal(hosted, { tag: SignalTag.ArmScope, scope: root });
  return committed(signal(armed, { tag: SignalTag.Begin, request: beginRequest({ element: start[0].id, scope: root }) }));
}

/** The body of `Hooks.completeCall`: return from the idle called instance whose root is `root`. */
export function returnFromCall(
  ctx: Ctx,
  _header: Header,
  _payload: ActivityPayload,
  work: CallWork,
  root: ScopeOccurrence,
  owner: Occurrence,
  state: State,
): Outcome {
  // dynamic-only(mechanism PLAN:A4): whether a source is set is the run's data
  const outputs = copy(ctx, "call-output-unavailable", evalContext(state, ctx.program, root.id), work.outputs);
  if (!outputs.ok) return outputs;
  return committed(signal(state, completeSignal(owner.id, leaveOutgoing, outputs.value, WriteRule.Outward)));
}

/**
 * What `PropagationHooks.callOutputs` writes when a raised Error or Escalation reaches the called root `root`: its
 * Call's output mappings evaluated against the called instance, to be written outward from the Call's scope occurrence,
 * as its normal return writes them (CIB-EXT-0034; `tree/OutputVariablesPropagator.java:34-43`,
 * `CallableElementActivityBehavior.java:133-139`). Only its `camunda:out` mappings pass: CIB reads no Call Data
 * Association (CIB-LIM-0013), and BPMN maps no output of a Call that ends abnormally. Only a Data Association's source
 * makes a set unavailable (`ctxEvaluateMappingsWith`), so an unavailable one here is an invariant failure. The writes
 * take effect before the search goes on, since an outer Call's outputs read what an inner pass wrote, so `registry.ts`
 * hands them to `Data.writeOutputs` instead of queueing a write signal. Whether the profile selects the pass is the
 * search's to decide.
 */
export function raisedOutputs(ctx: Ctx, root: ScopeOccurrence, state: State): Result<readonly [ScopeOccurrenceId, readonly Binding[]]> {
  const element = root.element === null ? null : programElement(ctx.program, root.element);
  const activity = element === null ? null : elementActivity(element);
  const work = activity === null ? null : workCall(activity[1].work);
  if (work === null) return semanticFailure(SemanticCause.Invariant, "called-root-without-call");
  const caller = scopeOccurrenceParent(root);
  if (caller === null) return semanticFailure(SemanticCause.Invariant, "called-root-without-caller");
  const passed = copiedMappings(work.outputs).filter((mapping) => mapping.dialect !== MappingDialect.DataAssociation);
  const outputs = ctxEvaluateMappings(ctx, evalContext(state, ctx.program, root.id), passed);
  if (!outputs.ok) return outputs;
  if (outputs.value === null) return semanticFailure(SemanticCause.Invariant, "raised-call-outputs-unavailable");
  return committed([caller, outputs.value] as const);
}

/**
 * The root-level names a User Task submission inside the called instance of `scope` may carry under the scope-chain
 * submission rule (`submission.ts`): its Call's input targets and the variables its outputs read, since the called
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
