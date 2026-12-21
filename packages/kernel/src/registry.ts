/** Registry, transcribed from `Kernel/Registry.lean`: the hooks record the features fill. Only `run.ts` imports it. */
import { defaultHooks, type Ctx, type Hooks } from "./hooks.js";
import * as Data from "./feature/data.js";
import * as Decision from "./feature/decision.js";
import * as Flow from "./feature/flow.js";
import * as Work from "./feature/work.js";
import * as Compensation from "./feature/compensation.js";
import * as MultiInstance from "./feature/multi-instance.js";
import * as Propagation from "./feature/propagation.js";
import * as Scopes from "./feature/scopes.js";
import * as Subscriptions from "./feature/subscriptions.js";
import * as Starts from "./feature/starts.js";
import * as Correlation from "./feature/correlation.js";
import * as Delivery from "./feature/subscriptions/delivery.js";
import * as Listeners from "./feature/listeners.js";
import * as Call from "./feature/work/call.js";
import { elementActivity, programElement, workCall, type CalledProcess, type ElementId } from "./il/types.js";
import { FailureTag, WriteRule, failed, scopeSource, type Outcome, type ScopeOccurrenceId, type State } from "./state.js";

/** What Starts reaches of Subscriptions: whether a trigger fires a start, and a Message payload's bindings. */
const startsHooks: Starts.StartsHooks = { ...Starts.defaultStartsHooks, fires: Subscriptions.fires, payloadBindings: Delivery.payloadBindings };
/**
 * What Subscriptions reaches of Correlation and Flow: the recheck of a Message firing's correlation, and the job a marked
 * boundary's firing stands.
 */
const subscriptionsHooks: Subscriptions.SubscriptionsHooks = {
  ...Subscriptions.defaultSubscriptionsHooks, correlationAccepts: Correlation.correlationAccepts, standBefore: Flow.standBefore,
};
/** Lean's `callProcessOf`: the process the Call `element` calls, none for an element that calls none. */
function callProcessOf(ctx: Ctx, element: ElementId): CalledProcess | null {
  const found = programElement(ctx.program, element);
  const activity = found === null ? null : elementActivity(found);
  const work = activity === null ? null : workCall(activity[1].work);
  if (activity === null || work === null) return null;
  const process = Call.calledProcess(ctx, activity[0], work);
  return process.ok ? process.value : null;
}
/**
 * What Listeners reaches of Data, its applier of variable operations and a script's bindings, and of Work, a listener's
 * own target and a Call's called process.
 */
const listenersHooks: Listeners.ListenersHooks = {
  apply: Data.applyOps, ownTarget: Work.ownTarget, bindings: Data.scriptBindings, calledProcess: callProcessOf,
};
/** Lean's `Registry.standCalled`: Flow stands the called process's start as its `asyncBefore` job in the called root (R-37). */
function standCalled(ctx: Ctx, start: ElementId, root: ScopeOccurrenceId, state: State): Outcome {
  return Flow.standBefore(ctx, start, null, root, state);
}
/**
 * What Work reaches of its sub-features: Decision's tables, Correlation's API criteria, a Message payload's bindings, a
 * called process's end listeners, the opening of its called root's Event Sub-Process starts, and the stand of its marked
 * start (`standCalled`).
 */
const workHooks: Work.WorkHooks = {
  ...Work.defaultWorkHooks, runDecision: Decision.runDecision, criteriaHold: Correlation.criteriaHold,
  payloadBindings: Delivery.payloadBindings, timeoutDetail: Subscriptions.timeoutDetail,
  calledListen: (ctx, process, event, at, state) => Listeners.calledListen(listenersHooks, ctx, process, event, at, state),
  openCalled: Subscriptions.openStarts,
  standCalled,
};
const propagationHooks: Propagation.PropagationHooks = {
  ...Propagation.defaultPropagationHooks,
  mappedErrorOutputs: (ctx, origin, installed, state) => Work.mappedErrorOutputs(Data.writeOutputs, ctx, origin, installed, state),
  writeCaught: (ctx, scope, writes, state) =>
    Data.writeOutputs(ctx, scope, writes, { rule: WriteRule.Outward, source: scopeSource(state, scope) }, state),
  callOutputs: (ctx, root, state) => Work.raisedCallOutputs(Data.writeOutputs, ctx, root, state),
  dropRuns: Compensation.dropWithin,
  handlerRecord: Compensation.runningRecord,
  exitRetained: Compensation.exitRetained,
  handlerFailed: Compensation.handlerFailed,
  standBefore: Flow.standBefore,
};

/** `Hooks.eventStart`: Scopes reads an Event Sub-Process's start and declared flag; Subscriptions decides whether that start interrupts. */
const startReading: Hooks["eventStart"] = (payload) => {
  const read = Scopes.eventStart(payload);
  return read === null ? null : [read[0], Subscriptions.startInterrupts(read[0], read[1])];
};

export const hooks: Hooks = {
  ...defaultHooks,
  arriveStart: Starts.arriveStart,
  startValues: (ctx, payload, trigger, state) => Starts.startValues(startsHooks, ctx, payload, trigger, state),
  enterActivity: (ctx, header, payload, occurrence, state) => Work.enterActivity(Data.writeOutputs, ctx, header, payload, occurrence, state),
  behaveActivity: (ctx, header, payload, occurrence, inputs, arrived, state) =>
    Work.behaveActivity(workHooks, Data.writeOutputs, ctx, header, payload, occurrence, inputs, arrived, state),
  enterBody: MultiInstance.enterBody,
  behaveBody: MultiInstance.behaveBody,
  enterSubProcess: Scopes.enterSubProcess,
  behaveSubProcess: Scopes.behaveSubProcess,
  arriveGateway: Flow.arriveGateway,
  arriveLink: Flow.arriveLink,
  opensArms: Flow.opensArms,
  enterEvent: Work.enterEvent,
  openCatch: Subscriptions.openCatch,
  behaveCatch: Subscriptions.behaveCatch,
  arriveThrow: Propagation.arriveThrow,
  completeScope: Scopes.completeScope,
  completeCall: (ctx, header, payload, calledRoot, owner, state) => Work.completeCall(workHooks, Data.writeOutputs, ctx, header, payload, calledRoot, owner, state),
  completeBody: MultiInstance.completeBody,
  completeUserTask: (ctx, header, payload, item, values, state) => Work.completeUserTask(Data.writeOutputs, ctx, header, payload, item, values, state),
  updateUserTask: Work.updateUserTask,
  effectResult: (ctx, item, outcome, state) => Work.effectResult(Data.applyOpsAt, Data.writeOutputs, ctx, item, outcome, state),
  retryIncident: Work.retryIncident,
  cancelIncidentProcess: Work.cancelIncidentProcess,
  setJobRetries: Subscriptions.setJobRetries,
  triggerActivity: (ctx, header, payload, item, fired, state) => Work.triggerActivity(workHooks, Data.writeOutputs, ctx, header, payload, item, fired, state),
  trigger: (ctx, item, fired, state) => Subscriptions.trigger(subscriptionsHooks, ctx, item, fired, state),
  openBegun: Subscriptions.openBegun,
  openTimers: (ctx, payload, occurrence, state) => Work.openTimers(workHooks, ctx, payload, occurrence, state),
  evaluateBegun: Subscriptions.evaluateBegun,
  evaluateTaken: Subscriptions.evaluateTaken,
  evaluateRoot: Subscriptions.evaluateRoot,
  openRoot: Subscriptions.openRoot,
  raise: (ctx, raised, origin, state) => Propagation.raise(propagationHooks, ctx, raised, origin, state),
  compensate: Compensation.compensate,
  compensationReady: Compensation.ready,
  leave: Subscriptions.leave,
  written: Subscriptions.offerWrites,
  select: Flow.select,
  listen: (ctx, occurrence, leave, carried, state) => Listeners.listen(listenersHooks, ctx, occurrence, leave, carried, state),
  take: (ctx, flow, scope, source, state) => Listeners.take(listenersHooks, ctx, flow, scope, source, state),
  processListen: (ctx, event, at, state) => Listeners.processListen(listenersHooks, ctx, event, at, state),
  cancelled: (ctx, occurrence, state) => Listeners.cancelledEnds(listenersHooks, ctx, occurrence, state),
  writeOutputs: Data.writeOutputs,
  removeVariables: Data.removeVariables,
  completed: Compensation.completed,
  outflow: Flow.outflow,
  standBefore: Flow.standBefore,
  instanceCompleted: MultiInstance.instanceCompleted,
  instanceEnded: MultiInstance.instanceEnded,
  handlerCompleted: Compensation.handlerCompleted,
  handlerEnded: Compensation.handlerEnded,
  // The evaluators read no issuer: admission refuses JUEL's readers of it (`expression.juel.engineContext`,
  // `expression.juel.function`).
  evaluate: (_issuer, context, expression) => Data.evaluate(context, expression),
  // A structured value's leaves and keys are read by the same evaluator.
  construct: (_issuer, context, nodes) => Data.construct(Data.evaluate, context, nodes),
  catches: Subscriptions.catches,
  competes: Subscriptions.competes,
  correlates: Correlation.correlates,
  startsFired: (ctx, input) => Starts.startsFired(startsHooks, ctx, input),
  delivered: Delivery.delivered,
  eventStart: startReading,
};
