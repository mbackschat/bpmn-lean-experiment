/**
 * Admission of Activities, transcribed from `Kernel/Admission/Work.lean`. A refusal carries a stable code.
 *
 * Boundaries are admitted by `admission/subscriptions.ts` through the admission registry. Input and output mappings
 * are admitted only on the work kinds whose item carries the evaluated inputs (a User Task's published inputs, an
 * effect's arguments) and whose completion submits the values the outputs read (a User Task's submission, an effect's
 * result patch); elsewhere `feature/work.ts` would evaluate a mapping and drop its binding. A plain Task's completion
 * submits nothing, so its output parameters are admitted only where they read the Task's own scope (`readsOwnScope`).
 */
import {
  CallBindingTag,
  ExpressionTag,
  MappingDialect,
  MessageNames,
  OutputContext,
  ValueSourceTag,
  WorkTag,
  assertNever,
  CalledElementResolution,
  ConfiguredTask,
  Initiator,
  ScriptTask,
  StartForm,
  TaskDescription,
  callWorkNamesDefinition,
  definitionRefEligibleFor,
  definitionRefEquals,
  elementHeader,
  programCalledProcessFor,
  programCaller,
  programCallsRoot,
  programCalledStart,
  programProcessOf,
  workCall,
  workResults,
  elementActivity,
  elementBeginsImplicitly,
  elementEnvelope,
  elementEvent,
  eventPayloadCatch,
  eventPayloadLinkCatch,
  eventPayloadLinkThrow,
  type EventPayload,
  elementIsCompensationActivity,
  elementOutgoing,
  elementParameters,
  elementScope,
  scopeKindStart,
  elementEffectHost, elementInstanceStanding, elementJobStanding, elementStandsHandler, elementStandsParent,
  elementJobBefore,
  elementJobAfter,
  elementIncoming,
  BranchSchedule,
  type Element,
  type ElementId,
  type Priorities,
  multiInstanceCounterNames,
  candidateSplit,
  taskPriority,
  Evaluator,
  utf8ByteSize,
  ImplementationFamily,
  ImplementationKeys,
  CalledBusinessKey,
  type ActivityPayload,
  type Boundary,
  type Bounds,
  type DeclaredImplementation,
  type CallBinding,
  type CalledProcess,
  type CallWork,
  type DefinitionRef,
  type Header,
  type Envelope,
  type EventEnvelope,
  type ExtensionProperty,
  type FormMetadata,
  formMetadataDeclaresForm,
  type Mapping,
  type Program,
  type ProfileOptions,
  type ReceiveWork,
  type ScriptWork,
  type ServiceWork,
  type StartPayload,
  type TaskListener, type UserWork, listenerImplementationScripted,
  type ValueSource,
  type Expression,
  type Work,
  allVariables,
  copiedMappings,
  itemRefEquals,
  mappingExpression,
  userPropertyWrites,
  valueSourceLiteral,
} from "../il/types.js";
import type { ExternalErrorDefinition } from "../il/types/work.js";
import { taskDate } from "../il/moment.js";
import * as Decision from "./work/decision.js";

/**
 * What admission reads of a work kind, read in one place (`traits`): whether the work carries mappings (a plain Task's
 * only where `readsOwnScope` holds; a decision task's, since `feature/work.ts` `evaluateDecision` writes its result and
 * maps its outputs, PC-AUTO-08), whether it may be a compensation subject (a User Task, Service Task or Call Activity,
 * single or Multi-Instance, whose body's completion retains one record, §13.5.5), what one
 * Multi-Instance instance submits (`instanceBody`), whether an occurrence no token began may do it
 * (`beginsWithoutToken`), the names CIB installs from it (`declaredNames`), whether its run may raise an Error or
 * Escalation in the closure that completes it (an effect's business failure, a called instance's raise), which
 * `admission/flow/closure.ts`'s closure walk follows, and the delegate token it binds.
 */
export interface Traits {
  readonly mapsData: boolean;
  readonly plainTask: boolean;
  readonly compensable: boolean;
  readonly instanceBody: boolean | null;
  readonly beginsWithoutToken: boolean;
  readonly raises: boolean;
  readonly delegateRoot: string | null;
}

const noTraits: Traits = {
  mapsData: false, plainTask: false, compensable: false, instanceBody: null, beginsWithoutToken: false, raises: false, delegateRoot: null,
};

/** The targets of the mappings CIB itself performs: every one except a BPMN Data Association, which it never runs. */
const writtenTargets = (mappings: readonly Mapping[]): string[] =>
  mappings.filter((mapping) => mapping.dialect !== MappingDialect.DataAssociation).map((mapping) => mapping.target);

/**
 * A User Task submits the loop's output data item; a Service Task's effect result is the empty OutputSet, since a
 * Multi-Instance Activity has no mappings (PC-MI-02); a Receive Task's instance submits no output data item
 * (PC-HUM-06), and its own mappings are the payload outputs `receive` admits. The Multi-Instance shape itself is
 * admitted by `admission/multi-instance.ts`.
 */
export function traits(work: Work): Traits {
  switch (work.tag) {
    case WorkTag.None:
      return { ...noTraits, plainTask: true, beginsWithoutToken: true };
    case WorkTag.Manual:
      return { ...noTraits, beginsWithoutToken: true };
    case WorkTag.User:
      return { ...noTraits, mapsData: true, compensable: true, instanceBody: true, beginsWithoutToken: true };
    case WorkTag.Receive:
      return { ...noTraits, mapsData: true, instanceBody: false };
    case WorkTag.Service:
      return { ...noTraits, mapsData: true, compensable: true, instanceBody: false, beginsWithoutToken: true, raises: true,
        delegateRoot: work.payload.delegateRoot };
    case WorkTag.Send:
      return { ...noTraits, raises: true, delegateRoot: work.payload.delegateRoot };
    case WorkTag.Script:
      return { ...noTraits, instanceBody: false };
    case WorkTag.Rule:
      return { ...noTraits, mapsData: true };
    case WorkTag.Call:
      return { ...noTraits, compensable: true, instanceBody: false, raises: true };
  }
  return assertNever(work);
}

/**
 * The names CIB installs from a work: its results (`workResults`) and a Call's mapping targets, those of its input
 * mappings among them, which the called instance receives.
 */
export function workNames(work: Work): readonly string[] {
  const call = workCall(work);
  return [...workResults(work), ...(call === null ? [] : writtenTargets(copiedMappings([...call.inputs, ...call.outputs])))];
}

/** The work one instance of a Multi-Instance Activity may do: whether it submits the output data item, else `null`. */
export const instanceBody = (work: Work): boolean | null => traits(work).instanceBody;

/** The work an occurrence no token began may do: a task without work, a User Task or a Service Task. */
export const beginsWithoutToken = (work: Work): boolean => traits(work).beginsWithoutToken;

/**
 * A plain Task completes with the empty submission, so its outputs have a source only under
 * `OutputContext.ActivityScope` (CIB-EXT-0031), and only as `camunda:outputParameter`s: CIB parses those on any task
 * (`BpmnParse.java:4825-4831`), makes the Task a scope (`:4801-4815`) and runs them when its execution ends
 * (`ExecutionEntity.java:521-525`), as for a User or Service Task.
 */
function readsOwnScope(options: ProfileOptions, outputs: readonly Mapping[]): boolean {
  return options.outputContext === OutputContext.ActivityScope && outputs.every((mapping) => mapping.dialect === MappingDialect.IoParameter);
}

function workEnvelope(options: ProfileOptions, work: Traits, fields: Envelope): string | null {
  if (fields.inputs.length > 0 && !work.mapsData) return "activity.inputMappings";
  if (fields.outputs.length > 0 && !work.mapsData && !(work.plainTask && readsOwnScope(options, fields.outputs))) {
    return "activity.outputMappings";
  }
  if (fields.multiInstance !== null && work.instanceBody === null) return "activity.multiInstanceBody";
  if (fields.compensationHandlers.length > 0 && !work.compensable) return "activity.compensationHandler";
  return null;
}

/**
 * An Activity or Scope compensates through one handler. BPMN 2.0.2 states no limit; CIB keeps one per Activity or scope
 * (`BpmnParse.java:913-920`, `:1199-1201`, `:1754`).
 */
export function handlerCount(fields: Envelope): string | null {
  return fields.compensationHandlers.length > 1 ? "compensation.handlerCount" : null;
}

/**
 * Lean's `retryCycleRefusal`: a retry cycle's refusal, an expression, which the kernel evaluates at a failed run
 * (`retryCycleOf` in `hooks.ts`) but does not admit yet (`job.retryCycleExpression`, R-44), or a literal text `admits`
 * does not read (`job.retryCycle`).
 */
export function retryCycleRefusal(admits: (text: string) => boolean, source: ValueSource): string | null {
  const text = valueSourceLiteral(source);
  if (text === null) return "job.retryCycleExpression";
  return admits(text) ? null : "job.retryCycle";
}

/**
 * Lean's `jobs`: the settings of the jobs an asynchronous continuation creates, on the element and on its loop's
 * instances: CIB's `camunda:exclusive` (`BpmnParse.java:4750-4752`), which the kernel does not read and so refuses while
 * carried (AD3), and `camunda:failedJobRetryTimeCycle` (`DefaultFailedJobParseListener.java:158-178`), refused where
 * `admits` does not read it (`retryCycleAdmitted` in `admission/subscriptions.ts`, passed by `admission-registry.ts`); a
 * second cycle on one element, which CIB refuses at parse (`Element.java:109-111`), is refused first.
 */
export function jobs(admits: (text: string) => boolean, fields: Envelope): string | null {
  const loop = fields.multiInstance;
  const cycles = [fields.retryCycles, loop === null ? [] : loop.retryCycles];
  if (cycles.some((list) => list.length > 1)) return "job.retryCycleRepeated";
  if (fields.exclusive !== null || (loop !== null && loop.exclusive !== null)) return "job.exclusive";
  const cycle = cycles.flat().map((source) => retryCycleRefusal(admits, source)).find((code) => code !== null);
  if (cycle !== undefined) return cycle;
  return priorityRefusal(fields.priorities);
}

/**
 * Lean's `priorityRefusal`: an element's or a process's `camunda:jobPriority` and `camunda:taskPriority`, which CIB evaluates
 * when it creates a job or an external task (`DefaultJobPriorityProvider.java:38-46`,
 * `DefaultPriorityProvider.java:106-131`), are refused while carried (S15): the kernel evaluates no priority, and its
 * job, Timer and effect details hold none yet.
 */
export function priorityRefusal(carried: Priorities): string | null {
  if (carried.job !== null) return "job.priority";
  if (carried.task !== null) return "work.taskPriority";
  return null;
}

/**
 * Lean's `deferredContinuation`: an asynchronous continuation no job stands for, which the kernel would run inside the
 * input that reaches it (CIB-EXT-0027, CIB-LIM-0139), is refused, so under every profile the only crossed mark of an
 * admitted program is an effect host's `asyncBefore` (`Laws.AdmissionRegistry.effectHostMarked_of_admit`). Under
 * `orderInvariant` that one is refused too (DC8, owner decision 2026-12-09; root decision OD-1, T53: the kernel still
 * crosses it inside the input), as are a compensation handler's marks, so no admitted program there carries a mark
 * `marks` reads (`Laws.AdmissionRegistry.unmarked_of_admit`). Under `declarationDepthFirst` an effect host's
 * `asyncBefore` keeps its effect's wait (PLAN:J design D), and a plain compensation handler's marks are inert, as in CIB
 * (CIB-LIM-0042). A loop whose instances stand their own `asyncBefore` jobs is admitted under both schedules (R-01):
 * each instance is staged behind its job (`programStagesInstances`), whose run begins it as the input's first work, so no
 * input crosses its mark and neither schedule reads a run order there. The jobs the refused positions need meet a hub
 * (`FrameAlongside.signalBegin`, the Multi-Instance ordering laws; root decision 2026-12-10, CIB-LIM-0139).
 */
export function deferredContinuation(schedule: BranchSchedule, site: EventSite, element: Element): string | null {
  switch (schedule) {
    case BranchSchedule.DeclarationDepthFirst:
      return deferredPosition(true, site, element);
    case BranchSchedule.OrderInvariant:
      return deferredPosition(false, site, element);
  }
  return assertNever(schedule);
}

/**
 * Lean's `EventSite`: what `deferredPosition` reads of an element's site beyond the element, which `admission-registry.ts`
 * fills from the other admissions, as no admission module imports another: of an intermediate or End Event, whether an
 * Event-Based Gateway arms it (`eventBasedTarget`), whether it throws what only an End throws, an Error, a Terminate or a
 * Cancel (`endOnly`, `Thrown.endOnly`); whether CIB keeps a scope execution for the element (`keepsScope`,
 * `programKeepsScope`), which holds its subscriptions, jobs, locals and pending output parameters past the completion
 * until an `asyncAfter` with no outgoing flow runs its deferred `ACTIVITY_END`
 * (`PvmAtomicOperationActivityEnd.java:60-69`, `ExecutionEntity.java:518-560`); of an Activity or Scope, its compensation
 * boundaries (`compensationBoundaries`, `compensates` in `admission/subscriptions.ts`), whose `asyncAfter` no job stands
 * for; of a Scope, whether it holds an Event Sub-Process (`eventSubProcesses`), whose start CIB keeps in the Scope's
 * execution until that execution is destroyed. Every other element's site is `noEventSite`.
 */
export interface EventSite {
  readonly eventBasedTarget: boolean;
  readonly endOnly: boolean;
  readonly keepsScope: boolean;
  readonly compensationBoundaries: readonly ElementId[];
  readonly eventSubProcesses: boolean;
}

export const noEventSite: EventSite = {
  eventBasedTarget: false, endOnly: false, keepsScope: false, compensationBoundaries: [], eventSubProcesses: false,
};

/**
 * Lean's `deferredPosition`: the first position of the element whose mark no job stands for (`marks` in
 * `state/crossing.ts`), except, where `inPlace` holds, an effect host's `asyncBefore`, whose effect's wait stands for the
 * job (`elementEffectHost`), and a compensation handler's marks, which CIB never stands as a job (CIB-LIM-0042): a
 * Multi-Instance body's `asyncBefore` no job stands for, as where no flow arrives (`multiInstanceBody`); an instance's
 * `asyncBefore` that stands no job of the instance's own (`elementInstanceStanding`, `multiInstanceInstance`), an effect
 * host's but in place; an instance's `asyncAfter` on a Scope holding an Event Sub-Process (`instanceEventSubProcess`, a
 * forward-compatible restriction), whose starts CIB keeps until the instance's job destroys its scope execution
 * (`PvmAtomicOperationActivityEnd.java:41-43, 60-62`), where the kernel's completion closes them; a compensation handler's
 * mark; an Event Sub-Process's; the `asyncBefore` of an element its scope begins without a flow; an `asyncAfter` no job stands for, which
 * no admitted position reaches since every other `asyncAfter` stands a job, kept as the premise `marks` needs; an
 * `asyncAfter` with no outgoing flow on an element CIB keeps as a scope (`EventSite.keepsScope`), whose `finish` job's
 * run would destroy state the kernel does not hold, or beside a compensation boundary, the timing of whose subscription is
 * unprobed there; any other `asyncBefore` no job stands for, an effect host's. A looping handler is refused whole before
 * (`compensation.handlerMultiInstance`).
 *
 * An intermediate or End Event's marks each stand a job on the Event's job counter (`elementJobBefore`,
 * `elementJobAfter`), so its arms (`eventPosition`) are the positions those jobs cannot stand at or CIB reads otherwise.
 *
 * A boundary's marks are its host's positions (`boundaryPosition`), read first. A Gateway's marks each stand a job on the
 * Gateway's own job counter (R-36): its `asyncBefore` one per arrival, which runs the Gateway, a join's arrival included,
 * whose reach reads the waiting job as standing at the join (`positionFlows` in `feature/flow/reach.ts`); its
 * `asyncAfter` one per flow it takes. CIB keeps no Gateway but the Event-Based one as a scope (`BpmnParse.java:2099`),
 * whose `asyncAfter` is refused before (`gateway.eventBased.asyncAfter`), and numbers a Parallel or Inclusive split's and
 * a Parallel join's jobs in the flows' order (probes of 2026-12-11, cited at Lean's), so its one arm is the `asyncBefore`
 * of a Gateway no flow arrives at (`implicitStart`), as an Event's.
 */
function deferredPosition(inPlace: boolean, site: EventSite, element: Element): string | null {
  const envelope = elementEnvelope(element);
  if (envelope === null) {
    const event = elementEvent(element);
    if (event !== null) return eventPosition(site, element, event[1]);
    // A Gateway's marks, or none: a start Event's are read before (`startPosition`).
    return elementJobBefore(element) && elementBeginsImplicitly(element) ? "job.asynchronous.implicitStart" : null;
  }
  for (const boundary of envelope.boundaries) {
    const code = boundaryPosition(site, boundary);
    if (code !== null) return code;
  }
  const loop = envelope.multiInstance;
  // An instance's `asyncAfter` stands its job (R-04, `stand` in `feature/multi-instance.ts`), and a body's its jobs (R-02).
  const after = envelope.asyncAfter;
  // An effect host's `asyncBefore` stands no job of its own (`elementJobStanding`), so only the last arm refuses it.
  const standing = envelope.asyncBefore && elementJobStanding(element);
  const unstood = envelope.asyncBefore && !(elementJobBefore(element) && elementIncoming(element).length > 0);
  const handler = elementIsCompensationActivity(element);
  const hostWaits = inPlace && elementEffectHost(element) && !handler;
  const scope = elementScope(element);
  const eventSubProcess = scope !== null && scopeKindStart(scope[1].kind) !== null;
  if (loop !== null && unstood) return "job.asynchronous.multiInstanceBody";
  // An instance that stands its own job (`elementInstanceStanding`) is staged behind it (`programStagesInstances`).
  if ((loop?.asyncBefore ?? false) && !hostWaits && !elementInstanceStanding(element)) return "job.asynchronous.multiInstanceInstance";
  if ((loop?.asyncAfter ?? false) && site.eventSubProcesses) return "job.asynchronous.instanceEventSubProcess";
  if (handler && inPlace) return null;
  if (handler && (standing || after)) return "job.asynchronous.compensationHandler";
  // A Compensation Event Sub-Process's `asyncBefore` stands its job in its handler context (R-07, `elementStandsHandler`),
  // and a Message, Signal, Conditional or Timer one's in the scope occurrence it fires in (R-06, `elementStandsParent`);
  // an Error or Escalation one's mark and every `asyncAfter` stay refused.
  if (eventSubProcess && ((envelope.asyncBefore && !elementStandsHandler(element) && !elementStandsParent(element)) || after)) {
    return "job.asynchronous.eventSubProcess";
  }
  if (standing && elementBeginsImplicitly(element)) return "job.asynchronous.implicitStart";
  // This arm and the effect host's read what `marks` reads: a non-looping element's marks are no job's only where these
  // hold.
  // guard-exception(12): no admitted position reaches it, as every asyncAfter the arms above pass stands a job.
  if (after && !elementJobAfter(element)) return "job.asynchronous.noOutflow";
  if (after && elementOutgoing(element).length === 0 && (site.keepsScope || site.compensationBoundaries.length > 0)) return "job.asynchronous.noOutflowScope";
  if (unstood && !hostWaits && !elementStandsHandler(element) && !elementStandsParent(element)) return "job.asynchronous.effectHost";
  return null;
}

/**
 * Lean's `boundaryPosition`: the position of a boundary's mark no job stands for (R-36, R-37), under every profile, as
 * the standards profile reads the marks as the same extension jobs (CIB-EXT-0027): its `asyncBefore` (`boundary`), whose
 * job CIB stands after the firing's interruption or concurrent execution, where no flow arrival places it, until R-37's
 * flowless entry job; and a compensation boundary's `asyncAfter` (`compensationBoundary`), whose mark is inert in CIB,
 * inferred: CIB parses the boundary with no behaviour (`BpmnParse.java:1748-1759`) and runs its handler through its
 * association (`:870-879`). Any other boundary's `asyncAfter` stands a job per flow it leaves by on the boundary's own
 * job counter, or with no outgoing flow its `finish` job, as CIB keeps no boundary as a scope (`BpmnParse.java:3280-3302`),
 * so its jobs number in the flows' order (probes of 2026-12-11, cited at Lean's).
 */
function boundaryPosition(site: EventSite, boundary: Boundary): string | null {
  if (boundary.envelope.asyncBefore) return "job.asynchronous.boundary";
  if (boundary.envelope.asyncAfter && site.compensationBoundaries.includes(boundary.id)) {
    return "job.asynchronous.compensationBoundary";
  }
  return null;
}

/**
 * Lean's `deferredPosition` on an intermediate or End Event, under every profile, as the standards profile reads the
 * marks as the same extension jobs (CIB-EXT-0027): either mark of a Link throw or catch (`link`), as CIB never parses a
 * throw's (`BpmnParse.java:1616-1628`) and stands the catch's jobs, while the kernel's link arrival begins the catch
 * without a flow; either mark of an Error, Terminate or Cancel End (`event`, per kind: a Terminate or Cancel End
 * interrupts its flow scope at the take, before its `asyncBefore` job stands
 * (`AbstractPvmAtomicOperationTransitionNotifyListenerTake.java:43-45`), and an Error End's `asyncAfter` stands a job
 * only when the Error is uncaught); the `asyncBefore` of an Event-Based Gateway's target (`eventBasedTarget`), whose
 * job CIB stands without a flow at the firing, after the payload write and the gateway's cancellation
 * (`PvmAtomicOperationActivityStartCancelScope.java:38-41`), where no flow arrival places it; the `asyncBefore` of an
 * Event no flow arrives at (`implicitStart`), which no job stands for (`Laws.State.EventsMarkedByJobs`), an Event its
 * scope would begin refused before (`scope.implicitStart`) and one beside a start Event never begun; an `asyncAfter`
 * with no outgoing flow on an Event CIB keeps as a scope (`EventSite.keepsScope`, `noOutflowScope`); and an `asyncAfter`
 * with more than one outgoing flow on such an Event (`scopeOutflows`), which stays refused though the kernel numbers a
 * leave's jobs last flow first at its command's top, as CIB does (CIB-EXT-0027): no retained witness observes an
 * Event's jobs there, and its scope premise is not CIB's criterion (probes of 2026-12-11, cited at Lean's).
 */
function eventPosition(site: EventSite, element: Element, payload: EventPayload): string | null {
  const before = payload.envelope.asyncBefore;
  const after = payload.envelope.asyncAfter;
  if (!(before || after)) return null;
  if (eventPayloadLinkCatch(payload) !== null || eventPayloadLinkThrow(payload) !== null) return "job.asynchronous.link";
  if (site.endOnly) return "job.asynchronous.event";
  if (before && site.eventBasedTarget) return "job.asynchronous.eventBasedTarget";
  if (before && elementBeginsImplicitly(element)) return "job.asynchronous.implicitStart";
  if (after && elementOutgoing(element).length === 0 && site.keepsScope) {
    return "job.asynchronous.noOutflowScope";
  }
  if (after && elementOutgoing(element).length > 1 && site.keepsScope) {
    return "job.asynchronous.scopeOutflows";
  }
  return null;
}

/**
 * Lean's `startPosition`: a start Event's marks (R-37), each its position's code or null. Its `asyncBefore` stands its
 * job where the scope occurrence its instance or Scope entered declares it, the root's or a Scope's, where `job-unplaced`
 * is proved unreachable; a called process's start (`calledLevel`) stands its job in the called root, whose placement no
 * proof covers yet (`job.asynchronous.calledStart`); and its `asyncAfter` leaves by jobs whose placement is the debt of
 * every element's (`job.asynchronous.start`).
 */
export function startPosition(calledLevel: boolean, envelope: EventEnvelope): string | null {
  if (envelope.asyncAfter) return "job.asynchronous.start";
  if (calledLevel) return "job.asynchronous.calledStart";
  return null;
}

/**
 * What an Event's or Gateway's envelope carries (`EventEnvelope`), each refused while carried (AD3), since the kernel
 * reads none of it but an Event's inputs (`enterEvent` in `feature/work.ts`), whose admission is a stage of its own (R-16): an End's output parameters, which CIB refuses at deployment (`BpmnParse.java:4851-4853`), first
 * (`event.inputOutput.endOutput`); then any parameter (`event.inputOutput`), which would make the Event a variable
 * scope (`:4800-4815`), whatever its source, so a structured one gets this code before any mapping rule reads it, and
 * whose lifting widens `ctxRerunsOutputs` (CIB-LIM-0006) to an intermediate Event with outputs, which CIB admits
 * (`:4829`); then
 * the job settings in `jobs`' order, a retry cycle refused where `admits` does not read it; then an asynchronous
 * continuation, refused as `asynchronous` names it for the element's position (`job.asynchronous.<position>`), a
 * start's, or, with `asynchronous` null, an intermediate or End Event's, a boundary's or a Gateway's, which stands a job
 * and is left to `deferredPosition`, the one owner of a mark's position.
 */
export function eventEnvelope(
  admits: (text: string) => boolean, asynchronous: string | null, finish: boolean, envelope: EventEnvelope,
): string | null {
  if (finish && envelope.outputs.length > 0) return "event.inputOutput.endOutput";
  if (envelope.inputs.length + envelope.outputs.length > 0) {
    return "event.inputOutput";
  }
  if (envelope.retryCycles.length > 1) return "job.retryCycleRepeated";
  if (envelope.exclusive !== null) return "job.exclusive";
  const cycle = envelope.retryCycles.map((source) => retryCycleRefusal(admits, source)).find((code) => code !== null);
  if (cycle !== undefined) return cycle;
  const priority = priorityRefusal(envelope.priorities);
  if (priority !== null) return priority;
  if (envelope.asyncBefore || envelope.asyncAfter) return asynchronous;
  return null;
}

/**
 * The names CIB installs from the model as variables an expression may read: every element's parameter targets and
 * loop item names, and its work's names (`workNames`). A process-level item is none, since CIB parses no Property, Data
 * Object or process I/O specification (`BpmnParse.java:726`).
 */
function declaredNames(program: Program): string[] {
  return program.elements.flatMap((element) => {
    const fields = elementEnvelope(element);
    const loop = fields?.multiInstance ?? null;
    const performed = elementActivity(element);
    return [
      ...(fields === null ? [] : writtenTargets([...fields.inputs, ...fields.outputs])),
      ...(loop === null ? [] : [loop.elementVariable, loop.inputDataItem, loop.inputDataItemName].filter((name): name is string => name !== null)),
      ...(performed === null ? [] : workNames(performed[1].work)),
    ];
  });
}

/**
 * CIB resolves a delegate token against the variables before its beans (`JuelExpressionManager.java:144-150`), so a
 * declared name equal to it shadows the handler and the job fails (CIB-LIM-0017).
 */
export function delegateRoot(program: Program, token: string | null): string | null {
  return token !== null && declaredNames(program).includes(token) ? "work.handlerKeyName" : null;
}

/**
 * An instantiating Receive Task starts its Process (BPMN 2.0.2 §10.3.3, Table 10.10), which pinned CIB never reads
 * (CIB-LIM-0008) (PC-BASIC-04). A Data Output of a Receive Task with a Message must be equivalent to the Message's
 * ItemDefinition (§10.4.1, "Receive Task Mapping"); equivalence is read narrowly as the same ItemDefinition identifier,
 * both absent included, and any other pair is refused (`work.receive.dataOutputItem`), a forward-compatible restriction
 * the carried identifiers keep open. The task has "at most outputSet set and at most one Data Output" (§10.4.1), so a
 * second of either is refused (`work.receive.dataOutputs`). Its payload reaches scope only through Data Associations
 * that read its Data Output (`feature/work.ts#triggerActivity`); an input mapping, or an output mapping of another kind
 * or source, is refused as on work that maps no data (`activity.inputMappings`, `activity.outputMappings`). Under name
 * addressing a Receive Task with a Message subscribes by its name as a Message Event does (`BpmnParse.java:2753-2759`),
 * so a missing or blank name is refused (CIB-LIM-0022).
 */
function receive(options: ProfileOptions, work: ReceiveWork, envelope: Envelope): string | null {
  if (work.instantiate) return "work.receive.instantiate";
  if (work.message.correlation.length > 0) return "work.receive.correlation";
  if (work.message.messageRef !== null && work.dataOutputs.some((output) => !itemRefEquals(output.itemRef, work.message.itemRef))) {
    return "work.receive.dataOutputItem";
  }
  if (work.dataOutputs.length > 1 || work.outputSets > 1) return "work.receive.dataOutputs";
  if (envelope.inputs.length > 0) return "activity.inputMappings";
  const readsDataOutput = (mapping: Mapping): boolean => {
    const source = mappingExpression(mapping.source);
    return mapping.dialect === MappingDialect.DataAssociation && source?.tag === ExpressionTag.Variable &&
      work.dataOutputs.some((output) => output.id === source.name);
  };
  if (!envelope.outputs.every(readsDataOutput)) return "activity.outputMappings";
  const unnamed = options.messageNames === MessageNames.Addresses && work.message.messageRef !== null;
  const name = work.message.name;
  if (name === null) return unnamed ? "message.unnamed" : null;
  switch (name.tag) {
    case ValueSourceTag.Literal:
      return unnamed && [...name.value].every((char) => char <= " ") ? "message.unnamed" : null;
    case ValueSourceTag.Expression:
      return "work.receive.messageExpression";
  }
  return assertNever(name);
}

/**
 * The called process's Data Associations correspond to the Call's by position (BPMN 2.0.2 §10.3.6): the kernel reads
 * exactly one input and one output Data Association, the scalar interface the reader resolves; anything else, or a mix
 * with CIB variable mappings, has no correspondence it could read.
 */
function dataCorrespondence(work: CallWork): string | null {
  const isData = (mapping: Mapping): boolean => mapping.dialect === MappingDialect.DataAssociation;
  const inputs = copiedMappings(work.inputs);
  const outputs = copiedMappings(work.outputs);
  const mappings = [...inputs, ...outputs];
  const exact = inputs.length === 1 && outputs.length === 1 && mappings.every(isData);
  return mappings.some(isData) && !exact ? "work.call.dataCorrespondence" : null;
}

/**
 * Under `CalledElementResolution.qualifiedName` the literal is a QName, and one whose prefix has no namespace binding
 * names nothing (`Semantic.xsd:149`). A carried process eligible for the Call's caller must answer the name before the
 * binding is read (PC-SCOPE-03).
 */
function calledElement(program: Program, header: Header, work: CallWork): string | null {
  const called = work.calledElement;
  const resolution = program.options.calledElementResolution;
  const caller = programCaller(program, header);
  switch (called.tag) {
    case ValueSourceTag.Expression:
      return "work.call.calledElementExpression";
    case ValueSourceTag.Literal: {
      if (resolution === CalledElementResolution.QualifiedName && work.calledQName === null) return "work.call.calledElementUnbound";
      if (programCallsRoot(program, resolution, work)) return "work.call.rootProcess";
      return program.processes.some((process) =>
        definitionRefEligibleFor(caller.deployment, process.definition) && callWorkNamesDefinition(resolution, work, process.definition))
        ? null : "work.call.calledProcessMissing";
    }
  }
  return assertNever(called);
}

/** Exactly one carried process must answer the whole selector at the Call's caller's deployment (PC-SCOPE-03). */
function calledProcess(program: Program, header: Header, work: CallWork): string | null {
  const resolution = program.options.calledElementResolution;
  const processes = programCalledProcessFor(program, resolution, programCaller(program, header), work);
  if (processes.length === 0) return "work.call.calledProcessMissing";
  return processes.length === 1 ? null : "work.call.ambiguous";
}

/**
 * A Call binds the latest version in every profile; under `cibKey` also its caller's own `deployment` and a literal
 * `version` or `versionTag` (CIB-EXT-0045), each resolved when its caller is deployed. CIB resolves a version or tag an
 * expression gives at each invocation (`CallableElementUtil.java:75-103`), which binding at deployment cannot
 * (CIB-LIM-0032).
 */
function callBinding(resolution: CalledElementResolution, binding: CallBinding): string | null {
  if (binding.tag === CallBindingTag.Latest) return null;
  if (resolution === CalledElementResolution.QualifiedName) return "work.call.binding";
  switch (binding.tag) {
    case CallBindingTag.Deployment:
      return null;
    case CallBindingTag.Version:
    case CallBindingTag.VersionTag:
      return binding.value.tag === ValueSourceTag.Literal ? null : "work.call.bindingExpression";
  }
  return assertNever(binding);
}

/** The carried process a Call on `header`'s element binds, when its selector admits exactly one. */
function boundProcess(program: Program, header: Header, work: CallWork): CalledProcess | null {
  const resolution = program.options.calledElementResolution;
  const [process, ...others] = programCalledProcessFor(program, resolution, programCaller(program, header), work);
  return process !== undefined && others.length === 0 ? process : null;
}

/** The carried processes the Calls on `process`'s elements bind. */
function callees(program: Program, process: CalledProcess): readonly CalledProcess[] {
  return program.elements.flatMap((element) => {
    const owner = programProcessOf(program, elementHeader(element));
    const activity = elementActivity(element);
    const work = activity === null ? null : workCall(activity[1].work);
    if (owner === null || !definitionRefEquals(owner.definition, process.definition) || activity === null || work === null) return [];
    const bound = boundProcess(program, activity[0], work);
    return bound === null ? [] : [bound];
  });
}

/**
 * Whether `origin` is in `frontier` or among the processes its Calls bind, transitively. Each process is expanded once
 * (`seen`), so the search is linear in the carried processes, which also bound its rounds (`fuel`).
 */
function callsInto(program: Program, origin: DefinitionRef, fuel: number, seen: readonly DefinitionRef[],
  frontier: readonly CalledProcess[]): boolean {
  if (fuel === 0) return false;
  const fresh = frontier.filter((process, index) => !seen.some((definition) => definitionRefEquals(definition, process.definition)) &&
    frontier.findIndex((other) => definitionRefEquals(other.definition, process.definition)) === index);
  return fresh.some((process) => definitionRefEquals(process.definition, origin)) ||
    (fresh.length > 0 && callsInto(program, origin, fuel - 1, [...seen, ...fresh.map((process) => process.definition)],
      fresh.flatMap((process) => callees(program, process))));
}

/**
 * A Call invokes its called process at a None Start Event (BPMN 2.0.2 §10.5.2, `BPMN-2.0.2.md:7348`, `:7374`), the start
 * `invoke` begins (`programCalledStart`), so a bound process with none is refused, whatever its triggered starts. CIB starts such a process at
 * its one start, triggered or not, and at no start if it has several (`BpmnParse.java:985-1003`,
 * `PvmExecutionImpl.java:223`), which no profile selects (CIB-LIM-0199).
 */
function calledStart(program: Program, header: Header, work: CallWork): string | null {
  const process = boundProcess(program, header, work);
  if (process === null) return null;
  return programCalledStart(program, process) !== null ? null : "work.call.calledWithoutNoneStart";
}

/**
 * A Call on a carried process whose callee leads back to that process is recursion, which CIB runs as a new instance per
 * invocation and assembly-time binding refuses (CIB-LIM-0034), as a call of the root process is.
 */
function cycle(program: Program, header: Header, work: CallWork): string | null {
  const own = programProcessOf(program, header);
  const callee = boundProcess(program, header, work);
  if (own === null || callee === null) return null;
  return callsInto(program, own.definition, program.processes.length + 1, [], [callee]) ? "work.call.cycle" : null;
}

/**
 * A Call's Data Associations correspond to its callee's by position (BPMN 2.0.2 §10.3.6), which the reader resolves only
 * within the caller's document; a callee of another deployment has no correspondence the program carries (CIB-LIM-0035).
 */
function dataAcrossDeployments(program: Program, header: Header, work: CallWork): string | null {
  const callee = boundProcess(program, header, work);
  const data = copiedMappings([...work.inputs, ...work.outputs]).some((mapping) => mapping.dialect === MappingDialect.DataAssociation);
  return data && callee !== null && callee.definition.deployment !== programCaller(program, header).deployment
    ? "work.call.dataAcrossDeployments" : null;
}

/**
 * CIB drops a Call output whose target is a Multi-Instance counter before writing it
 * (`CallableElementActivityBehavior.java:48,135,160-166`); the counters belong to the loop (BPMN 2.0.2 Table 10.30)
 * (PC-SCOPE-04). `loopCounter` is not among them: CIB's list holds only the three instance counts.
 */
const multiInstanceCounters: readonly string[] = multiInstanceCounterNames.filter((name) => name !== "loopCounter");

/**
 * A Call names a called process literally that the program carries, not the root process, binds as its profile admits
 * (`callBinding`), carries no business key or tenant and maps its data explicitly; its mappings live in `CallWork`,
 * never in the envelope. A Call on a carried process binds at that process's deployment and tenant (`programCaller`).
 */
function call(program: Program, header: Header, work: CallWork): string | null {
  const refused = calledElement(program, header, work) ?? callBinding(program.options.calledElementResolution, work.binding) ??
    calledProcess(program, header, work) ?? calledStart(program, header, work) ?? cycle(program, header, work);
  if (refused !== null) return refused;
  if (copiedMappings(work.outputs).some((mapping) => multiInstanceCounters.includes(mapping.target))) return "work.call.multiInstanceCounterOutput";
  if (work.businessKeys.length > 0 && program.options.calledBusinessKey === CalledBusinessKey.Refused) return "work.call.businessKey";
  if (work.businessKeys.length > 1) return "work.call.businessKeyRepeated";
  if (work.tenant !== null) return "work.call.tenant";
  const everything = allVariables([...work.inputs, ...work.outputs]);
  if (everything.some((scopeLocal) => scopeLocal)) return "mapping.local";
  if (everything.length > 0) return "work.call.propagateAll";
  return dataCorrespondence(work) ?? dataAcrossDeployments(program, header, work);
}

/**
 * A Business Rule Task names a decision among the DMN resources deployed with its own document, which a copy of another
 * deployment's process does not carry (CIB-LIM-0036).
 */
function ruleAcrossDeployments(program: Program, header: Header): string | null {
  const deployment = programProcessOf(program, header)?.definition.deployment ?? null;
  return deployment !== null && deployment !== program.identity.deployment ? "work.rule.acrossDeployments" : null;
}

/**
 * A User Task field under the profile's evaluator: a literal `admitted` reads, or under `Evaluator.Juel` an expression the
 * Task fields level reads (`reading`), which `userTaskDetail` in `feature/work.ts` evaluates when the task opens; under
 * Simple Boolean an expression is refused as `refusal`.
 */
function taskField(options: ProfileOptions, reading: (expression: Expression) => string | null, refusal: string,
  admitted: (value: string) => boolean, source: ValueSource | null): string | null {
  if (source === null) return null;
  switch (source.tag) {
    case ValueSourceTag.Literal:
      return admitted(source.value) ? null : refusal;
    case ValueSourceTag.Expression:
      return options.evaluator === Evaluator.Juel ? reading(source.body) : refusal;
  }
  return assertNever(source);
}

/**
 * CIB's built-in form field types without configuration (`ProcessEngineConfigurationImpl#initFormTypes`); an `enum`
 * field's values are not carried. CIB refuses a field without an id or type at deployment
 * (`DefaultFormHandler#parseFormField`, `FormTypes#parseFormPropertyType`).
 */
const formFieldTypes: readonly string[] = ["string", "long", "boolean", "date"];

/** The codes one form holder's refusals carry. */
type FormCodes = Readonly<{ key: string; ref: string; field: string }>;

const userFormCodes: FormCodes = { key: "work.user.formKey", ref: "work.user.formRef", field: "work.user.formField" };
const startFormCodes: FormCodes = { key: "start.formKey", ref: "start.formRef", field: "start.formField" };

/**
 * The one rule for a form, on a User Task and on an initial start alike, since CIB reads both with one
 * `DefaultFormHandler` (`DefaultFormHandler.java:76-200`): an expression-valued key waits for the Task fields JUEL level,
 * a reference names a deployed form the kernel has none of (OD6), and a field needs an id and one of `formFieldTypes`.
 */
function form(codes: FormCodes, metadata: FormMetadata): string | null {
  if (metadata.key !== null && valueSourceLiteral(metadata.key) === null) return codes.key;
  if (metadata.ref !== null) return codes.ref;
  if (metadata.fields.some(([key, type]) => key.length === 0 || !formFieldTypes.includes(type))) return codes.field;
  return null;
}

/**
 * Where a start's `camunda:initiator` sits: on a process-level start (`processLevel`), of a process only a Call starts
 * (`called`, a carried process), beside the names its level's starts give (`named`).
 */
export type InitiatorPlace = Readonly<{ processLevel: boolean; called: boolean; named: readonly string[] }>;

/**
 * A Start Event's `camunda:initiator`, which names the variable CIB sets to the starting user and keeps on the process
 * definition from whichever start names it (`BpmnParse.java:1006-1012`). An empty name is refused first, under every
 * profile (`start.initiator.blank`): CIB reads the attribute untrimmed and would install a variable named `""`, which no
 * witness shows. CIB reads it on a process-level start only and ignores it on a Sub-Process's or an Event Sub-Process's
 * (`BpmnParse.java:955-959`), which every profile refuses (`start.initiatorScope`); on a process-level start it is
 * admitted only under `Initiator.InstallsActor` (`start.initiator`). A called process's is refused
 * (`start.initiator.called`): CIB installs the user of whichever command reaches the Call, which the kernel splits across
 * inputs. Two starts of one process naming different variables are refused (`start.initiator.conflicting`), since CIB
 * keeps whichever it parses last.
 */
export function initiator(options: ProfileOptions, place: InitiatorPlace, name: string | null): string | null {
  if (name === null) return null;
  if (name === "") return "start.initiator.blank";
  if (!place.processLevel) return "start.initiatorScope";
  if (options.initiator === Initiator.Refused) return "start.initiator";
  if (place.called) return "start.initiator.called";
  if (place.named.some((other) => other !== name)) return "start.initiator.conflicting";
  return null;
}

/**
 * A Start Event's `camunda:initiator` (`initiator`) and its form. CIB reads a start's form only on its process's initial
 * start (`initial`, `initialStart` in `flow.ts`) and drops any other without a trace, which every profile refuses
 * (`start.form.notInitial`). An initial start's form follows the User Task form's rule (`form`) and is admitted only under
 * `StartForm.InitialMetadata` (`start.form`).
 */
export function startExtensions(options: ProfileOptions, place: InitiatorPlace, initial: boolean, payload: StartPayload): string | null {
  const named = initiator(options, place, payload.initiator);
  if (named !== null) return named;
  if (formMetadataDeclaresForm(payload.form) && !initial) return "start.form.notInitial";
  const refused = form(startFormCodes, payload.form);
  if (refused !== null) return refused;
  if (formMetadataDeclaresForm(payload.form) && options.startForm === StartForm.Refused) return "start.form";
  return null;
}

/**
 * Lean's `taskListenerRefusal`: the refusal of a User Task's task listeners (`TaskListener`): a `timeout` listener first,
 * whose Timer the kernel opens beside the task (R-N4) and whose body it cannot run (`work.user.timeoutListener`), then a
 * script listener, which needs a script host (`listener.task.script`, R-67), then every other (`listener.task.profile`):
 * the kernel runs no task listener until R-18 gives one a body.
 */
function taskListenerRefusal(listeners: readonly TaskListener[]): string | null {
  if (listeners.some((listener) => listener.event === "timeout")) return "work.user.timeoutListener";
  if (listeners.some((listener) => listener.implementation !== null && listenerImplementationScripted(listener.implementation))) {
    return "listener.task.script";
  }
  if (listeners.length === 0) return null;
  return "listener.task.profile";
}

/**
 * The User Task fields (PC-HUM-02), each a literal or, at the Task fields level, an expression (`taskField`); a literal
 * date outside `taskDate` and a literal priority outside `taskPriority` stay refused. The name is one of them: pinned
 * CIB evaluates it (`BpmnParse.java:2829-2831`), and so is the description under `TaskDescription.Published`
 * (CIB-EXT-0050), which is inert otherwise. A literal candidate entry CIB splits into an empty entry, one Java's `trim`
 * left empty included, CIB publishes as a candidate with the empty ID, which the canonical result cannot hold
 * (CIB-EXT-0011). A literal assignee, and each user or group a literal candidate entry names, is at most
 * `Bounds.keyBytes` UTF-8 bytes, as a computed one is (`ctxIdentifier`); PostgreSQL keeps 255 characters of each for CIB.
 * Its task listeners are refused (`taskListenerRefusal`): a timeout listener's Timer runs, but no listener
 * has a body to run yet (R-18). A property that writes is refused (`work.user.property`) until the
 * reader reads one (R-51); one without a write only makes the task a scope (`workScopeInLoop`).
 */
function userTask(options: ProfileOptions, reading: (dates: boolean, expression: Expression) => string | null, task: UserWork): string | null {
  const always = (): boolean => true;
  const names = (value: string): boolean => utf8ByteSize(value) <= options.bounds.keyBytes;
  const named = (value: string): boolean => candidateSplit(value).every(names);
  const readableDate = (value: string): boolean => taskDate(value) !== null;
  const field = (refusal: string, admitted: (value: string) => boolean, source: ValueSource | null): string | null =>
    taskField(options, (expression) => reading(false, expression), refusal, admitted, source);
  const date = (refusal: string, source: ValueSource | null): string | null =>
    taskField(options, (expression) => reading(true, expression), refusal, readableDate, source);
  const splitsEmpty = (entry: ValueSource): boolean => {
    switch (entry.tag) {
      case ValueSourceTag.Literal:
        return candidateSplit(entry.value).some((name) => name.length === 0);
      case ValueSourceTag.Expression:
        return false;
    }
    return assertNever(entry);
  };
  const assignee = field("work.user.assignee", names, task.assignee);
  const users = task.candidateUsers.reduce<string | null>((found, user) => found ?? field("work.user.candidateUsers", named, user), null);
  const dueDate = date("work.user.dueDate", task.dueDate);
  const followUpDate = date("work.user.followUpDate", task.followUpDate);
  const priority = field("work.user.priority", (value) => taskPriority(value) !== null, task.priority);
  const groups = task.candidateGroups.reduce<string | null>(
    (found, group) => found ?? field("work.user.candidateGroupExpression", named, group), null);
  const description = options.taskDescription === TaskDescription.Published
    ? field("work.user.description", always, task.description)
    : null;
  if (assignee !== null) return assignee;
  if ([...task.candidateUsers, ...task.candidateGroups].some(splitsEmpty)) return "work.user.emptyCandidate";
  if (users !== null) return users;
  const refusedForm = form(userFormCodes, task.form);
  if (refusedForm !== null) return refusedForm;
  if (dueDate !== null) return dueDate;
  if (followUpDate !== null) return followUpDate;
  if (priority !== null) return priority;
  if (groups !== null) return groups;
  if (description !== null) return description;
  const listeners = taskListenerRefusal(task.taskListeners);
  if (listeners !== null) return listeners;
  if (userPropertyWrites(task).length > 0) return "work.user.property";
  return field("work.user.name", always, task.name);
}

/**
 * The `scriptFormat` names CIB runs on its JavaScript engine, compared ignoring ASCII case: `javascript` and `ecmascript`
 * by name (`DefaultScriptEngineResolver.java:76-89`), `js` by the engine's own (probe P1, 2026-11-12).
 */
const javascriptFormats: readonly string[] = ["javascript", "ecmascript", "js"];

const asciiLower = (text: string): string => text.replace(/[A-Z]/gu, (letter) => letter.toLowerCase());

/** Whether `format` names CIB's JavaScript engine; the host's evaluator asks this, so admission owns the list. */
export const isJavascriptFormat = (format: string): boolean => javascriptFormats.includes(asciiLower(format));

/**
 * A source CIB evaluates as a JUEL expression before it runs the value as the script: its text after the characters
 * Java's `trim` drops starts with `${` or `#{` (`ScriptUtil.java:89-93,192-194`, `StringUtil.java:58-61`).
 */
function sourceExpression(source: string): boolean {
  const text = source.replace(/^[\u0000-\u0020]+/u, "");
  return text.startsWith("${") || text.startsWith("#{");
}

/**
 * A Script Task ([script semantics](../../../../docs/kernel/semantics/SCRIPT-SEMANTICS-SPEC.md)). The standards profile
 * names no script language and refuses every one. Under `ScriptTask.Javascript` it is admitted as an inline JavaScript
 * source; a Script referenced by `camunda:resource` has no source in the program, and one with neither a source nor a
 * resource CIB refuses at deployment (`ScriptUtil.java:66-75`).
 */
function script(options: ProfileOptions, work: ScriptWork): string | null {
  if (work.resource !== null) return "work.script.resource";
  switch (options.scriptTask) {
    case ScriptTask.Refused:
      return "work.script";
    case ScriptTask.Javascript:
      if (work.format === null || !isJavascriptFormat(work.format)) return "work.script.language";
      if (work.source === null) return "work.script.source";
      return sourceExpression(work.source) ? "work.script.sourceExpression" : null;
  }
  return assertNever(options.scriptTask);
}

/**
 * A declared implementation's text, which OD1 makes the opaque handler key: one Java's `trim` leaves empty names no
 * handler (CIB ignores a blank `class` or `expression` and refuses the task, and fails a blank delegate expression when
 * it runs, `BpmnParse.java:2286-2304`); one over `Bounds.keyBytes` would not fit the host's identifiers; an external
 * task whose topic is not the literal its text keys, an expression CIB evaluates per execution
 * (`BpmnParse.java:2468-2478`, `:4870-4876`), a routing the host does not model, a forward-compatible restriction.
 */
function declaredImplementation(bounds: Bounds, declared: DeclaredImplementation): string | null {
  if (/^[\u0000-\u0020]*$/u.test(declared.text)) return "work.service.blankImplementation";
  if (utf8ByteSize(declared.text) > bounds.keyBytes) return "work.service.implementationTooLong";
  if (declared.family === ImplementationFamily.ExternalTask &&
    (declared.topic === null ? null : valueSourceLiteral(declared.topic)) !== declared.text) return "work.service.topicExpression";
  return null;
}

/**
 * An external task's error definition, which `feature/work.ts#definedError` evaluates on its worker's report
 * (CIB-EXT-0066): its expression under `Evaluator.Juel` as the Task fields level reads it (`reading`), refused under
 * Simple Boolean, which CIB does not read; and its `camunda:errorCodeVariable` or `errorMessageVariable`, which CIB
 * parses and nothing on the throwing side reads (`BpmnParse.java:3365-3386`), so a model carrying one expects what CIB
 * does not do, a forward-compatible restriction (R-N3 E5).
 */
function errorDefinition(options: ProfileOptions, reading: (expression: Expression) => string | null,
  definition: ExternalErrorDefinition): string | null {
  if (definition.codeVariable !== null || definition.messageVariable !== null) return "work.service.externalErrorDefinition.variables";
  if (definition.expression === null) return null;
  return options.evaluator === Evaluator.Juel ? reading(definition.expression) : "work.service.externalErrorDefinition.expression";
}

/** A declared implementation's `camunda:properties`, read only by an external task's worker. */
function externalProperties(family: ImplementationFamily, properties: readonly ExtensionProperty[]): string | null {
  switch (family) {
    case ImplementationFamily.ExternalTask:
      return properties.length === 0 ? null : "work.service.externalProperties";
    case ImplementationFamily.JavaClass:
    case ImplementationFamily.DelegateExpression:
    case ImplementationFamily.Expression:
      return null;
  }
  return assertNever(family);
}

/**
 * Service work without a binding has no handler to invoke (CIB-LIM-0051), and so has one whose descriptor the declared
 * implementation keys unless the profile selects `ImplementationKeys.Opaque` (OD1). The work of a Task carrying the
 * `bpmnLean:taskDefinition` extension is refused under `ConfiguredTask.Refused`, since CIB ignores the extension and
 * passes the Task through (CIB-LIM-0011). A result variable is read only beside a `camunda:expression`: CIB refuses one
 * beside a class or delegate expression and drops one beside an external task (`BpmnParse.java:2287-2297`,
 * `2553-2561`). Field injection is not modeled (scope row 76). CIB hands an external task's `camunda:properties` to its
 * worker (`LockedExternalTaskImpl.java:184`), an input the handler contract does not carry (O-A2-1), so an external
 * task with properties is refused (`work.service.externalProperties`); beside every other family CIB reads them
 * nowhere, so they are admitted and run nothing (CIB-AGR-0037). A `camunda:connector` is refused first
 * (`work.service.connector`): CIB runs it in place of any implementation, a call whose effect contract is not designed
 * (R-39).
 */
function service(options: ProfileOptions, reading: (expression: Expression) => string | null, work: ServiceWork): string | null {
  if (work.connector !== null) return "work.service.connector";
  if (work.taskDefinition && options.configuredTask === ConfiguredTask.Refused) return "work.configuredTask";
  if (work.keyed && options.implementationKeys === ImplementationKeys.Refused) return "work.service.unboundImplementation";
  const declared = work.declared === null ? null
    : declaredImplementation(options.bounds, work.declared) ??
      work.declared.errorDefinitions.reduce<string | null>((found, definition) => found ?? errorDefinition(options, reading, definition), null) ??
      externalProperties(work.declared.family, work.properties);
  if (declared !== null) return declared;
  if (work.resultVariable !== null && work.declared?.family !== ImplementationFamily.Expression) return "work.service.resultVariable";
  if (work.fields.length > 0) return "work.field";
  return work.protocol.length === 0 || work.operation.length === 0 ? "work.service.unboundImplementation" : null;
}

/**
 * Lean's `externalOutflows`: under `declarationDepthFirst`, an external task whose completion could take two or more
 * flows: CIB completes one from outside any loop (`ExternalTaskEntity.java:390`), so its leave takes its flows last
 * first, and so does the leave of a scope its completion ends (CIB-EXT-0027); the kernel delivers every effect result as
 * a delegate's, whose work CIB runs inside the command that reached it, and takes them in declaration order. Refused are
 * two or more outgoing flows, and none, whose completion may end its scope, unless an `asyncAfter` marks it, which
 * `job.asynchronous.noOutflowScope` then refuses, as an external task holds a scope. A single flow orders nothing. A
 * forward-compatible restriction until an effect result carries its resumption's
 * class; under `orderInvariant` no order is claimed.
 */
function externalOutflows(options: ProfileOptions, envelope: Envelope, work: ServiceWork): string | null {
  switch (options.branchSchedule) {
    case BranchSchedule.OrderInvariant:
      return null;
    case BranchSchedule.DeclarationDepthFirst:
      return work.declared?.family === ImplementationFamily.ExternalTask &&
        (envelope.outgoing.length > 1 || (envelope.outgoing.length === 0 && !envelope.asyncAfter))
        ? "work.service.externalOutflows"
        : null;
  }
  return assertNever(options.branchSchedule);
}

/**
 * A looping Call's input Data Associations: the reader reads the loop's item association as the Call's own input from
 * the `inputDataItem`, while each instance holds the item under the Data Input that association feeds (BPMN 2.0.2
 * Table 10.29, §10.3.6), and it reads the collection's association as a second input, so the called instance would not
 * receive the item and the Call would wait held for an input no write supplies. A forward-compatible restriction; CIB
 * performs no Data Association (CIB-LIM-0013).
 */
function loopedCallInputs(envelope: Envelope, work: CallWork): string | null {
  return envelope.multiInstance !== null && copiedMappings(work.inputs).some((mapping) => mapping.dialect === MappingDialect.DataAssociation)
    ? "work.call.multiInstanceDataInput"
    : null;
}

function work(program: Program, header: Header, payload: ActivityPayload, reading: (dates: boolean, expression: Expression) => string | null): string | null {
  const assigned = payload.work;
  switch (assigned.tag) {
    case WorkTag.None:
    case WorkTag.Manual:
      return null;
    case WorkTag.User:
      return userTask(program.options, reading, assigned.payload);
    case WorkTag.Receive:
      return receive(program.options, assigned.payload, payload.envelope);
    case WorkTag.Service:
      return service(program.options, (expression) => reading(false, expression), assigned.payload) ?? externalOutflows(program.options, payload.envelope, assigned.payload);
    case WorkTag.Send:
      return "work.send";
    case WorkTag.Script:
      return script(program.options, assigned.payload);
    case WorkTag.Rule:
      return ruleAcrossDeployments(program, header) ?? Decision.task(program, header, assigned.payload, payload.envelope);
    case WorkTag.Call:
      return loopedCallInputs(payload.envelope, assigned.payload) ?? call(program, header, assigned.payload);
  }
  return assertNever(assigned);
}

/**
 * `reading` is how the Task fields level reads an expression at the element's site (`loopAt` in `admission/data.ts`),
 * which the admission registry passes, since admission modules do not import each other.
 */
export function activity(program: Program, header: Header, payload: ActivityPayload,
  reading: (dates: boolean, expression: Expression) => string | null): string | null {
  const read = traits(payload.work);
  return work(program, header, payload, reading) ?? delegateRoot(program, read.delegateRoot) ?? workEnvelope(program.options, read, payload.envelope);
}
