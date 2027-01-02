/**
 * Host interface, transcribed from `Kernel/Host.lean`.
 *
 * The adapter sees the kernel only through these projections
 * ([architecture](../../../docs/kernel/ARCHITECTURE-SPEC.md#host-interface)): what a program needs from its host, what
 * a definition offers before any instance runs, and the open waits and occurrence facts of a state. Matches no guarded
 * type; every wait is read through `openKindView`.
 */
import {
  elementActivity,
  elementEnvelope,
  elementEvent,
  elementExecutionListeners,
  elementHeader,
  elementBodyStanding,
  elementIncoming,
  elementJobAfter,
  elementJobBefore,
  elementAsksAsyncAfter,
  elementScope,
  elementStandsHandler,
  elementStandsParent,
  programStartStands,
  elementStart,
  eventPayloadCatch,
  eventPayloadThrow,
  programChildren,
  programElement,
  programProcessOf,
  programPublicId,
  programStagesInstances,
  scopeKindStart,
  SignalPayload,
  throwEffect,
  throwView,
  triggerMessage,
  triggerTimer,
  triggerView,
  valueSourceLiteral,
  assertNever,
  workCall,
  workIsService,
  workIsUser,
  workReceive,
  elementEffectHost,
  type CorrelationCriterion,
  type DefinitionRef,
  type Element,
  type ElementId,
  type FlowId,
  type MessageTrigger,
  JobDefinitionKind,
  type JobDefinitionKey,
  JobSubject,
  type ProfileOptions,
  type Program,
  SignalNames,
  type SignalTrigger,
  SubmissionRule,
  type Subscription,
  TechnicalFailure,
  type Throw,
  type ValueSource,
  type Work,
  programPublishesOccurrences,
} from "./il/types.js";
import {
  ActivationRole,
  type Cause, CauseTag,
  instanceOf, instanceText,
  instanceRoot,
  type Binding,
  type DecisionFact,
  mapDecisions,
  mapDropped,
  mapWriteFact,
  messageChannelEquals,
  occurrenceOf,
  openKindView,
  ownScope,
  type JobDefinitionRef,
  type BroadcastIntent,
  type WriteFact,
  writeFacts,
  type InstanceFailure,
  type InstanceStatus,
  type MessageChannel,
  type OccurrenceKey,
  type OccurrenceRef,
  type OpenItem,
  type SignalAddress,
  type State,
  type Transition,
  type WaitView,
  breadthUnitKey, issueNotAfter, itemList, itemsInOrder, ownVariables, type OccurrenceName,
  issueNumber,
  compareScopeOccurrenceId, type OrderedMap, orderedGet, orderedMapValues, type ScopeOccurrenceId,
  roleMember,
  spelledRole,
  activationRolePublished,
  jobPhaseMapFlows,
  visible,
} from "./state.js";
import { messageTriggerChannel, resolve, type Resolved } from "./hooks.js";

// The host records a step's failure, bounds the names it publishes and spells a called instance's identity as the kernel does; `Kernel/Host.lean` imports
// `Hooks` and through it `State` publicly, so these are the host interface's in Lean too.
export { nameWithinBound, publishedNameCharacters } from "./hooks.js";
export { instanceText, recorded } from "./state.js";

/**
 * What a program needs from its host. `maxConcurrentWaits` is `null` when the shape bounds nothing, which is every
 * program that can hold a wait: tokens can multiply through implicit splits and loops, and no finer bound is selected.
 * Every declared subscription counts as one that can, a Signal or Conditional one included, which no flag names.
 * `requests` is whether a step can ask the host something it answers inside the transaction (`HostRequest`), so a host
 * without a request loop refuses the program: every execution listener asks, whatever implements it (`runAt` in
 * `feature/listeners.ts`). A script expression is the other asker; admission refuses it at every site, and the change
 * that admits one sets this flag for it. `timers` is whether the host may have to wake an instance at a time: for a Timer,
 * for the job of an asynchronous continuation, which it fires when due, and for a failed effect's next run, which a retry
 * cycle moves to a later time. A User Task's timeout listener and a Signal thrown with `camunda:async` would open such
 * waits too; admission refuses both (`work.user.timeoutListener`, `throw.signal.asynchronous`), and the change that admits
 * one sets this flag for it.
 */
export interface Requirements {
  readonly timers: boolean;
  readonly messages: boolean;
  readonly effects: boolean;
  readonly userTasks: boolean;
  readonly calls: boolean;
  readonly requests: boolean;
  readonly maxConcurrentWaits: number | null;
}

/**
 * Every subscription a program declares, with the element that declares it: catch Events, boundaries, starts and Event
 * Sub-Process starts (declared by the Event Sub-Process).
 */
function subscriptions(program: Program): readonly (readonly [ElementId, Subscription])[] {
  return program.elements.flatMap((element) => {
    const boundaries = (elementEnvelope(element)?.boundaries ?? []).map((boundary) => [boundary.id, boundary.subscription] as const);
    const event = elementEvent(element);
    const catching = event === null ? null : eventPayloadCatch(event[1]);
    const starting = elementStart(element)?.[1].subscription ?? null;
    const scope = elementScope(element);
    const eventStart = scope === null ? null : scopeKindStart(scope[1].kind);
    const id = elementHeader(element).id;
    const own = [catching, starting, eventStart].filter((entry) => entry !== null).map((entry) => [id, entry] as const);
    return [...boundaries, ...own];
  });
}

function activityWork(program: Program): readonly Work[] {
  return program.elements.flatMap((element) => {
    const activity = elementActivity(element);
    return activity === null ? [] : [activity[1].work];
  });
}

/** Every throw a program's throw Events declare. */
function throws(program: Program): readonly Throw[] {
  return program.elements.flatMap((element) => {
    const event = elementEvent(element);
    const thrown = event === null ? null : eventPayloadThrow(event[1]);
    return thrown === null ? [] : [thrown];
  });
}

/** Every Message a program waits for: its subscriptions' and its Receive Tasks'. */
function awaitedMessages(program: Program): readonly MessageTrigger[] {
  return [
    ...subscriptions(program).map(([, subscription]) => triggerMessage(subscription.trigger)),
    ...activityWork(program).map((work) => workReceive(work)?.message ?? null),
  ].filter((message) => message !== null);
}

/** Every Signal a program's subscriptions wait for and its Signal throws send. */
function namedSignals(program: Program): readonly SignalTrigger[] {
  return [
    ...subscriptions(program).map(([, subscription]) => triggerView(subscription.trigger).signal),
    ...throws(program).map((thrown) => throwView(thrown).signal),
  ].filter((signal) => signal !== null);
}

/**
 * Lean's `publishedReferences`: the Message, Interface, Operation and Signal identifiers the program's subscriptions and
 * Signal throws reference, with repeats: what a host publishes of them beside an occurrence or start waiting on them and
 * in a throw's broadcast. A Message throw's references reach no runtime output, so they are not listed. A pure query: the
 * host applies its own bound.
 */
export function publishedReferences(program: Program): readonly string[] {
  return [
    ...awaitedMessages(program).flatMap(({ messageRef, interfaceRef, operationRef }) => [messageRef, interfaceRef, operationRef]),
    ...namedSignals(program).map(({ signalRef }) => signalRef?.localName ?? null),
  ].filter((identifier) => identifier !== null);
}

/**
 * Lean's `publishedSignalName?`: what a host publishes of a Signal beside its identifier, which `publishedNameCharacters`
 * bounds: under `SignalNames.Identifier` its reference's namespace, part of the qualified address; under `Addresses` its
 * literal name, the address CIB keys by and persists (`ACT_RU_EVENT_SUBSCR.EVENT_NAME_`). A name an expression gives is
 * bounded where it is evaluated.
 */
function publishedSignalName(options: ProfileOptions, { signalRef, name }: SignalTrigger): string | null {
  switch (options.signalNames) {
    case SignalNames.Identifier:
      return signalRef?.namespace ?? null;
    case SignalNames.Addresses:
      return name === null ? null : valueSourceLiteral(name);
  }
  return assertNever(options.signalNames);
}

/**
 * Lean's `publishedNames`: the literal Message names, and what the profile publishes of each Signal beside its identifier
 * (`publishedSignalName`), of the program's subscriptions and Signal throws, with repeats; the host bounds each by
 * `nameWithinBound`. A name an expression gives is bounded where it is evaluated. A Message throw's name reaches no
 * runtime output, so it is not listed.
 */
export function publishedNames(program: Program): readonly string[] {
  return [
    ...awaitedMessages(program).map(({ name }) => name === null ? null : valueSourceLiteral(name)),
    ...namedSignals(program).map((signal) => publishedSignalName(program.options, signal)),
  ].filter((name) => name !== null);
}

/**
 * Lean's `declaresListeners`: whether the program declares an execution listener anywhere: on its root or a called
 * process, an element, a boundary Event or a Sequence Flow.
 */
function declaresListeners(program: Program): boolean {
  return program.listeners.length > 0 || program.processes.some((process) => process.listeners.length > 0) ||
    program.flows.some((flow) => flow.listeners.length > 0) ||
    program.elements.some((element) => elementExecutionListeners(element).length > 0 ||
      (elementEnvelope(element)?.boundaries ?? []).some((boundary) => boundary.envelope.listeners.length > 0));
}

/**
 * The jobs of asynchronous continuations `element` stands itself, its boundaries' apart, as the state names them
 * (`JobDefinitionRef`): its `asyncBefore` job, its `asyncAfter` job, then its instances' `asyncBefore` job where it stages
 * them (`programStagesInstances`), a start Event's `asyncBefore`, an Event Sub-Process's, and its instances' `asyncAfter`
 * job. The one list of these positions, which the job definitions and the host's requirements read. Beside each stands
 * whether a job can open there, as the run decides it: an arrival's only where a flow arrives (`arrive` in `step.ts`), a
 * leave's only where the leave asks the mark (`elementAsksAsyncAfter`), so neither of a compensation handler's own marks
 * (CIB-LIM-0042), whose definitions are published all the same; every other position's always.
 */
function continuationJobs(program: Program, element: Element): readonly (readonly [JobDefinitionRef, boolean])[] {
  const id = elementHeader(element).id;
  const job = (kind: JobDefinitionKind, opens = true, inner = false) => [{ element: id, kind, inner }, opens] as const;
  return [
    ...(elementJobBefore(element) ? [job(JobDefinitionKind.AsyncBefore, elementIncoming(element).length > 0)] : []),
    ...(elementJobAfter(element) ? [job(JobDefinitionKind.AsyncAfter, elementAsksAsyncAfter(element))] : []),
    ...(programStagesInstances(program, id) ? [job(JobDefinitionKind.AsyncBefore, true, true)] : []),
    ...(programStartStands(program, id) ? [job(JobDefinitionKind.AsyncBefore)] : []),
    // A Compensation Event Sub-Process's `asyncBefore` job (R-07, `elementStandsHandler`).
    ...(elementStandsHandler(element) || elementStandsParent(element) ? [job(JobDefinitionKind.AsyncBefore)] : []),
    ...(elementEnvelope(element)?.multiInstance?.asyncAfter ?? false ? [job(JobDefinitionKind.AsyncAfter, true, true)] : []),
  ];
}

/** Whether an asynchronous continuation of `element` or of one of its boundaries can stand as a job. */
function standsJob(program: Program, element: Element): boolean {
  return continuationJobs(program, element).some(([, opens]) => opens) ||
    (elementEnvelope(element)?.boundaries ?? []).some((boundary) => boundary.envelope.asyncAfter);
}

/**
 * Whether a retry cycle may move the next run of an effect that `element` opens to a later time, as `retryCycleOf` reads
 * the cycle: a looping Activity's effects are its instances', whose marks and cycle are the loop's, any other Activity's
 * its own, each under an asynchronous mark only, and a bound Message throw's under none; an absent or empty text reads the
 * profile's `defaultRetryCycle`, which delays nothing when it is absent or empty too. Admission lets no other text through
 * that states no cycle (`retryCycleAdmitted`). Only a profile that keeps a failed effect as an incident runs one again.
 */
function delaysRetry(program: Program, element: Element): boolean {
  if (program.options.technicalFailure !== TechnicalFailure.Incident) return false;
  const cycled = ([first]: readonly ValueSource[]): boolean =>
    (first !== undefined && valueSourceLiteral(first) !== "") || (program.options.defaultRetryCycle ?? "") !== "";
  const envelope = elementEnvelope(element);
  if (envelope !== null && elementEffectHost(element)) {
    const { asyncBefore, asyncAfter, retryCycles } = envelope.multiInstance ?? envelope;
    return (asyncBefore || asyncAfter) && cycled(retryCycles);
  }
  const payload = elementEvent(element)?.[1] ?? null;
  const thrown = payload === null ? null : eventPayloadThrow(payload);
  return payload !== null && thrown !== null && throwEffect(thrown) !== null && cycled(payload.envelope.retryCycles);
}

export function hostRequirements(program: Program): Requirements {
  const triggers = subscriptions(program).map(([, subscription]) => subscription.trigger);
  const work = activityWork(program);
  const timers = triggers.some((trigger) => triggerTimer(trigger) !== null) ||
    program.elements.some((element) => standsJob(program, element) || delaysRetry(program, element));
  const messages = triggers.some((trigger) => triggerMessage(trigger) !== null) || work.some((entry) => workReceive(entry) !== null);
  // A bound Message throw opens an effect item as a Service Task does (`feature/propagation/throws.ts#throwMessage`).
  const effects = work.some(workIsService) || throws(program).some((thrown) => throwEffect(thrown) !== null);
  const userTasks = work.some(workIsUser);
  const calls = work.some((entry) => workCall(entry) !== null);
  // A Script's evaluation is an effect wait too, which the host serves itself (`elementEffectHost`).
  const waits = triggers.length > 0 || timers || messages || effects || userTasks || calls || program.elements.some(elementEffectHost);
  return { timers, messages, effects, userTasks, calls, requests: declaresListeners(program), maxConcurrentWaits: waits ? null : 0 };
}

/**
 * A start the host can offer, by how it fires: a Message start on its channel with its literal Message name, a Signal or
 * a Conditional start, a Timer start with its resolved schedule (`il/timer.ts#resolve`), or a none start, which sets
 * none of these. The engine API's start list (`{startEventId, trigger, schedule}`) renders it.
 */
export interface StartCapability {
  readonly startEventId: ElementId;
  readonly channel: MessageChannel | null;
  readonly messageName: string | null;
  readonly signal: boolean;
  readonly condition: boolean;
  readonly schedule: Resolved | null;
}

/**
 * A correlated Message subscription as its host routes to it: the public identifier of the element that declares it and
 * its criteria, each a correlation key and the expression bound to its value, which the kernel evaluates in the waiting
 * instance when a delivery is matched (`Hooks.correlates`), never the host.
 */
export interface CorrelatedCatch {
  readonly element: ElementId;
  readonly criteria: readonly CorrelationCriterion[];
}

/** The correlated subscriptions on one Message channel. */
export interface CorrelatedChannel {
  readonly channel: MessageChannel;
  readonly catches: readonly CorrelatedCatch[];
}

/** `relations` are the profile's register entries, as provenance a host can show. */
export interface Capabilities {
  readonly starts: readonly StartCapability[];
  readonly correlatedChannels: readonly CorrelatedChannel[];
  readonly jobDefinitions: readonly JobDefinitionKey[];
  readonly relations: readonly string[];
}

/**
 * Lean's `jobDefinitionRefs`: the job definitions of the root process, in document order and per element its `asyncBefore`
 * job, its `asyncAfter` job, then its instances' `asyncBefore` job where it stages them (`programStagesInstances`) and
 * their `asyncAfter` job (R-04), CIB's at the inner activity, parsed after the body's (`BpmnParse.java:2412-2426`), then each Timer it declares, then per boundary its `asyncAfter` job and its Timer, under the
 * boundary, as CIB parses a boundary's continuation before its definition (`BpmnParse.java:3281`); a start Event's
 * `asyncBefore`, the root's, a Sub-Process's or an Event Sub-Process's (`programStartStands`), as CIB declares a job for
 * every activity's mark and deploys a definition per declaration (`BpmnParse.java:953`, `:1942-1947`,
 * `BpmnDeployer.java:174-178`). Whether a consumer
 * compares CIB's parse-phase order across elements is open (R-36's D13). Which positions stand jobs is the profile's
 * compiled decision, so a host never re-derives it from the BPMN; a called process's definitions belong to its own deployed
 * definition, and an Event Sub-Process's Timer start is published once, under its start Event, which CIB's job definition
 * names (`BpmnParse.java:3483`, `JobDefinitionEntity.java:75`); the copy of its subscription the Event Sub-Process holds
 * names no job definition of its own.
 */
export function jobDefinitionRefs(program: Program): readonly JobDefinitionRef[] {
  return program.elements.filter((element) => programProcessOf(program, elementHeader(element)) === null).flatMap((element) => {
    const job = (id: ElementId, kind: JobDefinitionKind): JobDefinitionRef => ({ element: id, kind, inner: false });
    const timed = (subscription: Subscription | null): boolean => subscription !== null && triggerTimer(subscription.trigger) !== null;
    const id = elementHeader(element).id;
    const event = elementEvent(element);
    const own = [
      event === null ? null : eventPayloadCatch(event[1]),
      elementStart(element)?.[1].subscription ?? null,
    ];
    return [
      ...continuationJobs(program, element).map(([definition]) => definition),
      ...own.filter(timed).map(() => job(id, JobDefinitionKind.Timer)),
      ...(elementEnvelope(element)?.boundaries ?? []).flatMap((boundary) => [
        ...(boundary.envelope.asyncAfter ? [job(boundary.id, JobDefinitionKind.AsyncAfter)] : []),
        ...(timed(boundary.subscription) ? [job(boundary.id, JobDefinitionKind.Timer)] : []),
      ]),
    ];
  });
}

/**
 * Lean's `jobDefinitionKey`: the published key of the job definition `definition` names (R-31): its element's public
 * identifier, and as subject the element, for an instance definition or a plain element, or a looping element's
 * Multi-Instance body, CIB's `<id>#multiInstanceBody` (`BpmnParse.java:2412-2426`), whose marks the body stands
 * (`elementBodyStanding`). The one derivation of a key, which publication reads and by which a host names the definition
 * a suspension addresses.
 */
export function jobDefinitionKey(program: Program, definition: JobDefinitionRef): JobDefinitionKey {
  const element = programElement(program, definition.element);
  const body = !definition.inner && element !== null && elementBodyStanding(element);
  return { element: programPublicId(program, definition.element), subject: body ? JobSubject.MultiInstanceBody : JobSubject.Element, kind: definition.kind };
}

/** Lean's `jobDefinitions`: the job definitions of the root process as their keys (`jobDefinitionRefs`, `jobDefinitionKey`). */
export function jobDefinitions(program: Program): readonly JobDefinitionKey[] {
  return jobDefinitionRefs(program).map((definition) => jobDefinitionKey(program, definition));
}

/** `catches` grouped by channel, each channel once, in the order of its first catch. */
function byChannel(catches: readonly (readonly [MessageChannel, CorrelatedCatch])[]): readonly CorrelatedChannel[] {
  return catches.reduce<readonly CorrelatedChannel[]>((grouped, [channel, entry]) =>
    grouped.some((group) => messageChannelEquals(group.channel, channel))
      ? grouped.map((group) => messageChannelEquals(group.channel, channel) ? { ...group, catches: [...group.catches, entry] } : group)
      : [...grouped, { channel, catches: [entry] }], []);
}

/**
 * A Timer start whose schedule does not resolve offers nothing: admission refuses it (`timer.*`), so an admitted
 * program's every Timer start is offered.
 */
export function definitionCapabilities(program: Program): Capabilities {
  const starts = programChildren(program, null).flatMap((element): StartCapability[] => {
    const start = elementStart(element);
    if (start === null) return [];
    const subscription = start[1].subscription;
    const trigger = subscription === null ? null : triggerView(subscription.trigger);
    const message = trigger?.message ?? null;
    const offered = (schedule: Resolved | null): StartCapability => ({
      startEventId: start[0].id,
      channel: message === null ? null : messageTriggerChannel(message),
      messageName: message === null || message.name === null ? null : valueSourceLiteral(message.name),
      signal: trigger?.signal != null,
      condition: trigger?.condition != null,
      schedule,
    });
    const timer = trigger?.timer ?? null;
    if (timer === null) return [offered(null)];
    const resolved = resolve(timer.schedule);
    return resolved.ok ? [offered(resolved.value)] : [];
  });
  const correlated = subscriptions(program).flatMap(([element, subscription]) => {
    const trigger = triggerMessage(subscription.trigger);
    return trigger === null || trigger.correlation.length === 0
      ? []
      : [[messageTriggerChannel(trigger), { element: programPublicId(program, element), criteria: trigger.correlation }] as const];
  });
  return { starts, correlatedChannels: byChannel(correlated), jobDefinitions: jobDefinitions(program), relations: program.options.relations };
}

/**
 * Each root start Event's public identifier with its own, in document order: a population receiver names a start by
 * its public identifier, the start input it is started with by its own.
 */
export function rootStarts(program: Program): readonly (readonly [string, ElementId])[] {
  return programChildren(program, null).flatMap((element) => {
    const start = elementStart(element);
    return start === null ? [] : [[programPublicId(program, start[0].id), start[0].id] as const];
  });
}

/**
 * Whether an instance of `program` refuses a Signal that carries variables: a broadcast with variables that reaches one
 * is `rejected broadcast-variables-not-admitted` before any receiver (`Kernel.Population.broadcast`).
 */
export function refusesSignalVariables(program: Program): boolean {
  return program.options.signalPayload === SignalPayload.None;
}

/**
 * One open wait: its public occurrence identity, the called definition it runs in (`null` in the root instance, whose
 * definition is the program's) and its view.
 */
export interface OpenWait {
  readonly id: OccurrenceRef;
  readonly definition: DefinitionRef | null;
  readonly view: WaitView;
}

/**
 * The address a population command reaches an open wait by: a Message wait's channel and literal name (`null` when the
 * name is no literal), or a Signal wait's address. The population ingress registers each one
 * ([population ingress](../../../docs/kernel/ARCHITECTURE-SPEC.md#population-ingress)).
 */
export interface WaitAddress {
  readonly occurrence: OccurrenceRef;
  readonly message: Readonly<{ channel: MessageChannel; name: string | null }> | null;
  readonly signal: SignalAddress | null;
}

export function addressesOf(waits: readonly OpenWait[]): readonly WaitAddress[] {
  return waits.flatMap((wait): WaitAddress[] => {
    if (wait.view.channel !== null) {
      return [{ occurrence: wait.id, message: { channel: wait.view.channel, name: wait.view.name }, signal: null }];
    }
    if (wait.view.signal !== null) return [{ occurrence: wait.id, message: null, signal: wait.view.signal.address }];
    return [];
  });
}

/**
 * `broadcasts` are the Signals the input threw to the population (`State.intents`), which the host publishes once the
 * input commits (PC-SIGNAL-01); `addresses` are the open waits' addresses (`addressesOf`).
 */
export interface View {
  readonly status: InstanceStatus;
  readonly failure: InstanceFailure | null;
  readonly openWaits: readonly OpenWait[];
  readonly addresses: readonly WaitAddress[];
  readonly journal: readonly Transition[];
  readonly broadcasts: readonly BroadcastIntent[];
}

function publicRef(program: Program, ref: OccurrenceRef): OccurrenceRef {
  return { ...ref, element: programPublicId(program, ref.element) };
}

/** Lean's `Host.publicName`. */
function publicName(program: Program, name: OccurrenceName): OccurrenceName {
  return { ...name, element: programPublicId(program, name.element) };
}

function publicKey(program: Program, key: OccurrenceKey): OccurrenceKey {
  return { ...key, element: programPublicId(program, key.element) };
}

/**
 * Lean's `Host.publicCause`: what caused a transition of `element`, with the flow a token arrived on as its author wrote it: that
 * flow ends at `element`.
 */
function publicCause(program: Program, element: ElementId | null, cause: Cause): Cause {
  return cause.tag === CauseTag.Arrive && element !== null ? { ...cause, flow: publicFlow(program, element, cause.flow) } : cause;
}

/**
 * `transition` as a host publishes it, with the facts `publicJournal` kept of it and without its variable writes, its opened
 * items and its decisions, which `publishedWrites`, `publishedOpened` and `publishedDecisions` give apart.
 */
function publicTransition(
  program: Program, transition: Transition, started: Transition["started"], ended: Transition["ended"], ready: Transition["ready"],
): Transition {
  return {
    cause: publicCause(program, transition.element, transition.cause),
    owner: transition.owner,
    element: transition.element === null ? null : programPublicId(program, transition.element),
    started: started.map((fact) => ({
      ...fact, occurrence: publicKey(program, fact.occurrence), parent: fact.parent === null ? null : publicKey(program, fact.parent),
    })),
    ended: ended.map(([key, terminal]) => [publicKey(program, key), terminal] as const),
    ready: ready.map((key) => publicKey(program, key)),
    activated: transition.activated.filter((key) => publicFact(program, key)).map((key) => publicKey(program, key)),
    ...(transition.instances === undefined ? {} : {
      instances: transition.instances.map((fact) => ({ ...fact, caller: fact.caller === null ? null : publicKey(program, fact.caller) })),
    }),
    ...mapDropped(transition, (key) => publicKey(program, key)),
  };
}

function publicFailure(program: Program, failure: InstanceFailure): InstanceFailure {
  return {
    ...failure,
    occurrence: publicName(program, failure.occurrence),
    related: failure.related.map(([role, name]) => [role, publicName(program, name)] as const),
  };
}

/**
 * An open User Task's inputs are its occurrence's input-mapped locals as they stand now, which a variable command can
 * rewrite or remove while it waits (CIB projects `RuntimeService#getVariablesLocal`); an effect's arguments stay the
 * snapshot taken when it opened.
 */
function currentInputs(state: State, item: OpenItem, view: WaitView): WaitView {
  if (view.userTask === null) return view;
  const own = ownVariables(state, ownScope(state, item.id.occurrence, item.scope));
  const inputs = view.userTask.inputs.flatMap(([name]) => own.filter(([key]) => key === name));
  return { ...view, userTask: { ...view.userTask, inputs } };
}

/** The called definition of each process instance by its root scope occurrence (`Host.definitionsByRoot`). */
function definitionsByRoot(state: State): OrderedMap<ScopeOccurrenceId, DefinitionRef | null> {
  return orderedMapValues(state.slots.instances, (data) => data.definition);
}

/**
 * Lean's `Host.publicFlow`: a flow's identifier as its author wrote it, read against `element`, an element of its
 * process. A copy of another deployment's process renames its flows as its elements, `<id>@<deploymentId>`
 * (`Admission.Data.origin`; `carriedId` in `packages/bpmn-source/src/kernel-reader/assembly.ts`), so the suffix the
 * element's identifier carries past its authored one is dropped. Flows of two copies cannot collide: admission refuses a
 * repeated flow identifier anywhere in the program (`il.reference`, `Admission.Flow.references`), so only their
 * published, authored identifiers coincide, as their elements' do.
 */
function publicFlow(program: Program, element: ElementId, flow: FlowId): FlowId {
  const found = programElement(program, element);
  if (found === null) return flow;
  const { id, origin } = elementHeader(found);
  if (!id.startsWith(origin.sourceId)) return flow;
  const suffix = id.slice(origin.sourceId.length);
  return suffix !== "" && flow.endsWith(suffix) ? flow.slice(0, flow.length - suffix.length) : flow;
}

/** Lean's `Host.publicJob`: a job wait's view with its phase's flow as its author wrote it, as `publicRef` publishes its element. */
function publicJob(program: Program, element: ElementId, view: WaitView): WaitView {
  if (view.job === null) return view;
  return { ...view, job: { ...view.job, phase: jobPhaseMapFlows((flow) => publicFlow(program, element, flow), view.job.phase) } };
}

/** Lean's `Host.waitRef`: the published identity of the open item `item`, whose process instance has the identifier `processInstanceId`. */
function waitRef(program: Program, state: State, item: OpenItem, processInstanceId: string): OccurrenceRef {
  const occurrence = occurrenceOf(state, item.id.occurrence);
  return publicRef(program, {
    processInstanceId,
    element: item.element,
    activation: issueNumber(occurrence?.activation ?? 0),
    ...roleMember(occurrence?.role ?? ActivationRole.Element),
  });
}

/**
 * Lean's `Host.outputItem?`: the item the Data Output `output` of `element` is copied to when one Data Association alone
 * copies it; `null` where none does or several do, since no one value is then the output's. An admitted association with
 * one source copies it unchanged: a transformation is refused (`mapping.expression`) and an assignment is no part of the IL.
 */
function outputItem(program: Program, element: ElementId, output: string): string | null {
  const found = programElement(program, element);
  const outputs = (found === null ? null : elementEnvelope(found))?.outputs ?? [];
  const [association, ...others] = outputs.filter((mapping) => mapping.sources.includes(output));
  return association === undefined || others.length > 0 ? null : association.target;
}

/** Lean's `Host.replacedBy?`: the variable or item that completing the open User Task `element` with `name` replaces, `null` where that is no single one. */
function replacedBy(program: Program, element: ElementId, name: string): string | null {
  switch (program.options.submission) {
    case SubmissionRule.InstallsVariables: return name;
    case SubmissionRule.OutputSet: return outputItem(program, element, name);
  }
  return assertNever(program.options.submission);
}

/**
 * Lean's `Host.taskValues`: what the open User Task `task` shows under each of `names` that has a value, in the order of
 * `names`: what a completion submitting that name replaces (`completeUserTask`). Under CIB-EXT-0005 that is the variable
 * nearest to the task (`visible` from its own scope occurrence); under BPMN's OutputSet the item the Data Output of the
 * name is copied to (`outputItem`), whose binding `visible` shows from the occurrence of its declaring Scope alone, where
 * the write lands too. `null` where no such task is open.
 */
export function taskValues(program: Program, state: State, task: OccurrenceRef, names: readonly string[]): readonly Binding[] | null {
  const item = itemList(state.openItems).find((open) => {
    if (openKindView(open.kind).userTask === null) return false;
    const ref = waitRef(program, state, open, instanceText(instanceOf(state, open.scope)));
    return ref.processInstanceId === task.processInstanceId && ref.element === task.element && ref.activation === task.activation &&
      spelledRole(ref) === spelledRole(task);
  });
  if (item === undefined) return null;
  const seen = visible(state, program, ownScope(state, item.id.occurrence, item.scope));
  return names.flatMap((name): Binding[] => {
    const held = replacedBy(program, item.element, name);
    const binding = held === null ? undefined : seen.find(([key]) => key === held);
    return binding === undefined ? [] : [[name, binding[1]]];
  });
}

/** The process instance that a wait stands in: its published identifier and its called definition. */
type WaitInstance = Readonly<{ id: string; definition: DefinitionRef | null }>;

/**
 * Lean's `instanceOf` and `definitionsByRoot` for the scope occurrences of one view's waits, each searched once: a search
 * compares long keys at every level of a tree, and a host takes a view after every step of a rebuilt instance. With 200 open
 * tasks that and one search for each occurrence took two fifths off a view's time (2026-12-31).
 */
function instancesOfWaits(state: State): (scope: ScopeOccurrenceId) => WaitInstance {
  const definitions = definitionsByRoot(state);
  const byRoot = new Map<ScopeOccurrenceId, WaitInstance>();
  const byScope = new Map<ScopeOccurrenceId, WaitInstance>();
  return (scope) => {
    let instance = byScope.get(scope);
    if (instance === undefined) {
      const at = instanceRoot(state, scope);
      instance = byRoot.get(at) ??
        { id: instanceText(instanceOf(state, at)), definition: orderedGet(definitions, at, compareScopeOccurrenceId) ?? null };
      byRoot.set(at, instance);
      byScope.set(scope, instance);
    }
    return instance;
  };
}

function openWait(program: Program, state: State, instance: WaitInstance, item: OpenItem): OpenWait {
  return {
    id: waitRef(program, state, item, instance.id),
    definition: instance.definition,
    view: publicJob(program, item.element, currentInputs(state, item, openKindView(item.kind))),
  };
}

/**
 * Lean's `Host.publicFact`: whether publication carries a journal fact of the occurrence `key`: its element publishes
 * occurrences (`programPublishesOccurrences`, the observation contract's Link exception) and its role is published
 * (`activationRolePublished`: a job's anchor stands for no activity instance, as CIB's job has none, DECISIONS-J item 7).
 * The one decision of every filter of the published journal.
 */
function publicFact(program: Program, key: OccurrenceKey): boolean {
  return programPublishesOccurrences(program, key.element) && activationRolePublished(key.role);
}

/**
 * The journal as published: no fact of an occurrence publication does not carry (`publicFact`), and no transition acting
 * on an element that publishes no occurrences once nothing is left in it.
 */
function publicJournal(program: Program, journal: readonly Transition[]): Transition[] {
  const published: Transition[] = [];
  for (const transition of journal) {
    const started = transition.started.filter((fact) => publicFact(program, fact.occurrence));
    const ended = transition.ended.filter(([key]) => publicFact(program, key));
    const ready = transition.ready.filter((key) => publicFact(program, key));
    const kept = transition.element === null || programPublishesOccurrences(program, transition.element) ||
      started.length > 0 || ended.length > 0 || ready.length > 0;
    if (kept) published.push(publicTransition(program, transition, started, ended, ready));
  }
  return published;
}

/**
 * Lean's `Host.publishedWrites`: the variable writes of the last input in run order, by public element identifiers. Apart
 * from `View`, since a host reads a view after every input and publishes no write yet: five values at the value bound
 * written in one input, or a start at its own bound, would outgrow the publication batch's 64 KiB
 * (`packages/temporal-host/src/capacity.ts`), so publishing them needs paging or stored values (R-33 in the conformance
 * risk register).
 */
export function publishedWrites(program: Program, state: State): WriteFact[] {
  return state.journal.flatMap((transition) =>
    writeFacts(transition).map((fact) => mapWriteFact(fact, (key) => publicKey(program, key), (scope) => scope, (name) => name)));
}

/**
 * Lean's `Host.publishedOpened`: the open items the last input added, in run order, each with its occurrence and its view
 * as it opened, the ones it also closed and a job's anchor included, whose role publication otherwise leaves out
 * (`publicFact`). Apart from `View` as `publishedWrites`, and for its reason: each would add its wait's detail, inputs
 * included, to the publication batch.
 */
export function publishedOpened(program: Program, state: State): (readonly [OccurrenceKey, WaitView])[] {
  return state.journal.flatMap((transition) => (transition.opened ?? []).map((fact) =>
    [publicKey(program, fact.occurrence), publicJob(program, fact.occurrence.element, openKindView(fact.kind))] as const));
}

/**
 * Lean's `Host.publishedDecisions`: the decisions the last input evaluated, in run order, by public element identifiers.
 * Apart from `View` as `publishedWrites`, and for its reason: each would add its inputs and outputs to the publication batch.
 */
export function publishedDecisions(program: Program, state: State): DecisionFact[] {
  return state.journal.flatMap((transition) => mapDecisions(transition, (key) => publicKey(program, key)).decisions ?? []);
}

export function hostView(program: Program, state: State): View {
  // A committed state holds committed positions only, which every unit order orders alike.
  const instanceAt = instancesOfWaits(state);
  const openWaits = itemsInOrder((left, right) => issueNotAfter(breadthUnitKey, state.issued, left, right), state.openItems)
    .map((item) => openWait(program, state, instanceAt(item.scope), item));
  return {
    status: state.status,
    failure: state.failure === null ? null : publicFailure(program, state.failure),
    openWaits,
    addresses: addressesOf(openWaits),
    journal: publicJournal(program, state.journal),
    broadcasts: state.intents.map((intent) => ({ ...intent, origin: publicName(program, intent.origin) })),
  };
}
