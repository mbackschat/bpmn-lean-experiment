/**
 * Kernel scenario runner, transcribed from `Kernel/Run.lean`.
 *
 * `runScenario` returns the canonical result (`contracts/schemas/canonical-result.schema.json`). Trace rules: a
 * committed input, or a rejected one that is not last, adds its command and state observation and the run continues;
 * any other outcome adds them and ends the run with that outcome. A program the admission registry refuses yields only an
 * unsupported deployment carrying the refusal code. A command observation of an input that did not commit carries the
 * failure's code.
 *
 * A state observation's open waits are `hostView`'s, in the schema's canonical order: process instance, element,
 * activation, then detail kind, so the order an implementation opens them in is never published.
 *
 * `runHostView` returns `{result, hostRequirements, definitionCapabilities, hostViews}`, one host view, with the input's
 * variable writes beside it (`runViewJson`), per committed
 * input. `runPopulation` returns the engine-population result for a population scenario
 * (`contracts/schemas/engine-population-scenario.schema.json`), one deployment source per deployment in deploy order
 * (`run/population.ts`) and one digest per step. Its entry lives here because this is the one module that may import
 * both registries; `run/population.ts` reads the scenario and renders the result. A source the reader or admission
 * refuses is a refused deployment, a result; a malformed population scenario is a harness error with a stable code,
 * thrown.
 *
 * `runFixture` returns the answer of one host-facing function no scenario run reaches (`kernelRun --fixture`), applied to
 * a kernel fixture's admitted programs and input. A fixture never carries its expected answer; the comparing test reads
 * that from a separate file. A malformed fixture is a harness error with a stable `fixture-` code, thrown.
 *
 * `runBatchCase` returns the answer of one `kernelRun --batch` case: the mode its `entry` names over inline documents,
 * besides the modes above `ungated` (`ungatedRun`), `evaluate` (`evaluationAnswer`) and `stimulus` (the stimulus codec's
 * refusal), so the unit cases replay against the Lean kernel in one process. Because `ungated` runs a program past an
 * admission refusal, the published entry (`index.ts`) leaves it out: the package's test-only `./testing` export, this
 * module, offers it to the unit tests' pairing helper (`packages/kernel/test/lean-paired.ts`).
 */
import {
  assertNever, compareStrings, defaultBounds, elementScope, mergeSort, programChildren, signedDigits, type DefinitionRef, type Program, type Subscription,
  type TimerRecurrence,
} from "./il/types.js";
import {
  bindingsFromJson, bindingsToJson, decodeExpression, decodeProgram, encodeExpression, encodeProgram, parseStrict, valueCodec,
  type EntryJson, type JsonValue,
} from "./il/codec.js";
import {
  channelToJson, conditionChoicesToJson, decodeAnswers, decodeBindings, decodeSignalAddress, failureCode, failureName, firingStimulusFromJson, hostRequestToJson,
  occurrenceFromJson, signalAddressToJson, type TimerFiring,
} from "./il/codec/stimulus.js";
import {
  CauseTag,
  FailureTag,
  type Cause,
  type EffectDetail,
  type IncidentSubject,
  IncidentSubjectTag,
  type JobDetail,
  jobPhaseView,
  openIncident,
  type Binding,
  type Input,
  type InstanceFailure,
  type Issuer,
  type MessageChannel,
  type OccurrenceKey,
  type BroadcastIntent,
  type OccurrenceRef,
  type Outcome,
  type Result,
  committed,
  type SignalAddress,
  type StartInput,
  type State,
  type Transition,
  type UserTaskDetail,
  type DecisionEvaluation, type DecisionFact, type ScopeName, ScopeNameTag, type WriteFact, type WriteSource, WriteSourceTag,
  type WaitView, type CallerInput, type Closing, ClosingTag, closingDeadlineMs, closingInput, InputTag, instanceFacts, instanceStatusName, instanceText, nameRef, roleRank, spelledRole,
} from "./state.js";
import { step, stepUnder } from "./step.js";
import { defaultSchedule, type Schedule } from "./step/order.js";
export { type Schedule, ScheduleTag } from "./step/order.js";
export { ShapeTag, elementShape, type Shape } from "./il/codec.js";
import { publishedScopes, scopeRoleName, variables, type PublishedScope } from "./publish.js";
import {
  definitionCapabilities,
  hostRequirements,
  hostView,
  publishedDecisions,
  publishedNames,
  publishedOpened,
  publishedReferences,
  publishedWrites,
  refusesSignalVariables,
  taskValues,
  rootStarts,
  type Capabilities,
  type CorrelatedChannel,
  type OpenWait,
  type Requirements,
  type StartCapability,
  type View,
  type WaitAddress,
} from "./host.js";
import {
  addDoubles, decimalOfDouble, divideDoubles, doubleOfDecimal, doubleOfText, multiplyDoubles, negateDouble, orderDoubles, remainderDoubles,
  subtractDoubles, textOfDouble, wholeOfDouble,
} from "./il/double.js";
import { ResolvedTag, cron, periodMs, type Resolved } from "./il/timer.js";
import { runStimuli as runInstances } from "./population.js";
import { onTimeRefusal, timerOccurrences } from "./population/timers.js";
import { compactRegistryWith, deploymentSummary, emptyCompactRegistry, registerSummary, type CompactRegistry } from "./population/deploy.js";
import { conditionalStartVerdict, type ConditionalStartVerdict } from "./population/conditions.js";
import type { Publication, Receiver } from "./population/contract.js";
import { messageReceivers } from "./population/messages.js";
import { reachOccurrence, signalStartReceivers, type OccurrenceReach } from "./population/signals.js";
import { EvaluationTag } from "./hooks.js";
import { hooks } from "./registry.js";
import {
  admit, admitAll, admitLocated, checkSequence, closureCost, footprint, heldReads, type AdmissionRefusal, type NameSet,
} from "./admission-registry.js";
import { arrayField, field, nullable, referenceJson, requiredString, stimulusOf } from "./run/wire.js";
import {
  definitionRefFromJson, deploymentSourceFromJson, failureText, harnessRecorded, populationResultJson, receiverJson, stimuliOfPopulation,
  type Declared, type DeploymentSource,
} from "./run/population.js";
import {
  conditionalVerdictAnswer, fanOutScript, instanceIdAnswer, linearizedAnswer, listenerKeysAnswer, messageReceiversAnswer, nameDigestAnswer, publishAnswer, boolFlag, nullableAt,
  projectedPart, reachAnswers, signalAddressJson, signalReceiversAnswer, startCandidatesAnswer, timerChecks,
  transientHooks, transientWritesAnswer,
} from "./run/fixture.js";

const jsonString = (value: string): JsonValue => value;
const number = (value: number): JsonValue => value;
const flag = (value: boolean): JsonValue => value;

function definitionRefJson(ref: DefinitionRef): JsonValue {
  return {
    key: ref.key,
    version: nullable(ref.version, number),
    versionTag: nullable(ref.versionTag, jsonString),
    deployment: nullable(ref.deployment, number),
    tenant: nullable(ref.tenant, jsonString),
    sourceSha256: nullable(ref.sourceSha256, jsonString),
  };
}

function effectFields(effect: EffectDetail): Record<string, JsonValue> {
  return {
    protocol: effect.protocol,
    operation: effect.operation,
    arguments: bindingsToJson(effect.arguments),
    failures: effect.failures,
    send: nullable(effect.send, (send) => ({ recipient: nullable(send.recipient, jsonString), correlation: bindingsToJson(send.correlation) })),
  };
}

function userTaskFields(task: UserTaskDetail): Record<string, JsonValue> {
  return {
    name: nullable(task.name, jsonString),
    ...(task.description === null ? {} : { description: task.description }),
    assignee: nullable(task.assignee, jsonString),
    candidateUsers: [...task.candidateUsers],
    candidateGroups: [...task.candidateGroups],
    formKey: nullable(task.formKey, jsonString),
    formFields: task.formFields.map(([key, type]) => ({ key, type })),
    dueDate: nullable(task.dueDate, jsonString),
    followUpDate: nullable(task.followUpDate, jsonString),
    // A Java `int` may be negative, which a wire number is only as an Integer value (`contracts/README.md`, exact scalar boundary).
    priority: nullable(task.priority, (priority) => jsonString(String(priority))),
    inputs: bindingsToJson(task.inputs),
    // Published only when an update set them, so a task no host changed keeps its published shape.
    ...(task.owner === null ? {} : { owner: task.owner }),
    ...(task.delegation === null ? {} : { delegationState: task.delegation }),
    ...(task.locals.length === 0 ? {} : { locals: bindingsToJson(task.locals) }),
  };
}

/**
 * Lean's `Run.jobFields`: a job publishes its side of its element, an `asyncAfter` job its flow, and its due time, as
 * CIB's job definition, handler configuration and due date expose them; its retries and failures are not observed (AD8).
 * A `before` job publishes no flow: CIB stores the arrival transition only on the `asyncBefore` job of an element also
 * marked `asyncAfter` (`MessageJobDeclaration.java:74-81` keys on `isAsyncAfter`), which the CIB runner does not read.
 * A `finish` job publishes none either: CIB's `activity-end` job stores no transition, as its completion cleared it
 * (`PvmAtomicOperationActivityInstanceEnd.java:60`).
 */
function jobFields(job: JobDetail): Record<string, JsonValue> {
  const { side, flow } = jobPhaseView(job.phase);
  return { phase: side, flow, dueMs: job.dueMs };
}

/** A Timer wait's due time and, for a cycle, its recurrence. */
function timerFields(deadlineMs: number, recurrence: TimerRecurrence | null): Record<string, JsonValue> {
  return {
    deadlineMs,
    recurrence: nullable(recurrence, (cycle) => ({
      periodMs: nullable(periodMs(cycle), number),
      cron: nullable(cron(cycle), jsonString),
      remaining: nullable(cycle.remaining, number),
    })),
  };
}

/** What an incident item's failure belongs to, published under its own member: `effect`. */
function subjectFields(subject: IncidentSubject): Record<string, JsonValue> {
  switch (subject.tag) {
    case IncidentSubjectTag.Effect:
      return { effect: effectFields(subject.detail) };
  }
  return assertNever(subject.tag);
}

/**
 * Lean's `incidentFields`: an open incident's record (`openIncident`), built alike for an incident item and for a job or
 * a Timer whose incident is open, which publishes its job under `job` and its Timer under `timer`: what failed, the
 * generation, whether it publishes `cancelIncidentProcess` and, when its host reported one, the failure's message as
 * `cause`. A job's or a Timer's incident has none: its failure is the model's own, whose Java exception text the kernel
 * does not model.
 */
function incidentFields(view: WaitView, generation: number, cancellable: boolean): Record<string, JsonValue> {
  const subject = view.incident !== null ? subjectFields(view.incident.subject)
    : view.job !== null ? { job: jobFields(view.job) }
    : view.timer !== null ? { timer: timerFields(view.timer.deadlineMs, view.timer.recurrence) } : {};
  const cause = view.incident?.cause ?? null;
  return { ...subject, generation, cancellable, ...(cause === null ? {} : { cause }) };
}

/** A wait's detail kind and fields, read from the one view field its kind sets (`openKindView`). */
function detail(view: WaitView): readonly [string, Record<string, JsonValue>] | null {
  if (view.userTask !== null) return ["userTask", userTaskFields(view.userTask)];
  const incident = openIncident(view);
  if (incident !== null) return ["incident", incidentFields(view, incident[0], incident[1])];
  if (view.job !== null) return ["job", jobFields(view.job)];
  if (view.effect !== null) return ["effect", effectFields(view.effect)];
  if (view.signal !== null) return ["signal", { ...signalAddressToJson(view.signal.address), payload: view.signal.payload }];
  if (view.conditional !== null) {
    const condition = view.conditional;
    return ["conditional", {
      variableName: nullable(condition.variableName, jsonString),
      variableEvents: [...condition.variableEvents],
      lastValue: nullable(condition.lastValue, flag),
    }];
  }
  const deadlineMs = closingDeadlineMs(view.closing);
  if (deadlineMs !== null) return ["timer", timerFields(deadlineMs, view.recurrence)];
  if (view.channel !== null) {
    // The resolved name is `messageName`, not `name`: the observation policy classifies a path for every kind writing it.
    return ["message", {
      channel: channelToJson(view.channel), payload: view.payload, criteria: [...view.criteria],
      ...(view.name === null ? {} : { messageName: view.name }),
    }];
  }
  return null;
}

/** One rendered open wait with the key of the canonical order. */
interface PublishedWait {
  readonly id: OccurrenceRef;
  readonly kind: string;
  readonly json: JsonValue;
}

/** A wait's detail kind and its rendered detail. */
function detailJson(view: WaitView): readonly [string, JsonValue] {
  // Every view sets exactly one detail field, so the empty fallback never renders.
  const [kind, fields] = detail(view) ?? ["", {}];
  return [kind, { kind, ...fields }];
}

function renderWait(wait: OpenWait): PublishedWait {
  const [kind, shown] = detailJson(wait.view);
  return {
    id: wait.id,
    kind,
    json: {
      id: referenceJson(wait.id),
      definition: nullable(wait.definition, definitionRefJson),
      input: nullable(closingInput(wait.view.closing), jsonString),
      detail: shown,
    },
  };
}

/** The schema's canonical order: process instance, element (both in Lean's `String` order), activation, detail kind. */
function publishedWaitLe(left: PublishedWait, right: PublishedWait): boolean {
  const instance = compareStrings(left.id.processInstanceId, right.id.processInstanceId);
  if (instance !== 0) return instance < 0;
  const element = compareStrings(left.id.element, right.id.element);
  if (element !== 0) return element < 0;
  if (left.id.activation !== right.id.activation) return left.id.activation < right.id.activation;
  const role = roleRank(spelledRole(left.id)) - roleRank(spelledRole(right.id));
  if (role !== 0) return role < 0;
  return compareStrings(left.kind, right.kind) <= 0;
}

function failureJson(failure: InstanceFailure): JsonValue {
  return {
    code: failure.code,
    message: nullable(failure.message, jsonString),
    occurrence: referenceJson(nameRef(failure.occurrence)),
    related: failure.related.map(([name, held]) => ({ name, occurrence: referenceJson(nameRef(held)) })),
  };
}

/** The state observation; `failure` appears only in a failed state. */
function scopeJson(scope: PublishedScope): JsonValue {
  const place = scope.element === null ? {} : { elementId: scope.element, activation: scope.activation };
  return {
    scope: { processInstanceId: scope.processInstanceId, role: scopeRoleName(scope.role), ...place },
    variables: bindingsToJson(scope.variables),
  };
}

/**
 * A Signal an input threw to the population: kernel-only, since an observer sees an intent only through its receivers
 * (PC-SIGNAL-01).
 */
function broadcastJson(intent: BroadcastIntent): JsonValue {
  return {
    ...signalAddressToJson(intent.address),
    variables: bindingsToJson(intent.variables),
    ...(intent.businessKey === null ? {} : { businessKey: intent.businessKey }),
    origin: referenceJson(nameRef(intent.origin)),
  };
}

/** `broadcasts` when the input threw a Signal to the population, else nothing. */
function broadcastsJson(intents: readonly BroadcastIntent[]): Record<string, JsonValue> {
  return intents.length === 0 ? {} : { broadcasts: intents.map(broadcastJson) };
}

/**
 * The state observation; `failure` appears only in a failed state, `broadcasts` only after an input that threw a Signal
 * to the population. A state whose scopes cannot be published (`publishedScopes`) has none: its invariant failure is the
 * answer. `view` is `hostView(program, state)`, which a host-view run keeps (`observedStep`).
 */
function observationOf(program: Program, state: State, view: View): Result<JsonValue> {
  const scopes = publishedScopes(program, state);
  if (!scopes.ok) return scopes;
  const waits = mergeSort(view.openWaits.map(renderWait), publishedWaitLe);
  return committed({
    kind: "state",
    instanceId: state.instanceId,
    status: instanceStatusName(view.status),
    logicalTimeMs: state.logicalTimeMs,
    variables: bindingsToJson(variables(state)),
    scopes: scopes.value.map(scopeJson),
    openWaits: waits.map((wait) => wait.json),
    ...(view.failure === null ? {} : { failure: failureJson(view.failure) }),
    ...broadcastsJson(view.broadcasts),
  });
}

export function observationJson(program: Program, state: State): Result<JsonValue> {
  return observationOf(program, state, hostView(program, state));
}

/** What the open User Task `task` shows under each of `names` (`taskValues`), `null` where no such task is open. */
export function taskValuesJson(program: Program, state: State, task: OccurrenceRef, names: readonly string[]): JsonValue {
  return nullable(taskValues(program, state, task, names), bindingsToJson);
}

/** `code` appears only on an input that did not commit. */
function commandJson(commandId: string, outcome: string, code: string | null): JsonValue {
  return code === null ? { kind: "command", commandId, outcome } : { kind: "command", commandId, outcome, code };
}

/**
 * The step of a single-instance run: a stimulus stating a Timer firing (`firingStimulusFromJson`) is refused before the
 * step unless it is on time in the degenerate population (`onTimeRefusal`). A host that serves one instance per chain
 * steps every input through it with the firing its stimulus stated, so its verdicts are the runner's. The codec reads
 * the firing from the stimulus, so nothing outside the step matches the input.
 */
export function runStep(program: Program, state: State | null, input: Input, firing: TimerFiring | null): Outcome {
  return runStepScheduled(program, state, input, firing, defaultSchedule);
}

/**
 * `runStep` under the closure schedule `choice`, which only `runHostViewScheduled` and the schedule oracle
 * (`packages/differential/test/schedule-oracle.ts`) pass other than the default (K3). It steps past the admission gate, so
 * the oracle can run a program admission refuses and compare the refusal with the orders' results; no host imports it
 * (`scripts/schedule-boundary.test.ts`).
 */
export function runStepScheduled(program: Program, state: State | null, input: Input, firing: TimerFiring | null, choice: Schedule): Outcome {
  const refusal = firing === null ? null : onTimeRefusal(program, firing.startEvent, firing.dueMs);
  return refusal === null ? stepUnder(hooks, program, state, input, choice) : { ok: false, failure: { tag: FailureTag.Rejected, code: refusal } };
}

/**
 * `messageReceivers` under the registered hooks: a host scans an instance for a publication's receivers through the run
 * layer, which alone supplies the hooks record.
 */
export function runMessageReceivers(
  program: Program,
  state: State,
  publication: Publication,
): Result<readonly (readonly [OccurrenceRef, MessageChannel])[]> {
  return messageReceivers(hooks, program, state, publication);
}

/** `reachOccurrence` under the registered hooks: a host reaches one broadcast receiver through the run layer. */
export function runReachOccurrence(
  program: Program,
  state: State,
  address: SignalAddress,
  variables: readonly Binding[],
  issuer: Issuer | null,
  target: OccurrenceRef,
  atMs: number,
): OccurrenceReach {
  return reachOccurrence(hooks, program, state, address, variables, issuer, target, atMs);
}

/** `signalStartReceivers` under the registered hooks: the root Signal starts a broadcast fires, for a host's fan-out. */
export function runSignalStartReceivers(
  deploymentId: number,
  program: Program,
  address: SignalAddress,
  variables: readonly Binding[],
): readonly Receiver[] {
  return signalStartReceivers(hooks, deploymentId, program, address, variables);
}

/**
 * `conditionalStartVerdict` under the registered hooks: a host decides a Conditional root start before starting the
 * instance with the same input.
 */
export function runConditionalStartVerdict(program: Program, input: StartInput): ConditionalStartVerdict {
  return conditionalStartVerdict(hooks, program, input);
}

/**
 * `Ctx.eventStart` of each Event Sub-Process of the process itself under the registered hooks, with whether it interrupts: a host tells by
 * them whether a value that it adds to a start would begin one (CIB-EXT-0062).
 */
export function runProcessEventStarts(program: Program): readonly (readonly [Subscription, boolean])[] {
  return programChildren(program, null).flatMap((element) => {
    const scope = elementScope(element);
    const start = scope === null ? null : hooks.eventStart(scope[1]);
    return start === null ? [] : [start];
  });
}

/** A scenario stimulus: its command identifier, its input and the Timer firing it states. */
type RunStimulus = readonly [string, Input, TimerFiring | null];

/**
 * A committed input as a run shows it: what a host reads (`View`), and the input's variable writes, opened items and
 * decisions, which it does not (`publishedWrites`, `publishedOpened`, `publishedDecisions`).
 */
type RunView = Readonly<{
  view: View; writes: readonly WriteFact[]; opened: readonly (readonly [OccurrenceKey, WaitView])[]; decisions: readonly DecisionFact[];
}>;

/** What a run shows of the committed `state`, whose host view is `view`. */
export function runViewOf(program: Program, state: State, view: View): RunView {
  return {
    view, writes: publishedWrites(program, state), opened: publishedOpened(program, state), decisions: publishedDecisions(program, state),
  };
}

/**
 * `runStep`, then the committed state's observation and host view, whose failure (`observationOf`) fails the input as the
 * step's would.
 */
function observedStep(
  program: Program, state: State | null, input: Input, firing: TimerFiring | null, choice: Schedule,
): Result<readonly [State, JsonValue, RunView]> {
  const stepped = runStepScheduled(program, state, input, firing, choice);
  if (!stepped.ok) return stepped;
  const view = hostView(program, stepped.value);
  const observed = observationOf(program, stepped.value, view);
  if (!observed.ok) return observed;
  return committed([stepped.value, observed.value, runViewOf(program, stepped.value, view)] as const);
}

/**
 * The trace after deployment, the scenario outcome and every committed input's host view; `shown` is the observation of
 * the state reached so far, which a rejected input repeats. One pass yields the trace and the views, so a host-view run
 * steps each input once.
 */
function execute(
  program: Program, stimuli: readonly RunStimulus[], choice: Schedule,
): readonly [JsonValue[], string, readonly RunView[]] {
  const trace: JsonValue[] = [];
  const views: RunView[] = [];
  let state: State | null = null;
  let shown: JsonValue[] = [];
  for (const [index, [commandId, input, firing]] of stimuli.entries()) {
    const outcome = observedStep(program, state, input, firing, choice);
    if (outcome.ok) {
      const [next, observed, view] = outcome.value;
      trace.push(commandJson(commandId, "committed", null), observed);
      views.push(view);
      state = next;
      shown = [observed];
      continue;
    }
    const failure = harnessRecorded(outcome.failure);
    const name = failureName(failure);
    trace.push(commandJson(commandId, name, failureCode(failure)), ...shown);
    const continues = failure.tag === FailureTag.Rejected && index < stimuli.length - 1;
    if (!continues) return [trace, name, views];
  }
  return [trace, "committed", views];
}

/** `code` appears only on a refused deployment. */
function deploymentJson(outcome: string, code: string | null): JsonValue {
  return code === null ? { kind: "deployment", outcome } : { kind: "deployment", outcome, code };
}

const semantic = (outcome: string): JsonValue => ({ kind: "semantic", outcome });

/** The result of a refused deployment, which runs no input; `code` names the refusal. */
export function unsupportedDeploymentResult(code: string): JsonValue {
  return { outcome: semantic("unsupported"), trace: [deploymentJson("unsupported", code)] };
}

/** The result and every committed input's host view, none when admission refuses the program. */
function resultAndViews(
  program: Program, stimuli: readonly RunStimulus[], choice: Schedule = defaultSchedule,
): readonly [JsonValue, readonly RunView[]] {
  const code = admit(program);
  if (code !== null) return [unsupportedDeploymentResult(code), []];
  const [trace, outcome, views] = execute(program, stimuli, choice);
  return [{ outcome: semantic(outcome), trace: [deploymentJson("committed", null), ...trace] }, views];
}

function result(program: Program, stimuli: readonly RunStimulus[], choice: Schedule = defaultSchedule): JsonValue {
  return resultAndViews(program, stimuli, choice)[0];
}


/** A scenario's stimuli, decoded by the stimulus codec with the Timer firing each states. */
function stimuliFromJson(json: unknown, where: string): readonly RunStimulus[] {
  return arrayField(json, "stimuli", where).map((item) => {
    const decoded = firingStimulusFromJson(item);
    if (!decoded.ok) throw new Error(`${where}: ${decoded.refusal}`);
    return decoded.value;
  });
}

function programFromJson(programJson: unknown, where: string): Program {
  const program = decodeProgram(programJson);
  if (!program.ok) throw new Error(`${where}: ${program.refusal}`);
  return program.value;
}

/** `kernelRun <program.json> <scenario.json>`. */
export function runScenario(programJson: unknown, scenarioJson: unknown): unknown {
  const program = programFromJson(programJson, "program");
  return result(program, stimuliFromJson(scenarioJson, "scenario"));
}

// Host-view mode

function keyJson(key: OccurrenceKey): JsonValue {
  return { processInstanceId: instanceText(key.processInstanceId), elementId: key.element, activation: key.activation, role: key.role };
}

/**
 * A transition's cause and occurrence facts, public fields only (PD2): the kernel's scope-occurrence ordinals
 * (`Transition.owner`, an idle cause's scope) are internal identities and never published; a started fact's parent is
 * published as the parent occurrence's public key.
 */
function causeJson(cause: Cause): JsonValue {
  switch (cause.tag) {
    case CauseTag.Input:
      return { kind: "input", input: cause.input };
    case CauseTag.Signal:
      return { kind: "signal", signal: cause.name };
    case CauseTag.Arrive:
      return { kind: "arrive", flow: cause.flow };
    case CauseTag.Idle:
      return { kind: "idle" };
  }
  return assertNever(cause);
}

/** Lean's `scopeNameJson`: a variable scope by its published identities. */
function scopeNameJson(scope: ScopeName): JsonValue {
  switch (scope.tag) {
    case ScopeNameTag.Instance:
      return { kind: "instance", processInstanceId: instanceText(scope.name) };
    case ScopeNameTag.Occurrence:
      return { kind: "occurrence", occurrence: keyJson(scope.key) };
    case ScopeNameTag.Item:
      return { kind: "item", body: keyJson(scope.body), index: scope.index };
    case ScopeNameTag.Context:
      return { kind: "context", subject: keyJson(scope.subject) };
  }
  return assertNever(scope);
}

/**
 * Lean's `writeSourceJson`: a write's writer; a take names its flow alone, since the scope occurrence it carries is no
 * published identity.
 */
function writeSourceJson(source: WriteSource): JsonValue {
  switch (source.tag) {
    case WriteSourceTag.Occurrence:
      return { kind: "occurrence", occurrence: keyJson(source.key) };
    case WriteSourceTag.Take:
      return { kind: "take", flow: source.flow };
    case WriteSourceTag.Instance:
      return { kind: "instance", processInstanceId: instanceText(source.name) };
    case WriteSourceTag.Command:
      return { kind: "command" };
  }
  return assertNever(source);
}

/** Lean's `writeJson`; `value` is absent for a removal. */
function writeJson(fact: WriteFact): JsonValue {
  return {
    scope: scopeNameJson(fact.scope), name: fact.name, kind: fact.kind,
    ...(fact.value === null ? {} : { value: valueCodec.encode(fact.value) }), source: writeSourceJson(fact.source),
  };
}

function transitionJson(transition: Transition): JsonValue {
  return {
    cause: causeJson(transition.cause),
    element: transition.element,
    started: transition.started.map((fact) => ({
      occurrence: keyJson(fact.occurrence), parent: fact.parent === null ? null : keyJson(fact.parent), sourceType: fact.sourceType,
    })),
    ended: transition.ended.map(([key, terminal]) => ({ occurrence: keyJson(key), terminal })),
    // Absent when empty, so a run that holds nothing publishes what it published before PD2.
    ...(transition.ready.length === 0 ? {} : { ready: transition.ready.map(keyJson) }),
    ...(transition.activated.length === 0 ? {} : { activated: transition.activated.map(keyJson) }),
    ...(instanceFacts(transition).length === 0 ? {} : {
      instances: instanceFacts(transition).map((fact) => ({
        processInstanceId: instanceText(fact.processInstanceId),
        definition: fact.definition === null ? null : { ...fact.definition },
        businessKey: nullable(fact.businessKey, jsonString), caller: nullable(fact.caller, keyJson),
      })),
    }),
    ...(transition.dropped === undefined ? {} : {
      dropped: transition.dropped.map((fact) => ({ occurrence: keyJson(fact.occurrence), interruptedBy: keyJson(fact.interruptedBy) })),
    }),
  };
}

/**
 * How a wait ends, as a host reads it: by a variable write, by a caller's input, or by work of the host's own, with the
 * input that work brings, when it is due and which attempt it is. A `timerFire` input must name that due time.
 */
export type WaitEnds =
  | { readonly by: "write" }
  | { readonly by: "caller"; readonly input: `${CallerInput}` }
  | { readonly by: "host"; readonly input: `${InputTag.TimerFire}`; readonly dueMs: number; readonly failures: number; readonly retries: number | null }
  | { readonly by: "host"; readonly input: `${InputTag.EffectResult}`; readonly effect: EndsEffect };

export type EndsEffect = {
  readonly protocol: string;
  readonly operation: string;
  readonly arguments: readonly EntryJson[];
  readonly failures: number;
  readonly retries: number | null;
  readonly dueMs: number | null;
};

/** Lean's `closingJson`. */
export function closingJson(closing: Closing): WaitEnds {
  switch (closing.tag) {
    case ClosingTag.Write: return { by: "write" };
    case ClosingTag.Caller: return { by: "caller", input: closing.input };
    case ClosingTag.Timer:
    case ClosingTag.Job: return { by: "host", input: InputTag.TimerFire, ...closing.firing };
    case ClosingTag.Effect: {
      const { protocol, operation, failures, retries, dueMs } = closing.detail;
      return { by: "host", input: InputTag.EffectResult,
        effect: { protocol, operation, arguments: bindingsToJson(closing.detail.arguments), failures, retries, dueMs } };
    }
  }
  return assertNever(closing);
}

/** `lastFailure` is a failed job's or Timer's, which the state observation leaves out (CIB-LIM-0131). */
function waitJson(wait: OpenWait): JsonValue {
  const view = wait.view;
  const failure = (view.job ?? view.timer)?.lastFailure;
  const period = view.recurrence === null ? null : periodMs(view.recurrence);
  const incident = openIncident(view);
  return {
    id: referenceJson(wait.id),
    ...(wait.definition === null ? {} : { definition: { ...wait.definition } }),
    ends: closingJson(view.closing),
    ...(period === null ? {} : { period }),
    ...(view.channel === null ? {} : { channel: channelToJson(view.channel) }),
    ...(view.criteria.length === 0 ? {} : { criteria: [...view.criteria] }),
    ...(failure === undefined ? {} : { lastFailure: { ...failure } }),
    ...(incident === null ? {} : { incident: { generation: incident[0], cancellable: incident[1] } }),
    ...(view.userTask === null ? {} : {
      userTask: {
        name: view.userTask.name,
        ...(view.userTask.description === null ? {} : { description: view.userTask.description }),
        inputs: bindingsToJson(view.userTask.inputs),
      },
    }),
  };
}

function failureViewJson(failure: InstanceFailure): JsonValue {
  return {
    code: failure.code,
    message: failure.message,
    occurrence: referenceJson(nameRef(failure.occurrence)),
    related: Object.fromEntries(failure.related.map(([name, held]) => [name, referenceJson(nameRef(held))])),
  };
}

function addressJson(address: WaitAddress): JsonValue {
  return {
    occurrence: referenceJson(address.occurrence),
    ...(address.message === null ? {} : {
      message: { channel: channelToJson(address.message.channel), ...(address.message.name === null ? {} : { name: address.message.name }) },
    }),
    ...(address.signal === null ? {} : { signal: signalAddressToJson(address.signal) }),
  };
}

/** `addresses` appears only when an open wait has one; the scenario contract's `waitJson` stays as it is. */
export function hostViewJson(view: View): JsonValue {
  return {
    status: instanceStatusName(view.status),
    openWaits: view.openWaits.map(waitJson),
    journal: view.journal.map(transitionJson),
    ...(view.failure === null ? {} : { failure: failureViewJson(view.failure) }),
    ...broadcastsJson(view.broadcasts),
    ...(view.addresses.length === 0 ? {} : { addresses: view.addresses.map(addressJson) }),
  };
}

function evaluationJson(evaluation: DecisionEvaluation): JsonValue {
  return {
    decision: evaluation.decision,
    inputs: evaluation.inputs.map(valueCodec.encode),
    matched: evaluation.matched.map((rule) => ({ ruleId: rule.ruleId, outputs: rule.outputs.map(valueCodec.encode) })),
    ...(evaluation.collectResult === undefined ? {} : { collectResult: valueCodec.encode(evaluation.collectResult) }),
  };
}

function decisionJson(fact: DecisionFact): JsonValue {
  return {
    occurrence: keyJson(fact.occurrence),
    evaluation: evaluationJson(fact.evaluation),
    ...(fact.required === undefined ? {} : { required: fact.required.map(evaluationJson) }),
  };
}

/**
 * Lean's `runViewJson`: `hostViewJson` with the input's `writes`, `opened` items and `decisions` beside it, each absent when
 * it made none.
 */
export function runViewJson({ view, writes, opened, decisions }: RunView): JsonValue {
  return {
    ...hostViewJson(view) as Record<string, JsonValue>,
    ...(writes.length === 0 ? {} : { writes: writes.map(writeJson) }),
    ...(opened.length === 0 ? {} : {
      opened: opened.map(([occurrence, wait]) => ({ occurrence: keyJson(occurrence), detail: detailJson(wait)[1] })),
    }),
    ...(decisions.length === 0 ? {} : { decisions: decisions.map(decisionJson) }),
  };
}

function requirementsJson(requirements: Requirements): JsonValue {
  return { ...requirements };
}

/**
 * A resolved Timer schedule: `{durationMs}`, `{instantMs}`, `{cron}`, or `{cycle: {periodMs, repetitions}}`
 * (`repetitions` null when unbounded); `periodMs` is null only for an interval the kernel does not compute (`periodMs`),
 * which `resolve` never offers.
 */
function resolvedTimerJson(timer: Resolved): JsonValue {
  switch (timer.tag) {
    case ResolvedTag.Duration:
      return { durationMs: timer.ms };
    case ResolvedTag.Date:
      return { instantMs: timer.instantMs };
    case ResolvedTag.Cycle: {
      const text = cron(timer.recurrence);
      return text !== null ? { cron: text }
        : { cycle: { periodMs: nullable(periodMs(timer.recurrence), number), repetitions: nullable(timer.recurrence.remaining, number) } };
    }
  }
  return assertNever(timer);
}

function correlatedChannelJson(group: CorrelatedChannel): JsonValue {
  return {
    channel: channelToJson(group.channel),
    catches: group.catches.map((entry) => ({
      elementId: entry.element,
      criteria: entry.criteria.map((criterion) => ({ key: criterion.key, value: encodeExpression(criterion.value) })),
    })),
  };
}

/**
 * A start's trigger as the engine API offers it: its kind, the vocabulary's `startTrigger` name, and for a Message start
 * its channel and literal name.
 */
function startTriggerJson(start: StartCapability): JsonValue {
  if (start.channel !== null) {
    return { kind: "message", channel: channelToJson(start.channel), ...(start.messageName === null ? {} : { messageName: start.messageName }) };
  }
  return { kind: start.schedule !== null ? "timer" : start.signal ? "signal" : start.condition ? "condition" : "none" };
}

export function capabilitiesJson(capabilities: Capabilities): JsonValue {
  return {
    starts: capabilities.starts.map((start) => ({
      startEventId: start.startEventId,
      trigger: startTriggerJson(start),
      ...(start.schedule === null ? {} : { schedule: resolvedTimerJson(start.schedule) }),
    })),
    correlatedChannels: capabilities.correlatedChannels.map(correlatedChannelJson),
    jobDefinitions: capabilities.jobDefinitions.map((definition) =>
      ({ elementId: definition.element, subject: definition.subject, kind: definition.kind })),
    relations: [...capabilities.relations],
  };
}

/**
 * The host-view run of `stimuli` over `program`: its result, host requirements, definition capabilities and the host view
 * of every committed input, none when admission refuses the program.
 */
function hostViewRun(program: Program, stimuli: readonly RunStimulus[], choice: Schedule = defaultSchedule): JsonValue {
  const [outcome, views] = resultAndViews(program, stimuli, choice);
  return {
    result: outcome,
    hostRequirements: requirementsJson(hostRequirements(program)),
    definitionCapabilities: capabilitiesJson(definitionCapabilities(program)),
    hostViews: views.map(runViewJson),
  };
}

/** `kernelRun --host-view <program.json> <scenario.json>`. */
export function runHostView(programJson: unknown, scenarioJson: unknown): unknown {
  return hostViewRun(programFromJson(programJson, "program"), stimuliFromJson(scenarioJson, "scenario"));
}

/**
 * `runHostView` with the closure's units picked by `choice` (`Schedule`), for K3's schedule sweep alone: no host runs a
 * schedule but the kernel's own, which a guard checks (`scripts/schedule-boundary.test.ts`).
 */
export function runHostViewScheduled(programJson: unknown, scenarioJson: unknown, choice: Schedule): unknown {
  return hostViewRun(programFromJson(programJson, "program"), stimuliFromJson(scenarioJson, "scenario"), choice);
}

// Population mode

/**
 * `kernelRun --population <digests.json> <source.json>... <population-scenario.json>`: one deployment source per
 * deployment, in deploy order, and one digest per step. A program the admission registry refuses is a refused
 * deployment.
 */
export function runPopulation(sourceJsons: readonly unknown[], scenarioJson: unknown, digests: readonly string[]): unknown {
  return populationRun(scenarioJson, sourceJsons.map((json, index) => deploymentSourceFromJson(json, `source ${index}`)), digests);
}

/** The population result of `scenarioJson` over the read deployment sources and the steps' digests. */
function populationRun(scenarioJson: unknown, sources: readonly DeploymentSource[], digests: readonly string[]): JsonValue {
  const where = "population scenario";
  const scenarioId = requiredString(scenarioJson, "id", where);
  const profile = requiredString(scenarioJson, "profile", where);
  const declared = arrayField(scenarioJson, "definitions", where).map((resource): Declared => ({
    definitionRef: requiredString(resource, "definitionRef", where),
    ref: definitionRefFromJson(field(resource, "bpmn", where), profile, where),
  }));
  const stimuli = stimuliOfPopulation(declared, sources, arrayField(scenarioJson, "steps", where), digests, where);
  const population = runInstances(hooks, admit, stimuli);
  if (!population.ok) throw new Error(`${where}: ${population.error}`);
  const rendered = populationResultJson(observationJson, scenarioId, population.value);
  if (!rendered.ok) throw new Error(`${where}: ${failureText(rendered.failure)}`);
  return rendered.value;
}

// Fixture mode

/** A fixture's programs, each decoded and admitted: the host applies these functions only to admitted programs. */
function fixturePrograms(fixture: unknown): readonly Program[] {
  return arrayField(fixture, "programs", "fixture").map((programJson) => {
    const program = programFromJson(programJson, "fixture");
    const code = admit(program);
    if (code !== null) throw new Error(`fixture-program-refused: ${code}`);
    return program;
  });
}

function onlyProgram(programs: readonly Program[]): Program {
  const [program, ...rest] = programs;
  if (program === undefined || rest.length > 0) throw new Error("fixture-program-count");
  return program;
}

/**
 * The program a fixture commits its instances under and the one it then reads them under: the same one, or, where a
 * fixture names two, the second. A step leaves no wait open whose key this kernel cannot use (`usableKeys`), so a state
 * with such a wait is made by reading an instance under a program that models another key than its own.
 */
function madeAndRead(programs: readonly Program[]): readonly [Program, Program] {
  const [made, read = made, ...rest] = programs;
  if (made === undefined || read === undefined || rest.length > 0) throw new Error("fixture-program-count");
  return [made, read];
}

/** The instance state after `stimuli`, each of which must commit; a fixture's population question is asked of a committed state only. */
function committedState(program: Program, stimuli: readonly unknown[]): State {
  let current: State | null = null;
  for (const stimulus of stimuli) {
    const [commandId, input] = stimulusOf(stimulus, "fixture");
    const outcome = step(hooks, program, current, input);
    if (!outcome.ok) throw new Error(`fixture-stimulus-not-committed: ${commandId} ${failureText(outcome.failure)}`);
    current = outcome.value;
  }
  if (current === null) throw new Error("fixture-without-instance");
  return current;
}

/**
 * Each program's summary (`deploymentSummary`) registered in order as `deploymentIds` names it, in the compact registry
 * of the summaries registered before it, as the host's deployment ingress does: its own ordinal, then the versions or the
 * refusal. When `projected`, each registers over only the part of that registry a host keeping its keys apart reads
 * (`projectedPart`).
 */
function registrations(programs: readonly Program[], deploymentIds: readonly unknown[], projected: boolean): JsonValue {
  if (programs.length !== deploymentIds.length) throw new Error("fixture-deployment-count");
  let registry: CompactRegistry = emptyCompactRegistry;
  return programs.map((program, index): JsonValue => {
    const deploymentId = deploymentIds[index];
    if (typeof deploymentId !== "number" || !Number.isSafeInteger(deploymentId) || deploymentId < 0) {
      throw new Error("fixture: deploymentIds: Nat expected");
    }
    const candidate = deploymentSummary(program);
    const read = projected ? projectedPart(registry, [candidate.key, ...candidate.keys], candidate.messageStartNames) : registry;
    const registered = registerSummary(read, deploymentId, candidate);
    if (!registered.ok) return { ordinal: candidate.deploymentId, refused: registered.error };
    const { versions } = registered.value;
    registry = compactRegistryWith(registry, { ...candidate, deploymentId: registered.value.deploymentId, versions });
    return { ordinal: candidate.deploymentId, deploymentId: registered.value.deploymentId, versions: versions.map(([key, version]) => [key, version]) };
  });
}

function natField(json: unknown, key: string): number {
  const value = field(json, key, "fixture");
  if (typeof value !== "number" || !Number.isSafeInteger(value) || value < 0) throw new Error(`fixture: ${key}: Nat expected`);
  return value;
}

function stringsField(json: unknown, key: string): string[] {
  return arrayField(json, key, "fixture").map((value) => {
    if (typeof value !== "string") throw new Error(`fixture: ${key}: String expected`);
    return value;
  });
}

/** Each program's `timerOccurrences` for every start Event `startEvents` names, its summary deployed at `deployedAtMs`. */
function occurrenceAnswers(programs: readonly Program[], input: unknown): JsonValue {
  const deployedAtMs = natField(input, "deployedAtMs");
  const fromMs = natField(input, "fromMs");
  const limit = natField(input, "limit");
  const startEvents = stringsField(input, "startEvents");
  return programs.map((program) => {
    const summary = { ...deploymentSummary(program), deployedAtMs };
    return startEvents.map((startEvent) => {
      const due = timerOccurrences(summary, startEvent, fromMs, limit);
      return due === null ? null : [...due];
    });
  });
}

/** One refusal as a fixture answers it: its code, element, related elements and refused property. */
function refusalJson(refusal: AdmissionRefusal): JsonValue {
  return {
    code: refusal.code, element: refusal.element, related: [...refusal.related],
    property: refusal.property === null ? null : { namespace: refusal.property.namespace, localName: refusal.property.localName },
  };
}

/**
 * The located refusal (`admitLocated`) of a fixture's one program, decoded but not admitted, since the refusal is the
 * answer: `null` when admitted, else the refusal (`refusalJson`).
 */
function admitLocatedAnswer(fixture: unknown): JsonValue {
  const refusal = admitLocated(onlyProgram(arrayField(fixture, "programs", "fixture").map((json) => programFromJson(json, "fixture"))));
  return refusal === null ? null : refusalJson(refusal);
}

/**
 * Every refusal of a fixture's one program (`admitAll`), and the skipped checks as their positions in `checkSequence`, so
 * the answer names no check by a second spelling.
 */
function admitAllAnswer(fixture: unknown): JsonValue {
  const report = admitAll(onlyProgram(arrayField(fixture, "programs", "fixture").map((json) => programFromJson(json, "fixture"))));
  return { refusals: report.refusals.map(refusalJson), skipped: report.skipped.map((check) => checkSequence.indexOf(check)) };
}

/** What a closure walk over a fixture's program costs (`closureCost`). */
function closureVisitsAnswer(program: Program): JsonValue {
  const [visits, tasks, checked] = closureCost(program);
  return { visits, tasks, checked };
}

/** The host-facing functions a fixture's `entry` names, each over the fixture and its `input`. */
const fixtureEntries: Readonly<Record<string, (fixture: unknown, input: unknown) => JsonValue>> = {
  admitLocated: (fixture) => admitLocatedAnswer(fixture),
  admitAll: (fixture) => admitAllAnswer(fixture),
  closureVisits: (fixture) => closureVisitsAnswer(onlyProgram(fixturePrograms(fixture))),
  rootStarts: (fixture) => rootStarts(onlyProgram(fixturePrograms(fixture))).map(([publicId, own]) => [publicId, own]),
  refusesSignalVariables: (fixture) => refusesSignalVariables(onlyProgram(fixturePrograms(fixture))),
  publishedReferences: (fixture) => [...publishedReferences(onlyProgram(fixturePrograms(fixture)))],
  publishedNames: (fixture) => [...publishedNames(onlyProgram(fixturePrograms(fixture)))],
  registerSummary: (fixture, input) => registrations(fixturePrograms(fixture), arrayField(input, "deploymentIds", "fixture"),
    nullableAt(input, "projected", boolFlag) ?? false),
  definitionCapabilities: (fixture) => capabilitiesJson(definitionCapabilities(onlyProgram(fixturePrograms(fixture)))),
  taskValues: (fixture, input) => {
    const program = onlyProgram(fixturePrograms(fixture));
    const task = occurrenceFromJson(field(input, "task", "fixture"));
    if (!task.ok) throw new Error(`fixture: ${task.refusal}`);
    return taskValuesJson(program, committedState(program, arrayField(input, "stimuli", "fixture")), task.value, stringsField(input, "names"));
  },
  timerOccurrences: (fixture, input) => occurrenceAnswers(fixturePrograms(fixture), input),
  timerStartCheck: (fixture, input) => timerChecks(fixturePrograms(fixture), input),
  signalReceivers: (fixture, input) => {
    const program = onlyProgram(fixturePrograms(fixture));
    return signalReceiversAnswer(program, committedState(program, arrayField(input, "stimuli", "fixture")), input);
  },
  reachOccurrence: (fixture, input) => {
    const program = onlyProgram(fixturePrograms(fixture));
    return reachAnswers(hooks, program, committedState(program, arrayField(input, "stimuli", "fixture")), input);
  },
  transientWrites: (fixture, input) => {
    const program = onlyProgram(fixturePrograms(fixture));
    const [, stimulus] = stimulusOf(field(input, "stimulus", "fixture"), "fixture");
    return transientWritesAnswer(step(transientHooks(hooks, input), program, committedState(program, arrayField(input, "stimuli", "fixture")), stimulus));
  },
  messageReceivers: (fixture, input) => {
    const [made, read] = madeAndRead(fixturePrograms(fixture));
    return messageReceiversAnswer(hooks, read, committedState(made, arrayField(input, "stimuli", "fixture")), input);
  },
  step: (fixture, input) => {
    const [made, read] = madeAndRead(fixturePrograms(fixture));
    const [, stimulus] = stimulusOf(field(input, "stimulus", "fixture"), "fixture");
    return transientWritesAnswer(step(hooks, read, committedState(made, arrayField(input, "stimuli", "fixture")), stimulus));
  },
  publish: (fixture, input) => {
    const [made, read] = madeAndRead(fixturePrograms(fixture));
    const states = arrayField(input, "instances", "fixture").map((stimuli) => {
      if (!Array.isArray(stimuli)) throw new Error("fixture: Array expected");
      return committedState(made, stimuli);
    });
    return publishAnswer(hooks, read, states, input);
  },
  signalStartReceivers: (fixture, input) => {
    const address = decodeSignalAddress(field(input, "address", "fixture"));
    if (!address.ok) throw new Error(`fixture: ${address.refusal}`);
    const variables = decodeBindings(input, "variables");
    if (!variables.ok) throw new Error(`fixture: ${variables.refusal}`);
    return signalStartReceivers(hooks, natField(input, "deploymentId"), onlyProgram(fixturePrograms(fixture)), address.value, variables.value)
      .map(receiverJson);
  },
  messageStartCandidates: (fixture, input) => startCandidatesAnswer(onlyProgram(fixturePrograms(fixture)), input),
  conditionalStartVerdict: (fixture, input) => conditionalVerdictAnswer(hooks, onlyProgram(fixturePrograms(fixture)), input),
  linearizeReceivers: (_fixture, input) => linearizedAnswer(input),
  fanOut: (_fixture, input) => fanOutScript(input),
  instanceId: (_fixture, input) => instanceIdAnswer(input),
  nameDigest: (_fixture, input) => nameDigestAnswer(input),
  listenerKeys: () => listenerKeysAnswer(),
  signalAddress: (_fixture, input) => {
    const address = decodeSignalAddress(field(input, "address", "fixture"));
    if (!address.ok) throw new Error(`fixture: ${address.refusal}`);
    return signalAddressJson(address.value);
  },
  conditionChoices: (_fixture, input) => {
    const decoded = firingStimulusFromJson(field(input, "stimulus", "fixture"));
    if (!decoded.ok) throw new Error(`fixture: ${decoded.refusal}`);
    return conditionChoicesToJson(decoded.value[1].payload.conditionChoices);
  },
};

/** `kernelRun --fixture <fixture.json>`, for one fixture. */
export function runFixture(fixtureJson: unknown): unknown {
  const input = field(fixtureJson, "input", "fixture");
  const entry = requiredString(fixtureJson, "entry", "fixture");
  const answer = Object.hasOwn(fixtureEntries, entry) ? fixtureEntries[entry] : undefined;
  if (answer === undefined) throw new Error(`fixture-entry-unknown: ${entry}`);
  return answer(fixtureJson, input);
}

// Batch mode

/**
 * The run of `stimuli` over `program` without the admission gate, with the admission refusal beside it. It exists only
 * to pair the TypeScript kernel's unit cases that step a program admission refuses (a profile option admission does not
 * admit yet); no product path runs a refused program. It steps through the one `runStep`.
 */
function ungatedRun(program: Program, stimuli: readonly RunStimulus[]): JsonValue {
  const [trace, outcome, views] = execute(program, stimuli, defaultSchedule);
  return { admission: admit(program), outcome, trace, hostViews: views.map(runViewJson) };
}

/**
 * The registry's evaluator, the one `step` uses, applied to an IL expression over wire bindings and the optional script
 * `answers` a stimulus carries.
 */
function evaluationAnswer(batchCase: unknown): JsonValue {
  const expression = decodeExpression(field(batchCase, "expression", "batch"));
  if (!expression.ok) throw new Error(`batch: ${expression.refusal}`);
  const variables = bindingsFromJson(field(batchCase, "variables", "batch"));
  if (!variables.ok) throw new Error(`batch: ${variables.refusal}`);
  const nowMs = natField(batchCase, "nowMs");
  const answers = decodeAnswers(batchCase);
  if (!answers.ok) throw new Error(answers.refusal);
  const evaluation = hooks.evaluate(null, { variables: variables.value, nowMs, bounds: defaultBounds, answers: answers.value }, expression.value);
  switch (evaluation.tag) {
    case EvaluationTag.Value:
      return { value: valueCodec.encode(evaluation.result) };
    case EvaluationTag.Failure:
      return { failure: evaluation.code };
    case EvaluationTag.Unsupported:
      return { unsupported: evaluation.code };
    case EvaluationTag.Request:
      return { request: hostRequestToJson(evaluation.request) };
  }
  return assertNever(evaluation);
}

/** The strict codecs' answer for a program text: its refusal, or `null` and the program's canonical encoding. */
function decodeAnswer(text: string): JsonValue {
  const parsed = parseStrict(text);
  const decoded = parsed.ok ? decodeProgram(parsed.value) : parsed;
  return decoded.ok ? { refusal: null, encoded: encodeProgram(decoded.value) } : { refusal: decoded.refusal, encoded: null };
}

/**
 * What the IL's accounts say each element of a program reads: as it runs through (`footprint`) and through the
 * subscriptions it holds (`heldReads`).
 */
function readsAnswer(program: Program): JsonValue {
  const named = (reads: NameSet): JsonValue => ({ names: reads.names, all: reads.all });
  return program.elements.map((element) =>
    ({ run: named(footprint(program, element).reads), held: named(heldReads(element)) }));
}

/**
 * One rule of `il/double.ts` over operands written as text: a double as the unsigned decimal number of its bits, a
 * `BigDecimal` as its coefficient and its scale. The answer is text too, a `BigDecimal` a pair of them, `null` where Java
 * throws `NumberFormatException`.
 */
function doubleAnswer(batchCase: unknown): JsonValue {
  const operation = requiredString(batchCase, "operation", "batch");
  const operands = field(batchCase, "operands", "batch");
  if (!Array.isArray(operands) || !operands.every((operand) => typeof operand === "string")) throw new Error("double-operands: no texts");
  const [first = "", second = ""] = operands;
  const number = (text: string): bigint => {
    const value = signedDigits(text);
    if (value === null) throw new Error(`decimal-operand: ${text}`);
    return value;
  };
  const bits = (text: string): bigint => {
    const value = /^[0-9]+$/u.test(text) ? BigInt(text) : null;
    if (value === null || BigInt.asUintN(64, value) !== value) throw new Error(`double-operand: ${text}`);
    return value;
  };
  const answers: Readonly<Record<string, readonly [operands: number, answer: () => string | readonly string[] | null]>> = {
    add: [2, () => addDoubles(bits(first), bits(second)).toString()],
    subtract: [2, () => subtractDoubles(bits(first), bits(second)).toString()],
    multiply: [2, () => multiplyDoubles(bits(first), bits(second)).toString()],
    divide: [2, () => divideDoubles(bits(first), bits(second)).toString()],
    remainder: [2, () => remainderDoubles(bits(first), bits(second)).toString()],
    negate: [1, () => negateDouble(bits(first)).toString()],
    order: [2, () => {
      const order = orderDoubles(bits(first), bits(second));
      return order === null ? "unordered" : order < 0 ? "less" : order > 0 ? "greater" : "equal";
    }],
    read: [1, () => doubleOfText(first)?.toString() ?? null],
    write: [1, () => textOfDouble(bits(first))],
    ofDecimal: [2, () => doubleOfDecimal(number(first), number(second)).toString()],
    toDecimal: [1, () => decimalOfDouble(bits(first))?.map(String) ?? null],
    whole: [2, () => wholeOfDouble(bits(first), number(second)).toString()],
  };
  const rule = Object.hasOwn(answers, operation) ? answers[operation] : undefined;
  if (rule === undefined || rule[0] !== operands.length) throw new Error(`double-operation-unknown: ${operation}`);
  return rule[1]();
}

/** The batch entries, each a mode of this runner over one case's inline documents. */
const batchEntries: Readonly<Record<string, (batchCase: unknown) => JsonValue>> = {
  hostView: (batchCase) => hostViewRun(programFromJson(field(batchCase, "program", "batch"), "batch"),
    stimuliFromJson(field(batchCase, "scenario", "batch"), "batch")),
  ungated: (batchCase) => ungatedRun(programFromJson(field(batchCase, "program", "batch"), "batch"),
    stimuliFromJson(field(batchCase, "scenario", "batch"), "batch")),
  population: (batchCase) => populationRun(field(batchCase, "scenario", "batch"),
    arrayField(batchCase, "sources", "batch").map((json, index) => deploymentSourceFromJson(json, `source ${index}`)),
    arrayField(batchCase, "digests", "batch").map((digest) => {
      if (typeof digest !== "string") throw new Error("batch: digests: String expected");
      return digest;
    })),
  decode: (batchCase) => decodeAnswer(requiredString(batchCase, "text", "batch")),
  stimulus: (batchCase) => {
    const decoded = firingStimulusFromJson(field(batchCase, "stimulus", "batch"));
    return { refusal: decoded.ok ? null : decoded.refusal };
  },
  evaluate: evaluationAnswer,
  double: doubleAnswer,
  reads: (batchCase) => readsAnswer(programFromJson(field(batchCase, "program", "batch"), "batch")),
  fixture: (batchCase) => runFixture(field(batchCase, "fixture", "batch")) as JsonValue,
};

/** One batch case's answer (`kernelRun --batch`), by its `entry`; a harness error throws. */
export function runBatchCase(batchCase: unknown): unknown {
  const entry = requiredString(batchCase, "entry", "batch");
  const answer = Object.hasOwn(batchEntries, entry) ? batchEntries[entry] : undefined;
  if (answer === undefined) throw new Error(`batch-entry-unknown: ${entry}`);
  return answer(batchCase);
}
