/**
 * Exact-definition direct start: preparation recompiles the stored bytes and binds the start into an intent
 * once the population holds the version's registration; a stored start is made ready, which sends nothing, and then sent
 * at most once; recovery compares the intent the host retained.
 */
import {
  requireWireString,
  snapshotValue,
  snapshotOverlay,
  snapshotProfile,
  snapshotResources,
  type EngineBinding,
  type EngineDefinitionIdentity,
  type EngineFailure,
  type EngineIntent,
  type EngineLimits,
  type EngineProfile,
  type EngineSourceIdentity,
  type EngineResourceSelection,
  type EngineSourceOverlaySelection,
  type JsonValue,
} from "./common.js";
import { atVersion, storedCompilationFailure, type CompiledDefinition } from "./definition.js";
import { compileStoredProgram, deploymentScope, engineDeploymentScope, registeredDeployment, runnableProgram, type EngineDeploymentScope } from "./definition-deployment.js";
import { engineProcessWorkflowId, type EngineHost } from "./host.js";
import { engineProcessLocatorForCanonicalProcess, type EngineProcessLocator } from "./process-locator.js";
import {
  EngineStartDescriptionStatus,
  EngineStartReadinessStatus,
  StartDispatchKind,
  foundStart,
  describeStart,
  prepareStart,
  sameIntent,
  sendableStart,
  unreadyStart,
  type EngineStartReadiness,
  type FoundStart,
  type PreparedStart,
  type StartDispatch,
  takenVerdict,
  type EngineStartVerdict,
  type StartRefusal,
} from "./start-dispatch.js";
import { asStored, startedBy } from "./starter.js";

/** The intent protocol of a direct start. */
export const engineDirectStartProtocol = "bpmn-kernel-direct-start";

export enum EngineDefinitionStartStatus {
  Admitted = "admitted",
  Started = "started",
  Rejected = "rejected",
  IntegrityFailure = "integrityFailure",
}

export enum EngineDefinitionStartIntegrityCode {
  CompilationRejected = "definitionCompilationRejected",
  IdentityDrift = "definitionIdentityDrift",
  ConstructorDrift = "directStartConstructorDrift",
}

/** Why the Event a direct start names cannot begin it. */
export enum EngineDefinitionStartSelectionCode {
  UnknownStartEvent = "directStartEventUnknown",
  NoTimerStart = "directStartEventNotTimer",
  /** No Event is named and the version has no None start. It is the kernel's own code for such a start. */
  NoStartEvent = "no-start-event",
}

export type EngineDefinitionStartPreparationRequest = Readonly<{
  bytes: Uint8Array;
  sourceId: string;
  expectedSha256: string;
  profile: EngineProfile;
  sourceOverlay?: EngineSourceOverlaySelection | null;
  /** The DMN files the version was deployed with. */
  resources?: readonly EngineResourceSelection[];
  expectedProcessId: string;
  /** The deployed version the platform stored the definition under. */
  version: number;
  processInstanceId: string;
  /**
   * The root Timer start to begin at by hand (CIB-EXT-0080): the caller vouches for the start, no due date is read, and
   * the schedule's own occurrences stay due, so the work can run once by hand and once by the timer. Without it, or with
   * `null`, the start begins at the version's None start and is refused as `no-start-event` where there is none, since
   * the engine never chooses a triggered start for its caller.
   */
  startEventId?: string | null;
  /** The business key of the instance, as CIB's start takes one. Several instances may have the same; absent or `null` gives none. */
  businessKey?: string | null;
  /**
   * Who asks for the start. A model that names a variable for it with `camunda:initiator` begins with the name in it, which then belongs to the
   * intent; every other model ignores it. Without it, or with `null`, that variable is empty unless the start gives it a value (`startedBy`).
   */
  starter?: string | null;
  initialVariables: readonly EngineBinding[];
  limits: EngineLimits;
}>;

export type EngineDefinitionStartRequest = EngineDefinitionStartPreparationRequest & Readonly<{ host: EngineHost }>;

export type EnginePreparedDefinitionStartRequest = EngineDefinitionStartRequest & Readonly<{
  expectedIntent: EngineIntent;
  /** The registered deployment of the definition version, as its preparation or `engineDeploymentScope` answered it. */
  deployment: EngineDeploymentScope;
}>;

/** A stored start to make ready; without a `deployment` its version's is read from the population. */
export type EngineDefinitionStartReadinessRequest = Omit<EnginePreparedDefinitionStartRequest, "deployment"> & Readonly<{
  deployment: EngineDeploymentScope | null;
}>;

type Outcome<S extends EngineDefinitionStartStatus> = Readonly<{
  status: S;
  source: EngineSourceIdentity;
  definition: EngineDefinitionIdentity;
}>;

export type EnginePreparedDefinitionStart = Outcome<EngineDefinitionStartStatus.Admitted> & Readonly<{
  processInstanceId: string;
  locator: EngineProcessLocator;
  intent: EngineIntent;
  deployment: EngineDeploymentScope;
}>;

export type EngineStartedDefinition = Outcome<EngineDefinitionStartStatus.Started> & Readonly<{ processInstanceId: string }> & FoundStart;

export type EngineDefinitionStartRefusal =
  Outcome<EngineDefinitionStartStatus.Rejected | EngineDefinitionStartStatus.IntegrityFailure> & Readonly<{
    failure: EngineFailure;
    /** Only of a start that the engine took and refused (`EngineStartVerdict`); `null` where its chain does not tell the verdict. */
    verdict?: EngineStartVerdict | null;
  }>;

export type EngineDefinitionStartPreparationResult = EnginePreparedDefinitionStart | EngineDefinitionStartRefusal;
export type EngineDefinitionStartResult = EngineStartedDefinition | EngineDefinitionStartRefusal;

export type EngineDefinitionStartDescriptionRequest = Readonly<{
  host: EngineHost;
  processInstanceId: string;
  /** `null` asks only whether the address is free (`describeStart`). */
  expectedIntent: EngineIntent | null;
}>;

/**
 * Recompiles and binds one direct start, and starts nothing. A version no registration holds, or one that now compiles to
 * another program than the registered one, is refused here rather than at its dispatch, because a caller stores the
 * prepared start and may dispatch it once only: refused then, it could never succeed after the version registers.
 */
export async function prepareBpmnDefinitionVersionStart(
  request: EngineDefinitionStartPreparationRequest & Readonly<{ host: EngineHost }>,
): Promise<EngineDefinitionStartPreparationResult> {
  const { host } = request;
  const prepared = await prepare(snapshot(request), host);
  if ("failure" in prepared) return prepared;
  const { source, definition } = prepared.compiled.compilation;
  const deployment = await registeredDeployment(host, prepared.compiled);
  if ("code" in deployment) return { status: EngineDefinitionStartStatus.Rejected, source, definition, failure: deployment };
  return {
    status: EngineDefinitionStartStatus.Admitted,
    source,
    definition,
    processInstanceId: prepared.processInstanceId,
    locator: engineProcessLocatorForCanonicalProcess(host.population.population, prepared.processInstanceId),
    intent: prepared.intent,
    deployment: deploymentScope(host, deployment),
  };
}

/** Makes the prepared start ready and sends it, at most once. */
export async function startPreparedBpmnDefinitionVersion(
  request: EnginePreparedDefinitionStartRequest,
): Promise<EngineDefinitionStartResult> {
  const start = await sendable(request);
  return "failure" in start ? start : await start.send();
}

/** Repeats preparation for a stored start and answers whether it can be sent now (`EngineStartReadiness`). */
export async function readyBpmnDefinitionVersionStart(
  request: EngineDefinitionStartReadinessRequest,
): Promise<EngineStartReadiness<EngineDefinitionStartResult>> {
  const start = await sendable(request);
  return "failure" in start ? unreadyStart(start.status, start.failure) : { status: EngineStartReadinessStatus.Ready, send: start.send };
}

async function sendable(request: EngineDefinitionStartReadinessRequest):
  Promise<EngineDefinitionStartRefusal | Readonly<{ send: () => Promise<EngineDefinitionStartResult> }>> {
  const expected = { protocol: request.expectedIntent.protocol, intentSha256: request.expectedIntent.intentSha256 };
  const { host, deployment: given } = request;
  const prepared = await prepare(snapshot(request), host, expected);
  if ("failure" in prepared) return prepared;
  const { source, definition } = prepared.compiled.compilation;
  const deployment = given ?? await engineDeploymentScope(host, definition);
  if ("code" in deployment) return { status: EngineDefinitionStartStatus.Rejected, source, definition, failure: deployment };
  if (!sameIntent(prepared.intent, expected)) {
    return {
      status: EngineDefinitionStartStatus.IntegrityFailure,
      source,
      definition,
      failure: {
        code: EngineDefinitionStartIntegrityCode.ConstructorDrift,
        evidence: "The recomputed start differs from the prepared intent.",
      },
    };
  }
  const start = await sendableStart(host, prepared, deployment);
  return "failure" in start ? refusedDispatch(prepared, start) : { send: async () => dispatchResult(prepared, await start.send()) };
}

function dispatchResult(prepared: PreparedStart, dispatched: StartDispatch): EngineDefinitionStartResult {
  const { source, definition } = prepared.compiled.compilation;
  return dispatched.kind === StartDispatchKind.Started
    ? { status: EngineDefinitionStartStatus.Started, source, definition, processInstanceId: prepared.processInstanceId, ...foundStart(dispatched) }
    : refusedDispatch(prepared, dispatched);
}

function refusedDispatch(prepared: PreparedStart, refusal: StartRefusal): EngineDefinitionStartRefusal {
  const { source, definition } = prepared.compiled.compilation;
  switch (refusal.kind) {
    case StartDispatchKind.Rejected:
      return { status: EngineDefinitionStartStatus.Rejected, source, definition, failure: refusal.failure, ...takenVerdict(refusal) };
    case StartDispatchKind.IntegrityFailure:
      return { status: EngineDefinitionStartStatus.IntegrityFailure, source, definition, failure: refusal.failure };
  }
}

/** Preparation followed by its own prepared start. */
export async function startBpmnDefinitionVersion(request: EngineDefinitionStartRequest): Promise<EngineDefinitionStartResult> {
  const start = { ...snapshot(request), host: request.host };
  const prepared = await prepareBpmnDefinitionVersionStart(start);
  if (prepared.status !== EngineDefinitionStartStatus.Admitted) return prepared;
  return startPreparedBpmnDefinitionVersion({ ...start, expectedIntent: prepared.intent, deployment: prepared.deployment });
}

/** Compares the intent the host retained for the instance with the expected one. */
export function describeBpmnDefinitionVersionStart(
  request: EngineDefinitionStartDescriptionRequest,
): Promise<EngineStartDescriptionStatus> {
  return describeStart(request.host, engineProcessWorkflowId(request.host.population.population, request.processInstanceId), request.expectedIntent === null ? null : {
    protocol: request.expectedIntent.protocol,
    intentSha256: request.expectedIntent.intentSha256,
  });
}

type Snapshot = Omit<EngineDefinitionStartPreparationRequest, "sourceOverlay" | "resources" | "startEventId" | "businessKey" | "starter"> & Readonly<{
  sourceOverlay: EngineSourceOverlaySelection | null;
  resources: readonly EngineResourceSelection[];
  startEventId: string | null;
  businessKey: string | null;
  starter: string | null;
}>;

function snapshot(request: EngineDefinitionStartPreparationRequest): Snapshot {
  if (!(request.bytes instanceof Uint8Array)) throw new TypeError("bytes must be a Uint8Array");
  return {
    bytes: Uint8Array.from(request.bytes),
    sourceId: requireWireString(request.sourceId, "sourceId"),
    expectedSha256: requireWireString(request.expectedSha256, "expectedSha256"),
    profile: snapshotProfile(request.profile),
    sourceOverlay: snapshotOverlay(request.sourceOverlay),
    resources: snapshotResources(request.resources),
    expectedProcessId: requireWireString(request.expectedProcessId, "expectedProcessId"),
    version: request.version,
    processInstanceId: requireWireString(request.processInstanceId, "processInstanceId"),
    startEventId: request.startEventId == null ? null : requireWireString(request.startEventId, "startEventId"),
    businessKey: request.businessKey == null ? null : requireWireString(request.businessKey, "businessKey"),
    starter: request.starter == null ? null : requireWireString(request.starter, "starter"),
    initialVariables: request.initialVariables.map((binding) => ({
      name: requireWireString(binding.name, "initialVariables.name"),
      value: snapshotValue(binding.value, "initialVariables.value"),
    })),
    limits: { maxBytes: request.limits.maxBytes },
  };
}

function expectedIdentity(snapshot: Snapshot): EngineDefinitionIdentity {
  return {
    ref: { definitionKey: snapshot.expectedProcessId, version: snapshot.version, sha256: snapshot.expectedSha256 },
    profile: snapshot.profile.id,
    sourceOverlay: snapshot.sourceOverlay === null ? null : { id: snapshot.sourceOverlay.id, sha256: snapshot.sourceOverlay.sha256 },
  };
}

/** `expected` is the intent of a stored start, which decides whether the name of its starter belongs to it (`asStored`). */
async function prepare(snapshot: Snapshot, host: EngineHost, expected: EngineIntent | null = null): Promise<PreparedStart | EngineDefinitionStartRefusal> {
  const read = await compileStoredProgram({ ...snapshot, host });
  const definition = expectedIdentity(snapshot);
  if (!("program" in read)) {
    return {
      status: EngineDefinitionStartStatus.IntegrityFailure, source: read.source, definition,
      failure: storedCompilationFailure(read, EngineDefinitionStartIntegrityCode.CompilationRejected),
    };
  }
  const compiled = atVersion(read, snapshot.version);
  if (!identityMatches(compiled, snapshot)) {
    return integrityFailure(compiled.compilation.source, definition, EngineDefinitionStartIntegrityCode.IdentityDrift,
      "Compiled source and definition identity did not match the stored definition version.");
  }
  const { startEventId } = snapshot;
  const unselected = selectionRefusal(compiled, startEventId);
  if (unselected !== null) {
    return { status: EngineDefinitionStartStatus.Rejected, source: compiled.compilation.source, definition, failure: unselected };
  }
  const runnable = await runnableProgram(host, compiled);
  if ("code" in runnable) {
    return { status: EngineDefinitionStartStatus.Rejected, source: compiled.compilation.source, definition, failure: runnable };
  }
  // Of an unnamed start the kernel takes the only None start, and refuses it where there are several.
  const begunAt = startEventId ?? compiled.compilation.capabilities.starts.find(({ trigger }) => trigger.kind === "none")!.startEventId;
  const rejected = (failure: EngineFailure): EngineDefinitionStartRefusal =>
    ({ status: EngineDefinitionStartStatus.Rejected, source: compiled.compilation.source, definition, failure });
  return asStored((starter) => {
    const values = startedBy(runnable, begunAt, snapshot.initialVariables, starter);
    if ("code" in values) return rejected(values);
    const stimulus: JsonValue = {
      kind: "start",
      commandId: `start:${snapshot.processInstanceId}`,
      instanceId: snapshot.processInstanceId,
      ...(startEventId === null ? {} : { startEvent: startEventId }),
      ...(snapshot.businessKey === null ? {} : { businessKey: snapshot.businessKey }),
      variables: values.variables as unknown as JsonValue,
    };
    const prepared = prepareStart(host, engineDirectStartProtocol, compiled, runnable,
      engineProcessWorkflowId(host.population.population, snapshot.processInstanceId), snapshot.processInstanceId, stimulus, values.namesStarter);
    return "code" in prepared ? rejected(prepared) : prepared;
  }, snapshot.starter, expected);
}

/**
 * Why a direct start cannot begin at `startEventId`, or without a name at a None start; `null` when it can. The kernel
 * would begin at a root start of any kind that an input names without its trigger; a Message, a Signal and a condition
 * have operations of their own here, and a None start needs no name, so each start has one form. The kernel refuses an
 * unnamed start without a None start too, but only in the Workflow, which then holds the instance's address against the
 * corrected start.
 */
function selectionRefusal(compiled: CompiledDefinition, startEventId: string | null): EngineFailure | null {
  if (startEventId === null) {
    return compiled.compilation.capabilities.starts.some((start) => start.trigger.kind === "none") ? null : {
      code: EngineDefinitionStartSelectionCode.NoStartEvent,
      evidence: "The definition has no None start, and the start names no Timer start to begin at.",
    };
  }
  const named = compiled.compilation.capabilities.starts.find((start) => start.startEventId === startEventId);
  if (named === undefined) {
    return { code: EngineDefinitionStartSelectionCode.UnknownStartEvent, evidence: "The definition publishes no start Event of the name given." };
  }
  return named.trigger.kind === "timer" ? null : {
    code: EngineDefinitionStartSelectionCode.NoTimerStart,
    evidence: `The start Event named is of the kind ${named.trigger.kind}; a direct start names a Timer start or none.`,
  };
}

function identityMatches(compiled: CompiledDefinition, snapshot: Snapshot): boolean {
  const { source, definition } = compiled.compilation;
  return source.id === snapshot.sourceId && source.sha256 === snapshot.expectedSha256 &&
    definition.ref.definitionKey === snapshot.expectedProcessId && definition.profile === snapshot.profile.id;
}

function integrityFailure(
  source: EngineSourceIdentity,
  definition: EngineDefinitionIdentity,
  code: EngineDefinitionStartIntegrityCode,
  evidence: string,
): EngineDefinitionStartRefusal {
  return { status: EngineDefinitionStartStatus.IntegrityFailure, source, definition, failure: { code, evidence } };
}
