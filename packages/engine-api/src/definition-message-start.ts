/**
 * Exact-definition Message Start: the caller selects one published Message start capability and owns the instance,
 * command and Workflow identities (Product 2 derives them from its publication identity, so a repeated publication
 * reuses them); preparation binds the start into an intent; a stored start is made ready, which sends nothing, and then
 * sent at most once; recovery compares the retained intent.
 */
import {
  requireWireString,
  sameJson,
  snapshotOverlay,
  snapshotProfile,
  snapshotResources,
  type EngineFailure,
  type EngineIntent,
  type EngineLimits,
  type EngineProfile,
  type EngineResourceSelection,
  type EngineSourceOverlaySelection,
  type JsonValue,
} from "./common.js";
import { commandIdentifierRefusal } from "./command-identifier.js";
import type { EngineMessageChannel, EngineStartCapability } from "./definition-capabilities.js";
import { compileStoredProgram, engineDeploymentScope, runnableProgram, type EngineDeploymentScope } from "./definition-deployment.js";
import { atVersion, storedCompilationFailure, type CompiledDefinition } from "./definition.js";
import { engineProcessWorkflowId, type EngineHost } from "./host.js";
import {
  EngineStartReadinessStatus,
  StartDispatchKind,
  foundStart,
  describeStart,
  prepareStart,
  sameIntent,
  sendableStart,
  unreadyStart,
  EngineStartDescriptionStatus,
  type EngineStartReadiness,
  type FoundStart,
  type PreparedStart,
  takenVerdict,
  type EngineStartVerdict,
  type StartRefusal,
} from "./start-dispatch.js";
import { asStored, startedBy } from "./starter.js";

export const engineMessageStartProtocol = "bpmn-kernel-message-start";

export enum EngineDefinitionMessageStartStatus {
  Admitted = "admitted",
  Started = "started",
  Rejected = "rejected",
  IntegrityFailure = "integrityFailure",
}

export enum EngineDefinitionMessageStartFailureCode {
  CompilationRejected = "definitionCompilationRejected",
  IdentityDrift = "definitionIdentityDrift",
  CapabilityDrift = "definitionStartCapabilityDrift",
  CapabilityNotSelected = "messageStartCapabilityNotSelected",
  ConstructorDrift = "messageStartConstructorDrift",
}

export type EngineMessageStartSelection = Readonly<{ startEventId: string; channel: EngineMessageChannel }>;

export type EngineDefinitionMessageStartPreparationRequest = Readonly<{
  host: EngineHost;
  bytes: Uint8Array;
  sourceOverlay?: EngineSourceOverlaySelection | null;
  /** The DMN files the version was deployed with. */
  resources?: readonly EngineResourceSelection[];
  sourceId: string;
  expectedSha256: string;
  expectedByteLength: number;
  profile: EngineProfile;
  expectedProcessId: string;
  /** The deployed version the platform stored the definition under. */
  version: number;
  expectedStarts: readonly EngineStartCapability[];
  messageStart: EngineMessageStartSelection;
  /** What the caller's business calls the instance. It belongs to the intent, so a repeat with another one is another start. */
  businessKey?: string | null;
  /** Who sends the Message (`EngineDefinitionStartPreparationRequest`). */
  starter?: string | null;
  processInstanceId: string;
  commandId: string;
  workflowId: string;
  limits: EngineLimits;
}>;

export type EngineDefinitionMessageStartRequest = EngineDefinitionMessageStartPreparationRequest & Readonly<{
  expectedIntent: EngineIntent;
  /** The registered deployment of the definition version, as `engineDeploymentScope` answered it. */
  deployment: EngineDeploymentScope;
}>;

/**
 * A stored Message start to make ready. It names no `expectedStarts`: the intent binds the program, and with it the starts
 * the version published when the start was prepared.
 */
export type EngineDefinitionMessageStartReadinessRequest =
  Omit<EngineDefinitionMessageStartPreparationRequest, "expectedStarts"> & Readonly<{ expectedIntent: EngineIntent }>;

type Refusal = Readonly<{
  status: EngineDefinitionMessageStartStatus.Rejected | EngineDefinitionMessageStartStatus.IntegrityFailure;
  failure: EngineFailure;
  /** As of a direct start (`EngineDefinitionStartRefusal`). */
  verdict?: EngineStartVerdict | null;
}>;

export type EngineDefinitionMessageStartPreparationResult =
  | Readonly<{ status: EngineDefinitionMessageStartStatus.Admitted; intent: EngineIntent }>
  | Refusal;

export type EngineDefinitionMessageStartResult =
  | (Readonly<{ status: EngineDefinitionMessageStartStatus.Started }> & FoundStart)
  | Refusal;

export type EngineDefinitionMessageStartDescriptionRequest = Readonly<{
  host: EngineHost;
  workflowId: string;
  /** `null` asks only whether the address is free (`describeStart`). */
  expectedIntent: EngineIntent | null;
}>;

/** The canonical Workflow ID of a Message-started instance, the same address as a direct start's. */
export function engineDefinitionMessageStartWorkflowId(population: string, processInstanceId: string): string {
  return engineProcessWorkflowId(population, processInstanceId);
}

export async function prepareBpmnDefinitionMessageStart(
  request: EngineDefinitionMessageStartPreparationRequest,
): Promise<EngineDefinitionMessageStartPreparationResult> {
  const prepared = await prepare(snapshot(request), request.host);
  return "failure" in prepared ? prepared : { status: EngineDefinitionMessageStartStatus.Admitted, intent: prepared.intent };
}

/** Makes the prepared start ready and sends it, at most once. */
export async function startBpmnDefinitionMessageStart(
  request: EngineDefinitionMessageStartRequest,
): Promise<EngineDefinitionMessageStartResult> {
  const start = await sendable(request, request.deployment);
  return "failure" in start ? start : await start.send();
}

/** Repeats preparation for a stored start and answers whether it can be sent now (`EngineStartReadiness`). */
export async function readyBpmnDefinitionMessageStart(
  request: EngineDefinitionMessageStartReadinessRequest,
): Promise<EngineStartReadiness<EngineDefinitionMessageStartResult>> {
  const start = await sendable(request, null);
  return "failure" in start ? unreadyStart(start.status, start.failure) : { status: EngineStartReadinessStatus.Ready, send: start.send };
}

async function sendable(request: EngineDefinitionMessageStartReadinessRequest, given: EngineDeploymentScope | null):
  Promise<Refusal | Readonly<{ send: () => Promise<EngineDefinitionMessageStartResult> }>> {
  const expected = { protocol: request.expectedIntent.protocol, intentSha256: request.expectedIntent.intentSha256 };
  const { host } = request;
  const prepared = await prepare(snapshot(request), host, expected);
  if ("failure" in prepared) return prepared;
  const deployment = given ?? await engineDeploymentScope(host, prepared.compiled.compilation.definition);
  if ("code" in deployment) return { status: EngineDefinitionMessageStartStatus.Rejected, failure: deployment };
  if (!sameIntent(prepared.intent, expected)) {
    return integrityFailure(EngineDefinitionMessageStartFailureCode.ConstructorDrift,
      "The recomputed Message start differs from the prepared intent.");
  }
  const start = await sendableStart(host, prepared, deployment);
  if ("failure" in start) return refusedDispatch(start);
  return {
    send: async () => {
      const dispatched = await start.send();
      return dispatched.kind === StartDispatchKind.Started ? { status: EngineDefinitionMessageStartStatus.Started, ...foundStart(dispatched) } : refusedDispatch(dispatched);
    },
  };
}

function refusedDispatch(refusal: StartRefusal): Refusal {
  switch (refusal.kind) {
    case StartDispatchKind.Rejected:
      return { status: EngineDefinitionMessageStartStatus.Rejected, failure: refusal.failure, ...takenVerdict(refusal) };
    case StartDispatchKind.IntegrityFailure:
      return { status: EngineDefinitionMessageStartStatus.IntegrityFailure, failure: refusal.failure };
  }
}

/**
 * What the host retains of the start. A matching memo establishes the start only because this constructor writes it, so
 * an intent of another protocol, which another constructor wrote, is `missing` whatever its address retains.
 */
export async function describeBpmnDefinitionMessageStart(
  request: EngineDefinitionMessageStartDescriptionRequest,
): Promise<EngineStartDescriptionStatus> {
  if (request.expectedIntent !== null && request.expectedIntent.protocol !== engineMessageStartProtocol) return EngineStartDescriptionStatus.Missing;
  return await describeStart(request.host, requireWireString(request.workflowId, "workflowId"), request.expectedIntent === null ? null : {
    protocol: request.expectedIntent.protocol,
    intentSha256: request.expectedIntent.intentSha256,
  });
}

type Snapshot = Omit<EngineDefinitionMessageStartPreparationRequest, "host" | "sourceOverlay" | "resources" | "expectedStarts" | "businessKey" | "starter"> & Readonly<{
  sourceOverlay: EngineSourceOverlaySelection | null;
  resources: readonly EngineResourceSelection[];
  expectedStarts: readonly EngineStartCapability[] | null;
  businessKey: string | null;
  starter: string | null;
}>;

function snapshot(request: Omit<EngineDefinitionMessageStartPreparationRequest, "expectedStarts"> &
  Partial<Pick<EngineDefinitionMessageStartPreparationRequest, "expectedStarts">>): Snapshot {
  if (!(request.bytes instanceof Uint8Array)) throw new TypeError("bytes must be a Uint8Array");
  return {
    bytes: Uint8Array.from(request.bytes),
    sourceOverlay: snapshotOverlay(request.sourceOverlay),
    resources: snapshotResources(request.resources),
    sourceId: requireWireString(request.sourceId, "sourceId"),
    expectedSha256: requireWireString(request.expectedSha256, "expectedSha256"),
    expectedByteLength: request.expectedByteLength,
    profile: snapshotProfile(request.profile),
    expectedProcessId: requireWireString(request.expectedProcessId, "expectedProcessId"),
    version: request.version,
    expectedStarts: structuredClone(request.expectedStarts ?? null),
    messageStart: structuredClone(request.messageStart),
    businessKey: request.businessKey == null ? null : requireWireString(request.businessKey, "businessKey"),
    starter: request.starter == null ? null : requireWireString(request.starter, "starter"),
    processInstanceId: requireWireString(request.processInstanceId, "processInstanceId"),
    commandId: requireWireString(request.commandId, "commandId"),
    workflowId: requireWireString(request.workflowId, "workflowId"),
    limits: { maxBytes: request.limits.maxBytes },
  };
}

/** `expected` as of a direct start (`asStored`). */
async function prepare(snapshot: Snapshot, host: EngineHost, expected: EngineIntent | null = null): Promise<PreparedStart | Refusal> {
  const tooLong = commandIdentifierRefusal(snapshot.commandId);
  if (tooLong !== null) return { status: EngineDefinitionMessageStartStatus.Rejected, failure: tooLong };
  const read = await compileStoredProgram({ ...snapshot, host });
  if (!("program" in read)) {
    return {
      status: EngineDefinitionMessageStartStatus.IntegrityFailure,
      failure: storedCompilationFailure(read, EngineDefinitionMessageStartFailureCode.CompilationRejected),
    };
  }
  const compiled = atVersion(read, snapshot.version);
  if (!identityMatches(compiled, snapshot)) {
    return integrityFailure(EngineDefinitionMessageStartFailureCode.IdentityDrift,
      "Compiled source and definition identity did not match the stored definition version.");
  }
  const starts = compiled.compilation.capabilities.starts;
  if (snapshot.expectedStarts !== null && !sameJson(starts, snapshot.expectedStarts)) {
    return integrityFailure(EngineDefinitionMessageStartFailureCode.CapabilityDrift,
      "Compiled start capabilities did not match the stored definition version.");
  }
  const selected = starts.filter((start) => start.startEventId === snapshot.messageStart.startEventId &&
    start.trigger.kind === "message" && sameJson(start.trigger.channel, snapshot.messageStart.channel));
  if (selected.length !== 1) {
    return {
      status: EngineDefinitionMessageStartStatus.Rejected,
      failure: {
        code: EngineDefinitionMessageStartFailureCode.CapabilityNotSelected,
        evidence: "The definition does not publish exactly the selected Message start.",
      },
    };
  }
  const runnable = await runnableProgram(host, compiled);
  if ("code" in runnable) return { status: EngineDefinitionMessageStartStatus.Rejected, failure: runnable };
  return asStored((starter): PreparedStart | Refusal => {
    const values = startedBy(runnable, snapshot.messageStart.startEventId, [], starter);
    if ("code" in values) return { status: EngineDefinitionMessageStartStatus.Rejected, failure: values };
    const stimulus: JsonValue = {
      kind: "start",
      commandId: snapshot.commandId,
      instanceId: snapshot.processInstanceId,
      startEvent: snapshot.messageStart.startEventId,
      trigger: { kind: "message", channel: snapshot.messageStart.channel },
      variables: values.variables as unknown as JsonValue,
      ...(snapshot.businessKey === null ? {} : { businessKey: snapshot.businessKey }),
    };
    const prepared = prepareStart(host, engineMessageStartProtocol, compiled, runnable, snapshot.workflowId, snapshot.processInstanceId,
      stimulus, values.namesStarter);
    return "code" in prepared ? { status: EngineDefinitionMessageStartStatus.Rejected, failure: prepared } : prepared;
  }, snapshot.starter, expected);
}

function identityMatches(compiled: CompiledDefinition, snapshot: Snapshot): boolean {
  const { source, definition } = compiled.compilation;
  return source.id === snapshot.sourceId && source.sha256 === snapshot.expectedSha256 &&
    source.byteLength === snapshot.expectedByteLength && definition.ref.definitionKey === snapshot.expectedProcessId &&
    definition.profile === snapshot.profile.id;
}

function integrityFailure(code: EngineDefinitionMessageStartFailureCode, evidence: string): Refusal {
  return { status: EngineDefinitionMessageStartStatus.IntegrityFailure, failure: { code, evidence } };
}
