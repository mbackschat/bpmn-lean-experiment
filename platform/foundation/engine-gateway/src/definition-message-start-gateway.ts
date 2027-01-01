/** Product 2's representation-free Message start host. */
import {
  EngineDefinitionMessageStartStatus,
  EngineStartDescriptionStatus,
  EngineStartReadinessStatus,
  describeBpmnDefinitionMessageStart,
  engineStartAddressTakenCode,
  prepareBpmnDefinitionMessageStart,
  readyBpmnDefinitionMessageStart,
  type EngineDefinitionMessageStartPreparationRequest,
  type EngineDefinitionMessageStartPreparationResult,
  type EngineDefinitionMessageStartResult,
  type EngineIntent,
  type EngineResourceSelection,
  type EngineSourceOverlaySelection,
  type EngineStartReadiness,
} from "@bpmn-lean/engine-api";

import type { DefinitionMessageStartCapability } from "./definition-capabilities.js";
import { storedProfile, withHolder, type GatewayContext, type HeldDefinition } from "./gateway-context.js";
import { describedRefusal, refusedStart, type RefusedStart } from "./refused-start.js";
import { recompileStoredDefinition, type StoredDefinitionVersion } from "./stored-definition.js";

export type DefinitionMessageStartIntent = EngineIntent;

export type DefinitionMessageStartRequest = Readonly<{
  bytes: Uint8Array;
  sourceOverlay?: EngineSourceOverlaySelection | null;
  /** The version's DMN files. */
  resources: readonly EngineResourceSelection[];
  definition: StoredDefinitionVersion;
  messageStart: DefinitionMessageStartCapability;
  businessKey?: string;
  /** Who sends the Message, as of a start by hand (`DefinitionVersionStartRequest.starter`). */
  starter?: string | null;
  processInstanceId: string;
  commandId: string;
  workflowId: string;
}>;

export type DefinitionMessageStartReadinessRequest = DefinitionMessageStartRequest & Readonly<{
  expectedIntent: DefinitionMessageStartIntent;
}>;

export type DefinitionMessageStartDescribeRequest = Readonly<{
  workflowId: string;
  /** `null` asks only whether the instance's address is free: `missing` says so, and `divergent` is any start there. */
  expectedIntent: DefinitionMessageStartIntent | null;
}>;

export enum DefinitionMessageStartStatus {
  Admitted = "admitted",
  Started = "started",
  Rejected = "rejected",
  IntegrityFailure = "integrityFailure",
  /** Another start holds the address. */
  AddressTaken = "addressTaken",
}

export type DefinitionMessageStartPreparationResult =
  | Readonly<{ status: DefinitionMessageStartStatus.Admitted; intent: DefinitionMessageStartIntent }>
  | Readonly<{ status: DefinitionMessageStartStatus.Rejected; evidence: string }>
  | Readonly<{ status: DefinitionMessageStartStatus.IntegrityFailure; evidence: string }>;

export type DefinitionMessageStartResult =
  /** `found`: the engine held this very start already, and with `provesStarter` it was who asks now who began it (`EngineStartedDefinition`). */
  | Readonly<{ status: DefinitionMessageStartStatus.Started; found?: true; provesStarter?: true }>
  | Readonly<{ status: DefinitionMessageStartStatus.AddressTaken }>
  | (Exclude<DefinitionMessageStartPreparationResult, { status: DefinitionMessageStartStatus.Admitted }> & RefusedStart);

export const DefinitionMessageStartDescriptionStatus = EngineStartDescriptionStatus;

export type DefinitionMessageStartDescriptionResult = Readonly<{
  status: EngineStartDescriptionStatus;
  /** Told with `divergent` alone, when the start that holds the address retained its definition. */
  held?: HeldDefinition;
}> & RefusedStart;

export interface DefinitionMessageStartHost {
  prepare(request: DefinitionMessageStartRequest): Promise<DefinitionMessageStartPreparationResult>;
  /** Compiles and checks a start prepared earlier and sends nothing; its `send` does nothing but send. */
  ready(request: DefinitionMessageStartReadinessRequest): Promise<EngineStartReadiness<DefinitionMessageStartResult>>;
  describe(request: DefinitionMessageStartDescribeRequest): Promise<DefinitionMessageStartDescriptionResult>;
}

export class BpmnDefinitionMessageStartGateway implements DefinitionMessageStartHost {
  readonly #context: GatewayContext;

  constructor(context: GatewayContext) {
    this.#context = context;
  }

  async prepare(request: DefinitionMessageStartRequest): Promise<DefinitionMessageStartPreparationResult> {
    const resolved = await recompileStoredDefinition(
      this.#context, request.bytes, request.sourceOverlay ?? null, request.resources, request.definition);
    if (resolved.kind === "integrityFailure") {
      return { status: DefinitionMessageStartStatus.IntegrityFailure, evidence: resolved.evidence };
    }
    return mapPreparation(await prepareBpmnDefinitionMessageStart({
      ...this.#engineRequest(request), expectedStarts: resolved.compilation.capabilities.starts,
    }));
  }

  async ready(request: DefinitionMessageStartReadinessRequest): Promise<EngineStartReadiness<DefinitionMessageStartResult>> {
    const readiness = await readyBpmnDefinitionMessageStart({ ...this.#engineRequest(request), expectedIntent: request.expectedIntent });
    return readiness.status === EngineStartReadinessStatus.Ready
      ? { status: readiness.status, send: async () => mapStart(await readiness.send()) }
      : readiness;
  }

  async describe(request: DefinitionMessageStartDescribeRequest): Promise<DefinitionMessageStartDescriptionResult> {
    const { host } = this.#context;
    const { workflowId, expectedIntent } = request;
    const status = await describeBpmnDefinitionMessageStart({ host, workflowId, expectedIntent });
    return { ...await withHolder(host, status, workflowId), ...await describedRefusal(host, status, workflowId) };
  }

  #engineRequest(request: DefinitionMessageStartRequest): Omit<EngineDefinitionMessageStartPreparationRequest, "expectedStarts"> {
    const { definition } = request;
    return {
      host: this.#context.host,
      bytes: request.bytes,
      sourceOverlay: request.sourceOverlay ?? null,
      resources: request.resources,
      sourceId: definition.source.id,
      expectedSha256: definition.source.sha256,
      expectedByteLength: definition.source.byteLength,
      profile: storedProfile(this.#context, definition.semanticProfile),
      expectedProcessId: definition.processId,
      version: definition.version,
      messageStart: { startEventId: request.messageStart.startEventId, channel: { ...request.messageStart.channel } },
      businessKey: request.businessKey ?? null,
      starter: request.starter ?? null,
      processInstanceId: request.processInstanceId,
      commandId: request.commandId,
      workflowId: request.workflowId,
      limits: this.#context.limits,
    };
  }
}

function mapPreparation(result: EngineDefinitionMessageStartPreparationResult): DefinitionMessageStartPreparationResult {
  switch (result.status) {
    case EngineDefinitionMessageStartStatus.Admitted:
      return { status: DefinitionMessageStartStatus.Admitted, intent: result.intent };
    case EngineDefinitionMessageStartStatus.Rejected:
      return { status: DefinitionMessageStartStatus.Rejected, evidence: result.failure.evidence };
    case EngineDefinitionMessageStartStatus.IntegrityFailure:
      return { status: DefinitionMessageStartStatus.IntegrityFailure, evidence: result.failure.evidence };
  }
}

function mapStart(result: EngineDefinitionMessageStartResult): DefinitionMessageStartResult {
  switch (result.status) {
    case EngineDefinitionMessageStartStatus.Started:
      return { status: DefinitionMessageStartStatus.Started, ...(result.found === undefined ? {} : { found: result.found }), ...(result.provesStarter === undefined ? {} : { provesStarter: result.provesStarter }) };
    case EngineDefinitionMessageStartStatus.Rejected:
      return { status: DefinitionMessageStartStatus.Rejected, evidence: result.failure.evidence, ...refusedStart(result) };
    case EngineDefinitionMessageStartStatus.IntegrityFailure:
      return result.failure.code === engineStartAddressTakenCode
        ? { status: DefinitionMessageStartStatus.AddressTaken }
        : { status: DefinitionMessageStartStatus.IntegrityFailure, evidence: result.failure.evidence };
  }
}
