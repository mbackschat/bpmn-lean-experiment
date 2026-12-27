/** Product 2's representation-free Message start host. */
import {
  EngineDefinitionMessageStartStatus,
  EngineStartDescriptionStatus,
  describeBpmnDefinitionMessageStart,
  engineDefinitionNotDeployedCode,
  engineProgramChangedCode,
  engineStartDeployment,
  prepareBpmnDefinitionMessageStart,
  startBpmnDefinitionMessageStart,
  type EngineDefinitionMessageStartPreparationRequest,
  type EngineDefinitionMessageStartPreparationResult,
  type EngineDefinitionMessageStartResult,
  type EngineDeploymentScope,
  type EngineIntent,
  type EngineSourceOverlaySelection,
} from "@bpmn-lean/engine-api";

import type { DefinitionMessageStartCapability } from "./definition-capabilities.js";
import { storedProfile, type GatewayContext } from "./gateway-context.js";
import { recompileStoredDefinition, type StoredDefinitionVersion } from "./stored-definition.js";

export type DefinitionMessageStartIntent = EngineIntent;

export type DefinitionMessageStartRequest = Readonly<{
  bytes: Uint8Array;
  sourceOverlay?: EngineSourceOverlaySelection | null;
  definition: StoredDefinitionVersion;
  messageStart: DefinitionMessageStartCapability;
  processInstanceId: string;
  commandId: string;
  workflowId: string;
}>;

export type DefinitionMessageStartDispatchRequest = DefinitionMessageStartRequest & Readonly<{
  expectedIntent: DefinitionMessageStartIntent;
  deployment: EngineDeploymentScope;
}>;

export type DefinitionMessageStartDescribeRequest = Readonly<{
  workflowId: string;
  expectedIntent: DefinitionMessageStartIntent;
}>;

export enum DefinitionMessageStartStatus {
  Admitted = "admitted",
  Started = "started",
  Rejected = "rejected",
  IntegrityFailure = "integrityFailure",
}

export type DefinitionMessageStartPreparationResult =
  | Readonly<{ status: DefinitionMessageStartStatus.Admitted; intent: DefinitionMessageStartIntent }>
  | Readonly<{ status: DefinitionMessageStartStatus.Rejected; evidence: string }>
  | Readonly<{ status: DefinitionMessageStartStatus.IntegrityFailure; evidence: string }>;

export type DefinitionMessageStartResult =
  | Readonly<{ status: DefinitionMessageStartStatus.Started }>
  | Exclude<DefinitionMessageStartPreparationResult, { status: DefinitionMessageStartStatus.Admitted }>;

export const DefinitionMessageStartDescriptionStatus = EngineStartDescriptionStatus;

/** Why the engine gives a stored version no deployment to start under; `integrityFailure` when its bytes no longer compile to it. */
export type DefinitionStartDeploymentRefusal = Readonly<{
  refused: "unregistered" | "programChanged" | "integrityFailure";
  evidence: string;
}>;

export type DefinitionMessageStartDescriptionResult = Readonly<{ status: EngineStartDescriptionStatus }>;

export type DefinitionStartDeploymentRequest = Pick<DefinitionMessageStartRequest, "bytes" | "definition" | "sourceOverlay">;

export interface DefinitionMessageStartHost {
  prepare(request: DefinitionMessageStartRequest): Promise<DefinitionMessageStartPreparationResult>;
  /** The deployment every start of the stored version runs under, refused when the registered program is not what it compiles to. */
  deployment(request: DefinitionStartDeploymentRequest): Promise<EngineDeploymentScope | DefinitionStartDeploymentRefusal>;
  start(request: DefinitionMessageStartDispatchRequest): Promise<DefinitionMessageStartResult>;
  describe(request: DefinitionMessageStartDescribeRequest): Promise<DefinitionMessageStartDescriptionResult>;
}

export class BpmnDefinitionMessageStartGateway implements DefinitionMessageStartHost {
  readonly #context: GatewayContext;

  constructor(context: GatewayContext) {
    this.#context = context;
  }

  async prepare(request: DefinitionMessageStartRequest): Promise<DefinitionMessageStartPreparationResult> {
    const bound = await this.#bound(request);
    return "evidence" in bound ? bound : mapPreparation(await prepareBpmnDefinitionMessageStart(bound));
  }

  async deployment(
    request: DefinitionStartDeploymentRequest,
  ): Promise<EngineDeploymentScope | DefinitionStartDeploymentRefusal> {
    const { processId, version, source, semanticProfile } = request.definition;
    const scope = await engineStartDeployment({
      host: this.#context.host,
      bytes: request.bytes,
      sourceOverlay: request.sourceOverlay ?? null,
      sourceId: source.id,
      expectedSha256: source.sha256,
      profile: storedProfile(this.#context, semanticProfile),
      expectedProcessId: processId,
      version,
      limits: this.#context.limits,
    });
    return "code" in scope ? { refused: refusalKind(scope.code), evidence: scope.evidence } : scope;
  }

  async start(request: DefinitionMessageStartDispatchRequest): Promise<DefinitionMessageStartResult> {
    const bound = await this.#bound(request);
    if ("evidence" in bound) return bound;
    return mapStart(await startBpmnDefinitionMessageStart({
      ...bound, expectedIntent: request.expectedIntent, deployment: request.deployment,
    }));
  }

  async describe(request: DefinitionMessageStartDescribeRequest): Promise<DefinitionMessageStartDescriptionResult> {
    return {
      status: await describeBpmnDefinitionMessageStart({
        host: this.#context.host,
        workflowId: request.workflowId,
        expectedIntent: request.expectedIntent,
      }),
    };
  }

  async #bound(
    request: DefinitionMessageStartRequest,
  ): Promise<EngineDefinitionMessageStartPreparationRequest | Readonly<{
    status: DefinitionMessageStartStatus.IntegrityFailure;
    evidence: string;
  }>> {
    const overlay = request.sourceOverlay ?? null;
    const resolved = await recompileStoredDefinition(this.#context, request.bytes, overlay, request.definition);
    if (resolved.kind === "integrityFailure") {
      return { status: DefinitionMessageStartStatus.IntegrityFailure, evidence: resolved.evidence };
    }
    const definition = request.definition;
    return {
      host: this.#context.host,
      bytes: request.bytes,
      sourceOverlay: overlay,
      sourceId: definition.source.id,
      expectedSha256: definition.source.sha256,
      expectedByteLength: definition.source.byteLength,
      profile: storedProfile(this.#context, definition.semanticProfile),
      expectedProcessId: definition.processId,
      version: definition.version,
      expectedStarts: resolved.compilation.capabilities.starts,
      messageStart: { startEventId: request.messageStart.startEventId, channel: { ...request.messageStart.channel } },
      processInstanceId: request.processInstanceId,
      commandId: request.commandId,
      workflowId: request.workflowId,
      limits: this.#context.limits,
    };
  }
}

function refusalKind(code: string): DefinitionStartDeploymentRefusal["refused"] {
  switch (code) {
    case engineDefinitionNotDeployedCode:
      return "unregistered";
    case engineProgramChangedCode:
      return "programChanged";
    default:
      return "integrityFailure";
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
      return { status: DefinitionMessageStartStatus.Started };
    case EngineDefinitionMessageStartStatus.Rejected:
      return { status: DefinitionMessageStartStatus.Rejected, evidence: result.failure.evidence };
    case EngineDefinitionMessageStartStatus.IntegrityFailure:
      return { status: DefinitionMessageStartStatus.IntegrityFailure, evidence: result.failure.evidence };
  }
}
