import {
  DefinitionDeployStatus,
  ProcessInstanceStartStatus,
  calledDefinitionPath,
  decodeCalledDefinitionResponse,
  decodeDefinitionCallersResponse,
  decodeDefinitionCallsResponse,
  decodeDefinitionDecisionFilesResponse,
  decodeDefinitionDeployResult,
  decodeDefinitionListResponse,
  decodeDefinitionNoticesResponse,
  decodeResolvedBpmnDiagramPresentation,
  decodeDefinitionVersionListResponse,
  decodeLostDefinitionVersionsResponse,
  decodeProcessInstanceStartResult,
  decodePublicApiErrorResponse,
  definitionCallersPath,
  definitionCallsPath,
  definitionDecisionFilePath,
  definitionDecisionFilesPath,
  definitionNoticesPath,
  definitionsCollectionPath,
  definitionVersionPresentationPath,
  definitionVersionStartPath,
  definitionVersionsPath,
  DefinitionDeployApiErrorCodes,
  DefinitionPresentationApiErrorCodes,
  DefinitionStartApiErrorCodes,
  definitionVersionSourcePath,
  LegacyPublicApiErrorCodes,
  PublicApiErrorCode,
  lostDefinitionVersionsPath,
  parseWireJson,
  serializeDefinitionVersionStartCommand,
} from "@bpmn-lean/platform-contracts";
import type {
  DefinitionDeployApiErrorCode,
  DefinitionPresentationApiErrorCode,
  DefinitionScheduleApiErrorCode,
  DefinitionStartApiErrorCode,
  DefinitionVersionStartCommand,
  DefinitionCallersResponse,
  DefinitionCallsResponse,
  DefinitionDecisionFilesResponse,
  DefinitionDeployResult,
  DefinitionListResponse,
  DefinitionNoticesResponse,
  DefinitionVersionListResponse,
  DeployedDefinitionVersion,
  LostDefinitionVersionsResponse,
  ProcessInstanceStartResult,
  PublicCalledProcess,
  ResolvedBpmnDiagramPresentation,
  TimerStartWish,
} from "@bpmn-lean/platform-contracts";

import { browserFetch } from "./browser-fetch.ts";
import {
  sameExactDefinition,
  snapshotExactDefinition,
} from "./exact-definition.ts";

/** Caller-owned bytes are borrowed; deploy captures every byte and literal before I/O. */
export type DefinitionDeploymentInput = Readonly<{
  bytes: Uint8Array;
  sourceId: string;
  semanticProfile: string;
  sourceOverlay?: Readonly<{ id: string; sha256: string; bytes: Uint8Array }>;
  decisionFiles?: ReadonlyArray<Readonly<{ name: string; bytes: Uint8Array }>>;
  /** The number of a lost version to restore. */
  asVersion?: number;
  /** Whether the version's timer starts instances; without it the version before decides, and without one the installation. */
  timerStart?: TimerStartWish;
}>;

type ErrorCode = DefinitionStartApiErrorCode | DefinitionDeployApiErrorCode | DefinitionPresentationApiErrorCode | DefinitionScheduleApiErrorCode | typeof PublicApiErrorCode.Forbidden;

export class DefinitionApiError extends Error {
  readonly status: number;
  readonly code: ErrorCode;

  constructor(status: number, code: ErrorCode, message: string) {
    super(message);
    this.name = "DefinitionApiError";
    this.status = status;
    this.code = code;
  }
}

export class DefinitionProtocolError extends Error {
  constructor(message: string, options?: ErrorOptions) {
    super(message, options);
    this.name = "DefinitionProtocolError";
  }
}

/** Same-origin public definition client. It never consumes server or engine implementation state. */
export class DefinitionApiClient {
  readonly #origin: string;
  readonly #fetch: typeof fetch;

  constructor(baseUrl: string | URL, fetcher?: typeof fetch) {
    const url = new URL(baseUrl);
    if (url.protocol !== "http:" && url.protocol !== "https:") {
      throw new TypeError("definition API base URL must use HTTP or HTTPS");
    }
    this.#origin = url.origin;
    this.#fetch = fetcher ?? browserFetch;
  }

  async deploy(input: DefinitionDeploymentInput): Promise<DefinitionDeployResult> {
    const sourceId = input.sourceId;
    const semanticProfile = input.semanticProfile;
    requireNonempty(sourceId, "sourceId");
    requireNonempty(semanticProfile, "semanticProfile");
    const bytes = input.bytes.slice();
    const selectedOverlay = input.sourceOverlay;
    const overlaySelection = selectedOverlay === undefined ? undefined : {
      id: selectedOverlay.id, sha256: selectedOverlay.sha256, bytes: selectedOverlay.bytes,
    };
    if (overlaySelection !== undefined) requireSourceOverlay(overlaySelection);
    const sourceOverlay = overlaySelection === undefined ? undefined : {
      ...overlaySelection, bytes: overlaySelection.bytes.slice(),
    };
    const decisionFiles = (input.decisionFiles ?? []).map((file) => ({ name: file.name, bytes: file.bytes.slice() }));
    const { timerStart } = input;
    const plain = sourceOverlay === undefined && decisionFiles.length === 0 && timerStart === undefined;
    const url = this.#url(definitionsCollectionPath());
    url.searchParams.set("sourceId", sourceId);
    url.searchParams.set("semanticProfile", semanticProfile);
    if (input.asVersion !== undefined) url.searchParams.set("asVersion", String(input.asVersion));
    const response = await this.#fetch(url, {
      method: "POST",
      headers: plain ? {
        accept: "application/json",
        "content-type": "application/bpmn+xml",
      } : { accept: "application/json" },
      body: plain ? bytes : deploymentMultipart(bytes, sourceOverlay, decisionFiles, timerStart),
    });
    if (response.status !== 201 && response.status !== 422) {
      return await this.#throwApiError(response, DefinitionDeployApiErrorCodes);
    }
    const result = decodeResponse(
      await readJson(response),
      decodeDefinitionDeployResult,
      "deployment response",
    );
    if (
      (response.status === 201 && result.status !== DefinitionDeployStatus.Deployed) ||
      (response.status === 422 && result.status !== DefinitionDeployStatus.Rejected)
    ) {
      throw new DefinitionProtocolError("deployment HTTP status does not match its result status");
    }
    return result;
  }

  async listLostVersions(): Promise<LostDefinitionVersionsResponse> {
    const response = await this.#fetch(this.#url(lostDefinitionVersionsPath()), { headers: { accept: "application/json" } });
    if (response.status !== 200) return await this.#throwApiError(response, DefinitionDeployApiErrorCodes);
    return decodeResponse(await readJson(response), decodeLostDefinitionVersionsResponse, "lost-versions response");
  }

  async listDefinitions(): Promise<DefinitionListResponse> {
    const response = await this.#fetch(this.#url(definitionsCollectionPath()), {
      headers: { accept: "application/json" },
    });
    if (response.status !== 200) {
      return await this.#throwApiError(response);
    }
    return decodeResponse(
      await readJson(response),
      decodeDefinitionListResponse,
      "definition-list response",
    );
  }

  async listVersions(processId: string): Promise<DefinitionVersionListResponse> {
    const response = await this.#fetch(this.#url(definitionVersionsPath(processId)), {
      headers: { accept: "application/json" },
    });
    if (response.status !== 200) {
      return await this.#throwApiError(response);
    }
    return decodeResponse(
      await readJson(response),
      decodeDefinitionVersionListResponse,
      "definition-version response",
    );
  }

  async getSource(definition: DeployedDefinitionVersion): Promise<Uint8Array> {
    const response = await this.#fetch(this.#url(definitionVersionSourcePath(
      definition.processId,
      definition.version,
    )), {
      headers: { accept: "application/bpmn+xml, application/xml, text/xml" },
    });
    if (response.status !== 200) {
      return await this.#throwApiError(response);
    }
    return await deployedBytes(response, definition.source, "definition source");
  }

  /** The DMN files of `definition`, which must be the answer for that very version. */
  async listDecisionFiles(definition: DeployedDefinitionVersion): Promise<DefinitionDecisionFilesResponse> {
    const { processId, version } = definition;
    const response = await this.#fetch(this.#url(definitionDecisionFilesPath(processId, version)), { headers: { accept: "application/json" } });
    if (response.status !== 200) return await this.#throwApiError(response);
    const files = decodeResponse(await readJson(response), decodeDefinitionDecisionFilesResponse, "decision-files response");
    if (files.processId !== processId || files.version !== version) {
      throw new DefinitionProtocolError("decision-files response does not match the requested definition version");
    }
    return files;
  }

  /** One DMN file of a version as it was deployed. An answer that is something else, as a page that a proxy puts in between, is refused. */
  async getDecisionFile({ processId, version, name, ...identity }: Readonly<{ processId: string; version: number; name: string }> & DeployedIdentity): Promise<Blob> {
    const response = await this.#fetch(this.#url(definitionDecisionFilePath(processId, version, name)), { headers: { accept: "application/xml" } });
    if (response.status !== 200) return await this.#throwApiError(response);
    return new Blob([await deployedBytes(response, identity, "decision file")], { type: "application/xml" });
  }

  /** The notices about the model of `definition`, which must be the answer for that very version. */
  async getNotices(definition: DeployedDefinitionVersion): Promise<DefinitionNoticesResponse> {
    const { processId, version } = definition;
    const response = await this.#fetch(this.#url(definitionNoticesPath(processId, version)), { headers: { accept: "application/json" } });
    if (response.status !== 200) return await this.#throwApiError(response);
    const told = decodeResponse(await readJson(response), decodeDefinitionNoticesResponse, "notices response");
    if (told.processId !== processId || told.version !== version) {
      throw new DefinitionProtocolError("notices response does not match the requested definition version");
    }
    return told;
  }

  /** What `definition` calls and who calls it, which must be the answer for that very version. */
  async getCalls(definition: DeployedDefinitionVersion): Promise<DefinitionCallsResponse> {
    const { processId, version } = definition;
    const response = await this.#fetch(this.#url(definitionCallsPath(processId, version)), { headers: { accept: "application/json" } });
    if (response.status !== 200) return await this.#throwApiError(response);
    const calls = decodeResponse(await readJson(response), decodeDefinitionCallsResponse, "calls response");
    if (calls.processId !== processId || calls.version !== version) {
      throw new DefinitionProtocolError("calls response does not match the requested definition version");
    }
    return calls;
  }

  /** The callers in force of `definition` from `cursor` on, which must be the answer for that very version. */
  async getCallers(definition: DeployedDefinitionVersion, cursor: string): Promise<DefinitionCallersResponse> {
    const { processId, version } = definition;
    const response = await this.#fetch(this.#url(definitionCallersPath(processId, version, cursor)), { headers: { accept: "application/json" } });
    if (response.status !== 200) return await this.#throwApiError(response);
    const callers = decodeResponse(await readJson(response), decodeDefinitionCallersResponse, "callers response");
    if (callers.processId !== processId || callers.version !== version) {
      throw new DefinitionProtocolError("callers response does not match the requested definition version");
    }
    return callers;
  }

  /** The version whose file brought `called` into the program of `hosting`, `null` where the platform does not have that file. */
  async getCalledDefinition(hosting: Pick<DeployedDefinitionVersion, "processId" | "version">, called: PublicCalledProcess): Promise<DeployedDefinitionVersion | null> {
    const response = await this.#fetch(this.#url(calledDefinitionPath(hosting.processId, hosting.version, called)), { headers: { accept: "application/json" } });
    if (response.status !== 200) return await this.#throwApiError(response);
    const answer = decodeResponse(await readJson(response), decodeCalledDefinitionResponse, "called-definition response");
    if (answer.called.processId !== called.processId || answer.called.version !== called.version || answer.called.sourceSha256 !== called.sourceSha256) {
      throw new DefinitionProtocolError("called-definition response does not match the requested process");
    }
    return answer.definition;
  }

  async getPresentation(
    definition: DeployedDefinitionVersion,
  ): Promise<ResolvedBpmnDiagramPresentation> {
    const expected = snapshotExactDefinition(definition);
    const response = await this.#fetch(this.#url(definitionVersionPresentationPath(
      expected.processId,
      expected.version,
    )), {
      headers: { accept: "application/json" },
    });
    if (response.status !== 200) {
      return await this.#throwApiError(response, DefinitionPresentationApiErrorCodes);
    }
    const presentation = decodeResponse(
      await readJson(response),
      decodeResolvedBpmnDiagramPresentation,
      "definition presentation response",
    );
    if (!sameExactDefinition(presentation.definition, expected)) {
      throw new DefinitionProtocolError(
        "definition presentation response does not match the requested definition identity",
      );
    }
    if (presentation.sourceSha256 !== presentation.definition.source.sha256) {
      throw new DefinitionProtocolError(
        "definition presentation source digest does not match its deployed identity",
      );
    }
    const digest = await sha256(new TextEncoder().encode(
      presentation.presentationBpmnXml,
    ));
    if (digest !== presentation.presentationSha256) {
      throw new DefinitionProtocolError(
        "definition presentation digest does not match its exact UTF-8 bytes",
      );
    }
    return presentation;
  }

  /** Starts `definition` under the identity `startId`; the same request again answers with the same instance. */
  async start(
    definition: DeployedDefinitionVersion,
    startId: string,
    command: DefinitionVersionStartCommand,
  ): Promise<ProcessInstanceStartResult> {
    const expected = snapshotExactDefinition(definition);
    const commandBytes = serializeDefinitionVersionStartCommand(command);
    const response = await this.#fetch(this.#url(definitionVersionStartPath(
      expected.processId,
      expected.version,
      startId,
    )), {
      method: "PUT",
      headers: {
        accept: "application/json",
        "content-type": "application/json",
      },
      body: Uint8Array.from(commandBytes).buffer,
    });
    // With 422 comes a start that was refused, or the error of a command that could not be read.
    if (response.status !== 200 && response.status !== 201 && (response.status !== 422 || await tellsError(response))) {
      return await this.#throwApiError(response, DefinitionStartApiErrorCodes);
    }
    const result = decodeResponse(
      await readJson(response),
      decodeProcessInstanceStartResult,
      "process-instance start response",
    );
    if (
      (response.status === 422) !== (result.status !== ProcessInstanceStartStatus.Started)
    ) {
      throw new DefinitionProtocolError(
        "process-instance start HTTP status does not match its result status",
      );
    }
    const actual = result.status === ProcessInstanceStartStatus.Started
      ? result.instance.definition
      : result.definition;
    if (!sameExactDefinition(actual, expected)) {
      throw new DefinitionProtocolError(
        "process-instance start response does not match the requested definition identity",
      );
    }
    return result;
  }

  #url(pathname: string): URL {
    return new URL(pathname, this.#origin);
  }

  async #throwApiError(
    response: Response,
    codes: readonly ErrorCode[] = LegacyPublicApiErrorCodes,
  ): Promise<never> {
    const decoded = decodeResponse(
      await readJson(response),
      (value) => decodePublicApiErrorResponse(value, codes),
      "API error response",
    );
    throw new DefinitionApiError(
      response.status,
      decoded.error.code,
      decoded.error.message,
    );
  }
}

function requireSourceOverlay(overlay: NonNullable<DefinitionDeploymentInput["sourceOverlay"]>): void {
  if (!overlay.id.isWellFormed() || Array.from(overlay.id).length < 1 || Array.from(overlay.id).length > 256) {
    throw new TypeError("Source overlay ID must contain 1–256 well-formed Unicode characters.");
  }
  if (!/^[0-9a-f]{64}$/u.test(overlay.sha256)) {
    throw new TypeError("Source overlay SHA-256 must contain exactly 64 lowercase hexadecimal characters.");
  }
  if (overlay.bytes.byteLength === 0 || overlay.bytes.byteLength > 65_536) {
    throw new TypeError("Choose a nonempty source overlay file of at most 65536 bytes.");
  }
}

function deploymentMultipart(
  bytes: Uint8Array,
  overlay: DefinitionDeploymentInput["sourceOverlay"],
  decisionFiles: NonNullable<DefinitionDeploymentInput["decisionFiles"]>,
  timerStart: TimerStartWish | undefined,
): FormData {
  const form = new FormData();
  form.append("bpmn", new Blob([Uint8Array.from(bytes).buffer], { type: "application/bpmn+xml" }), "definition.bpmn");
  for (const file of decisionFiles) {
    form.append("dmn", new Blob([Uint8Array.from(file.bytes).buffer], { type: "application/xml" }), file.name);
  }
  if (timerStart !== undefined) form.append("timerStart", timerStart);
  if (overlay === undefined) return form;
  form.append("sourceOverlay", new Blob([Uint8Array.from(overlay.bytes).buffer], { type: "application/json" }), "source-overlay.json");
  // HTML §4.10.22.8 normalizes scalar line endings; BPD-CAPTURE-01 requires literal IDs.
  form.append("sourceOverlayId", new Blob([overlay.id], { type: "text/plain" }), "source-overlay-id.txt");
  form.append("sourceOverlaySha256", overlay.sha256);
  // BPD-CAPTURE-01 preserves literal bytes; native FormData owns its matching transport boundary.
  return form;
}

async function tellsError(response: Response): Promise<boolean> {
  const body = await readJson(response.clone());
  return typeof body === "object" && body !== null && Object.hasOwn(body, "error");
}

async function readJson(response: Response): Promise<unknown> {
  const mediaType = response.headers.get("content-type")?.split(";", 1)[0]?.trim().toLowerCase();
  if (mediaType !== "application/json") {
    throw new DefinitionProtocolError("definition API JSON response has an unexpected media type");
  }
  try {
    const bytes = new Uint8Array(await response.arrayBuffer());
    return parseWireJson(bytes);
  } catch (cause: unknown) {
    throw new DefinitionProtocolError("definition API returned malformed JSON", { cause });
  }
}

function decodeResponse<Result>(
  value: unknown,
  decoder: (candidate: unknown) => Result,
  label: string,
): Result {
  try {
    return decoder(value);
  } catch (cause: unknown) {
    throw new DefinitionProtocolError(`${label} violates the public contract`, { cause });
  }
}

type DeployedIdentity = Readonly<{ byteLength: number; sha256: string }>;

/** The XML file that `response` brings, refused unless it is byte for byte the one with this `identity`. */
async function deployedBytes(response: Response, identity: DeployedIdentity, label: string): Promise<Uint8Array<ArrayBuffer>> {
  requireXml(response, label);
  const bytes = new Uint8Array(await response.arrayBuffer());
  if (bytes.byteLength !== identity.byteLength) {
    throw new DefinitionProtocolError(`${label} byte length does not match its deployed identity`);
  }
  const digest = await sha256(bytes);
  if (digest !== identity.sha256) {
    throw new DefinitionProtocolError(`${label} digest does not match its deployed identity`);
  }
  if (response.headers.get("etag") !== `"sha256-${digest}"`) {
    throw new DefinitionProtocolError(`${label} ETag does not match its deployed identity`);
  }
  return bytes;
}

function requireXml(response: Response, label: string): void {
  const mediaType = response.headers.get("content-type")?.split(";", 1)[0]?.trim().toLowerCase();
  switch (mediaType) {
    case "application/bpmn+xml":
    case "application/xml":
    case "text/xml":
      return;
    default:
      throw new DefinitionProtocolError(`${label} response has an unexpected media type`);
  }
}

async function sha256(bytes: Uint8Array): Promise<string> {
  const ownedBytes = new Uint8Array(bytes.byteLength);
  ownedBytes.set(bytes);
  const digest = await globalThis.crypto.subtle.digest("SHA-256", ownedBytes);
  return [...new Uint8Array(digest)]
    .map((value) => value.toString(16).padStart(2, "0"))
    .join("");
}

function requireNonempty(value: string, label: string): void {
  if (typeof value !== "string" || value.length === 0) {
    throw new TypeError(`${label} must not be empty`);
  }
}
