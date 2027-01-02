import {
  decodeIncidentActionApiResponse,
  decodeIncidentActionRequest,
  decodeIncidentAuditApiResponse,
  decodeIncidentAuditRequest,
  decodeIncidentDetailApiResponse,
  decodeFailingInstancesApiResponse,
  decodeEnginePopulationApiResponse,
  decodeInstanceSearchApiResponse,
  decodeHistoryDeletionApiResponse,
  decodeHistoryDeletionChangeApiResponse,
  decodeHistoryLossesApiResponse,
  decodeStoppedInstancesApiResponse,
  decodeInstanceReleaseApiResponse,
  decodeInstanceWaitingStepsApiResponse,
  decodeInstanceReleaseRequest,
  decodeUnknownInstancesApiResponse,
  decodeIncidentListApiResponse,
  failingInstancesPath,
  enginePopulationPath,
  instanceSearchPath,
  instanceWaitingStepsPath,
  historyDeletionChangePath,
  historyDeletionPath,
  historyLossesPath,
  stoppedInstancesPath,
  instanceReleasePath,
  incidentActionPath,
  incidentAuditPath,
  incidentDetailPath,
  incidentsPath,
  parseWireJson,
  unknownInstancesPath,
} from "@bpmn-lean/platform-contracts";
import type {
  HistoryDeletionChangeApiErrorCodes,
  HistoryDeletionWish,
  IncidentActionApiErrorCode,
  IncidentActionRequest,
  IncidentActionResult,
  IncidentAuditApiErrorCode,
  IncidentAuditPage,
  IncidentAuditRequest,
  IncidentDetailApiErrorCode,
  IncidentListApiErrorCode,
  InstanceReleaseApiErrorCodes,
  InstanceReleaseRefusalResponse,
  InstanceReleaseRequest,
  InstanceReleaseResult,
  PublicEffectIncidentId,
  PublicFailingInstances,
  PublicEnginePopulation,
  PublicInstanceSearch,
  PublicInstanceWaitingSteps,
  PublicHistoryDeletion,
  PublicHistoryDeletionChange,
  PublicHistoryLosses,
  PublicStoppedInstances,
  PublicIncident,
  PublicIncidentSnapshot,
  PublicUnknownInstances,
} from "@bpmn-lean/platform-contracts";

import { thisInstant, withAge } from "./answer-age.ts";
import type { Aging } from "./answer-age.ts";
import { browserFetch } from "./browser-fetch.ts";

export type IncidentOperationsApi = Readonly<{
  /** The list, or with `find` its matching incidents and held steps. */
  listIncidents(find?: string): Promise<Aging<PublicIncidentSnapshot>>;
  /** The instances the engine itself fails to carry on, which it is asked for with every call. */
  listFailingInstances(): Promise<PublicFailingInstances>;
  getInstanceWaitingSteps(processInstanceId: string): Promise<PublicInstanceWaitingSteps>;
  /** How many histories lack steps and how many may come to. */
  readHistoryLosses(): Promise<PublicHistoryLosses>;
  /** Whether ended instances are deleted, and how many would go. */
  readHistoryDeletion(): Promise<PublicHistoryDeletion>;
  /** Makes the change `revision` of that setting, which follows the last one that the person saw. */
  changeHistoryDeletion(revision: number, wish: HistoryDeletionWish): Promise<PublicHistoryDeletionChange>;
  /** The stopped instances noticed last, or those before `cursor`, which an answer gave. */
  listStoppedInstances(cursor?: string): Promise<PublicStoppedInstances>;
  readEnginePopulation(): Promise<PublicEnginePopulation>;
  readInstanceSearch(): Promise<PublicInstanceSearch>;
  readUnknownInstances(): Promise<PublicUnknownInstances>;
  /** Releases every instance of the request or none; the same ID with the same request takes place once. */
  releaseInstances(releaseId: string, request: InstanceReleaseRequest): Promise<InstanceReleaseResult | InstanceReleaseRefusalResponse>;
  getIncident(incidentId: PublicEffectIncidentId): Promise<PublicIncident>;
  submitAction(
    actionId: string,
    request: IncidentActionRequest,
  ): Promise<IncidentActionResult>;
  readAudit(request?: IncidentAuditRequest): Promise<IncidentAuditPage>;
}>;

export class IncidentOperationsApiError extends Error {
  readonly status: number;
  readonly code:
    | IncidentActionApiErrorCode
    | IncidentAuditApiErrorCode
    | IncidentDetailApiErrorCode
    | IncidentListApiErrorCode
    | typeof InstanceReleaseApiErrorCodes[number]
    | typeof HistoryDeletionChangeApiErrorCodes[number];

  constructor(status: number, code: IncidentOperationsApiError["code"], message: string) {
    super(message);
    this.name = "IncidentOperationsApiError";
    this.status = status;
    this.code = code;
  }
}

export class IncidentOperationsProtocolError extends Error {
  constructor(message: string, options?: ErrorOptions) {
    super(message, options);
    this.name = "IncidentOperationsProtocolError";
  }
}

/** Same-origin HTTP-only client for the complete strict incident-operations contract. */
export class IncidentOperationsApiClient implements IncidentOperationsApi {
  readonly #origin: string;
  readonly #fetch: typeof fetch;

  constructor(baseUrl: string | URL, fetcher?: typeof fetch) {
    const url = new URL(baseUrl);
    if (url.protocol !== "http:" && url.protocol !== "https:") {
      throw new TypeError("Incident Operations API base URL must use HTTP or HTTPS");
    }
    this.#origin = url.origin;
    this.#fetch = fetcher ?? browserFetch;
  }

  async listIncidents(find?: string): Promise<Aging<PublicIncidentSnapshot>> {
    const response = await this.#get(incidentsPath(find));
    const cameAt = thisInstant();
    const decoded = await decodeJson(
      response,
      (value) => {
        const answer = decodeIncidentListApiResponse(value);
        return "error" in answer ? answer : withAge(answer, response.headers, cameAt);
      },
      "Incident collection response",
    );
    if (hasError(decoded)) {
      return throwExactApiError(response.status, decoded.error, listErrorStatus);
    }
    requireStatus(response.status, 200, "Incident collection");
    return decoded;
  }

  async listFailingInstances(): Promise<PublicFailingInstances> {
    const response = await this.#get(failingInstancesPath());
    const decoded = await decodeJson(response, decodeFailingInstancesApiResponse, "Failing instances response");
    if (hasError(decoded)) return throwExactApiError(response.status, decoded.error, failingErrorStatus);
    requireStatus(response.status, 200, "Failing instances");
    return decoded;
  }

  async getInstanceWaitingSteps(processInstanceId: string): Promise<PublicInstanceWaitingSteps> {
    const response = await this.#get(instanceWaitingStepsPath(processInstanceId));
    const decoded = await decodeJson(response, decodeInstanceWaitingStepsApiResponse, "Waiting steps response");
    if (hasError(decoded)) return throwExactApiError(response.status, decoded.error, detailErrorStatus);
    requireStatus(response.status, 200, "Waiting steps");
    return decoded;
  }

  async readHistoryLosses(): Promise<PublicHistoryLosses> {
    const response = await this.#get(historyLossesPath());
    const decoded = await decodeJson(response, decodeHistoryLossesApiResponse, "History losses response");
    if (hasError(decoded)) return throwExactApiError(response.status, decoded.error, auditErrorStatus);
    requireStatus(response.status, 200, "History losses");
    return decoded;
  }

  async readHistoryDeletion(): Promise<PublicHistoryDeletion> {
    const response = await this.#get(historyDeletionPath());
    const decoded = await decodeJson(response, decodeHistoryDeletionApiResponse, "History deletion response");
    if (hasError(decoded)) return throwExactApiError(response.status, decoded.error, auditErrorStatus);
    requireStatus(response.status, 200, "History deletion");
    return decoded;
  }

  async changeHistoryDeletion(revision: number, { isOn, defaultDays }: HistoryDeletionWish): Promise<PublicHistoryDeletionChange> {
    const response = await this.#fetch(this.#url(historyDeletionChangePath(revision)), {
      method: "PUT",
      headers: { accept: "application/json", "content-type": "application/json" },
      body: JSON.stringify({ isOn, defaultDays }),
    });
    const decoded = await decodeJson(response, decodeHistoryDeletionChangeApiResponse, "History deletion change response");
    if (hasError(decoded)) return throwExactApiError(response.status, decoded.error, deletionErrorStatus);
    requireStatus(response.status, 200, "History deletion change");
    if (decoded.revision !== revision || decoded.isOn !== isOn || decoded.defaultDays !== defaultDays) {
      throw new IncidentOperationsProtocolError("History deletion change response names another change");
    }
    return decoded;
  }

  async listStoppedInstances(cursor?: string): Promise<PublicStoppedInstances> {
    const response = await this.#get(stoppedInstancesPath(cursor));
    const decoded = await decodeJson(response, decodeStoppedInstancesApiResponse, "Stopped instances response");
    if (hasError(decoded)) return throwExactApiError(response.status, decoded.error, auditErrorStatus);
    requireStatus(response.status, 200, "Stopped instances");
    return decoded;
  }

  async readEnginePopulation(): Promise<PublicEnginePopulation> {
    const response = await this.#get(enginePopulationPath());
    const decoded = await decodeJson(response, decodeEnginePopulationApiResponse, "Engine population response");
    if (hasError(decoded)) return throwExactApiError(response.status, decoded.error, auditErrorStatus);
    requireStatus(response.status, 200, "Engine population");
    return decoded;
  }

  async readInstanceSearch(): Promise<PublicInstanceSearch> {
    const response = await this.#get(instanceSearchPath());
    const decoded = await decodeJson(response, decodeInstanceSearchApiResponse, "Instance search response");
    if (hasError(decoded)) return throwExactApiError(response.status, decoded.error, auditErrorStatus);
    requireStatus(response.status, 200, "Instance search");
    return decoded;
  }

  async readUnknownInstances(): Promise<PublicUnknownInstances> {
    const response = await this.#get(unknownInstancesPath());
    const decoded = await decodeJson(response, decodeUnknownInstancesApiResponse, "Unknown instances response");
    if (hasError(decoded)) return throwExactApiError(response.status, decoded.error, auditErrorStatus);
    requireStatus(response.status, 200, "Unknown instances");
    return decoded;
  }

  async releaseInstances(releaseId: string, request: InstanceReleaseRequest): Promise<InstanceReleaseResult | InstanceReleaseRefusalResponse> {
    const exact = decodeInstanceReleaseRequest(structuredClone(request));
    const response = await this.#fetch(this.#url(instanceReleasePath(releaseId)), {
      method: "PUT",
      headers: { accept: "application/json", "content-type": "application/json" },
      body: JSON.stringify(exact),
    });
    const decoded = await decodeJson(response, decodeInstanceReleaseApiResponse, "Instance release response");
    if (hasError(decoded)) return throwExactApiError(response.status, decoded.error, releaseErrorStatus);
    if ("refused" in decoded) {
      requireStatus(response.status, 409, "Refused instance release");
      return decoded;
    }
    requireStatus(response.status, 200, "Instance release");
    if (decoded.releaseId !== releaseId || decoded.released !== exact.processInstanceIds.length) {
      throw new IncidentOperationsProtocolError("Instance release response names another release");
    }
    return decoded;
  }

  async getIncident(incidentId: PublicEffectIncidentId): Promise<PublicIncident> {
    const exactId = structuredClone(incidentId);
    const response = await this.#get(incidentDetailPath(exactId));
    const decoded = await decodeJson(
      response,
      decodeIncidentDetailApiResponse,
      "Incident detail response",
    );
    if (hasError(decoded)) {
      return throwExactApiError(response.status, decoded.error, detailErrorStatus);
    }
    requireStatus(response.status, 200, "Incident detail");
    requireIncidentIdentity(decoded.incident.id, exactId, "Incident detail response");
    return decoded;
  }

  async submitAction(
    actionId: string,
    request: IncidentActionRequest,
  ): Promise<IncidentActionResult> {
    const exact = decodeIncidentActionRequest(structuredClone(request));
    const response = await this.#fetch(this.#url(incidentActionPath(actionId)), {
      method: "PUT",
      headers: { accept: "application/json", "content-type": "application/json" },
      body: JSON.stringify(exact),
    });
    const decoded = await decodeJson(
      response,
      decodeIncidentActionApiResponse,
      "Incident action response",
    );
    if (hasError(decoded)) {
      return throwExactApiError(response.status, decoded.error, actionErrorStatus);
    }
    const expectedStatus = decoded.state === "indeterminate" ? 202 : 200;
    requireStatus(response.status, expectedStatus, "Incident action");
    if (decoded.actionId !== actionId) {
      throw new IncidentOperationsProtocolError(
        "Incident action response action identity drifted",
      );
    }
    requireInteraction(decoded.interaction, exact);
    return decoded;
  }

  async readAudit(request: IncidentAuditRequest = {}): Promise<IncidentAuditPage> {
    const exact = decodeIncidentAuditRequest(structuredClone(request));
    const response = await this.#get(incidentAuditPath(exact));
    const decoded = await decodeJson(
      response,
      decodeIncidentAuditApiResponse,
      "Incident audit response",
    );
    if (hasError(decoded)) {
      return throwExactApiError(response.status, decoded.error, auditErrorStatus);
    }
    requireStatus(response.status, 200, "Incident audit");
    return decoded;
  }

  #get(path: string): Promise<Response> {
    return this.#fetch(this.#url(path), {
      headers: { accept: "application/json" },
    });
  }

  #url(path: string): URL {
    return new URL(path, this.#origin);
  }
}

type ApiError = Readonly<{ code: string; message: string }>;
type ErrorStatus = Readonly<Record<string, number>>;

const listErrorStatus: ErrorStatus = {
  invalidRequest: 400,
  methodNotAllowed: 405,
  forbidden: 403,
  incidentSnapshotUnavailable: 503,
  internalFailure: 500,
};
const detailErrorStatus: ErrorStatus = { ...listErrorStatus, notFound: 404, instanceDeleted: 410 };
const actionErrorStatus: ErrorStatus = {
  invalidRequest: 400,
  methodNotAllowed: 405,
  unsupportedMediaType: 415,
  payloadTooLarge: 413,
  conflict: 409,
  cancelUnderway: 409,
  forbidden: 403,
  notFound: 404,
  instanceDeleted: 410,
  incidentSnapshotUnavailable: 503,
  internalFailure: 500,
};
/** Also that of the history losses. */
const auditErrorStatus: ErrorStatus = {
  invalidRequest: 400,
  methodNotAllowed: 405,
  forbidden: 403,
  operatorNeeded: 503,
  internalFailure: 500,
};
const failingErrorStatus: ErrorStatus = { ...auditErrorStatus, engineUnanswered: 503 };

const releaseErrorStatus: ErrorStatus = { ...auditErrorStatus, unsupportedMediaType: 415, payloadTooLarge: 413, conflict: 409, engineUnanswered: 503 };
const deletionErrorStatus: ErrorStatus = { ...auditErrorStatus, unsupportedMediaType: 415, payloadTooLarge: 413, conflict: 409, deletionNotAvailable: 409 };

function hasError(value: unknown): value is Readonly<{ error: ApiError }> {
  return value !== null && typeof value === "object" && Object.hasOwn(value, "error");
}

function throwExactApiError(
  status: number,
  error: ApiError,
  expectedStatuses: ErrorStatus,
): never {
  if (expectedStatuses[error.code] !== status) {
    throw new IncidentOperationsProtocolError(
      `Incident API status ${status} disagrees with error ${error.code}`,
    );
  }
  throw new IncidentOperationsApiError(status, error.code as IncidentOperationsApiError["code"], error.message);
}

function requireStatus(actual: number, expected: number, label: string): void {
  if (actual !== expected) {
    throw new IncidentOperationsProtocolError(
      `${label} HTTP status ${actual} must be ${expected}`,
    );
  }
}

async function decodeJson<Result>(
  response: Response,
  decoder: (value: unknown) => Result,
  label: string,
): Promise<Result> {
  const mediaType = response.headers.get("content-type")?.split(";", 1)[0]?.trim().toLowerCase();
  if (mediaType !== "application/json") {
    throw new IncidentOperationsProtocolError(`${label} has an unexpected media type`);
  }
  try {
    const bytes = new Uint8Array(await response.arrayBuffer());
    return decoder(parseWireJson(bytes));
  } catch (cause: unknown) {
    if (cause instanceof IncidentOperationsProtocolError) throw cause;
    throw new IncidentOperationsProtocolError(`${label} violates the public contract`, { cause });
  }
}

function requireInteraction(
  actual: IncidentActionRequest,
  expected: IncidentActionRequest,
): void {
  if (actual.kind === "releaseHeldStep" && expected.kind === "releaseHeldStep") {
    if (JSON.stringify(actual) !== JSON.stringify(expected)) {
      throw new IncidentOperationsProtocolError("Incident action response held step identity drifted");
    }
    return;
  }
  if (actual.kind === "cancelInstance" && expected.kind === "cancelInstance") {
    if (actual.processInstanceId !== expected.processInstanceId) {
      throw new IncidentOperationsProtocolError("Incident action response Process identity drifted");
    }
    return;
  }
  if (actual.kind !== expected.kind || !("incidentId" in actual) || !("incidentId" in expected)) {
    throw new IncidentOperationsProtocolError("Incident action response interaction drifted");
  }
  requireIncidentIdentity(actual.incidentId, expected.incidentId, "Incident action response");
  if (
    actual.kind === "cancelIncidentProcess" &&
    expected.kind === "cancelIncidentProcess" &&
    actual.processInstanceId !== expected.processInstanceId
  ) {
    throw new IncidentOperationsProtocolError("Incident action response Process identity drifted");
  }
}

function requireIncidentIdentity(
  actual: PublicEffectIncidentId,
  expected: PublicEffectIncidentId,
  label: string,
): void {
  if (
    actual.generation !== expected.generation ||
    actual.effectId.processInstanceId !== expected.effectId.processInstanceId ||
    actual.effectId.elementId !== expected.effectId.elementId ||
    actual.effectId.activation !== expected.effectId.activation
  ) {
    throw new IncidentOperationsProtocolError(`${label} incident identity drifted`);
  }
}
