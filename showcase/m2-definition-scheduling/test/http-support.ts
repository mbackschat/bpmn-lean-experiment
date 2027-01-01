/** Strict HTTP-only support for the M2 definition-scheduling witness. */
import { setTimeout as delay } from "node:timers/promises";

import {
  DefinitionDeployStatus,
  DefinitionScheduleStatus,
  PublicApiErrorCode,
  decodeDefinitionDeployResult,
  decodeDefinitionSchedule,
  decodeDefinitionScheduleConflictErrorResponse,
  decodeDefinitionScheduleListResponse,
  decodeDefinitionScheduleOccurrenceListResponse,
  decodePublicApiErrorResponse,
  decodeTimerStartResponse,
  definitionScheduleOccurrencesPath,
  definitionSchedulePath,
  definitionSchedulesPath,
  definitionTimerStartPath,
  definitionsCollectionPath,
} from "@bpmn-lean/platform-contracts";
import { defaultAnswerLimitMs } from "@bpmn-lean/platform-server";
import type {
  DefinitionSchedule,
  DefinitionScheduleConflictErrorResponse,
  DefinitionScheduleListResponse,
  DefinitionScheduleOccurrenceListResponse,
  DeployedDefinitionVersion,
  PublicTimerStart,
} from "@bpmn-lean/platform-contracts";

/** Longer than the server takes for any answer: whoever breaks a request off before that never reads what a slow one tells. */
const httpDeadlineMs = defaultAnswerLimitMs + 5_000;

export type CapturedJson<Result> = Readonly<{
  status: number;
  text: string;
  value: Result;
}>;

export async function deployDefinition(
  origin: string,
  input: Readonly<{
    bytes: Uint8Array;
    sourceId: string;
    semanticProfile: string;
  }>,
): Promise<CapturedJson<DeployedDefinitionVersion>> {
  const url = new URL(definitionsCollectionPath(), origin);
  url.searchParams.set("sourceId", input.sourceId);
  url.searchParams.set("semanticProfile", input.semanticProfile);
  const captured = await requestJson(url, {
    method: "POST",
    headers: {
      accept: "application/json",
      "content-type": "application/bpmn+xml",
    },
    body: input.bytes.slice(),
  });
  if (captured.status !== 201) {
    throw new Error(`definition deployment returned HTTP ${captured.status}: ${captured.text}`);
  }
  const result = decodeDefinitionDeployResult(captured.json);
  if (result.status !== DefinitionDeployStatus.Deployed) {
    throw new Error(`definition deployment was rejected: ${captured.text}`);
  }
  return { status: captured.status, text: captured.text, value: result.definition };
}

/** Binds `scheduleId` to the occurrence due at `dueAt`, which the occurrences route must have listed. */
export function putDefinitionSchedule(
  origin: string,
  definition: DeployedDefinitionVersion,
  scheduleId: string,
  dueAt: string,
): Promise<CapturedJson<DefinitionSchedule>> {
  return requestSchedule(
    scheduleUrl(origin, definition, scheduleId),
    putInit(dueAt),
    [200, 201],
  );
}

/** A PUT the platform refuses: 409 when the identity or the occurrence is already bound, 422 for an unusable `dueAt`. */
export async function putDefinitionScheduleExpectingRefusal(
  origin: string,
  definition: DeployedDefinitionVersion,
  scheduleId: string,
  dueAt: string,
  expected: Readonly<{ status: 409 | 422 }>,
): Promise<CapturedJson<Readonly<{ error: Readonly<{ code: string; message: string }> }>>> {
  const captured = await requestJson(scheduleUrl(origin, definition, scheduleId), putInit(dueAt));
  requireStatus(captured, [expected.status]);
  return {
    status: captured.status,
    text: captured.text,
    value: decodePublicApiErrorResponse(captured.json, [
      PublicApiErrorCode.Conflict,
      PublicApiErrorCode.InvalidRequest,
    ]),
  };
}

/** The engine's occurrences of the version's Timer Start due at or after `from` (the server's now by default). */
export async function listScheduleOccurrences(
  origin: string,
  definition: DeployedDefinitionVersion,
  query: Readonly<{ from?: string; limit?: number }> = {},
): Promise<CapturedJson<DefinitionScheduleOccurrenceListResponse>> {
  const url = new URL(
    definitionScheduleOccurrencesPath(definition.processId, definition.version),
    origin,
  );
  if (query.from !== undefined) {
    url.searchParams.set("from", query.from);
  }
  if (query.limit !== undefined) {
    url.searchParams.set("limit", String(query.limit));
  }
  const captured = await requestJson(url, { headers: { accept: "application/json" } });
  requireStatus(captured, [200]);
  return {
    status: captured.status,
    text: captured.text,
    value: decodeDefinitionScheduleOccurrenceListResponse(captured.json),
  };
}

/** The states an entry no longer leaves. */
const settledStatuses: ReadonlySet<DefinitionSchedule["status"]> = new Set([
  DefinitionScheduleStatus.Started, DefinitionScheduleStatus.Refused, DefinitionScheduleStatus.Missed, DefinitionScheduleStatus.Cancelled,
]);

/**
 * Does `work`, whose calls have to be over before its date has come, with a listed date of a repeating Timer start. Where it fails and
 * the date has come meanwhile, as on a machine under load, that says nothing of the product: `work` is done anew with a later date,
 * twice as far ahead, once what it left has settled. A failure before the date is one. `attempt` tells the IDs of one date from those of another.
 */
export async function withDateAhead<Result>(
  origin: string,
  definition: DeployedDefinitionVersion,
  work: (dueAt: string, attempt: number) => Promise<Result>,
): Promise<Result> {
  for (let attempt = 1, aheadMs = 3_000; ; attempt += 1, aheadMs *= 2) {
    const { value: { occurrences: [next] } } = await listScheduleOccurrences(origin, definition, { from: new Date(Date.now() + aheadMs).toISOString(), limit: 1 });
    if (next === undefined) throw new Error("the Timer start of the version does not repeat");
    try {
      return await work(next.dueAt, attempt);
    } catch (error: unknown) {
      if (attempt === 5 || Date.now() < Date.parse(next.dueAt)) throw error;
    }
    for (const endsAt = Date.now() + httpDeadlineMs; ; await delay(100)) {
      const { value: { schedules } } = await listDefinitionSchedules(origin, definition);
      if (schedules.every(({ status }) => settledStatuses.has(status))) break;
      if (Date.now() >= endsAt) throw new Error(`what was planned for ${next.dueAt} did not settle: ${JSON.stringify(schedules)}`);
    }
  }
}

export async function getTimerStart(
  origin: string,
  definition: DeployedDefinitionVersion,
): Promise<PublicTimerStart> {
  const captured = await requestJson(
    new URL(definitionTimerStartPath(definition.processId, definition.version), origin),
    { headers: { accept: "application/json" } },
  );
  requireStatus(captured, [200]);
  return decodeTimerStartResponse(captured.json).timerStart;
}

export function getDefinitionSchedule(
  origin: string,
  definition: DeployedDefinitionVersion,
  scheduleId: string,
): Promise<CapturedJson<DefinitionSchedule>> {
  return requestSchedule(
    new URL(definitionSchedulePath(
      definition.processId,
      definition.version,
      scheduleId,
    ), origin),
    { headers: { accept: "application/json" } },
    [200],
  );
}

export async function listDefinitionSchedules(
  origin: string,
  definition: DeployedDefinitionVersion,
): Promise<CapturedJson<DefinitionScheduleListResponse>> {
  const captured = await requestJson(
    new URL(definitionSchedulesPath(
      definition.processId,
      definition.version,
    ), origin),
    { headers: { accept: "application/json" } },
  );
  requireStatus(captured, [200]);
  return {
    status: captured.status,
    text: captured.text,
    value: decodeDefinitionScheduleListResponse(captured.json),
  };
}

export function deleteDefinitionSchedule(
  origin: string,
  definition: DeployedDefinitionVersion,
  scheduleId: string,
): Promise<CapturedJson<DefinitionSchedule>> {
  return requestSchedule(
    new URL(definitionSchedulePath(
      definition.processId,
      definition.version,
      scheduleId,
    ), origin),
    { method: "DELETE", headers: { accept: "application/json" } },
    [200],
  );
}

export async function deleteDefinitionScheduleExpectingConflict(
  origin: string,
  definition: DeployedDefinitionVersion,
  scheduleId: string,
): Promise<CapturedJson<DefinitionScheduleConflictErrorResponse>> {
  const captured = await requestJson(
    new URL(definitionSchedulePath(
      definition.processId,
      definition.version,
      scheduleId,
    ), origin),
    { method: "DELETE", headers: { accept: "application/json" } },
  );
  requireStatus(captured, [409]);
  return {
    status: captured.status,
    text: captured.text,
    value: decodeDefinitionScheduleConflictErrorResponse(captured.json),
  };
}

function scheduleUrl(
  origin: string,
  definition: DeployedDefinitionVersion,
  scheduleId: string,
): URL {
  return new URL(definitionSchedulePath(definition.processId, definition.version, scheduleId), origin);
}

function putInit(dueAt: string): RequestInit {
  return {
    method: "PUT",
    headers: { accept: "application/json", "content-type": "application/json" },
    body: JSON.stringify({ dueAt }),
  };
}

async function requestSchedule(
  url: URL,
  init: RequestInit,
  expectedStatuses: readonly number[],
): Promise<CapturedJson<DefinitionSchedule>> {
  const captured = await requestJson(url, init);
  requireStatus(captured, expectedStatuses);
  return {
    status: captured.status,
    text: captured.text,
    value: decodeDefinitionSchedule(captured.json),
  };
}

async function requestJson(
  url: URL,
  init: RequestInit,
): Promise<Readonly<{ status: number; text: string; json: unknown }>> {
  const response = await fetch(url, {
    ...init,
    signal: AbortSignal.timeout(httpDeadlineMs),
  });
  const mediaType = response.headers.get("content-type")
    ?.split(";", 1)[0]
    ?.trim()
    .toLowerCase();
  if (mediaType !== "application/json") {
    throw new TypeError(`HTTP ${response.status} returned ${mediaType ?? "no media type"}`);
  }
  const text = await response.text();
  let json: unknown;
  try {
    json = JSON.parse(text) as unknown;
  } catch (cause: unknown) {
    throw new TypeError(`HTTP ${response.status} returned malformed JSON`, { cause });
  }
  return { status: response.status, text, json };
}

function requireStatus(
  captured: Readonly<{ status: number; text: string }>,
  expected: readonly number[],
): void {
  if (!expected.includes(captured.status)) {
    throw new Error(
      `expected HTTP ${expected.join(" or ")}, received ${captured.status}: ${captured.text}`,
    );
  }
}
