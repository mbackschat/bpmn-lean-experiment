import {
  readOwn,
  requireExactKeys,
  requireNonemptyString,
  requireObject,
  requirePositiveSafeInteger,
} from "./decoder-primitives.js";
import { decodeCanonicalUtcInstant } from "./canonical-instant.js";
import { decodeInstanceBusinessKey, decodeSearchedBusinessKey } from "./instance-business-keys.js";
import { decodePublicProcessInstanceIdentity } from "./process-instance-identity-decoder.js";
import type {
  ListedInstanceBusinessKeys,
  ListedInstanceStarter,
  ProcessInstanceSearchPage,
  ProcessInstanceSearchRequest,
  ReleasedProcessInstance,
} from "./process-instance-search.js";

const requestFields = new Set([
  "businessKey",
  "cursor",
  "limit",
  "processId",
  "processInstanceId",
  "sourceSha256",
  "version",
]);
const lowercaseSha256 = /^[0-9a-f]{64}$/u;
const opaqueCursor = /^v1\.[A-Za-z0-9_-]+$/u;

/** Decodes the closed optional exact-filter request without adding defaults. */
export function decodeProcessInstanceSearchRequest(
  value: unknown,
): ProcessInstanceSearchRequest {
  requireObject(value, "process instance search request");
  requireKnownRequestFields(value);
  return {
    ...(Object.hasOwn(value, "processInstanceId")
      ? {
          processInstanceId: requireNonemptyString(
            readOwn(value, "processInstanceId"),
            "process instance search request.processInstanceId",
          ),
        }
      : {}),
    ...(Object.hasOwn(value, "processId")
      ? {
          processId: requireNonemptyString(
            readOwn(value, "processId"),
            "process instance search request.processId",
          ),
        }
      : {}),
    ...(Object.hasOwn(value, "version")
      ? { version: decodePositiveSafeInteger(readOwn(value, "version"), "version") }
      : {}),
    ...(Object.hasOwn(value, "sourceSha256")
      ? { sourceSha256: decodeSourceSha256(readOwn(value, "sourceSha256")) }
      : {}),
    ...(Object.hasOwn(value, "businessKey")
      ? { businessKey: decodeSearchedBusinessKey(readOwn(value, "businessKey")) }
      : {}),
    ...(Object.hasOwn(value, "cursor")
      ? { cursor: decodeOpaqueCursor(readOwn(value, "cursor"), "cursor") }
      : {}),
    ...(Object.hasOwn(value, "limit")
      ? { limit: decodeLimit(readOwn(value, "limit")) }
      : {}),
  };
}

/** Decodes one closed page and rejects private fields at every nested level. */
export function decodeProcessInstanceSearchPage(
  value: unknown,
): ProcessInstanceSearchPage {
  requireObject(value, "process instance search page");
  const hasKeys = Object.hasOwn(value, "businessKeys");
  const hasStarters = Object.hasOwn(value, "startedBy");
  const lacksNames = Object.hasOwn(value, "unnamed");
  requireExactKeys(value, "process instance search page", [
    ...(hasKeys ? ["businessKeys"] : []),
    "instances",
    "nextCursor",
    "released",
    ...(hasStarters ? ["startedBy"] : []),
    "takenUp",
    ...(lacksNames ? ["unnamed"] : []),
  ]);
  const instances = readOwn(value, "instances");
  if (!Array.isArray(instances)) {
    throw new TypeError("process instance search page.instances must be an array");
  }
  const nextCursor = readOwn(value, "nextCursor");
  const takenUp = readOwn(value, "takenUp");
  const decoded = Array.from(instances, (instance, index) =>
    decodePublicProcessInstanceIdentity(instance, `process instance search page.instances[${index}]`));
  const listed = new Set(decoded.map(({ processInstanceId }) => processInstanceId));
  if (!Array.isArray(takenUp) || new Set(takenUp).size !== takenUp.length || !takenUp.every((id) => listed.has(id))) {
    throw new TypeError("process instance search page.takenUp must name instances of the page, each once");
  }
  const releasedValue = readOwn(value, "released");
  if (!Array.isArray(releasedValue)) throw new TypeError("process instance search page.released must be an array");
  const released = Array.from(releasedValue, (entry, index) => decodeReleased(entry, `process instance search page.released[${index}]`));
  const releasedIds = released.map(({ processInstanceId }) => processInstanceId);
  if (new Set(releasedIds).size !== releasedIds.length || !releasedIds.every((id) => listed.has(id))) {
    throw new TypeError("process instance search page.released must name instances of the page, each once");
  }
  return {
    instances: decoded,
    takenUp: [...takenUp],
    released,
    ...(hasKeys ? { businessKeys: decodeListedBusinessKeys(readOwn(value, "businessKeys"), listed) } : {}),
    ...(hasStarters ? { startedBy: decodeListedStarters(readOwn(value, "startedBy"), listed) } : {}),
    ...(lacksNames ? { unnamed: requirePositiveSafeInteger(readOwn(value, "unnamed"), "process instance search page.unnamed") } : {}),
    nextCursor: nextCursor === null
      ? null
      : decodeOpaqueCursor(nextCursor, "process instance search page.nextCursor"),
  };
}

function decodeListedBusinessKeys(value: unknown, listed: ReadonlySet<string>): readonly ListedInstanceBusinessKeys[] {
  const label = "process instance search page.businessKeys";
  if (!Array.isArray(value)) throw new TypeError(`${label} must be an array`);
  const keys = Array.from(value, (entry, index) => {
    const own = `${label}[${index}]`;
    requireObject(entry, own);
    const members = (["businessKey", "called"] as const).filter((member) => Object.hasOwn(entry, member));
    requireExactKeys(entry, own, [...members, "processInstanceId"]);
    if (members.length === 0) throw new TypeError(`${own} must name a key`);
    return {
      processInstanceId: requireNonemptyString(readOwn(entry, "processInstanceId"), `${own}.processInstanceId`),
      ...(members.includes("businessKey") ? { businessKey: requireNonemptyString(readOwn(entry, "businessKey"), `${own}.businessKey`) } : {}),
      ...(members.includes("called") ? { called: decodeInstanceBusinessKey(readOwn(entry, "called"), `${own}.called`) } : {}),
    };
  });
  const ids = keys.map(({ processInstanceId }) => processInstanceId);
  if (new Set(ids).size !== ids.length || !ids.every((id) => listed.has(id))) {
    throw new TypeError(`${label} must name instances of the page, each once`);
  }
  return keys;
}

function decodeListedStarters(value: unknown, listed: ReadonlySet<string>): readonly ListedInstanceStarter[] {
  const label = "process instance search page.startedBy";
  if (!Array.isArray(value)) throw new TypeError(`${label} must be an array`);
  const starters = Array.from(value, (entry, index) => {
    const own = `${label}[${index}]`;
    requireObject(entry, own);
    requireExactKeys(entry, own, ["person", "processInstanceId"]);
    const person = readOwn(entry, "person");
    return {
      processInstanceId: requireNonemptyString(readOwn(entry, "processInstanceId"), `${own}.processInstanceId`),
      person: person === null ? null : requireNonemptyString(person, `${own}.person`),
    };
  });
  const ids = starters.map(({ processInstanceId }) => processInstanceId);
  if (new Set(ids).size !== ids.length || !ids.every((id) => listed.has(id))) {
    throw new TypeError(`${label} must name instances of the page, each once`);
  }
  return starters;
}

function decodeReleased(value: unknown, label: string): ReleasedProcessInstance {
  requireObject(value, label);
  requireExactKeys(value, label, ["lastReadAt", "processInstanceId", "releasedAt"]);
  const lastReadAt = readOwn(value, "lastReadAt");
  return {
    processInstanceId: requireNonemptyString(readOwn(value, "processInstanceId"), `${label}.processInstanceId`),
    releasedAt: decodeCanonicalUtcInstant(readOwn(value, "releasedAt"), `${label}.releasedAt`),
    lastReadAt: lastReadAt === null ? null : decodeCanonicalUtcInstant(lastReadAt, `${label}.lastReadAt`),
  };
}

/** Validates the public syntax while leaving the cursor payload opaque. */
export function decodeOpaqueProcessInstanceSearchCursor(
  value: unknown,
  label = "cursor",
): string {
  return decodeOpaqueCursor(value, label);
}

function requireKnownRequestFields(value: object): void {
  for (const key of Reflect.ownKeys(value)) {
    if (typeof key !== "string" || !requestFields.has(key)) {
      throw new TypeError("process instance search request contains an unknown field");
    }
  }
}

function decodePositiveSafeInteger(value: unknown, label: string): number {
  if (typeof value !== "number" || !Number.isSafeInteger(value) || value <= 0) {
    throw new TypeError(
      `process instance search request.${label} must be a positive safe integer`,
    );
  }
  return value;
}

function decodeSourceSha256(value: unknown): string {
  if (typeof value !== "string" || !lowercaseSha256.test(value)) {
    throw new TypeError(
      "process instance search request.sourceSha256 must be a lowercase SHA-256 digest",
    );
  }
  return value;
}

function decodeOpaqueCursor(value: unknown, label: string): string {
  if (typeof value !== "string" || !opaqueCursor.test(value)) {
    throw new TypeError(`${label} must be an opaque versioned cursor`);
  }
  return value;
}

function decodeLimit(value: unknown): number {
  if (
    typeof value !== "number" ||
    !Number.isSafeInteger(value) ||
    value < 1 ||
    value > 100
  ) {
    throw new TypeError(
      "process instance search request.limit must be an integer from 1 through 100",
    );
  }
  return value;
}
