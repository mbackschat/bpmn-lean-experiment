import {
  readOwn,
  requireArray,
  requireExactKeys,
  requireNonemptyString,
  requireObject,
  requireNonnegativeSafeInteger,
  requirePositiveSafeInteger,
} from "./decoder-primitives.js";
import { definitionVersionPath } from "./definition-routes.js";

/**
 * A process version by the engine's number, which counts every deployment that contains the process, with the version of a file sent to
 * this platform that it came with; `null` where this platform does not know that file.
 */
export type PublicProcessVersion = Readonly<{
  processId: string;
  version: number;
  upload: PublicUpload | null;
}>;

export type PublicUpload = Readonly<{ processId: string; version: number }>;

/** At most `listed` of a list, and how many more there are. */
export type PublicPart<Entry> = Readonly<{ listed: readonly Entry[]; more: number }>;

/** A process that a version calls, itself or through others: the way to it, from the first called process on. `available` is its newest number where that is later. */
export type PublicCalledVersion = Readonly<{ path: readonly PublicProcessVersion[]; available: number | null }>;

/** What deploying a version's file again as it is would change: the versions of `processId` that it reaches now, and the ones it would reach. */
export type PublicCallChange = Readonly<{ processId: string; from: readonly number[]; to: readonly number[] }>;

/** One file to deploy again, by the process that is meant and the process that the file is listed under. */
export type PublicDeploymentStep = Readonly<{ processId: string; file: string }>;

/** What deploying again would change and in which order; both are empty where the version already calls the newest of all. */
export type PublicCallUpdate = Readonly<{ changes: PublicPart<PublicCallChange>; steps: PublicPart<PublicDeploymentStep> }>;

/** The version of a process that new starts use, which calls a process of the file asked about. */
export type PublicCallerInForce = PublicCallUpdate & Readonly<{ caller: PublicProcessVersion; path: readonly PublicProcessVersion[]; available: number | null }>;

/** An earlier version that a start can still name, with the versions that it calls of the file asked about. */
export type PublicOlderCaller = Readonly<{ caller: PublicProcessVersion; called: readonly PublicProcessVersion[] }>;

export const DefinitionEngineState = {
  Registered: "registered",
  /** The engine has not taken the version yet, and the platform asks for it again by itself. */
  Pending: "pending",
  Refused: "refused",
} as const;
export type DefinitionEngineState = typeof DefinitionEngineState[keyof typeof DefinitionEngineState];

/** Which versions of other files' processes one version calls for good, and who calls the processes of its file, in any version of them. */
export type DefinitionCallsResponse = Readonly<{
  processId: string;
  version: number;
  state: DefinitionEngineState;
  /** For a pending version, the called process of which an earlier sent file waits itself, and that file; `null` where none does. */
  waitsFor: Readonly<{ processId: string; file: string; version: number | null }> | null;
  /** The engine's numbers of the processes of the file; empty where they were not kept, as for a version from before they were. */
  numbers: readonly Readonly<{ processId: string; version: number; newest: number }>[];
  /** What the version calls; `null` where the engine lost it. */
  calls: PublicPart<PublicCalledVersion> & PublicCallUpdate | null;
  callersInForce: PublicPart<PublicCallerInForce>;
  olderCallers: PublicPart<PublicOlderCaller>;
}>;

/** Public endpoint of what one exact version calls and who calls it. */
export function definitionCallsPath(processId: string, version: number): string {
  return `${definitionVersionPath(processId, version)}/calls`;
}

export function decodeDefinitionCallsResponse(value: unknown): DefinitionCallsResponse {
  requireObject(value, "calls");
  requireExactKeys(value, "calls", ["callersInForce", "calls", "numbers", "olderCallers", "processId", "state", "version", "waitsFor"]);
  const calls = readOwn(value, "calls");
  return {
    ...decodeNumber(value, "calls"),
    state: decodeState(readOwn(value, "state")),
    waitsFor: decodeWait(readOwn(value, "waitsFor")),
    numbers: requireArray(readOwn(value, "numbers"), "numbers").map((entry, index) => {
      const label = `numbers[${String(index)}]`;
      requireObject(entry, label);
      requireExactKeys(entry, label, ["newest", "processId", "version"]);
      return { ...decodeNumber(entry, label), newest: requirePositiveSafeInteger(readOwn(entry, "newest"), `${label}.newest`) };
    }),
    calls: calls === null ? null : decodeCalls(calls),
    callersInForce: decodePart(readOwn(value, "callersInForce"), "callersInForce", decodeCaller),
    olderCallers: decodePart(readOwn(value, "olderCallers"), "olderCallers", (entry, label) => {
      requireExactKeys(entry, label, ["called", "caller"]);
      return { caller: decodeProcessVersion(readOwn(entry, "caller"), `${label}.caller`), called: decodeVersions(readOwn(entry, "called"), `${label}.called`) };
    }),
  };
}

function decodeState(value: unknown): DefinitionEngineState {
  const state = Object.values(DefinitionEngineState).find((known) => known === value);
  if (state === undefined) throw new TypeError("calls.state is unknown");
  return state;
}

function decodeWait(value: unknown): DefinitionCallsResponse["waitsFor"] {
  if (value === null) return null;
  requireObject(value, "waitsFor");
  requireExactKeys(value, "waitsFor", ["file", "processId", "version"]);
  const version = readOwn(value, "version");
  return {
    processId: requireNonemptyString(readOwn(value, "processId"), "waitsFor.processId"),
    file: requireNonemptyString(readOwn(value, "file"), "waitsFor.file"),
    version: version === null ? null : requirePositiveSafeInteger(version, "waitsFor.version"),
  };
}

function decodeCalls(value: unknown): NonNullable<DefinitionCallsResponse["calls"]> {
  requireObject(value, "calls.calls");
  requireExactKeys(value, "calls.calls", ["changes", "listed", "more", "steps"]);
  const { listed, more } = decodePart({ listed: readOwn(value, "listed"), more: readOwn(value, "more") }, "calls.calls", (entry, label) => {
    requireExactKeys(entry, label, ["available", "path"]);
    return decodeWay(entry, label);
  });
  return { listed, more, ...decodeUpdate(value, "calls.calls") };
}

function decodeCaller(entry: object, label: string): PublicCallerInForce {
  requireExactKeys(entry, label, ["available", "caller", "changes", "path", "steps"]);
  return { caller: decodeProcessVersion(readOwn(entry, "caller"), `${label}.caller`), ...decodeWay(entry, label), ...decodeUpdate(entry, label) };
}

function decodeWay(entry: object, label: string): PublicCalledVersion {
  const available = readOwn(entry, "available");
  const path = decodeVersions(readOwn(entry, "path"), `${label}.path`);
  if (path.length === 0) throw new TypeError(`${label}.path must not be empty`);
  return { path, available: available === null ? null : requirePositiveSafeInteger(available, `${label}.available`) };
}

function decodeUpdate(entry: object, label: string): PublicCallUpdate {
  return {
    changes: decodePart(readOwn(entry, "changes"), `${label}.changes`, (change, where) => {
      requireExactKeys(change, where, ["from", "processId", "to"]);
      const numbers = (name: string): readonly number[] =>
        requireArray(readOwn(change, name), `${where}.${name}`).map((number) => requirePositiveSafeInteger(number, `${where}.${name}`));
      return { processId: requireNonemptyString(readOwn(change, "processId"), `${where}.processId`), from: numbers("from"), to: numbers("to") };
    }),
    steps: decodePart(readOwn(entry, "steps"), `${label}.steps`, (step, where) => {
      requireExactKeys(step, where, ["file", "processId"]);
      return { processId: requireNonemptyString(readOwn(step, "processId"), `${where}.processId`), file: requireNonemptyString(readOwn(step, "file"), `${where}.file`) };
    }),
  };
}

function decodePart<Entry>(value: unknown, label: string, decode: (entry: object, label: string) => Entry): PublicPart<Entry> {
  requireObject(value, label);
  requireExactKeys(value, label, ["listed", "more"]);
  return {
    listed: requireArray(readOwn(value, "listed"), `${label}.listed`).map((entry, index) => {
      const where = `${label}.listed[${String(index)}]`;
      requireObject(entry, where);
      return decode(entry, where);
    }),
    more: requireNonnegativeSafeInteger(readOwn(value, "more"), `${label}.more`),
  };
}

const decodeVersions = (value: unknown, label: string): readonly PublicProcessVersion[] =>
  requireArray(value, label).map((entry, index) => decodeProcessVersion(entry, `${label}[${String(index)}]`));

function decodeProcessVersion(value: unknown, label: string): PublicProcessVersion {
  requireObject(value, label);
  requireExactKeys(value, label, ["processId", "upload", "version"]);
  const upload = readOwn(value, "upload");
  if (upload === null) return { ...decodeNumber(value, label), upload };
  requireObject(upload, `${label}.upload`);
  requireExactKeys(upload, `${label}.upload`, ["processId", "version"]);
  return { ...decodeNumber(value, label), upload: decodeNumber(upload, `${label}.upload`) };
}

function decodeNumber(value: object, label: string): PublicUpload {
  return {
    processId: requireNonemptyString(readOwn(value, "processId"), `${label}.processId`),
    version: requirePositiveSafeInteger(readOwn(value, "version"), `${label}.version`),
  };
}
