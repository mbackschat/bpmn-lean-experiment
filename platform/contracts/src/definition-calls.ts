import { decodeCalledProcess } from "./called-process.js";
import type { PublicCalledProcess } from "./called-process.js";
import { decodeDeployedDefinitionVersion } from "./deployed-definition-decoder.js";
import type { DeployedDefinitionVersion } from "./definitions.js";
import {
  readOwn,
  requireArray,
  requireExactKeys,
  requireListKeys,
  requireNonemptyString,
  requireObject,
  requireNonnegativeSafeInteger,
  requirePositiveSafeInteger,
} from "./decoder-primitives.js";
import { requireBoolean } from "./work-task-snapshot-decoders.js";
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

/**
 * A process of another file that a version calls, itself or through others: the way to it, from the first called process on, and the
 * process of the version's own file that makes the call. `available` is its newest number where that is later.
 */
export type PublicCalledVersion = Readonly<{ caller: PublicProcessVersion; path: readonly PublicProcessVersion[]; available: number | null }>;

/** What deploying a version's file again as it is would change: the versions of `processId` that it reaches now, and the ones it would reach. */
export type PublicCallChange = Readonly<{ processId: string; from: readonly number[]; to: readonly number[] }>;

/** One file to deploy again, by the process that is meant and the process that the file is listed under. */
export type PublicDeploymentStep = Readonly<{ processId: string; file: string }>;

/**
 * Why no deployment brings everything up to date: the file listed under `calledFrom` calls `processId`, which comes with the file listed
 * under `file`, and that one calls the first, itself or through others. Each deployment of either leaves the other behind until
 * `processId` has a file of its own.
 */
export type PublicFileCycle = Readonly<{ processId: string; file: string; calledFrom: string }>;

/** The files to deploy in this order until a version reaches the newest of everything, each once; none where it does, or where a `cycle` prevents it. */
export type PublicDeploymentSteps = PublicPart<PublicDeploymentStep> & Readonly<{
  cycle: PublicFileCycle | null;
  /** Only where the record of a version on the way is damaged: then neither what would change nor what to deploy is known. */
  isUnknown?: true;
}>;

/** What deploying again would change and in which order; both are empty where the version already calls the newest of all. */
export type PublicCallUpdate = Readonly<{ changes: PublicPart<PublicCallChange>; steps: PublicDeploymentSteps }>;

/** The version of a process that new starts use, which calls a process of the file asked about; with its update where it calls an older one of it. */
export type PublicCallerInForce = PublicCallUpdate & Readonly<{ caller: PublicProcessVersion; path: readonly PublicProcessVersion[]; available: number | null }>;

/** How many callers this part lacks because the record of their calls is damaged; absent without any. The totals count them. */
type UnnamedCallers = { unnamed?: number };

/** Those behind come first, then by name; `total` and `behind` count all, listed or not. `nextCursor` asks `definitionCallersPath` for the next ones. */
export type PublicCallersInForce = Readonly<{ listed: readonly PublicCallerInForce[]; total: number; behind: number; nextCursor: string | null } & UnnamedCallers>;

/** Why the engine did not take a version. `evidence` is told of a pending one, with what to do; a refusal for good has its code alone. */
export type PublicVersionRefusal = Readonly<{ code: string; evidence: string | null }>;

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
  /** There where a pending version does not come into use by itself, since a record that it needs first cannot be read: its own, an earlier one's or one of another process. */
  needsOperator?: true;
  /** Why the engine refused the version for good, or a pending one when it was last asked, for what that one calls. A deployment can end the latter. */
  refusal: PublicVersionRefusal | null;
  /** For a pending version, the pending versions of other files that wait for it. */
  pendingCallers: PublicPart<PublicUpload>;
  /**
   * False for a version from before the platform kept the processes of a file, where the file cannot be read any more: if it holds a second
   * process, neither its number nor who calls it is told.
   */
  areProcessesKnown: boolean;
  /** The engine's numbers of the processes of the file; empty where they were not kept, as for a version from before they were. */
  numbers: readonly Readonly<{ processId: string; version: number; newest: number }>[];
  /** What the version calls; `null` where the engine lost it. */
  calls: PublicPart<PublicCalledVersion> & PublicCallUpdate | null;
  callersInForce: PublicCallersInForce;
  olderCallers: PublicPart<PublicOlderCaller> & Readonly<UnnamedCallers>;
}>;

/** A further part of `callersInForce` of a version's calls. */
export type DefinitionCallersResponse = Pick<DefinitionCallsResponse, "processId" | "version" | "callersInForce">;

/** Public endpoint of what one exact version calls and who calls it. */
export function definitionCallsPath(processId: string, version: number): string {
  return `${definitionVersionPath(processId, version)}/calls`;
}

/** Public endpoint of all callers in force of the processes of one version's file, from `cursor` on. */
export function definitionCallersPath(processId: string, version: number, cursor: string | null = null): string {
  return `${definitionCallsPath(processId, version)}/callers-in-force${cursor === null ? "" : `?cursor=${encodeURIComponent(cursor)}`}`;
}

/** The version whose file brought `called` into the program of another one, `null` where the platform does not have that file. */
export type CalledDefinitionResponse = Readonly<{ called: PublicCalledProcess; definition: DeployedDefinitionVersion | null }>;

/** Public endpoint of the version whose file brought `called`, which the engine names with a step, into the program of the version `processId`, `version`. */
export function calledDefinitionPath(processId: string, version: number, called: PublicCalledProcess): string {
  const { processId: calledId, version: number, sourceSha256 } = decodeCalledProcess(called, "called process");
  return `${definitionCallsPath(processId, version)}/${encodeURIComponent(calledId)}/${String(number)}/${sourceSha256}`;
}

export function decodeCalledDefinitionResponse(value: unknown): CalledDefinitionResponse {
  const label = "called definition";
  requireObject(value, label);
  requireExactKeys(value, label, ["called", "definition"]);
  const called = decodeCalledProcess(readOwn(value, "called"), `${label}.called`);
  const stored = readOwn(value, "definition");
  const definition = stored === null ? null : decodeDeployedDefinitionVersion(stored, `${label}.definition`);
  if (definition !== null && definition.source.sha256 !== called.sourceSha256) throw new TypeError(`${label}.definition must have the file of the called process`);
  return { called, definition };
}

const opaqueCursor = /^v1\.[A-Za-z0-9_-]+$/u;

export function decodeDefinitionCallersCursor(value: unknown): string {
  if (typeof value !== "string" || !opaqueCursor.test(value)) throw new TypeError("the cursor must be one that an answer gave");
  return value;
}

export function decodeDefinitionCallersResponse(value: unknown): DefinitionCallersResponse {
  requireObject(value, "callers");
  requireExactKeys(value, "callers", ["callersInForce", "processId", "version"]);
  return { ...decodeNumber(value, "callers"), callersInForce: decodeCallersInForce(readOwn(value, "callersInForce")) };
}

export function decodeDefinitionCallsResponse(value: unknown): DefinitionCallsResponse {
  requireObject(value, "calls");
  const needsOperator = Object.hasOwn(value, "needsOperator");
  requireExactKeys(value, "calls", ["areProcessesKnown", "callersInForce", "calls", "numbers", "olderCallers", "pendingCallers", "processId", "refusal", "state", "version", "waitsFor", ...needsOperator ? ["needsOperator"] : []]);
  const calls = readOwn(value, "calls");
  if (needsOperator && (readOwn(value, "needsOperator") !== true || readOwn(value, "state") !== DefinitionEngineState.Pending)) throw new TypeError("calls.needsOperator is there for a pending version alone");
  return {
    ...decodeNumber(value, "calls"),
    state: decodeState(readOwn(value, "state")),
    waitsFor: decodeWait(readOwn(value, "waitsFor")),
    ...needsOperator ? { needsOperator } : {},
    refusal: decodeRefusal(readOwn(value, "refusal")),
    pendingCallers: decodePart(readOwn(value, "pendingCallers"), "pendingCallers", (entry, label) => {
      requireExactKeys(entry, label, ["processId", "version"]);
      return decodeNumber(entry, label);
    }),
    areProcessesKnown: requireBoolean(readOwn(value, "areProcessesKnown"), "areProcessesKnown"),
    numbers: requireArray(readOwn(value, "numbers"), "numbers").map((entry, index) => {
      const label = `numbers[${String(index)}]`;
      requireObject(entry, label);
      requireExactKeys(entry, label, ["newest", "processId", "version"]);
      return { ...decodeNumber(entry, label), newest: requirePositiveSafeInteger(readOwn(entry, "newest"), `${label}.newest`) };
    }),
    calls: calls === null ? null : decodeCalls(calls),
    callersInForce: decodeCallersInForce(readOwn(value, "callersInForce")),
    olderCallers: decodeOlderCallers(readOwn(value, "olderCallers")),
  };
}

function decodeOlderCallers(value: unknown): DefinitionCallsResponse["olderCallers"] {
  requireObject(value, "olderCallers");
  const unnamed = requireListKeys(value, "olderCallers", ["listed", "more"]);
  return {
    ...decodePart({ listed: readOwn(value, "listed"), more: readOwn(value, "more") }, "olderCallers", (entry, label) => {
      requireExactKeys(entry, label, ["called", "caller"]);
      return { caller: decodeProcessVersion(readOwn(entry, "caller"), `${label}.caller`), called: decodeVersions(readOwn(entry, "called"), `${label}.called`) };
    }),
    ...unnamed,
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

function decodeRefusal(value: unknown): PublicVersionRefusal | null {
  if (value === null) return null;
  requireObject(value, "refusal");
  requireExactKeys(value, "refusal", ["code", "evidence"]);
  const evidence = readOwn(value, "evidence");
  return { code: requireNonemptyString(readOwn(value, "code"), "refusal.code"), evidence: evidence === null ? null : requireNonemptyString(evidence, "refusal.evidence") };
}

function decodeCallersInForce(value: unknown): PublicCallersInForce {
  const label = "callersInForce";
  requireObject(value, label);
  const unnamed = requireListKeys(value, label, ["behind", "listed", "nextCursor", "total"]);
  const nextCursor = readOwn(value, "nextCursor");
  return {
    listed: decodeEntries(readOwn(value, "listed"), label, decodeCaller),
    total: requireNonnegativeSafeInteger(readOwn(value, "total"), `${label}.total`),
    behind: requireNonnegativeSafeInteger(readOwn(value, "behind"), `${label}.behind`),
    nextCursor: nextCursor === null ? null : decodeDefinitionCallersCursor(nextCursor),
    ...unnamed,
  };
}

function decodeCalls(value: unknown): NonNullable<DefinitionCallsResponse["calls"]> {
  requireObject(value, "calls.calls");
  requireExactKeys(value, "calls.calls", ["changes", "listed", "more", "steps"]);
  const { listed, more } = decodePart({ listed: readOwn(value, "listed"), more: readOwn(value, "more") }, "calls.calls", (entry, label) => {
    requireExactKeys(entry, label, ["available", "caller", "path"]);
    return decodeWay(entry, label);
  });
  return { listed, more, ...decodeUpdate(value, "calls.calls") };
}

function decodeCaller(entry: object, label: string): PublicCallerInForce {
  requireExactKeys(entry, label, ["available", "caller", "changes", "path", "steps"]);
  return { ...decodeWay(entry, label), ...decodeUpdate(entry, label) };
}

function decodeWay(entry: object, label: string): PublicCalledVersion {
  const available = readOwn(entry, "available");
  const path = decodeVersions(readOwn(entry, "path"), `${label}.path`);
  if (path.length === 0) throw new TypeError(`${label}.path must not be empty`);
  return { caller: decodeProcessVersion(readOwn(entry, "caller"), `${label}.caller`), path, available: available === null ? null : requirePositiveSafeInteger(available, `${label}.available`) };
}

const decodeUpdate = (entry: object, label: string): PublicCallUpdate =>
  ({ changes: decodeChanges(readOwn(entry, "changes"), `${label}.changes`), steps: decodeSteps(readOwn(entry, "steps"), `${label}.steps`) });

function decodeChanges(value: unknown, label: string): PublicPart<PublicCallChange> {
  return decodePart(value, label, (change, where) => {
    requireExactKeys(change, where, ["from", "processId", "to"]);
    const numbers = (name: string): readonly number[] =>
      requireArray(readOwn(change, name), `${where}.${name}`).map((number) => requirePositiveSafeInteger(number, `${where}.${name}`));
    return { processId: requireNonemptyString(readOwn(change, "processId"), `${where}.processId`), from: numbers("from"), to: numbers("to") };
  });
}

function decodeSteps(value: unknown, label: string): PublicDeploymentSteps {
  requireObject(value, label);
  const isUnknown = Object.hasOwn(value, "isUnknown");
  requireExactKeys(value, label, isUnknown ? ["cycle", "isUnknown", "listed", "more"] : ["cycle", "listed", "more"]);
  const cycle = readOwn(value, "cycle");
  const name = (entry: object, member: string, where: string): string => requireNonemptyString(readOwn(entry, member), `${where}.${member}`);
  const { listed, more } = decodePart({ listed: readOwn(value, "listed"), more: readOwn(value, "more") }, label, (step, where) => {
    requireExactKeys(step, where, ["file", "processId"]);
    return { processId: name(step, "processId", where), file: name(step, "file", where) };
  });
  if (isUnknown && (readOwn(value, "isUnknown") !== true || cycle !== null || listed.length + more > 0)) throw new TypeError(`${label}.isUnknown contradicts the steps`);
  if (cycle === null) return { listed, more, cycle, ...isUnknown ? { isUnknown } : {} };
  const where = `${label}.cycle`;
  requireObject(cycle, where);
  requireExactKeys(cycle, where, ["calledFrom", "file", "processId"]);
  return { listed, more, cycle: { processId: name(cycle, "processId", where), file: name(cycle, "file", where), calledFrom: name(cycle, "calledFrom", where) } };
}

function decodePart<Entry>(value: unknown, label: string, decode: (entry: object, label: string) => Entry): PublicPart<Entry> {
  requireObject(value, label);
  requireExactKeys(value, label, ["listed", "more"]);
  return { listed: decodeEntries(readOwn(value, "listed"), label, decode), more: requireNonnegativeSafeInteger(readOwn(value, "more"), `${label}.more`) };
}

function decodeEntries<Entry>(value: unknown, label: string, decode: (entry: object, label: string) => Entry): readonly Entry[] {
  return requireArray(value, `${label}.listed`).map((entry, index) => {
    const where = `${label}.listed[${String(index)}]`;
    requireObject(entry, where);
    return decode(entry, where);
  });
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
