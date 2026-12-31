import type { DefinitionCall, EngineNumberedProcess, RegisteredDefinition } from "@bpmn-lean/platform-engine-gateway";

import { DamagedEntryKind, UndecodableValueError, parseStoredJson } from "@bpmn-lean/platform-contracts";

import { CalledWays, endOf, type NumberedProcess } from "./called-ways.js";
import { versionKey } from "./contracts.js";
import { damagedEntry, readableEntries, type PassOver } from "./damaged-entries.js";
import type { CallRefusal, CallerInForce, DefinitionReference, NewestProcess, PendingDefinitionReference, PendingProcesses, RegisteredFile, RegisteredProcesses, StoredCaller, StoredFileProcess, StoredProcesses } from "./contracts.js";

/**
 * A name as the stores' JSON holds it. PostgreSQL reads no text with a null character out of JSON, which a process identifier here may
 * have, and SQL compares these names.
 */
export const storedName = (name: string): string => encodeURIComponent(requireName(name));
function readName(stored: unknown): string {
  const name = requireName(stored);
  if (!name.includes("%")) return name;
  try {
    return requireName(decodeURIComponent(name));
  } catch (error: unknown) {
    throw new UndecodableValueError("a stored process name is invalid", { cause: error });
  }
}

/** What both stores write of a version: as compiled, and once more when it is registered. */
export const processesOf = (processId: string, processes: StoredProcesses | undefined): StoredProcesses => processes ?? { declared: [processId], called: [] };

export const processesSqlValues = ({ declared, called }: StoredProcesses): readonly [string, string] => [encodeNames(declared), encodeNames(called)];

/** A version stored before the store kept them, which has no row, tells its own process alone. */
export function decodeProcesses(processId: string, declaredJson: unknown, calledJson: unknown): StoredProcesses {
  return declaredJson === null || declaredJson === undefined ? processesOf(processId, undefined) : { declared: decodeNames(declaredJson), called: decodeNames(calledJson) };
}

/** A record that cannot be read is told with its version, which must neither be taken for one that nobody sent nor keep the others from the engine. */
export function decodePending(reference: PendingDefinitionReference, row: Row): PendingProcesses {
  const { processId, version } = reference;
  const read = <Value>(decode: () => Value, orElse: Value): Readonly<{ value: Value; error?: UndecodableValueError }> => {
    try {
      return { value: decode() };
    } catch (error: unknown) {
      if (!(error instanceof UndecodableValueError)) throw error;
      return { value: orElse, error };
    }
  };
  const declared = read(() => decodeProcesses(processId, row.declared_json, "[]").declared, [processId]);
  const called = read(() => decodeProcesses(processId, row.declared_json == null ? null : "[]", row.called_json).called, []);
  const error = declared.error ?? called.error;
  return {
    ...reference, declared: declared.value, called: called.value, refusal: decodeRefusal(row.refusal_json),
    ...error === undefined ? {} : { unreadable: damagedEntry(DamagedEntryKind.DefinitionVersion, { process_id: processId, version }, error) },
  };
}

/** The engine's numbers and calls of a registered version as the stores keep them, each value in an order of its own. */
export type RegisteredSqlValues = Readonly<{
  numbers: string;
  calls: string | null;
  /** What the file's own processes call in other files, as names and numbers in turn. */
  direct: string | null;
  newest: readonly (readonly [name: string, number: number])[];
  /** Every version that a process of the file reaches in another file (`CalledWays.from`). */
  reached: readonly (readonly [caller: string, callerNumber: number, called: string, calledNumber: number])[];
  /**
   * The other files that the engine names with the calls, with its numbers of their processes there. A file from before the store kept
   * these has no row of its own, and who calls it would be told of none of its processes.
   */
  otherFiles: readonly Readonly<{ file: Readonly<{ processId: string; version: number; sourceSha256: string }>; numbers: string; newest: RegisteredSqlValues["newest"] }>[];
}>;

/** The calls of a version from before the store kept them: none, since its deployment would have been refused. */
export const noCallsSqlValue = encodeCalls([]);

export function registeredSqlValues(reference: DefinitionReference, { numbers, calls }: RegisteredDefinition): RegisteredSqlValues {
  const newest = numbers.map(({ processId, version }) => [storedName(processId), requireNumber(version)] as const);
  const own = new Set(numbers.map(({ processId, version }) => `${String(version)} ${processId}`));
  const direct = new Map((calls ?? []).filter(({ caller, within }) => !within && own.has(`${String(caller.version)} ${caller.processId}`))
    .map(({ called: { processId, version } }) => [`${String(version)} ${processId}`, [storedName(processId), requireNumber(version)]]));
  const ways = new CalledWays(calls ?? []);
  const named = new Map((calls ?? []).flatMap(({ caller, called }) => [caller, called]).flatMap((process) => {
    const { deployedAs } = process;
    return deployedAs === null || versionKey(deployedAs) === versionKey(reference) ? [] : [[JSON.stringify([deployedAs, process.processId, process.version]), { ...process, deployedAs }] as const];
  }));
  return {
    numbers: encodeNumbers(newest),
    calls: calls === null ? null : encodeCalls(calls),
    direct: calls === null ? null : JSON.stringify([...direct.values()].flat()),
    newest: newest.toSorted(([left], [right]) => left < right ? -1 : 1),
    reached: numbers.flatMap((caller) => ways.from(caller).map(endOf)
      .map((called) => [storedName(caller.processId), caller.version, storedName(called.processId), requireNumber(called.version)] as const)),
    otherFiles: [...Map.groupBy(named.values(), ({ deployedAs }) => JSON.stringify([deployedAs.processId, deployedAs.version, deployedAs.sourceSha256])).values()].map((processes) => {
      const own = processes.map(({ processId, version }) => [storedName(processId), requireNumber(version)] as const);
      return { file: processes[0]!.deployedAs, numbers: encodeNumbers(own), newest: own };
    }),
  };
}

const encodeNumbers = (numbers: readonly (readonly [name: string, number: number])[]): string => JSON.stringify(numbers.map(([processId, version]) => ({ processId, version })));

/**
 * The calls as `{files: [processId, version, sourceSha256][], processes: [processId, version, file][], calls: [caller, element, called, within][]}`,
 * where each file and each process is written once and then named by its place: a version can reach the same ones by many ways.
 */
function encodeCalls(calls: readonly DefinitionCall[]): string {
  const files = new Map<string, number>();
  const processes = new Map<string, number>();
  const placeOf = (places: Map<string, number>, entry: readonly (string | number | null)[]): number => {
    const key = JSON.stringify(entry);
    const place = places.get(key) ?? places.size;
    places.set(key, place);
    return place;
  };
  const processOf = ({ processId, version, deployedAs }: EngineNumberedProcess): number => placeOf(processes, [storedName(processId), requireNumber(version),
    deployedAs === null ? null : placeOf(files, [storedName(deployedAs.processId), requireNumber(deployedAs.version), requireName(deployedAs.sourceSha256)])]);
  const stored = calls.map(({ caller, element, called, within }) => JSON.stringify([processOf(caller), storedName(element), processOf(called), within ? 1 : 0]));
  const list = (entries: Iterable<string>): string => `[${[...entries].toString()}]`;
  return `{"files":${list(files.keys())},"processes":${list(processes.keys())},"calls":${list(stored)}}`;
}

function decodeCalls(json: unknown): readonly DefinitionCall[] {
  const { files, processes, calls } = recordOf(parseStoredJson(json, "stored calls"));
  const deployed = tuplesOf(files).map(([processId, version, sourceSha256]) => ({ processId: readName(processId), version: requireNumber(version), sourceSha256: requireName(sourceSha256) }));
  const held = tuplesOf(processes).map(([processId, version, file]): EngineNumberedProcess =>
    ({ processId: readName(processId), version: requireNumber(version), deployedAs: file === null ? null : requireEntry(deployed, file) }));
  return tuplesOf(calls).map(([caller, element, called, within]) => ({ caller: requireEntry(held, caller), element: readName(element), called: requireEntry(held, called), within: within === 1 }));
}

type Row = Readonly<Record<string, unknown>>;

/** The rows of the queries in `definition-calls-sql.ts`; `processId` is the row's process as its database gives it. */
export const decodeRegistered = (row: Row, processId: string): RegisteredProcesses => ({
  reference: { processId, version: requireNumber(Number(row.version)) },
  isWhole: row.declared_json !== null,
  numbers: listOf(parseStoredJson(row.engine_versions_json, "stored engine versions")).map(recordOf).map(({ processId: name, version }) => ({ processId: readName(name), version: requireNumber(version) })),
  calls: row.calls_json === null ? null : decodeCalls(row.calls_json),
});

/** The number stands in an index of its own, so it is known also where the record of the file is damaged. */
export function decodeNewest(row: Row, processId: string, passOver: PassOver): NewestProcess {
  const [file = null] = readableEntries(DamagedEntryKind.CallsOfVersion, [row], (one): RegisteredFile => ({
    reference: { processId, version: requireNumber(Number(one.version)) }, declared: decodeProcesses(processId, one.declared_json, "[]").declared,
    direct: one.direct_json === null ? null : decodeDirect(one.direct_json),
  }), passOver);
  return { processId: readName(String(row.name)), version: requireNumber(Number(row.number)), file };
}

function decodeDirect(json: unknown): readonly NumberedProcess[] {
  const pairs = listOf(parseStoredJson(json, "stored direct calls"));
  const direct: NumberedProcess[] = [];
  for (let at = 0; at < pairs.length; at += 2) direct.push({ processId: readName(pairs[at]), version: requireNumber(pairs[at + 1]) });
  return direct;
}

export const decodeReached = (row: Row): Readonly<{ by: string; reached: NumberedProcess }> =>
  ({ by: readName(String(row.name)), reached: { processId: readName(String(row.called)), version: requireNumber(Number(row.called_number)) } });

export const decodeCaller = (row: Row, processId: string): StoredCaller => ({
  processId: readName(String(row.caller)), version: requireNumber(Number(row.caller_number)), file: { processId, version: requireNumber(Number(row.version)) },
});
export const decodeCallerInForce = (row: Row, processId: string): CallerInForce => ({ ...decodeCaller(row, processId), isBehind: Number(row.behind) === 1 });

export const decodeFileProcess = (row: Row, processId: string): StoredFileProcess =>
  ({ processId: readName(String(row.name)), file: { processId, version: requireNumber(Number(row.version)) } });

export const refusalSqlValue = (refusal: CallRefusal | null): string | null => refusal === null ? null : JSON.stringify([refusal.code, refusal.evidence]);

/** Words for the page alone, so ones that cannot be read are as good as none: the next asking of the engine writes them again. */
export function decodeRefusal(json: unknown): CallRefusal | null {
  if (json === null || json === undefined) return null;
  try {
    const [code, evidence] = listOf(parseStoredJson(json, "stored refusal"));
    return { code: requireName(code), evidence: requireName(evidence) };
  } catch (error: unknown) {
    if (error instanceof UndecodableValueError) return null;
    throw error;
  }
}

function requireEntry<Entry>(entries: readonly Entry[], place: unknown): Entry {
  const entry = typeof place === "number" ? entries[place] : undefined;
  if (entry === undefined) throw new UndecodableValueError("a stored call names no process");
  return entry;
}

function listOf(value: unknown): readonly unknown[] {
  if (!Array.isArray(value)) throw new UndecodableValueError("a stored list of a definition version is invalid");
  return value;
}

const tuplesOf = (value: unknown): readonly (readonly unknown[])[] => listOf(value).map(listOf);

function recordOf(value: unknown): Row {
  if (typeof value !== "object" || value === null || Array.isArray(value)) throw new UndecodableValueError("a stored record of a definition version is invalid");
  return value as Row;
}

const encodeNames = (names: readonly string[]): string => JSON.stringify(names.map(storedName));
const decodeNames = (json: unknown): readonly string[] => listOf(parseStoredJson(json, "stored processes")).map(readName);

function requireName(value: unknown): string {
  if (typeof value !== "string" || value.length === 0 || !value.isWellFormed()) throw new UndecodableValueError("a stored process name is invalid");
  return value;
}

function requireNumber(value: unknown): number {
  if (typeof value !== "number" || !Number.isSafeInteger(value) || value <= 0) throw new UndecodableValueError("a stored process number is invalid");
  return value;
}
