import type { DefinitionCall, EngineNumberedProcess, RegisteredDefinition } from "@bpmn-lean/platform-engine-gateway";

import { CalledWays, endOf, type NumberedProcess } from "./called-ways.js";
import type { CallRefusal, CallerInForce, NewestProcess, RegisteredProcesses, StoredCaller, StoredProcesses } from "./contracts.js";

/**
 * A name as the stores' JSON holds it. PostgreSQL reads no text with a null character out of JSON, which a process identifier here may
 * have, and SQL compares these names.
 */
export const storedName = (name: string): string => encodeURIComponent(requireName(name));
const readName = (stored: string): string => requireName(stored.includes("%") ? decodeURIComponent(stored) : stored);

/** What both stores write of a version: as compiled, and once more when it is registered. */
export const processesOf = (processId: string, processes: StoredProcesses | undefined): StoredProcesses => processes ?? { declared: [processId], called: [] };

export const processesSqlValues = ({ declared, called }: StoredProcesses): readonly [string, string] => [encodeNames(declared), encodeNames(called)];

/** A version stored before the store kept them, which has no row, tells its own process alone. */
export function decodeProcesses(processId: string, declaredJson: unknown, calledJson: unknown): StoredProcesses {
  return declaredJson === null || declaredJson === undefined ? processesOf(processId, undefined) : { declared: decodeNames(declaredJson), called: decodeNames(calledJson) };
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
}>;

export function registeredSqlValues({ numbers, calls }: RegisteredDefinition): RegisteredSqlValues {
  const newest = numbers.map(({ processId, version }) => [storedName(processId), requireNumber(version)] as const);
  const own = new Set(numbers.map(({ processId, version }) => `${String(version)} ${processId}`));
  const direct = new Map((calls ?? []).filter(({ caller, within }) => !within && own.has(`${String(caller.version)} ${caller.processId}`))
    .map(({ called: { processId, version } }) => [`${String(version)} ${processId}`, [storedName(processId), requireNumber(version)]]));
  const ways = new CalledWays(calls ?? []);
  return {
    numbers: JSON.stringify(newest.map(([processId, version]) => ({ processId, version }))),
    calls: calls === null ? null : encodeCalls(calls),
    direct: calls === null ? null : JSON.stringify([...direct.values()].flat()),
    newest: newest.toSorted(([left], [right]) => left < right ? -1 : 1),
    reached: numbers.flatMap((caller) => ways.from(caller).map(endOf)
      .map((called) => [storedName(caller.processId), caller.version, storedName(called.processId), requireNumber(called.version)] as const)),
  };
}

/** The calls, with each file and each process written once: a version can reach the same ones by many ways. */
type StoredCalls = Readonly<{
  files: readonly (readonly [processId: string, version: number, sourceSha256: string])[];
  processes: readonly (readonly [processId: string, version: number, file: number | null])[];
  calls: readonly (readonly [caller: number, element: string, called: number, within: 0 | 1])[];
}>;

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
  const { files, processes, calls } = JSON.parse(String(json)) as StoredCalls;
  const deployed = files.map(([processId, version, sourceSha256]) => ({ processId: readName(processId), version: requireNumber(version), sourceSha256: requireName(sourceSha256) }));
  const held = processes.map(([processId, version, file]): EngineNumberedProcess =>
    ({ processId: readName(processId), version: requireNumber(version), deployedAs: file === null ? null : requireEntry(deployed[file]) }));
  return calls.map(([caller, element, called, within]) => ({ caller: requireEntry(held[caller]), element: readName(element), called: requireEntry(held[called]), within: within === 1 }));
}

type Row = Readonly<Record<string, unknown>>;

/** The rows of the queries in `definition-calls-sql.ts`; `processId` is the row's process as its database gives it. */
export const decodeRegistered = (row: Row, processId: string): RegisteredProcesses => ({
  reference: { processId, version: requireNumber(Number(row.version)) },
  numbers: (JSON.parse(String(row.engine_versions_json)) as RegisteredDefinition["numbers"]).map(({ processId: name, version }) => ({ processId: readName(name), version: requireNumber(version) })),
  calls: row.calls_json === null ? null : decodeCalls(row.calls_json),
});

export const decodeNewest = (row: Row, processId: string): NewestProcess => ({
  processId: readName(String(row.name)), version: requireNumber(Number(row.number)),
  file: { reference: { processId, version: requireNumber(Number(row.version)) }, declared: decodeNames(row.declared_json), direct: row.direct_json === null ? null : decodeDirect(row.direct_json) },
});

function decodeDirect(json: unknown): readonly NumberedProcess[] {
  const pairs = JSON.parse(String(json)) as readonly (string | number)[];
  const direct: NumberedProcess[] = [];
  for (let at = 0; at < pairs.length; at += 2) direct.push({ processId: readName(String(pairs[at])), version: requireNumber(Number(pairs[at + 1])) });
  return direct;
}

export const decodeReached = (row: Row): Readonly<{ by: string; reached: NumberedProcess }> =>
  ({ by: readName(String(row.name)), reached: { processId: readName(String(row.called)), version: requireNumber(Number(row.called_number)) } });

export const decodeCaller = (row: Row, processId: string): StoredCaller => ({
  processId: readName(String(row.caller)), version: requireNumber(Number(row.caller_number)), file: { processId, version: requireNumber(Number(row.version)) },
});
export const decodeCallerInForce = (row: Row, processId: string): CallerInForce => ({ ...decodeCaller(row, processId), isBehind: Number(row.behind) === 1 });

export const refusalSqlValue = (refusal: CallRefusal | null): string | null => refusal === null ? null : JSON.stringify([refusal.code, refusal.evidence]);

export function decodeRefusal(json: unknown): CallRefusal | null {
  if (json === null || json === undefined) return null;
  const [code, evidence] = JSON.parse(String(json)) as readonly [string, string];
  return { code: requireName(code), evidence: requireName(evidence) };
}

function requireEntry<Entry>(entry: Entry | undefined): Entry {
  if (entry === undefined) throw new TypeError("a stored call names no process");
  return entry;
}

const encodeNames = (names: readonly string[]): string => JSON.stringify(names.map(storedName));
const decodeNames = (json: unknown): readonly string[] => (JSON.parse(String(json)) as readonly string[]).map(readName);

function requireName(value: string): string {
  if (typeof value !== "string" || value.length === 0 || !value.isWellFormed()) throw new TypeError("a stored process name is invalid");
  return value;
}

function requireNumber(value: number): number {
  if (!Number.isSafeInteger(value) || value <= 0) throw new TypeError("a stored process number is invalid");
  return value;
}
