import type { DefinitionCall, EngineNumberedProcess, RegisteredDefinition } from "@bpmn-lean/platform-engine-gateway";

import type { StoredProcesses } from "./contracts.js";

/**
 * A name as the stores' JSON holds it. PostgreSQL reads no text with a null character out of JSON, which a process identifier here may
 * have, and SQL compares these names.
 */
export const storedName = (name: string): string => encodeURIComponent(requireName(name));
const readName = (stored: string): string => requireName(decodeURIComponent(stored));

/** What both stores write of a version: as compiled, and once more when it is registered. */
export const processesOf = (processId: string, processes: StoredProcesses | undefined): StoredProcesses => processes ?? { declared: [processId], called: [] };

export const processesSqlValues = ({ declared, called }: StoredProcesses): readonly [string, string] => [encodeNames(declared), encodeNames(called)];

/** A version stored before the store kept them, which has no row, tells its own process alone. */
export function decodeProcesses(processId: string, declaredJson: unknown, calledJson: unknown): StoredProcesses {
  return declaredJson === null || declaredJson === undefined ? processesOf(processId, undefined) : { declared: decodeNames(declaredJson), called: decodeNames(calledJson) };
}

/** The engine's numbers and calls of a registered version as the stores keep them, each value in an order of its own. */
export function registeredSqlValues({ numbers, calls }: RegisteredDefinition): readonly [string, string | null] {
  return [
    JSON.stringify(numbers.map(({ processId, version }) => ({ processId: storedName(processId), version: requireNumber(version) }))),
    calls === null ? null : JSON.stringify(calls.map((call) => mapCall(call, storedName))),
  ];
}

export const decodeCalls = (json: unknown): readonly DefinitionCall[] => (JSON.parse(String(json)) as readonly DefinitionCall[]).map((call) => mapCall(call, readName));

export const decodeNumbers = (json: unknown): RegisteredDefinition["numbers"] =>
  (JSON.parse(String(json)) as RegisteredDefinition["numbers"]).map(({ processId, version }) => ({ processId: readName(processId), version: requireNumber(version) }));

function mapCall({ caller, element, called }: DefinitionCall, name: (value: string) => string): DefinitionCall {
  return { caller: mapProcess(caller, name), element: name(element), called: mapProcess(called, name) };
}

function mapProcess({ processId, version, deployedAs }: EngineNumberedProcess, name: (value: string) => string): EngineNumberedProcess {
  return {
    processId: name(processId), version: requireNumber(version),
    deployedAs: deployedAs === null ? null
      : { processId: name(deployedAs.processId), version: requireNumber(deployedAs.version), sourceSha256: requireName(deployedAs.sourceSha256) },
  };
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
