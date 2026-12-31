import type { DefinitionCall, EngineNumberedProcess, RegisteredDefinition } from "@bpmn-lean/platform-engine-gateway";

import type { StoredProcesses } from "./contracts.js";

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
    JSON.stringify(numbers.map(({ processId, version }) => ({ processId: requireName(processId), version: requireNumber(version) }))),
    calls === null ? null : JSON.stringify(calls.map(requireCall)),
  ];
}

export const decodeCalls = (json: unknown): readonly DefinitionCall[] => (JSON.parse(String(json)) as readonly DefinitionCall[]).map(requireCall);

function requireCall({ caller, element, called }: DefinitionCall): DefinitionCall {
  return { caller: requireProcess(caller), element: requireName(element), called: requireProcess(called) };
}

function requireProcess({ processId, version, deployedAs }: EngineNumberedProcess): EngineNumberedProcess {
  return {
    processId: requireName(processId), version: requireNumber(version),
    deployedAs: deployedAs === null ? null
      : { processId: requireName(deployedAs.processId), version: requireNumber(deployedAs.version), sourceSha256: requireName(deployedAs.sourceSha256) },
  };
}

const encodeNames = (names: readonly string[]): string => JSON.stringify(names.map(requireName));
const decodeNames = (json: unknown): readonly string[] => (JSON.parse(String(json)) as readonly string[]).map(requireName);

function requireName(value: string): string {
  if (typeof value !== "string" || value.length === 0 || !value.isWellFormed()) throw new TypeError("a stored process name is invalid");
  return value;
}

function requireNumber(value: number): number {
  if (!Number.isSafeInteger(value) || value <= 0) throw new TypeError("a stored process number is invalid");
  return value;
}
