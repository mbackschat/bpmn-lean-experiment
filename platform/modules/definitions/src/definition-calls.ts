/** The page of a version's calls and callers: `DefinitionCallsResponse`. */
import type { EngineNumberedProcess } from "@bpmn-lean/platform-engine-gateway";
import { DefinitionEngineState } from "@bpmn-lean/platform-contracts";
import type { DefinitionCallsResponse, PublicCallUpdate, PublicPart, PublicProcessVersion } from "@bpmn-lean/platform-contracts";

import { versionKey } from "./contracts.js";
import type { DefinitionCallRepository, DefinitionEngineRegistrationRepository, DefinitionReference, DefinitionRepository } from "./contracts.js";
import { CallGraph, type CallUpdate } from "./definition-call-graph.js";
import { pendingCall } from "./definition-registration-order.js";

/**
 * How many entries each list has. One beyond is in no answer for this version; its own page tells what it calls. The callers that can
 * call something newer come first, so a list of them gets shorter with each one that is deployed.
 */
const listed = 50;
const listedOfAnUpdate = 20;

export type DefinitionCallOwners = Pick<DefinitionRepository, "get"> & Pick<DefinitionEngineRegistrationRepository, "engineRegistration" | "pendingProcesses"> & DefinitionCallRepository;

/** What one stored version calls and who calls the processes of its file, in any version of them; `null` for a version not stored. */
export async function readDefinitionCalls(owners: DefinitionCallOwners, reference: DefinitionReference): Promise<DefinitionCallsResponse | null> {
  const { processId, version } = reference;
  if (await owners.get(reference) === null) return null;
  const registration = await owners.engineRegistration(reference);
  const waits = registration === null ? pendingCall(await owners.pendingProcesses(), processId, version) : null;
  const own = await owners.registeredProcesses(reference);
  const graph = new CallGraph(await owners.newestProcesses());
  const names = new Set([processId, ...own?.numbers.map((number) => number.processId) ?? []]);
  const calls = own === null ? [] : graph.calledBy(own);
  const inForce = graph.callersInForce(names);
  const { callers, total } = await owners.olderCallers([...names], listed);
  const older = [...graph.olderInNewestFiles(names), ...callers.flatMap((caller) => graph.olderCallers(caller, names))];

  const shownCalls = calls.slice(0, listed);
  const shownInForce = inForce.slice(0, listed);
  const shownOlder = older.slice(0, listed);
  const named = await naming(owners, [
    ...shownCalls.flatMap(({ path }) => path),
    ...shownInForce.flatMap(({ caller, path }) => [caller, ...path]),
    ...shownOlder.flatMap(({ caller, called }) => [caller, ...called]),
  ]);
  return {
    processId, version,
    state: registration === null ? DefinitionEngineState.Pending : registration.state === "registered" ? DefinitionEngineState.Registered : DefinitionEngineState.Refused,
    waitsFor: waits === null ? null : { processId: waits.called, file: waits.by.processId, version: waits.by.version },
    numbers: own?.numbers.map((number) => ({ ...number, newest: Math.max(number.version, graph.newestNumber(number.processId) ?? 0) })) ?? [],
    calls: own !== null && own.calls === null ? null : {
      listed: shownCalls.map(({ path, available }) => ({ path: path.map(named), available })), more: calls.length - shownCalls.length,
      ...updateOf(own === null ? { changes: [], steps: [] } : graph.update(own)),
    },
    callersInForce: {
      listed: shownInForce.map(({ caller, path, available, ...update }) => ({ caller: named(caller), path: path.map(named), available, ...updateOf(update) })),
      more: inForce.length - shownInForce.length,
    },
    olderCallers: {
      listed: shownOlder.map(({ caller, called }) => ({ caller: named(caller), called: called.map(named) })),
      more: older.length - shownOlder.length + total - callers.length,
    },
  };
}

const updateOf = ({ changes, steps }: CallUpdate): PublicCallUpdate => ({ changes: part(changes, listedOfAnUpdate), steps: part(steps, listedOfAnUpdate) });

const part = <Entry>(entries: readonly Entry[], count: number): PublicPart<Entry> => ({ listed: entries.slice(0, count), more: Math.max(0, entries.length - count) });

/** Names each process by the version of this platform that it came with, where this platform has that very file. */
async function naming(owners: Pick<DefinitionCallRepository, "storedSources">, processes: readonly EngineNumberedProcess[]): Promise<(process: EngineNumberedProcess) => PublicProcessVersion> {
  const asked = new Map(processes.flatMap(({ deployedAs }) => deployedAs === null ? [] : [[versionKey(deployedAs), { processId: deployedAs.processId, version: deployedAs.version }] as const]));
  const stored = await owners.storedSources([...asked.values()]);
  return ({ processId, version, deployedAs }) => {
    const sha256 = deployedAs === null ? undefined : stored.get(versionKey(deployedAs));
    const isStored = deployedAs !== null && sha256 !== undefined && (deployedAs.sourceSha256 === "" || deployedAs.sourceSha256 === sha256);
    return { processId, version, upload: isStored ? { processId: deployedAs.processId, version: deployedAs.version } : null };
  };
}
