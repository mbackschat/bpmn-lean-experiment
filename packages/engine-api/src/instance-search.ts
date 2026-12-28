/**
 * The instances the engine holds, for a caller whose own record of them may lack some, as after its database was restored.
 * What tells an instance is the memo its chain retains; whether its start committed only the chain itself knows.
 */
import { ChainState, populationStarted, sendingBefore, type ListedChain } from "@bpmn-lean/temporal-host/host";

import type { EngineDefinitionIdentity } from "./common.js";
import { engineProcessWorkflowId, reportUnanswered, type EngineHost } from "./host.js";
import { retainedInstanceId, retainedMemo } from "./start-dispatch.js";

/**
 * One instance and when the last section of it began. A caller's start retains its `definition`. One the engine made itself, by a
 * Signal, a condition, a Message or a Timer, retains only the number its version was registered under, and `definition` is `null`.
 */
export type EngineListedInstance = Readonly<{
  processInstanceId: string;
  startedAtEpochMs: number;
  definition: EngineDefinitionIdentity | null;
  deploymentId: number | null;
}>;

/** One page of the list; `foreign` counts what stands in it at the engine's address and is none of its instances. */
export type EngineListedInstances = Readonly<{ instances: readonly EngineListedInstance[]; foreign: number; next: string | null }>;

/**
 * The instances whose last section began at `sinceEpochMs` or later, every one with `null`, ended ones included for as long as the
 * server keeps them. The list may be some seconds behind. It takes no Worker, and a failure is thrown.
 */
export async function engineInstancesSince(
  host: EngineHost, sinceEpochMs: number | null, page: string | null, sendBeforeEpochMs: number,
): Promise<EngineListedInstances> {
  const { chains, next } = await sendingBefore(sendBeforeEpochMs, () => host.processes.instancesSince(host.taskQueue, sinceEpochMs, page));
  const instances = chains.map((chain) => listedInstance(host, chain)).filter((instance) => instance !== null);
  return { instances, foreign: chains.length - instances.length, next };
}

function listedInstance(host: EngineHost, { workflowId, memo, startedMs }: ListedChain): EngineListedInstance | null {
  const processInstanceId = retainedInstanceId(memo);
  if (processInstanceId === null || !addresses(host, processInstanceId, workflowId)) return null;
  const definition = retainedMemo(memo)?.definition ?? null;
  return {
    processInstanceId, startedAtEpochMs: startedMs, definition,
    deploymentId: definition === null ? populationStarted(memo)?.deploymentId ?? null : null,
  };
}

/** Whether the instance has its chain under `workflowId`; another client's memo may name one that no chain can have. */
function addresses(host: EngineHost, processInstanceId: string, workflowId: string): boolean {
  try {
    return engineProcessWorkflowId(host.population.population, processInstanceId) === workflowId;
  } catch {
    return false;
  }
}

export enum EngineInstanceStart {
  Committed = "committed",
  /** Its chain ended without it. */
  NotCommitted = "notCommitted",
  /** The start is not through, its step fails again and again, or its chain gave no answer. */
  Undecided = "undecided",
  /** The server holds no such instance any more. */
  Missing = "missing",
}

/**
 * What the engine says of the start of `processInstanceId`, whoever made it. Only a chain can tell that its start committed, which
 * takes a Worker; one known to be `committed` is only looked for. A question without an answer is reported and leaves the start undecided.
 */
export async function engineInstanceStart(host: EngineHost, processInstanceId: string, committed: boolean, sendBeforeEpochMs: number): Promise<EngineInstanceStart> {
  const workflowId = engineProcessWorkflowId(host.population.population, processInstanceId);
  try {
    return await sendingBefore(sendBeforeEpochMs, async () => {
      const described = await host.processes.describe(workflowId);
      if (described === null || retainedInstanceId(described.memo) !== processInstanceId) return EngineInstanceStart.Missing;
      if (committed) return EngineInstanceStart.Committed;
      if (described.failing !== null) return EngineInstanceStart.Undecided;
      const { view, firstRunId } = await host.processes.hostView(workflowId);
      if (firstRunId !== described.firstRunId) return EngineInstanceStart.Undecided;
      if (view !== null) return EngineInstanceStart.Committed;
      return described.chain === ChainState.Running ? EngineInstanceStart.Undecided : EngineInstanceStart.NotCommitted;
    });
  } catch (error) {
    reportUnanswered(host, error);
    return EngineInstanceStart.Undecided;
  }
}
