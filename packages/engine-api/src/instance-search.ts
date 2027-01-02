/**
 * The instances the engine holds, for a caller whose own record of them may lack some, as after its database was restored.
 * What tells an instance is the memo its chain retains; whether its start committed only the chain itself knows.
 */
import { ChainState, populationStarted, sendingBefore, sendingOnce, type ListedChain } from "@bpmn-lean/temporal-host/host";

import { member, type EngineDefinitionIdentity, type EngineIntent } from "./common.js";
import { engineDirectStartProtocol } from "./definition-start.js";
import { engineProcessWorkflowId, reportUnanswered, type EngineHost } from "./host.js";
import { engineProcessLocatorWorkflowId, type EngineProcessLocator } from "./process-locator.js";
import { within } from "./process-observation.js";
import { retainedInstanceId, retainedMemo } from "./start-dispatch.js";

/**
 * One instance and when the last section of it began. A caller's start retains its `definition`. One the engine made itself, by a
 * Signal, a condition, a Message or a Timer, retains only the number its version was registered under, and `definition` is `null`. `mark` is
 * `run:number`, a safe integer from 0 on, and changes with every step of the instance and with nothing else: within one Run the greater number
 * is the later step, and marks of two Runs have no order. The list shows a new one mostly within seconds. `null` where it shows none.
 */
export type EngineListedInstance = Readonly<{
  processInstanceId: string;
  startedAtEpochMs: number;
  definition: EngineDefinitionIdentity | null;
  deploymentId: number | null;
  mark: string | null;
}>;

/** One page of the list; `foreign` counts what stands in it at the engine's address and is none of its instances. */
export type EngineListedInstances = Readonly<{ instances: readonly EngineListedInstance[]; foreign: number; next: string | null }>;

/**
 * The instances whose last section began at `sinceEpochMs` or later, every one with `null`, ended ones included for as long as the
 * server keeps them, unless only those `running` are asked for. The list may be some seconds behind. It takes no Worker, and a
 * failure is thrown.
 */
export async function engineInstancesSince(
  host: EngineHost, sinceEpochMs: number | null, page: string | null, sendBeforeEpochMs: number, running = false,
): Promise<EngineListedInstances> {
  const { chains, next } = await sendingBefore(sendBeforeEpochMs, () => host.processes.instancesSince(host.taskQueue, sinceEpochMs, page, running));
  const instances = chains.map((chain) => listedInstance(host, chain)).filter((instance) => instance !== null);
  return { instances, foreign: chains.length - instances.length, next };
}

/**
 * One page of the running instances, for a caller that reads the whole list again and again at a pace of its own: it is asked for with one request.
 * `EngineListRefusedError` is thrown where the server has no room for it, and every other failure as it is.
 */
export async function engineRunningInstances(host: EngineHost, page: string | null, sendBeforeEpochMs: number): Promise<EngineListedInstances> {
  return await sendingOnce(() => engineInstancesSince(host, null, page, sendBeforeEpochMs, true));
}

/**
 * One page of the instances that the server closed at `sinceEpochMs` or later, however they ended, asked for with one request as
 * `engineRunningInstances` asks. One that somebody reset in Temporal stands in it though it runs, so only a reading tells whether it has ended.
 */
export async function engineEndedInstances(host: EngineHost, sinceEpochMs: number, page: string | null, sendBeforeEpochMs: number): Promise<EngineListedInstances> {
  const { chains, next } = await sendingOnce(() => sendingBefore(sendBeforeEpochMs, () => host.processes.endedSince(host.taskQueue, sinceEpochMs, page)));
  const instances = chains.map((chain) => listedInstance(host, chain)).filter((instance) => instance !== null);
  return { instances, foreign: chains.length - instances.length, next };
}

function listedInstance(host: EngineHost, { workflowId, memo, startedMs, mark }: ListedChain): EngineListedInstance | null {
  const processInstanceId = retainedInstanceId(memo);
  if (processInstanceId === null || !addresses(host, processInstanceId, workflowId)) return null;
  const definition = retainedMemo(memo)?.definition ?? null;
  return {
    processInstanceId, startedAtEpochMs: startedMs, definition,
    deploymentId: definition === null ? populationStarted(memo)?.deploymentId ?? null : null, mark,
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

/**
 * The instance at `locator`, by what its chain retains; `null` where it is none of this engine's, or where nobody tells within
 * `limitMs`, which is reported. It takes no Worker.
 */
export async function engineInstanceIdAt(host: EngineHost, locator: EngineProcessLocator, limitMs: number): Promise<string | null> {
  const workflowId = engineProcessLocatorWorkflowId(locator);
  try {
    const processInstanceId = retainedInstanceId((await within(limitMs, host.processes.describe(workflowId)))?.memo ?? null);
    return processInstanceId !== null && addresses(host, processInstanceId, workflowId) ? processInstanceId : null;
  } catch (error) {
    reportUnanswered(host, error);
    return null;
  }
}

export enum EngineInstanceStart {
  Committed = "committed",
  /** Its chain ended without it. */
  NotCommitted = "notCommitted",
  /** The start is not through, its step fails again and again, or its chain gave no answer. */
  Undecided = "undecided",
  /** The server holds no chain at the address of the instance, by its own word. */
  Missing = "missing",
  /** A chain is there that is not this instance's, which does not say what became of it. */
  OtherInstance = "otherInstance",
}

/** `Committed` tells what a caller without a record of the instance needs to make one. */
export type EngineInstanceStartAnswer =
  | Readonly<{
      status: EngineInstanceStart.Committed;
      /** The intent of a direct start, by which its repeat is compared; `null` for every other start, whose callers compare none. */
      directIntent: EngineIntent | null;
      /** Whether its chain has ended, however it did. */
      ended: boolean;
    }>
  | Readonly<{ status: Exclude<EngineInstanceStart, EngineInstanceStart.Committed> }>;

/**
 * What the engine says of the start of `processInstanceId`, whoever made it. Only a chain can tell that its start committed, which
 * takes a Worker; one known to be `committed` is only looked for. A question without an answer is reported and leaves the start undecided.
 */
export async function engineInstanceStart(host: EngineHost, processInstanceId: string, committed: boolean, sendBeforeEpochMs: number): Promise<EngineInstanceStartAnswer> {
  const workflowId = engineProcessWorkflowId(host.population.population, processInstanceId);
  try {
    return await sendingBefore(sendBeforeEpochMs, async () => {
      const described = await host.processes.describe(workflowId);
      if (described === null) return { status: EngineInstanceStart.Missing };
      if (retainedInstanceId(described.memo) !== processInstanceId) return { status: EngineInstanceStart.OtherInstance };
      const intent = retainedMemo(described.memo)?.intent;
      const answer = {
        status: EngineInstanceStart.Committed, directIntent: intent?.protocol === engineDirectStartProtocol ? intent : null,
        ended: described.chain !== ChainState.Running,
      } as const;
      if (committed) return answer;
      if (described.failing !== null) return { status: EngineInstanceStart.Undecided };
      const { view, firstRunId } = await host.processes.hostView(workflowId);
      if (firstRunId !== described.firstRunId) return { status: EngineInstanceStart.Undecided };
      if (view !== null) return answer;
      return { status: answer.ended ? EngineInstanceStart.NotCommitted : EngineInstanceStart.Undecided };
    });
  } catch (error) {
    reportUnanswered(host, error);
    return { status: EngineInstanceStart.Undecided };
  }
}
