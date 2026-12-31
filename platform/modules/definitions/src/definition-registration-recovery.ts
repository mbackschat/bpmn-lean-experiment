import { DiagnosedFailure, FailureDiagnosis } from "@bpmn-lean/platform-contracts";
import { recoverAtStart } from "@bpmn-lean/platform-recovery-runtime";
import type { GrowingPauses, RoundOptions } from "@bpmn-lean/platform-recovery-runtime";

import {
  DefinitionArtifactIntegrityError,
  DefinitionRegistrationNotTakenError,
  DefinitionRegistrationUndecidedError,
  PendingVersionUnreadableError,
} from "./contracts.js";
import type {
  DefinitionCallsUnfitError,
  DefinitionEngineRegistrationRepository,
  PendingDefinitionReference,
} from "./contracts.js";

/**
 * How long a process waits before each further attempt at a version the engine had no room for or did not answer, so
 * that a full population queue can drain meanwhile; 7.75 s in all, since the local server's start waits for it.
 */
const registrationRetryDelaysMs = [250, 500, 1_000, 2_000, 4_000] as const;

/**
 * How many processes ask the engine at once. A registration is an Update that waits for its answer, and the population's
 * ingress has six places for Updates that are no population command (`populationCapacity.commandsWaiting` in
 * `@bpmn-lean/temporal-host`); four leave two of them to the instances already running.
 */
const processesAskingAtOnce = 4;

export type RegistrationRecoveryOwners = Readonly<{
  definitions: Pick<DefinitionEngineRegistrationRepository, "listPendingEngineRegistrations">;
  /** Registers the pending versions of one process and records the engine's answers (`registerInVersionOrder`). */
  register: (processId: string, beforeEach: (version: PendingDefinitionReference) => void) => Promise<ReadonlyMap<number, DefinitionCallsUnfitError>>;
  wait: (delayMs: number) => Promise<void>;
  memory?: RegistrationRecoveryMemory;
}>;

/**
 * What the recoveries of one platform share, so that a repeated one neither tells a failure again nor asks beside one whose answer is
 * still out: the failures told, by version, and the processes being asked for.
 */
export type RegistrationRecoveryMemory = Readonly<{ reported: Set<string>; asking: Set<string> }>;

/** What ended an attempt at a process's versions before the last: whether another may help, and of which version. */
type Interruption = Readonly<{ version: PendingDefinitionReference; unanswered: Readonly<{ cause: unknown }> | null }>;

/**
 * Registers every pending version with the engine: each process's in version order, the processes side by side, so that
 * a version waits for its own predecessors alone. All identities are read first, because a version that does not tell its
 * process could precede any other. It answers after the caller's wait at the latest and goes on by itself then. Of a
 * version at most one failure is reported; one report stands for every version still unanswered when the wait ends.
 *
 * A version that waits for another pending one is asked for once more after the others had their turn, for as long as that takes versions.
 * One that the engine refused for what it calls is asked for once: a deployment ends that, and no repetition does. With `pauses` a
 * process whose versions stay pending round after round is left out until it is due.
 */
export async function recoverPendingRegistrations(
  { definitions, register, wait, memory: { reported, asking } = { reported: new Set(), asking: new Set() } }: RegistrationRecoveryOwners,
  { reportFailure, pauses, ...options }: RoundOptions,
): Promise<void> {
  const reportOnce = (key: string, failure: unknown): void => {
    if (reported.has(key)) return;
    reported.add(key);
    reportFailure(failure);
  };
  const report = (version: PendingDefinitionReference, failure: unknown): void => { reportOnce(versionKey(version), failure); };

  /** The processes of which a version waits for another pending one. */
  const waiting = new Set<string>();

  /** One attempt at the pending versions of `processId`; `null` when no repetition would help. */
  const registerInOrder = async (processId: string): Promise<Interruption | null> => {
    let version: PendingDefinitionReference | null = null;
    try {
      const kept = await register(processId, (next) => {
        version = next;
        open.set(processId, next);
      });
      if ([...kept.values()].some(({ unfit }) => unfit.kind === "pending")) waiting.add(processId);
      return null;
    } catch (error: unknown) {
      // Without a version the store failed, and not the engine.
      if (version === null) throw error;
      if (error instanceof DefinitionRegistrationNotTakenError) return { version, unanswered: null };
      if (error instanceof DefinitionRegistrationUndecidedError || error instanceof DefinitionArtifactIntegrityError || error instanceof PendingVersionUnreadableError) {
        report(version, error);
        return null;
      }
      return { version, unanswered: { cause: error } };
    }
  };

  let processIds: readonly string[];
  let left: number;
  try {
    const pending = await definitions.listPendingEngineRegistrations();
    left = pending.length;
    // A version that came into use otherwise, as by a deployment, leaves no pause behind for the next one of its process.
    pauses?.keepOnly(new Set(pending.map(({ processId }) => processId)));
    processIds = [...new Set(pending.map(({ processId }) => processId))].filter((processId) => !asking.has(processId) && (pauses?.isDue(processId) ?? true));
  } catch (error: unknown) {
    reportOnce(String(error), error);
    return;
  }
  /** The processes not done yet, each with the version it asked for last. */
  const open = new Map<string, PendingDefinitionReference | null>(processIds.map((processId) => [processId, null]));
  const inTurn = turns(processesAskingAtOnce);
  const recoverProcess = async (processId: string): Promise<void> => {
    try {
      let interruption = await inTurn(() => registerInOrder(processId));
      for (const delayMs of registrationRetryDelaysMs) {
        if (interruption === null) return;
        await wait(delayMs);
        interruption = await inTurn(() => registerInOrder(processId));
      }
      if (interruption === null || interruption.unanswered === null) return;
      report(interruption.version, new DiagnosedFailure(FailureDiagnosis.EngineRegistrationUnanswered, interruption.unanswered));
    } finally {
      open.delete(processId);
    }
  };
  /** A store that does not tell what is still pending leaves each of them waiting. */
  const notePauses = async (asked: readonly string[], pauses: GrowingPauses): Promise<void> => {
    const pending = await definitions.listPendingEngineRegistrations().then((versions) => new Set(versions.map(({ processId }) => processId)), () => null);
    for (const processId of asked) {
      if (pending?.has(processId) ?? true) pauses.failed(processId);
      else pauses.settled(processId);
    }
  };
  for (const processId of processIds) asking.add(processId);
  await recoverAtStart([processIds], async (all) => {
    try {
      for (let turn = all; turn.length > 0;) {
        waiting.clear();
        await Promise.all(turn.map(async (processId) => { await recoverProcess(processId).catch(reportFailure); }));
        if (waiting.size === 0) return;
        const before = left;
        left = (await definitions.listPendingEngineRegistrations()).length;
        turn = left < before ? [...waiting] : [];
      }
    } finally {
      if (pauses !== undefined && all.length > 0) await notePauses(all, pauses);
      for (const processId of all) asking.delete(processId);
    }
  }, { reportFailure, ...options });

  if (open.size === 0) return;
  const silent = [...open].map(([processId, version]) => versionKey(version ?? { processId, version: null }));
  if (silent.every((key) => reported.has(key))) return;
  for (const key of silent) reported.add(key);
  reportFailure(new DiagnosedFailure(FailureDiagnosis.EngineRegistrationUnanswered));
}

function versionKey({ processId, version }: PendingDefinitionReference): string {
  return JSON.stringify([processId, version]);
}

/** Runs at most `count` of the actions given to it at once, the others in the order they came. */
function turns(count: number): <Result>(action: () => Promise<Result>) => Promise<Result> {
  const waiting: (() => void)[] = [];
  let free = count;
  return async (action) => {
    if (free > 0) free -= 1;
    else await new Promise<void>((resolve) => { waiting.push(resolve); });
    try {
      return await action();
    } finally {
      const next = waiting.shift();
      if (next === undefined) free += 1;
      else next();
    }
  };
}
