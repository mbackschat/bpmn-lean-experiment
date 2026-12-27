import { DiagnosedFailure, FailureDiagnosis } from "@bpmn-lean/platform-contracts";
import { recoverAtStart } from "@bpmn-lean/platform-recovery-runtime";
import type { StartRecoveryOptions } from "@bpmn-lean/platform-recovery-runtime";

import {
  DefinitionArtifactIntegrityError,
  DefinitionRegistrationNotTakenError,
  DefinitionRegistrationUndecidedError,
} from "./contracts.js";
import type {
  DefinitionEngineRegistrationRepository,
  DefinitionMetadata,
  DefinitionRepository,
  PendingDefinitionReference,
} from "./contracts.js";
import { readPendingVersion } from "./definition-engine-registration.js";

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
  definitions: Pick<DefinitionRepository, "get"> & Pick<DefinitionEngineRegistrationRepository, "listPendingEngineRegistrations">;
  /** Registers one stored version and records the engine's answer. */
  register: (definition: DefinitionMetadata) => Promise<unknown>;
  wait: (delayMs: number) => Promise<void>;
}>;

/** What ended an attempt at a process's versions before the last: whether another may help, and of which version. */
type Interruption = Readonly<{ version: PendingDefinitionReference; unanswered: Readonly<{ cause: unknown }> | null }>;

/**
 * Registers every pending version with the engine: each process's in version order, the processes side by side, so that
 * a version waits for its own predecessors alone. All identities are read first, because a version that does not tell its
 * process could precede any other. It answers after the caller's wait at the latest and goes on by itself then. Of a
 * version at most one failure is reported; one report stands for every version still unanswered when the wait ends.
 */
export async function recoverPendingRegistrations(
  { definitions, register, wait }: RegistrationRecoveryOwners,
  { reportFailure, ...options }: StartRecoveryOptions,
): Promise<void> {
  const reported = new Set<string>();
  const report = (version: PendingDefinitionReference, failure: unknown): void => {
    const key = versionKey(version);
    if (reported.has(key)) return;
    reported.add(key);
    reportFailure(failure);
  };

  /** One attempt at the pending versions of `processId`; `null` when no further one would help. */
  const registerInOrder = async (processId: string): Promise<Interruption | null> => {
    for (const version of await definitions.listPendingEngineRegistrations(processId)) {
      let definition: DefinitionMetadata;
      try {
        definition = await readPendingVersion(definitions, version);
      } catch (error: unknown) {
        report(version, error);
        return null;
      }
      open.set(processId, version);
      try {
        await register(definition);
      } catch (error: unknown) {
        if (error instanceof DefinitionRegistrationNotTakenError) return { version, unanswered: null };
        if (error instanceof DefinitionRegistrationUndecidedError || error instanceof DefinitionArtifactIntegrityError) {
          report(version, error);
          return null;
        }
        return { version, unanswered: { cause: error } };
      }
    }
    return null;
  };

  let processIds: readonly string[];
  try {
    processIds = [...new Set((await definitions.listPendingEngineRegistrations()).map(({ processId }) => processId))];
  } catch (error: unknown) {
    reportFailure(error);
    return;
  }
  /** The processes not done yet, each with the version it asked for last. */
  const open = new Map<string, PendingDefinitionReference | null>(processIds.map((processId) => [processId, null]));
  const inTurn = turns(processesAskingAtOnce);
  await recoverAtStart(processIds, async (processId) => {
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
  }, { reportFailure, ...options });

  if (open.size === 0) return;
  for (const version of open.values()) {
    if (version !== null) reported.add(versionKey(version));
  }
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
