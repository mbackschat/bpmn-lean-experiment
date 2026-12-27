import { decodeUnsupportedEntries, decodeUnsupportedTask, UnreadCause } from "@bpmn-lean/platform-contracts";
import type { UnsupportedTask } from "@bpmn-lean/platform-contracts";
import type {
  PostgresqlRuntime,
  PostgresqlSession,
} from "@bpmn-lean/platform-postgresql-runtime";
import { decodeExactText } from "@bpmn-lean/platform-postgresql-runtime/exact-text";
import { answerWithinAttempt } from "@bpmn-lean/platform-recovery-runtime";
import type { RecoveryHandlerContext } from "@bpmn-lean/platform-recovery-runtime";

import type { HumanTaskCatalogReader } from "./human-task-catalog-reader.js";
import { readBoundHumanTaskDefinition } from "./human-task-catalog-reader.js";
import {
  PostgresqlWorkSnapshotStoredValueError,
  recordUnansweredWorkSnapshotItem,
} from "./postgresql-work-snapshot-generation.js";
import {
  applyPreparedWorkSnapshot,
  readPreparedWorkSnapshotItem,
  WorkSnapshotObservationKind,
} from "./postgresql-work-snapshot-storage.js";
import type {
  PreparedWorkSnapshotItem,
  PreparedWorkSnapshotTask,
  PreparedWorkSnapshotWork,
} from "./postgresql-work-snapshot-storage.js";
import { projectEngineOpenWorkTask } from "./work-task-projection.js";

export const PostgresqlWorkSnapshotStepKind = {
  Complete: "complete",
  /** The engine gives no reading of the instance for now, and may never: it is asked again, less and less often. */
  Undecided: "undecided",
  Fail: "fail",
} as const;

export const PostgresqlWorkSnapshotFailureCode = {
  StoredCorruption: "storedCorruption",
} as const;

export const PostgresqlWorkSnapshotFailureEvidence = {
  GenerationItem: "generationItem",
} as const;

export type PostgresqlWorkSnapshotStepResult =
  | Readonly<{
      kind: typeof PostgresqlWorkSnapshotStepKind.Complete | typeof PostgresqlWorkSnapshotStepKind.Undecided;
      apply: (session: PostgresqlSession) => Promise<void>;
    }>
  | Readonly<{
      kind: typeof PostgresqlWorkSnapshotStepKind.Fail;
      code: typeof PostgresqlWorkSnapshotFailureCode[
        keyof typeof PostgresqlWorkSnapshotFailureCode
      ];
      evidence: typeof PostgresqlWorkSnapshotFailureEvidence[
        keyof typeof PostgresqlWorkSnapshotFailureEvidence
      ];
    }>;

type WorkObservationGateway = Readonly<{
  observeOpenWork(request: Readonly<{
    locator: string;
    hostingProcessInstanceId: string;
  }>): Promise<
    | Readonly<{ status: "open"; openUserTasks: readonly unknown[]; unsupportedTasks: readonly unknown[] }>
    | Readonly<{ status: "unreadable"; cause: unknown }>
    | Readonly<{ status: "closed" | "unknown" | "unavailable" }>
  >;
}>;

export type PostgresqlWorkSnapshotRecoveryStepOptions = Readonly<{
  runtime: PostgresqlRuntime;
  gateway: WorkObservationGateway;
  catalogs: HumanTaskCatalogReader;
  maxTasks: number;
}>;

const noWork: PreparedWorkSnapshotWork = { tasks: [], unsupportedTasks: [] };

/**
 * Prepares one exact Process observation and leaves all durable change behind the lease fence.
 *
 * An unreadable answer is an answer: it settles the item, and the next generation asks again. Without an answer the item
 * is undecided, so it is asked less and less often. Either way the list does not wait for the instance for good.
 */
export class PostgresqlWorkSnapshotRecoveryStep {
  readonly #options: PostgresqlWorkSnapshotRecoveryStepOptions;

  constructor(options: PostgresqlWorkSnapshotRecoveryStepOptions) {
    if (!Number.isSafeInteger(options.maxTasks) || options.maxTasks < 1) {
      throw new TypeError("Work snapshot task ceiling must be a positive safe integer");
    }
    this.#options = options;
  }

  /** `attempt` bounds the question, so that a silent instance leaves time to write down its silence. */
  async prepare(
    candidateKey: Uint8Array,
    attempt: Pick<RecoveryHandlerContext, "deadlineEpochMs">,
  ): Promise<PostgresqlWorkSnapshotStepResult> {
    const processInstanceId = decodeWorkSnapshotCandidateKey(candidateKey);
    let prepared;
    try {
      prepared = await readPreparedWorkSnapshotItem(
        this.#options.runtime,
        processInstanceId,
      );
    } catch (error: unknown) {
      if (!(error instanceof PostgresqlWorkSnapshotStoredValueError)) throw error;
      return failStored();
    }
    if (prepared === null) return completeWithoutChange();
    if (prepared.currentRegistration.observation === "closed") {
      return complete(
        prepared,
        WorkSnapshotObservationKind.RetainedClosed,
        noWork,
        this.#options.maxTasks,
      );
    }

    const { locator } = prepared.currentRegistration;
    let observation;
    try {
      observation = await answerWithinAttempt(
        async () => await this.#options.gateway.observeOpenWork({ locator, hostingProcessInstanceId: processInstanceId }),
        attempt,
      );
    } catch {
      return unanswered(prepared, UnreadCause.Unanswered);
    }
    switch (observation.status) {
      case "unknown":
        return unanswered(prepared, UnreadCause.Unknown);
      case "unavailable":
        return unanswered(prepared, UnreadCause.Unanswered);
      case "closed":
        return complete(
          prepared,
          WorkSnapshotObservationKind.Closed,
          noWork,
          this.#options.maxTasks,
        );
      case "open":
        return await this.#prepareOpen(prepared, observation.openUserTasks, observation.unsupportedTasks);
      case "unreadable":
      default:
        return this.#unreadable(prepared);
    }
  }

  #unreadable(prepared: PreparedWorkSnapshotItem): PostgresqlWorkSnapshotStepResult {
    return complete(prepared, WorkSnapshotObservationKind.Unreadable, noWork, this.#options.maxTasks);
  }

  async #prepareOpen(
    prepared: PreparedWorkSnapshotItem,
    tasksValue: readonly unknown[],
    unsupportedValue: readonly unknown[],
  ): Promise<PostgresqlWorkSnapshotStepResult> {
    if (!Array.isArray(tasksValue) || tasksValue.length > this.#options.maxTasks) {
      return this.#unreadable(prepared);
    }
    const tasks: PreparedWorkSnapshotTask[] = [];
    const seen = new Set<string>();
    let unsupportedTasks: readonly UnsupportedTask[];
    try {
      unsupportedTasks = decodeUnsupportedEntries(unsupportedValue, "unsupportedTasks", decodeUnsupportedTask);
      for (const taskValue of tasksValue) {
        const task = projectEngineOpenWorkTask(
          taskValue,
          prepared.currentRegistration.instance,
        );
        const identity = JSON.stringify(task.id);
        if (seen.has(identity)) return this.#unreadable(prepared);
        seen.add(identity);
        tasks.push({
          task,
          structuredTask: await readBoundHumanTaskDefinition(
            this.#options.catalogs,
            prepared.currentRegistration.instance,
            task.id.elementId,
          ),
        });
      }
    } catch {
      return this.#unreadable(prepared);
    }
    if (tasks.length + unsupportedTasks.length > this.#options.maxTasks) return this.#unreadable(prepared);
    return complete(
      prepared,
      WorkSnapshotObservationKind.Open,
      { tasks, unsupportedTasks },
      this.#options.maxTasks,
    );
  }
}

export function decodeWorkSnapshotCandidateKey(value: Uint8Array): string {
  if (!(value instanceof Uint8Array) || value.byteLength === 0) {
    throw new TypeError("Work snapshot candidate key must be nonempty exact UTF-8");
  }
  let decoded: string;
  try {
    decoded = decodeExactText(value);
  } catch {
    throw new TypeError("Work snapshot candidate key must be nonempty exact UTF-8");
  }
  if (decoded.length === 0 || !decoded.isWellFormed()) {
    throw new TypeError("Work snapshot candidate key must be nonempty exact UTF-8");
  }
  const encoded = new TextEncoder().encode(decoded);
  if (encoded.length !== value.length ||
      !encoded.every((byte, index) => byte === value[index])) {
    throw new TypeError("Work snapshot candidate key must be nonempty exact UTF-8");
  }
  return decoded;
}

function complete(
  prepared: PreparedWorkSnapshotItem,
  observation: WorkSnapshotObservationKind,
  work: PreparedWorkSnapshotWork,
  maximumTasks: number,
): PostgresqlWorkSnapshotStepResult {
  const expected = structuredClone(prepared);
  const exactWork = structuredClone(work);
  return {
    kind: PostgresqlWorkSnapshotStepKind.Complete,
    apply: async (session) => {
      await applyPreparedWorkSnapshot(
        session,
        expected,
        observation,
        exactWork,
        maximumTasks,
      );
    },
  };
}

function completeWithoutChange(): PostgresqlWorkSnapshotStepResult {
  return {
    kind: PostgresqlWorkSnapshotStepKind.Complete,
    apply: async () => undefined,
  };
}

function failStored(): PostgresqlWorkSnapshotStepResult {
  return {
    kind: PostgresqlWorkSnapshotStepKind.Fail,
    code: PostgresqlWorkSnapshotFailureCode.StoredCorruption,
    evidence: PostgresqlWorkSnapshotFailureEvidence.GenerationItem,
  };
}

function unanswered(
  { generation, populationOrdinal }: PreparedWorkSnapshotItem,
  cause: typeof UnreadCause.Unanswered | typeof UnreadCause.Unknown,
): PostgresqlWorkSnapshotStepResult {
  return {
    kind: PostgresqlWorkSnapshotStepKind.Undecided,
    apply: async (session) => {
      await recordUnansweredWorkSnapshotItem(session, generation, populationOrdinal, cause);
    },
  };
}
