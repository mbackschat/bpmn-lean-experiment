import { ExecutionPublicationResultKind, FlowNodeOccurrencePublicationResultKind, serializeCanonicalExecutionPublicationValue } from "@bpmn-lean/platform-contracts";
import type { ExecutionPublicationResult } from "@bpmn-lean/platform-contracts";
import type { PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";
import { RecoveryItemRefusedError } from "@bpmn-lean/platform-recovery-runtime";
import type { HistoryProgress, RecoveryGivenUp } from "@bpmn-lean/platform-recovery-runtime";

import type { EnginePopulationFinding, EnginePopulationService } from "./engine-population.js";
import type { ExecutionPublicationGateway, PublicationObservationRequest } from "./execution-publication-contracts.js";
import { projectionIdentityFromRegistration } from "./execution-publication-projection.js";
import { lockProjectedInstance } from "./execution-publication-storage.js";
import type { OperateProcessRegistration } from "./incident-contracts.js";
import { PostgresqlExecutionRecoveryStep } from "./postgresql-execution-recovery-step.js";
import { PostgresqlFlowNodeOccurrenceRecoveryStep } from "./postgresql-flow-node-occurrence-recovery-step.js";
import { historyFaultsTable, readHistoryState } from "./postgresql-instance-history-state.js";
import type { AnsweredHistory, HistoryPart, StoredHistoryState } from "./postgresql-instance-history-state.js";
import { PostgresqlOperateRecoveryFailureCode, PostgresqlOperateRecoveryFailureEvidence, PostgresqlOperateRecoveryStepKind } from "./postgresql-operate-recovery-step.js";
import type { PostgresqlOperateRecoveryStepResult } from "./postgresql-operate-recovery-step.js";
import { encodePostgresqlByteText } from "./process-instance-values.js";

/** How many batches of each part one question asks for. */
export const historyBatchesAtOnce = 100;

/** What a reading did for a history, and what it gave up in it. */
export type AdvancedHistory = Readonly<{ progress: HistoryProgress; givenUp: RecoveryGivenUp | null }>;

export type PostgresqlInstanceHistoryOptions = Readonly<{
  /** Is asked for the page after a gap alone, which the one reading of the instance cannot have. */
  gateway: ExecutionPublicationGateway;
  population: Pick<EnginePopulationService, "look">;
  reportFailure: (error: unknown) => void;
}>;

type Step = Readonly<{ prepare: (itemKey: Uint8Array) => Promise<PostgresqlOperateRecoveryStepResult> }>;

/**
 * Brings the stored execution and the steps of an instance further by what one reading of the engine told, in the transaction of that
 * reading. Whatever keeps a history from going on stays with the history: it is undone to its savepoint and noted, so that the tasks and
 * incidents of the same answer are stored all the same.
 */
export class PostgresqlInstanceHistory {
  readonly #options: PostgresqlInstanceHistoryOptions;

  constructor(options: PostgresqlInstanceHistoryOptions) {
    this.#options = options;
  }

  /**
   * What `answer` amounts to for the history stored as `stored`, with what has to be asked before a transaction begins. `null` where the
   * history is whole and nothing new was told, so that the reading of an instance at rest writes nothing for it.
   */
  async prepare(
    registration: OperateProcessRegistration, stored: StoredHistoryState, answer: AnsweredHistory,
  ): Promise<((session: PostgresqlSession) => Promise<AdvancedHistory>) | null> {
    if (stored.execution.isGivenUp || (stored.steps.isGivenUp && tellsNothingNew(stored, answer))) return async () => ({ progress: "givenUp", givenUp: null });
    if (tellsNothingNew(stored, answer)) return null;
    const { execution, occurrences, afterRevision } = answer;
    const pages = new Map<number, unknown>([[afterRevision, execution]]);
    if (execution.kind === ExecutionPublicationResultKind.Gap && afterRevision === stored.execution.headRevision && !stored.execution.isGivenUp) {
      pages.set(execution.retainedAfterRevision, await this.#pageAfter(registration, execution.retainedAfterRevision));
    }
    const isGone = occurrences.kind === FlowNodeOccurrencePublicationResultKind.NotFound && stored.execution.isOver && !stored.steps.isWhole;
    const found = isGone ? await this.#look() : null;
    return async (session) => await this.#advance(session, registration.instance.processInstanceId, answer, pages, found);
  }

  async #look(): Promise<EnginePopulationFinding | null> {
    try {
      return await this.#options.population.look();
    } catch (error: unknown) {
      this.#options.reportFailure(error);
      return null;
    }
  }

  async #pageAfter(registration: OperateProcessRegistration, afterRevision: number): Promise<unknown> {
    try {
      return await this.#options.gateway.observe({
        locator: registration.locator, ...projectionIdentityFromRegistration(registration), afterRevision, limit: historyBatchesAtOnce,
      });
    } catch (error: unknown) {
      this.#options.reportFailure(error);
      return { kind: ExecutionPublicationResultKind.Unavailable };
    }
  }

  async #advance(
    session: PostgresqlSession, processInstanceId: string, answer: AnsweredHistory, pages: ReadonlyMap<number, unknown>, found: EnginePopulationFinding | null,
  ): Promise<AdvancedHistory> {
    await lockProjectedInstance(session, processInstanceId);
    const before = await readHistoryState(session, processInstanceId);
    if (before === null) return { progress: "whole", givenUp: null };
    if (before.execution.isGivenUp) return { progress: "givenUp", givenUp: null };
    const { execution, occurrences, afterRevision } = answer;
    // A page after another revision than the one a part ends at says nothing to that part; an answer without a page says it to both.
    const observe = async (request: PublicationObservationRequest, isPage: boolean, result: unknown): Promise<unknown> =>
      !isPage || request.afterRevision === afterRevision ? result : pages.get(request.afterRevision) ?? { kind: ExecutionPublicationResultKind.Unavailable };
    const steps: readonly (readonly [HistoryPart, Step])[] = [
      ["execution", new PostgresqlExecutionRecoveryStep({ runtime: session, gateway: { observe: async (request) => await observe(request, hasPlace(execution), execution) } })],
      ["steps", new PostgresqlFlowNodeOccurrenceRecoveryStep({
        runtime: session, ...(found === null ? {} : { population: { look: async () => found } }),
        gateway: { observe: async (request) => hasPlace(occurrences) && request.afterRevision !== afterRevision ? { kind: ExecutionPublicationResultKind.Unavailable } : occurrences },
      })],
    ];
    const key = encodePostgresqlByteText(processInstanceId);
    let givenUp: RecoveryGivenUp | null = null;
    for (const [part, step] of steps) {
      if (part === "steps" && before.steps.isGivenUp) continue;
      const taken = await this.#take(session, key, part, step);
      givenUp = taken.givenUp;
      if (!taken.isThrough) break;
    }
    const after = await this.#stateAfter(session, processInstanceId);
    if (givenUp !== null || !after.steps.isOpenAfterEnd || after.steps.isGivenUp) return { progress: progressOf(before, after, answer), givenUp };
    // The engine has told all, so nothing that it can still answer ends the step.
    const { code, evidence } = openAfterEnd;
    givenUp = await noteFault(session, key, "steps", code, new TextEncoder().encode(JSON.stringify([code, evidence])), null);
    return { progress: progressOf(before, await this.#stateAfter(session, processInstanceId), answer), givenUp };
  }

  async #stateAfter(session: PostgresqlSession, processInstanceId: string): Promise<StoredHistoryState> {
    const after = await readHistoryState(session, processInstanceId);
    if (after === null) throw new Error("the registration of a locked instance is gone");
    return after;
  }

  /** Takes one step under a savepoint. `isThrough` is whether the next part may build on it. */
  async #take(session: PostgresqlSession, key: Uint8Array, part: HistoryPart, step: Step): Promise<Readonly<{ isThrough: boolean; givenUp: RecoveryGivenUp | null }>> {
    const giveUp = async (reason: string, evidence: Uint8Array, cause: RecoveryGivenUp["cause"]) =>
      ({ isThrough: false, givenUp: await noteFault(session, key, part, reason, evidence, cause) });
    await session.query({ text: "SAVEPOINT instance_history" });
    try {
      const result = await step.prepare(key);
      if (result.kind === PostgresqlOperateRecoveryStepKind.Fail) {
        return await giveUp(result.code, new TextEncoder().encode(JSON.stringify([result.code, result.evidence])), result.cause);
      }
      if ("apply" in result) await result.apply?.(session);
      if (result.cause !== null) this.#options.reportFailure(result.cause.error);
      return { isThrough: true, givenUp: null };
    } catch (error: unknown) {
      // Where the connection itself is at fault this fails as well, and with it the whole reading.
      await session.query({ text: "ROLLBACK TO SAVEPOINT instance_history" });
      if (error instanceof RecoveryItemRefusedError) return await giveUp(error.failureCode, error.failureEvidence, { error });
      this.#options.reportFailure(error);
      return { isThrough: false, givenUp: null };
    }
  }
}

const openAfterEnd = {
  code: PostgresqlOperateRecoveryFailureCode.ImpossibleAuthority, evidence: PostgresqlOperateRecoveryFailureEvidence.ExecutionAuthority,
} as const;

/** Notes that a part goes no further, so that nobody asks for it again. */
async function noteFault(
  session: PostgresqlSession, key: Uint8Array, part: HistoryPart, reason: string, evidence: Uint8Array, cause: RecoveryGivenUp["cause"],
): Promise<RecoveryGivenUp> {
  await session.query({
    text: `
      INSERT INTO ${historyFaultsTable} (process_instance_id, part, code, evidence, noticed_at_epoch_ms)
      VALUES ($1, $2, $3, $4, floor(extract(epoch FROM clock_timestamp()) * 1000)::bigint) ON CONFLICT (process_instance_id, part) DO NOTHING
    `,
    values: [key, part, reason, evidence],
  });
  return { reason, cause: cause ?? null };
}

/** Whether the answer holds only for the revision that was asked after. */
function hasPlace({ kind }: Readonly<{ kind: string }>): boolean {
  return kind === ExecutionPublicationResultKind.Available || kind === ExecutionPublicationResultKind.Gap;
}

function tellsNothingNew(stored: StoredHistoryState, { afterRevision, execution: answer }: AnsweredHistory): boolean {
  const { execution, steps } = stored;
  if (execution.isGivenUp || !execution.isWhole || !(steps.isWhole || steps.isGivenUp) || stored.isUnknownToEngine || stored.isNoteDue) return false;
  return afterRevision === execution.headRevision && answer.kind === ExecutionPublicationResultKind.Available && isSameHead(answer, execution);
}

function isSameHead({ page }: Extract<ExecutionPublicationResult, { kind: typeof ExecutionPublicationResultKind.Available }>, { headRevision, currentJson }: StoredHistoryState["execution"]): boolean {
  if (page.headRevision !== headRevision || page.batches.length > 0 || page.current === null) return false;
  try {
    return new TextDecoder().decode(serializeCanonicalExecutionPublicationValue(page.current)) === currentJson;
  } catch {
    // The step of the execution finds out what is wrong with it, and notes it beside the history alone.
    return false;
  }
}

function progressOf(before: StoredHistoryState, { execution, steps }: StoredHistoryState, answer: AnsweredHistory): HistoryProgress {
  const isAllToldStored = answer.revision === null ? hasPlace(answer.execution) : execution.headRevision >= answer.revision;
  if (!execution.isGivenUp && execution.isWhole && isAllToldStored) {
    if (steps.isWhole) return "whole";
    if (steps.isGivenUp) return "givenUp";
  }
  if (execution.isGivenUp) return "givenUp";
  const headsOf = (state: StoredHistoryState): string => JSON.stringify([
    state.execution.headRevision, state.execution.producerHeadRevision, state.execution.currentJson, state.steps.headRevision, state.steps.producerHeadRevision,
  ]);
  return headsOf(before) === headsOf({ ...before, execution, steps }) ? "stuck" : "goesOn";
}
