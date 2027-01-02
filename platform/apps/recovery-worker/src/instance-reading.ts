import { DiagnosedFailure, FailureDiagnosis, publicationIdentityForPublicProcessInstance } from "@bpmn-lean/platform-contracts";
import type { BpmnProcessReadingGateway } from "@bpmn-lean/platform-engine-gateway";
import { askedAfter, decodeOperateRecoveryCandidateKey, historyBatchesAtOnce, isHistorySettled, readHistoryState } from "@bpmn-lean/platform-operate";
import type { PostgresqlInstanceHistory, PostgresqlOpenIncidents, PostgresqlOperateRecoveryCandidateSource } from "@bpmn-lean/platform-operate";
import type { PostgresqlRuntime, PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";
import {
  answerWithinAttempt, columnKey, dueReadingsSql, endedMark, endSilence, foundInstance, longestUnreadSql, noRecoveryCandidates, RecoveryCandidatePager,
  RecoveryHandlerOutcomeKind, recordHistory, recordUnanswered, storeReading, storeUnsettled, takeTurns, unsettledAttemptsAtFault, unsettledReadingsSql,
  withActivitiesSql, withoutAttemptSql,
} from "@bpmn-lean/platform-recovery-runtime";
import type { InstancePart, RecoveryCandidatePage, RecoveryCause, RecoveryGivenUp, RecoveryHandlerContext, RecoveryHandlerOutcome, RecoveryLease, RecoveryShares } from "@bpmn-lean/platform-recovery-runtime";
import type { PostgresqlOpenTasks } from "@bpmn-lean/platform-work";

/**
 * An Activity that is under way or waits for its Worker changes without a step, and so does a step that waits for its Signals, for
 * which the engine names a time. No mark tells of either, so the instance is read again after a pause: a short one, or the list of
 * incidents would grow older than permitted between two readings. With many such instances it grows with their number, or their
 * questions would hold up those about what changed. That holds them at 83 a second from 1,667 to 5,000 instances; beyond that the
 * pause stays the longest and the questions grow with the number again.
 */
const activityPauseMs = { shortest: 20_000, longest: 60_000, forEachInstance: 12, countedEvery: 5_000 };

/**
 * How fast the turn through all instances goes while nothing else is due: 4 readings a second for the installation, so at 500 open
 * instances about 2 minutes and at 5,000 about 21. It slows down where one reading takes long, so that the turn never fills more than a
 * fifth of the time. While others are due without a pause it still has one reading every `overdueAfterMs` in each recovery Worker.
 */
const turnPace = { pauseMs: 250, pauseForEachReadingMs: 5, atOnce: 4, overdueAfterMs: 2_000 };
/** How many instances the turn offers for one claim. The first may be under way elsewhere. */
const offeredInTurn = 8;
/** How many instances whose last question had no answer one look finds. After an outage of the engine they fill all places, and looks are 250 ms apart. */
const unsettledAtOnce = 32;
/** What the last reading counts for in the mean time that one takes. */
const lastReadingShare = 0.2;

export type InstanceReadingOptions = Readonly<{
  database: PostgresqlRuntime;
  /** The family under which the instances are leased. */
  family: string;
  /** How far ahead the time of a lease of the family can be (`longestLeaseWaitMs`). */
  longestWaitMs: number;
  engine: Pick<BpmnProcessReadingGateway, "read">;
  tasks: PostgresqlOpenTasks;
  incidents: PostgresqlOpenIncidents;
  history: PostgresqlInstanceHistory;
  candidates: Pick<PostgresqlOperateRecoveryCandidateSource, "listHistories" | "listWished">;
  candidateLimit: number;
  reportFailure: (error: unknown) => void;
  /** A clock that nobody sets, by default the one of the process. */
  monotonicMs?: () => number;
}>;

/**
 * Reads the open instances of which something new is told, one question to the engine for all that is kept of an instance.
 *
 * Each part is stored for itself: one that could not be used costs neither the other part nor any other instance. The instance is then read
 * again after a pause that grows, and at once when something new is told of it. Only what the engine answers closes it, never that a list lacks it.
 *
 * One reading has at most `historyBatchesAtOnce` batches of the instance's history. A longer rest takes readings of its own, also after the
 * instance has ended, and these have a share of the claims, so that no list waits for them.
 */
export class InstanceReading {
  readonly #options: InstanceReadingOptions;
  readonly #pager = new RecoveryCandidatePager();
  #turnOverdueAtMs = -Infinity;
  /** The readings of the turn that were taken from the installation's pace and are still to be made here. */
  #turns = 0;
  #readingTakesMs = 0;
  #activityPause = { ms: activityPauseMs.shortest, countAgainAtMs: -Infinity };

  constructor(options: InstanceReadingOptions) {
    this.#options = options;
  }

  /**
   * How the readings share their places: the news come first, what is to be read again after an update may have half of the places beside them, and
   * the rests of histories a quarter. Whatever one of the lists has, and however many of its instances do not answer, the others go on.
   */
  shares({ places, questionsAtMost }: Readonly<{ places: number; questionsAtMost: number }>): RecoveryShares {
    return {
      listNews: async () => await this.listDue("news"),
      listUnsettled: async () => await this.listUnsettled(),
      listOthers: [
        { list: async () => await this.listDue("again"), places: Math.max(1, Math.floor(places / 2)) },
        { list: async () => await this.listHistories(), places: Math.max(1, Math.floor(places / 4)) },
      ],
      listWished: async () => await this.listWished(),
      listAtRest: async () => await this.listTurn(),
      pageSize: this.#options.candidateLimit,
      attemptsAtMost: questionsAtMost,
    };
  }

  /** What is due, without the instances that an attempt is under way for or had no result (`listUnsettled`). */
  async listDue(which: "news" | "again"): Promise<RecoveryCandidatePage> {
    const { database, family, candidateLimit } = this.#options;
    return await this.#pager.page(database, { family: which, text: withoutAttemptSql(dueReadingsSql(which), family), key: columnKey("candidate_key") }, candidateLimit);
  }

  /** The instances whose last question had no answer, once their pause is over. */
  async listUnsettled(): Promise<RecoveryCandidatePage> {
    const { database, family, longestWaitMs } = this.#options;
    return await this.#pager.inOrder(database, { text: unsettledReadingsSql(family, longestWaitMs), key: columnKey("candidate_key") }, unsettledAtOnce);
  }

  /** The instances of whose histories something has still to be read. */
  async listHistories(): Promise<RecoveryCandidatePage> {
    return await this.#options.candidates.listHistories(this.#options.candidateLimit);
  }

  /** What goes before the others: the turn where it did not go on for too long, and else the instances that somebody waits for. */
  async listWished(): Promise<RecoveryCandidatePage> {
    const overdue = await this.#listOverdueTurn();
    return overdue.length > 0 ? overdue : await this.#options.candidates.listWished();
  }

  /** The next instances of the turn where it did not go on for too long, as others are due all the time. */
  async #listOverdueTurn(): Promise<RecoveryCandidatePage> {
    if (this.#nowMs() < this.#turnOverdueAtMs) return noRecoveryCandidates;
    this.#turnOverdueAtMs = this.#nowMs() + turnPace.overdueAfterMs;
    return await this.#longestUnread();
  }

  /** The next instances of the turn at its own pace, for a claim that finds nothing else to do. */
  async listTurn(): Promise<RecoveryCandidatePage> {
    const longestUnread = await this.#longestUnread();
    if (longestUnread.length === 0) return longestUnread;
    if (this.#turns === 0) {
      const pauseMs = Math.ceil(Math.max(turnPace.pauseMs, this.#readingTakesMs * turnPace.pauseForEachReadingMs));
      this.#turns = await takeTurns(this.#options.database, { pauseMs, atMost: turnPace.atOnce });
    }
    if (this.#turns === 0) return noRecoveryCandidates;
    this.#turns -= 1;
    this.#turnOverdueAtMs = this.#nowMs() + turnPace.overdueAfterMs;
    return longestUnread;
  }

  async #longestUnread(): Promise<RecoveryCandidatePage> {
    const { database, family, longestWaitMs } = this.#options;
    return await this.#pager.inOrder(database, { text: longestUnreadSql(family, undefined, longestWaitMs), key: columnKey("candidate_key") }, offeredInTurn);
  }

  #nowMs(): number {
    return (this.#options.monotonicMs ?? (() => performance.now()))();
  }

  /**
   * When an instance is read again though its mark stays: after that pause, while it has an Activity out or its engine names a time.
   * The time itself is not waited for: until then the list would call the reading older than permitted.
   */
  async #lookAgainAt({ activities, lookAgainAtMs }: Readonly<{ activities: boolean; lookAgainAtMs: number | null }>, nowEpochMs: number): Promise<number | null> {
    return activities || lookAgainAtMs !== null ? nowEpochMs + await this.#pauseForActivities() : null;
  }

  async #pauseForActivities(): Promise<number> {
    const { database } = this.#options;
    if (this.#nowMs() >= this.#activityPause.countAgainAtMs) {
      const { rows: [row] } = await database.query({ text: withActivitiesSql });
      const { shortest, longest, forEachInstance, countedEvery } = activityPauseMs;
      this.#activityPause = { ms: Math.min(longest, Math.max(shortest, Number(row?.instances) * forEachInstance)), countAgainAtMs: this.#nowMs() + countedEvery };
    }
    return this.#activityPause.ms;
  }

  async handle(
    { itemKey, leftBehind, attempt: attempts }: Pick<RecoveryLease, "itemKey" | "leftBehind" | "attempt">, attempt: Pick<RecoveryHandlerContext, "applyWhileOwned" | "deadlineEpochMs">,
  ): Promise<RecoveryHandlerOutcome> {
    const { database, family, engine, tasks, incidents, history, reportFailure } = this.#options;
    const processInstanceId = decodeOperateRecoveryCandidateKey(itemKey);
    // Before the question, so that whatever is done meanwhile counts as later than the answer.
    const before = await foundInstance(database, processInstanceId);
    const operate = await incidents.registered(database, processInstanceId);
    const work = await tasks.registered(database, processInstanceId);
    const damaged = [operate, work].find((registration) => registration !== null && "damage" in registration);
    const damage: RecoveryCause = damaged !== undefined && damaged !== null && "damage" in damaged
      ? { error: new DiagnosedFailure(FailureDiagnosis.InstanceRecordDamaged, { processInstanceId, cause: damaged.damage }) } : null;
    const openIncidents = operate !== null && !("damage" in operate) && operate.observation !== "closed" ? operate : null;
    const openTasks = work !== null && !("damage" in work) && work.observation !== "closed" ? work : null;
    const stored = operate === null || "damage" in operate ? null : await readHistoryState(database, processInstanceId);
    const isOpen = openIncidents !== null || openTasks !== null;
    const asked = openIncidents ?? openTasks ?? (stored === null || isHistorySettled(stored) || operate === null || "damage" in operate ? null : operate);
    if (asked === null) {
      return damage === null
        ? { kind: RecoveryHandlerOutcomeKind.Complete, apply: async () => undefined, cause: null }
        : { kind: RecoveryHandlerOutcomeKind.Undecided, cause: damage };
    }

    // Operate closes a registration only when the engine told the end or when an operator released the instance.
    const isKnownEnd = operate !== null && "observation" in operate && operate.observation === "closed";
    const partsOf = async (answer: Readonly<{ work: Parameters<PostgresqlOpenTasks["prepare"]>[1]; incidents: unknown }>): Promise<readonly InstancePart[]> => [
      ...(openIncidents !== null ? [incidents.prepare(openIncidents, answer.incidents)] : operate === null ? [incidents.unregistered(processInstanceId)] : []),
      ...(openTasks !== null ? [await tasks.prepare(openTasks, answer.work, isKnownEnd)] : work === null ? [tasks.unregistered(processInstanceId)] : []),
    ];
    const noAnswer = { status: "unreadable", cause: new Error("no attempt settled anything") } as const;
    const unreadable = await partsOf({ work: noAnswer, incidents: noAnswer });
    // One that ended is in no list, so nobody has to be told that it cannot be read.
    const noteUnsettled = async (session: PostgresqlSession, diagnosis: FailureDiagnosis, atLeast?: number): Promise<number> => {
      const inARow = isOpen ? await storeUnsettled(session, processInstanceId, before, unreadable, atLeast) : 0;
      if (inARow === unsettledAttemptsAtFault) reportFailure(new DiagnosedFailure(diagnosis, { processInstanceId }));
      return inARow;
    };
    if (leftBehind === true) {
      // Before the question, since this attempt may end as the ones before it. Nobody counts that for one that ended, but its attempts are counted.
      let inARow = isOpen ? 0 : attempts - 1;
      await attempt.applyWhileOwned(async (session) => { inARow = Math.max(inARow, await noteUnsettled(session, FailureDiagnosis.InstanceEndsAttempts)); });
      // A Worker that has ended pauses for nobody, so this attempt gives its turn away for a pause that grows, and the next one asks.
      if (inARow >= unsettledAttemptsAtFault) return { kind: RecoveryHandlerOutcomeKind.Undecided, cause: null };
    }

    const unanswered = (cause: RecoveryCause): RecoveryHandlerOutcome => ({
      kind: RecoveryHandlerOutcomeKind.Undecided, cause, apply: async (session) => { if (isOpen) await recordUnanswered(session, processInstanceId, before); },
    });
    const afterRevision = stored === null ? 0 : askedAfter(stored);
    let answer;
    const askedAtMs = this.#nowMs();
    try {
      answer = await answerWithinAttempt(async () => await engine.read({
        locator: asked.locator, ...publicationIdentityForPublicProcessInstance(asked.instance), afterRevision, limit: historyBatchesAtOnce,
      }), attempt);
    } catch (error: unknown) {
      return unanswered({ error });
    } finally {
      this.#readingTakesMs += (this.#nowMs() - askedAtMs - this.#readingTakesMs) * lastReadingShare;
    }
    const { work: answeredTasks } = answer;
    if (answeredTasks.status === "unavailable" || answer.incidents.status === "unavailable") return unanswered(null);

    let parts: readonly InstancePart[];
    let advance: Awaited<ReturnType<PostgresqlInstanceHistory["prepare"]>> = null;
    try {
      parts = await partsOf(answer);
      if (stored !== null && operate !== null && !("damage" in operate)) advance = await history.prepare(operate, stored, { ...answer, afterRevision });
    } catch (error: unknown) {
      // Neither asks the database, whose failures reach nobody here, so this is what the engine told of the one instance.
      return { kind: RecoveryHandlerOutcomeKind.Undecided, cause: { error }, apply: async (session) => { await noteUnsettled(session, FailureDiagnosis.InstanceReadingFails); } };
    }
    const [cause = damage, ...furtherCauses] = [damage, ...parts.map((part) => part.cause)].filter((each) => each !== null);
    for (const { error } of furtherCauses) reportFailure(error);
    const isWhole = damage === null && parts.every((part) => part.isWhole);
    const lookAgainAtEpochMs = await this.#lookAgainAt(answer, before.nowEpochMs);
    const byWorker = answeredTasks.status === "open" || answeredTasks.status === "unreadable";
    return {
      // One that is not whole keeps its pause with its reading. A lease would hold up what is told of the instance meanwhile.
      kind: RecoveryHandlerOutcomeKind.Complete,
      cause,
      apply: async (session) => {
        // Temporal tells of an end and of an unknown instance by itself.
        if (byWorker) await endSilence(session, family);
        const history: { givenUp: RecoveryGivenUp | null } = { givenUp: null };
        await storeReading(session, {
          processInstanceId, readAtEpochMs: before.nowEpochMs, mark: answer.mark === null || answer.running ? answer.mark : endedMark, listedMark: before.listedMark,
          lookAgainAtEpochMs, actionHeads: before.actionHeads,
        }, parts, isWhole, async () => {
          if (stored === null) return;
          const advanced = await advance?.(session) ?? { progress: "whole", givenUp: null };
          history.givenUp = advanced.givenUp;
          await recordHistory(session, processInstanceId, before, advanced.progress);
        });
        return history.givenUp ?? undefined;
      },
      ifFailed: async (session, failure) => {
        await noteUnsettled(session, FailureDiagnosis.InstanceReadingFails, failure === "refusedValues" ? unsettledAttemptsAtFault : undefined);
      },
    };
  }
}
