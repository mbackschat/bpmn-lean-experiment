import { publicationIdentityForPublicProcessInstance } from "@bpmn-lean/platform-contracts";
import type { BpmnProcessReadingGateway } from "@bpmn-lean/platform-engine-gateway";
import { decodeOperateRecoveryCandidateKey } from "@bpmn-lean/platform-operate";
import type { PostgresqlOpenIncidents } from "@bpmn-lean/platform-operate";
import type { PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import {
  answerWithinAttempt, columnKey, dueReadingsSql, endSilence, foundInstance, longestUnreadSql, noRecoveryCandidates, RecoveryCandidatePager,
  RecoveryHandlerOutcomeKind, recordUnanswered, storeReading,
} from "@bpmn-lean/platform-recovery-runtime";
import type { InstancePart, RecoveryCandidatePage, RecoveryCause, RecoveryHandlerContext, RecoveryHandlerOutcome } from "@bpmn-lean/platform-recovery-runtime";
import type { PostgresqlOpenTasks } from "@bpmn-lean/platform-work";

/** An Activity that is under way or waits for its Worker changes without a step, so no mark tells of it, and the instance is read again after this long. */
const activityLookMs = 60_000;

/** The loop asks for the instance of the safety net before every claim, and it is one an hour or a silent engine. */
const safetyNetEveryMs = 2_000;

export type InstanceReadingOptions = Readonly<{
  database: PostgresqlRuntime;
  /** The family under which the instances are leased. */
  family: string;
  engine: Pick<BpmnProcessReadingGateway, "read">;
  tasks: PostgresqlOpenTasks;
  incidents: PostgresqlOpenIncidents;
  candidateLimit: number;
  /** A clock that nobody sets, by default the one of the process. */
  monotonicMs?: () => number;
}>;

/**
 * Reads the open instances of which something new is told, one question to the engine for all that is kept of an instance.
 *
 * Each part is stored for itself: one that could not be used costs neither the other part nor any other instance. The instance then stays
 * due, and its question waits longer each time. Only what the engine answers closes it, never that a list lacks it.
 */
export class InstanceReading {
  readonly #options: InstanceReadingOptions;
  readonly #pager = new RecoveryCandidatePager();
  #safetyNetAgainAtMs = -Infinity;

  constructor(options: InstanceReadingOptions) {
    this.#options = options;
  }

  async listDue(): Promise<RecoveryCandidatePage> {
    const { database, family, candidateLimit } = this.#options;
    return await this.#pager.page(database, { family, text: dueReadingsSql(), key: columnKey("candidate_key") }, candidateLimit);
  }

  async listLongestUnread(): Promise<RecoveryCandidatePage> {
    const { database, family, monotonicMs = () => performance.now() } = this.#options;
    if (monotonicMs() < this.#safetyNetAgainAtMs) return noRecoveryCandidates;
    this.#safetyNetAgainAtMs = monotonicMs() + safetyNetEveryMs;
    return await this.#pager.inOrder(database, { text: longestUnreadSql(family), key: columnKey("candidate_key") }, 1);
  }

  async handle(itemKey: Uint8Array, attempt: Pick<RecoveryHandlerContext, "deadlineEpochMs">): Promise<RecoveryHandlerOutcome> {
    const { database, family, engine, tasks, incidents } = this.#options;
    const processInstanceId = decodeOperateRecoveryCandidateKey(itemKey);
    // Before the question, so that whatever is done meanwhile counts as later than the answer.
    const before = await foundInstance(database, processInstanceId);
    const operate = await incidents.registered(database, processInstanceId);
    const work = await tasks.registered(database, processInstanceId);
    const damaged = [operate, work].find((registration) => registration !== null && "damage" in registration);
    const damage: RecoveryCause = damaged !== undefined && damaged !== null && "damage" in damaged ? { error: damaged.damage } : null;
    const openIncidents = operate !== null && !("damage" in operate) && operate.observation !== "closed" ? operate : null;
    const openTasks = work !== null && !("damage" in work) && work.observation !== "closed" ? work : null;
    const open = openIncidents ?? openTasks;
    if (open === null) {
      return damage === null
        ? { kind: RecoveryHandlerOutcomeKind.Complete, apply: async () => undefined, cause: null }
        : { kind: RecoveryHandlerOutcomeKind.Undecided, cause: damage };
    }

    const unanswered = (cause: RecoveryCause): RecoveryHandlerOutcome => ({
      kind: RecoveryHandlerOutcomeKind.Undecided, cause, apply: async (session) => { await recordUnanswered(session, processInstanceId, before); },
    });
    let answer;
    try {
      answer = await answerWithinAttempt(async () => await engine.read({
        locator: open.locator, ...publicationIdentityForPublicProcessInstance(open.instance), afterRevision: 0, limit: 1,
      }), attempt);
    } catch (error: unknown) {
      return unanswered({ error });
    }
    const { work: answeredTasks } = answer;
    if (answeredTasks.status === "unavailable" || answer.incidents.status === "unavailable") return unanswered(null);

    const parts: InstancePart[] = [];
    if (openIncidents !== null) parts.push(incidents.prepare(openIncidents, answer.incidents));
    else if (operate === null) parts.push(incidents.unregistered(processInstanceId));
    if (openTasks !== null) {
      // Operate closes a registration only when the engine told the end or when an operator released the instance.
      parts.push(await tasks.prepare(openTasks, answeredTasks, operate !== null && "observation" in operate && operate.observation === "closed"));
    } else if (work === null) {
      parts.push(tasks.unregistered(processInstanceId));
    }
    const isWhole = damage === null && parts.every((part) => part.isWhole);
    const byWorker = answeredTasks.status === "open" || answeredTasks.status === "unreadable";
    return {
      kind: isWhole ? RecoveryHandlerOutcomeKind.Complete : RecoveryHandlerOutcomeKind.Undecided,
      cause: damage ?? parts.find(({ cause }) => cause !== null)?.cause ?? null,
      apply: async (session) => {
        await storeReading(session, {
          processInstanceId, readAtEpochMs: before.nowEpochMs, mark: answer.mark, listedMark: before.listedMark,
          lookAgainAtEpochMs: answer.activities ? before.nowEpochMs + activityLookMs : null, actionHeads: before.actionHeads,
        }, parts, isWhole);
        // Temporal tells of an end and of an unknown instance by itself.
        if (byWorker) await endSilence(session, family);
      },
    };
  }
}
