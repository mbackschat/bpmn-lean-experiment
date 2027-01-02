import type { PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import { decodeExactText } from "@bpmn-lean/platform-postgresql-runtime/exact-text";
import { columnKey, isHistoryDueSql, isOpenSql, latelyActedOnSql, RecoveryCandidatePager, unansweredAtOnce, unansweredItemsSql } from "@bpmn-lean/platform-recovery-runtime";
import type { RecoveryCandidatePage } from "@bpmn-lean/platform-recovery-runtime";

import { enginePopulationDueSql } from "./postgresql-engine-population-repository.js";
import { instanceSearchDueSql } from "./postgresql-instance-search-repository.js";
import { instanceDeletionDueSql } from "./postgresql-deletion-clearing.js";
import { historyDeletionDueSql } from "./postgresql-history-deletion.js";
import { sentCommandsDueSql } from "./postgresql-sent-command-repository.js";
import { historyBacklogSql } from "./postgresql-instance-history-state.js";
import { countingWishSql, readingWishesTable } from "./postgresql-reading-wishes.js";
import { instancesOutsideTotals, isUncountedSql } from "./postgresql-step-statistics.js";

const maximumCandidateLimit = 1_000;

/**
 * How many instances one look names. The loop takes one of them and looks up the lease rows of all, so with more each claim would cost
 * more the more pages are open. Who asks for one behind them waits until these are read or a minute old.
 */
const maximumWishes = 100;
/**
 * How many of the instances outside the totals one look for uncounted ones sees. Each Worker looks about four times a second for as long as it
 * runs, while after a migration, when all of them are uncounted, a batch takes 100.
 */
const lookedAtForCount = 200;
const auditStreamKey = new TextEncoder().encode("stream");
const enginePopulationKey = new TextEncoder().encode("population");
const instanceSearchKey = new TextEncoder().encode("search");
const sentMessagesKey = new TextEncoder().encode("messages");
const historyDeletionKey = new TextEncoder().encode("deletion");
const instanceDeletionKey = new TextEncoder().encode("instances");

export enum OperatePostgresqlRecoveryFamily {
  IncidentAction = "operate.incident-action",
  IncidentAudit = "operate.incident-audit",
  StepStatistics = "operate.step-statistics",
  EnginePopulation = "operate.engine-population",
  InstanceSearch = "operate.instance-search",
  SentMessages = "operate.sent-messages",
  HistoryDeletion = "operate.history-deletion",
  InstanceDeletion = "operate.instance-deletion",
}

/** Whether the outcome of `action` is still unknown. */
const isUndecidedSql = (action: string): string => `${action}.state IN ('reserved', 'submitting', 'indeterminate')`;

/**
 * How many Retries and Releases of one instance may have been sent without an answer. Temporal keeps ten inputs of one Workflow that are not answered and
 * refuses the next one, a cancellation or a person's own completion too. So those of an instance that does not answer must not fill that.
 */
const unansweredOfOneInstance = 3;

/**
 * The undecided actions that were not sent yet. Of the Retries and Releases of one instance only as many as are missing to `unansweredOfOneInstance`, the
 * ones given first before the others. The others follow once an answer came, and `holds_back` says of an action that its instance has such others. Cancellations are not limited, and no kind waits for another one.
 *
 * None waits for the action history, which can stand still for days at an event that cannot be read: a cancellation held back until then would end an
 * instance that somebody has repaired meanwhile.
 *
 * Every undecided action is read once at each look, in whatever number one instance has them. To look for the others of its instance from each of them
 * would take a time that grows with the square of their number.
 */
const untriedActionsSql = `
  SELECT candidate_key, is_limited AND untried > ${String(unansweredOfOneInstance)} - tried_of_instance AS holds_back FROM (
    SELECT candidate_key, is_limited, was_tried, tried_of_instance,
      count(*) OVER (PARTITION BY instance, is_limited, was_tried) AS untried,
      row_number() OVER (PARTITION BY instance, is_limited, was_tried ORDER BY given, candidate_key) AS place
    FROM (
      SELECT action.action_id AS candidate_key, action.hosting_process_instance_id AS instance, kind.is_limited, lease.item_key IS NOT NULL AS was_tried,
        count(*) FILTER (WHERE kind.is_limited AND lease.state <> 'failed') OVER of_instance AS tried_of_instance,
        CASE WHEN count(*) OVER of_instance > ${String(unansweredOfOneInstance)} THEN (
          SELECT event.ordinal FROM bpmn_platform.operate_incident_action_audit_outbox AS event
          WHERE event.action_id = action.action_id AND event.action_outcome = 'reserved'
        ) END AS given
      FROM bpmn_platform.operate_incident_actions AS action
      CROSS JOIN LATERAL (SELECT action.action_kind IN ('retryIncident', 'releaseHeldStep') AS is_limited) AS kind
      LEFT JOIN bpmn_platform.recovery_leases AS lease
        ON lease.family = '${OperatePostgresqlRecoveryFamily.IncidentAction}' AND lease.item_key = action.action_id AND lease.attempt_count > 0
      WHERE ${isUndecidedSql("action")}
      WINDOW of_instance AS (PARTITION BY action.hosting_process_instance_id)
    ) AS undecided
  ) AS ranked
  WHERE NOT was_tried AND (NOT is_limited OR place <= ${String(unansweredOfOneInstance)} - tried_of_instance)
`;

const isOpenActionSql = `EXISTS (
  SELECT 1 FROM bpmn_platform.operate_incident_actions AS action WHERE action.action_id = lease.item_key AND ${isUndecidedSql("action")}
)`;

/**
 * Discovers one bounded, deterministic candidate page over a caller-owned PostgreSQL runtime.
 *
 * Limits are validated before SQL and capped at 1,000. A population family walks its bytea identity
 * keys bytewise with the shared pager, whose place lives with this source. The actions are those that were not sent yet, and `listUnansweredActions` has the others. The audit family returns the
 * exact `stream` singleton at cardinality zero or one, the look at the engine `population` where none was answered for ten minutes, the search for instances without a record `search` where its next step is due, the sent Messages without an answer `messages` where the turn of one has come, and the ended instances `deletion` where one has no time of its end or they are to be counted, and `instances` where some of them may be decided on, cleared or brought back. The step statistics list the instances whose steps are not counted up to their head, which are
 * those stored before the statistics were and those of which a migration deleted the count, and look for them in turn among the running ones, at 200 in each call. Every key is returned as a detached byte array. The source does not claim leases, mutate domain state, scan
 * Product 1, or close the supplied runtime; database and retained-value failures propagate.
 */
export class PostgresqlOperateRecoveryCandidateSource {
  readonly #pager = new RecoveryCandidatePager();

  constructor(private readonly runtime: PostgresqlRuntime) {}

  async listCandidateKeys(
    family: OperatePostgresqlRecoveryFamily,
    limitValue: number,
  ): Promise<RecoveryCandidatePage> {
    const limit = requirePositiveSafeInteger(limitValue);
    switch (family) {
      case OperatePostgresqlRecoveryFamily.IncidentAction:
        return await this.#pager.page(this.runtime, {
          family,
          text: untriedActionsSql,
          key: columnKey("candidate_key"),
          holdsBack: "holds_back",
        }, limit);
      case OperatePostgresqlRecoveryFamily.IncidentAudit:
        return await this.#pager.singleton(this.runtime, auditStreamKey, `
          SELECT 1
          FROM bpmn_platform.operate_incident_action_audit_outbox
          WHERE delivered = false
        `);
      case OperatePostgresqlRecoveryFamily.StepStatistics:
        return await this.#pager.walk(this.runtime, { ...instancesOutsideTotals, family }, isUncountedSql, Math.min(limit, lookedAtForCount));
      case OperatePostgresqlRecoveryFamily.EnginePopulation:
        return await this.#pager.singleton(this.runtime, enginePopulationKey, enginePopulationDueSql);
      case OperatePostgresqlRecoveryFamily.InstanceSearch:
        return await this.#pager.singleton(this.runtime, instanceSearchKey, instanceSearchDueSql);
      case OperatePostgresqlRecoveryFamily.SentMessages:
        return await this.#pager.singleton(this.runtime, sentMessagesKey, sentCommandsDueSql);
      case OperatePostgresqlRecoveryFamily.HistoryDeletion:
        return await this.#pager.singleton(this.runtime, historyDeletionKey, historyDeletionDueSql);
      case OperatePostgresqlRecoveryFamily.InstanceDeletion:
        return await this.#pager.singleton(this.runtime, instanceDeletionKey, instanceDeletionDueSql);
      default:
        throw new TypeError(`unknown Operate PostgreSQL recovery family: ${String(family)}`);
    }
  }

  /** The actions that were sent and had no answer, once their pause is over. `longestWaitMs` is how far ahead the time of a lease can be. */
  async listUnansweredActions(longestWaitMs: number): Promise<RecoveryCandidatePage> {
    return await this.#pager.inOrder(this.runtime, {
      text: unansweredItemsSql(OperatePostgresqlRecoveryFamily.IncidentAction, isOpenActionSql, longestWaitMs), key: columnKey("candidate_key"),
    }, unansweredAtOnce);
  }

  /** The instances of whose histories something has still to be read (`historyBacklogSql`), page by page through all of them. */
  async listHistories(limitValue: number): Promise<RecoveryCandidatePage> {
    return await this.#pager.page(this.runtime, { family: "histories", text: historyBacklogSql(), key: columnKey("candidate_key") }, requirePositiveSafeInteger(limitValue));
  }

  /**
   * The open instances that somebody waits for: those that an action was sent to since they were read, the last one at the front, in turns with
   * those that somebody looks at and that were not read since (`PostgresqlReadingWishes`), or whose history was not read to its end, the one
   * wished for first at the front.
   */
  async listWished(): Promise<RecoveryCandidatePage> {
    return await this.#pager.inOrder(this.runtime, {
      text: `
        WITH offered (process_instance_id, place) AS (
          SELECT acted.process_instance_id, 2 * row_number() OVER (ORDER BY acted.behind, acted.process_instance_id) - 1
          FROM (${latelyActedOnSql}) AS acted
          WHERE ${isOpenSql("acted.process_instance_id")}
          UNION ALL
          SELECT wish.process_instance_id, 2 * row_number() OVER (ORDER BY wish.asked_at_epoch_ms, wish.process_instance_id)
          FROM ${readingWishesTable} AS wish
          JOIN ${allInstances} AS process ON process.process_instance_id = wish.process_instance_id
          LEFT JOIN bpmn_platform.instance_readings AS reading ON reading.process_instance_id = wish.process_instance_id
          WHERE ${countingWishSql("wish")} AND process.observation IN ('active', 'indeterminate')
            AND ((reading.read_at_epoch_ms >= wish.asked_at_epoch_ms) IS NOT TRUE OR ${isHistoryDueSql("reading")})
        )
        SELECT process_instance_id AS candidate_key FROM offered GROUP BY process_instance_id ORDER BY min(place) LIMIT $1
      `,
      key: columnKey("candidate_key"),
    }, maximumWishes);
  }
}

const allInstances = "bpmn_platform.operate_process_instances";

/**
 * Strictly decodes one nonempty byte-preserving UTF-8 key before any database or gateway call.
 * U+0000 is valid because PostgreSQL stores these identities as bytea rather than text. Malformed or
 * non-round-tripping bytes throw `TypeError`; the input is never normalized or mutated.
 */
export function decodeOperateRecoveryCandidateKey(value: Uint8Array): string {
  if (!(value instanceof Uint8Array) || value.byteLength === 0) {
    throw new TypeError("Operate PostgreSQL recovery candidate key must be nonempty bytea");
  }
  let decoded: string;
  try {
    decoded = decodeExactText(value);
  } catch {
    throw new TypeError("Operate PostgreSQL recovery candidate key must be exact UTF-8");
  }
  const encoded = new TextEncoder().encode(decoded);
  if (
    encoded.byteLength !== value.byteLength ||
    !encoded.every((byte, index) => byte === value[index])
  ) {
    throw new TypeError("Operate PostgreSQL recovery candidate key must be exact UTF-8");
  }
  return decoded;
}

function requirePositiveSafeInteger(value: number): number {
  if (!Number.isSafeInteger(value) || value <= 0 || value > maximumCandidateLimit) {
    throw new TypeError(
      `Operate PostgreSQL recovery candidate limit must be a positive safe integer at most ${maximumCandidateLimit}`,
    );
  }
  return value;
}
