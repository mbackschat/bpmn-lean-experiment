import type { PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import { decodeExactText } from "@bpmn-lean/platform-postgresql-runtime/exact-text";
import { columnKey, RecoveryCandidatePager, replacedSnapshotsPending } from "@bpmn-lean/platform-recovery-runtime";
import type { RecoveryCandidatePage } from "@bpmn-lean/platform-recovery-runtime";

import { enginePopulationDueSql } from "./postgresql-engine-population-repository.js";
import { instanceSearchDueSql } from "./postgresql-instance-search-repository.js";
import { isOpenOccurrenceSql } from "./flow-node-occurrence-storage.js";
import { incidentSnapshotTables, PostgresqlIncidentSnapshotGeneration } from "./postgresql-incident-snapshot-generation.js";
import { countingWishSql, readingWishesTable } from "./postgresql-reading-wishes.js";
import { countableHeadersSql, postgresqlStepStatisticsTables } from "./postgresql-step-statistics.js";

const maximumCandidateLimit = 1_000;

/**
 * How many wishes one look names. The loop takes one of them and looks up the lease rows of all, so with more each claim would cost
 * more the more pages are open. Who asks for one behind them waits until these are read or a minute old.
 */
const maximumWishes = 100;
const auditStreamKey = new TextEncoder().encode("stream");
const replacedSnapshotsKey = new TextEncoder().encode("replaced");
const enginePopulationKey = new TextEncoder().encode("population");
const instanceSearchKey = new TextEncoder().encode("search");

export enum OperatePostgresqlRecoveryFamily {
  IncidentAction = "operate.incident-action",
  IncidentAudit = "operate.incident-audit",
  CommittedExecution = "operate.committed-execution",
  FlowNodeOccurrence = "operate.flow-node-occurrence",
  IncidentSnapshot = "operate.incident-snapshot",
  ReplacedSnapshots = "operate.replaced-snapshots",
  StepStatistics = "operate.step-statistics",
  EnginePopulation = "operate.engine-population",
  InstanceSearch = "operate.instance-search",
}

/**
 * Discovers one bounded, deterministic candidate page over a caller-owned PostgreSQL runtime.
 *
 * Limits are validated before SQL and capped at 1,000. A population family walks its bytea identity
 * keys bytewise with the shared pager, whose place lives with this source. The audit family returns the
 * exact `stream` singleton at cardinality zero or one, the clean-up of replaced snapshots likewise `replaced`, the look at the engine `population` where none was answered for ten minutes, the search for instances without a record `search` where its next step is due, and incident snapshots additionally require an
 * explicit positive freshness threshold. The step statistics list the instances that could be counted and are not, which only
 * those stored before the statistics are. Every key is returned as a detached byte array. The source does not claim leases, mutate domain state, scan
 * Product 1, or close the supplied runtime; database and retained-value failures propagate.
 */
export class PostgresqlOperateRecoveryCandidateSource {
  readonly #pager = new RecoveryCandidatePager();
  readonly #incidentSnapshots: PostgresqlIncidentSnapshotGeneration;

  constructor(private readonly runtime: PostgresqlRuntime) {
    this.#incidentSnapshots = new PostgresqlIncidentSnapshotGeneration(runtime);
  }

  async listCandidateKeys(
    family: OperatePostgresqlRecoveryFamily,
    limitValue: number,
    incidentSnapshotMaxAgeMs?: number,
  ): Promise<RecoveryCandidatePage> {
    const limit = requirePositiveSafeInteger(limitValue);
    switch (family) {
      case OperatePostgresqlRecoveryFamily.IncidentAction:
        return await this.#pager.page(this.runtime, {
          family,
          text: `
            SELECT action_id AS candidate_key
            FROM bpmn_platform.operate_incident_actions
            WHERE state IN ('reserved', 'submitting', 'indeterminate')
          `,
          key: columnKey("candidate_key"),
        }, limit);
      case OperatePostgresqlRecoveryFamily.IncidentAudit:
        return await this.#pager.singleton(this.runtime, auditStreamKey, `
          SELECT 1
          FROM bpmn_platform.operate_incident_action_audit_outbox
          WHERE delivered = false
        `);
      case OperatePostgresqlRecoveryFamily.CommittedExecution:
        return await this.#pager.page(this.runtime, { family, text: executionCandidates(unsettledExecutions), key: columnKey("candidate_key") }, limit);
      case OperatePostgresqlRecoveryFamily.FlowNodeOccurrence:
        return await this.#pager.page(this.runtime, { family, text: occurrenceCandidates(unsettledOccurrences), key: columnKey("candidate_key") }, limit);
      case OperatePostgresqlRecoveryFamily.IncidentSnapshot:
        if (incidentSnapshotMaxAgeMs === undefined) {
          throw new TypeError("incident snapshot maximum age is required");
        }
        return await this.#incidentSnapshots.listCandidateKeys(limit, incidentSnapshotMaxAgeMs);
      case OperatePostgresqlRecoveryFamily.ReplacedSnapshots:
        return await this.#pager.singleton(this.runtime, replacedSnapshotsKey, replacedSnapshotsPending(incidentSnapshotTables));
      case OperatePostgresqlRecoveryFamily.StepStatistics:
        return await this.#pager.page(this.runtime, {
          family,
          text: `
            SELECT process.process_instance_id AS candidate_key
            FROM bpmn_platform.operate_process_instances AS process
            INNER JOIN bpmn_platform.operate_execution_publications AS execution
              ON execution.process_instance_id = process.process_instance_id
            LEFT JOIN bpmn_platform.operate_flow_node_occurrence_publications AS occurrence
              ON occurrence.process_instance_id = process.process_instance_id
            WHERE NOT process.counted AND NOT EXISTS (
              SELECT 1 FROM ${postgresqlStepStatisticsTables.contributions} AS contribution
              WHERE contribution.process_instance_id = process.process_instance_id
            ) AND ${countableHeadersSql}
          `,
          key: columnKey("candidate_key"),
        }, limit);
      case OperatePostgresqlRecoveryFamily.EnginePopulation:
        return await this.#pager.singleton(this.runtime, enginePopulationKey, enginePopulationDueSql);
      case OperatePostgresqlRecoveryFamily.InstanceSearch:
        return await this.#pager.singleton(this.runtime, instanceSearchKey, instanceSearchDueSql);
      default:
        throw new TypeError(`unknown Operate PostgreSQL recovery family: ${String(family)}`);
    }
  }

  /**
   * The instances of which the family has stored nothing at all, the one registered first at the front, since the step
   * metrics count an instance only once both families have read it. It looks at the 1,000 newest instances alone, so what it
   * costs does not grow with the installation; an older one that was never read waits for its turn in the pages.
   */
  async listNeverRead(
    family: OperatePostgresqlRecoveryFamily.CommittedExecution | OperatePostgresqlRecoveryFamily.FlowNodeOccurrence,
  ): Promise<RecoveryCandidatePage> {
    const unread = family === OperatePostgresqlRecoveryFamily.CommittedExecution
      ? executionCandidates(newestWithout("operate_execution_publications"))
      : occurrenceCandidates(newestWithout("operate_flow_node_occurrence_publications"));
    return await this.#pager.inOrder(this.runtime, {
      text: `SELECT candidate_key FROM (${unread}) AS unread ORDER BY population_ordinal LIMIT $1`,
      key: columnKey("candidate_key"),
    }, newestInstances);
  }

  /**
   * The instances that somebody looks at and that the family has not read since (`PostgresqlReadingWishes`), the one wished for
   * first at the front. The steps of one follow once its execution was read for the wish: read before, they would have to wait for it.
   */
  async listWished(
    family: OperatePostgresqlRecoveryFamily.CommittedExecution | OperatePostgresqlRecoveryFamily.FlowNodeOccurrence,
  ): Promise<RecoveryCandidatePage> {
    const candidates = family === OperatePostgresqlRecoveryFamily.CommittedExecution
      ? executionCandidates(wishedInstances(`${isReadSince("operate_execution_publications")} IS NOT TRUE`))
      : occurrenceCandidates(wishedInstances(`${isReadSince("operate_execution_publications")}
          AND ${isReadSince("operate_flow_node_occurrence_publications")} IS NOT TRUE`));
    return await this.#pager.inOrder(this.runtime, {
      text: `
        SELECT wished.candidate_key FROM (${candidates}) AS wished
        INNER JOIN ${readingWishesTable} AS wish ON wish.process_instance_id = wished.candidate_key
        ORDER BY wish.asked_at_epoch_ms, wished.candidate_key LIMIT $1
      `,
      key: columnKey("candidate_key"),
    }, maximumWishes);
  }
}

const allInstances = "bpmn_platform.operate_process_instances";
const newestInstances = 1_000;

/**
 * The instances of `allInstances` that the list of `table` could name: the open ones, the ones the step statistics do not hold for
 * good, and those of which `table` has a status that asks for more. All others are finished, and the list never looks at one of
 * them, since they grow without end and it is asked for again and again: each of the three is an index of its own, and the rest is
 * looked up by key. Without the OFFSET the planner may read a whole table instead.
 */
function unsettled(table: "operate_execution_publications" | "operate_flow_node_occurrence_publications", settledStatuses: string): string {
  return `(
    SELECT unsettled.process_instance_id, stored.observation, stored.population_ordinal, stored.unknown_to_engine_since_epoch_ms
    FROM (
      SELECT process_instance_id FROM ${allInstances} WHERE observation IN ('active', 'indeterminate')
      UNION SELECT process_instance_id FROM ${allInstances} WHERE NOT counted
      UNION SELECT process_instance_id FROM bpmn_platform.${table} WHERE status NOT IN (${settledStatuses})
    ) AS unsettled
    CROSS JOIN ${instanceOf("unsettled")} AS stored
  )`;
}

/** The registration that `row` names, looked up by its key as `unsettled` explains. */
function instanceOf(row: string): string {
  return `LATERAL (SELECT * FROM ${allInstances} AS instance WHERE instance.process_instance_id = ${row}.process_instance_id OFFSET 0)`;
}

/** The instances with a wish that counts and meets `condition`, which names it `wish`. */
function wishedInstances(condition: string): string {
  return `(
    SELECT wish.process_instance_id, stored.observation, stored.population_ordinal, stored.unknown_to_engine_since_epoch_ms
    FROM ${readingWishesTable} AS wish CROSS JOIN ${instanceOf("wish")} AS stored
    WHERE ${countingWishSql("wish")} AND ${condition}
  )`;
}

/** Whether `table` holds a whole reading of the instance of `wish` that began after the wish; `null` where it has none at all. */
function isReadSince(table: "operate_execution_publications" | "operate_flow_node_occurrence_publications"): string {
  return `((
    SELECT publication.last_complete_observed_at_epoch_ms FROM bpmn_platform.${table} AS publication
    WHERE publication.process_instance_id = wish.process_instance_id
  ) >= wish.asked_at_epoch_ms)`;
}

const unsettledExecutions = unsettled("operate_execution_publications", "'healthy', 'released'");
const unsettledOccurrences = unsettled("operate_flow_node_occurrence_publications", "'healthy', 'lost'");

/** The one row of `table` about the instance of `process`, looked up by its key as `unsettled` explains. */
function publicationOf(process: string, table: "operate_execution_publications" | "operate_flow_node_occurrence_publications"): string {
  return `LATERAL (
    SELECT * FROM bpmn_platform.${table} AS publication WHERE publication.process_instance_id = ${process}.process_instance_id OFFSET 0
  )`;
}

/** The scalar subquery is asked for each of the newest instances by its key; a join could read all of `table` instead. */
function newestWithout(table: "operate_execution_publications" | "operate_flow_node_occurrence_publications"): string {
  return `(
    SELECT process_instance_id, observation, population_ordinal, unknown_to_engine_since_epoch_ms
    FROM (
      SELECT process_instance_id, observation, population_ordinal, unknown_to_engine_since_epoch_ms
      FROM ${allInstances} ORDER BY population_ordinal DESC LIMIT ${newestInstances}
    ) AS newest
    WHERE (SELECT true FROM bpmn_platform.${table} AS stored WHERE stored.process_instance_id = newest.process_instance_id) IS NULL
  )`;
}

function executionCandidates(instances: string): string {
  return `
    SELECT process.process_instance_id AS candidate_key, process.population_ordinal
    FROM ${instances} AS process
    LEFT JOIN ${publicationOf("process", "operate_execution_publications")} AS execution ON true
    WHERE execution.status IS DISTINCT FROM 'released' AND (
      process.observation <> 'closed'
       OR execution.process_instance_id IS NULL
       OR execution.status <> 'healthy'
       OR execution.current_json IS NULL
       OR execution.head_revision <> execution.producer_head_revision
       OR (execution.current_process_status = 'running' AND execution.current_stopped IS NULL)
    )
  `;
}

/** An instance the engine does not know is asked for by the execution's family alone, which finds out when it is known again. */
function occurrenceCandidates(instances: string): string {
  return `
    SELECT process.process_instance_id AS candidate_key, process.population_ordinal
    FROM ${instances} AS process
    INNER JOIN ${publicationOf("process", "operate_execution_publications")} AS execution ON execution.status = 'healthy'
    LEFT JOIN ${publicationOf("process", "operate_flow_node_occurrence_publications")} AS occurrence ON true
    WHERE process.unknown_to_engine_since_epoch_ms IS NULL AND occurrence.status IS DISTINCT FROM 'lost' AND (
      process.observation <> 'closed'
       OR (
         execution.current_json IS NOT NULL
         AND execution.head_revision = execution.producer_head_revision
         AND (execution.current_process_status <> 'running' OR execution.current_stopped IS NOT NULL)
         AND (
           occurrence.process_instance_id IS NULL
           OR occurrence.status <> 'healthy'
           OR occurrence.head_revision <> execution.head_revision
           OR occurrence.producer_head_revision <> execution.head_revision
           OR (execution.current_stopped IS NULL AND EXISTS (
             SELECT 1
             FROM bpmn_platform.operate_flow_node_occurrences AS open_occurrence
             WHERE open_occurrence.hosting_process_instance_id = process.process_instance_id
               AND ${isOpenOccurrenceSql("open_occurrence")}
           ))
         )
       )
    )
  `;
}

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
