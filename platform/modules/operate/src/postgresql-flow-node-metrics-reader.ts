import { Buffer } from "node:buffer";

import {
  decodeDeployedDefinitionVersion,
  ProcessStop,
} from "@bpmn-lean/platform-contracts";
import type {
  DeployedDefinitionVersion,
  FlowNodeMetricsResult,
  ProjectionRead,
} from "@bpmn-lean/platform-contracts";
import type {
  PostgresqlRow,
  PostgresqlRuntime,
} from "@bpmn-lean/platform-postgresql-runtime";
import { decodeExactText } from "@bpmn-lean/platform-postgresql-runtime/exact-text";

import {
  ExecutionPublicationProjectionStatus,
} from "./execution-publication-contracts.js";
import { executionGapsSql } from "./execution-publication-storage.js";
import { unavailableFlowNodeMetrics } from "./flow-node-metrics-aggregation-service.js";
import type { FlowNodeMetricsAnswer } from "./flow-node-metrics-aggregation-service.js";
import { FlowNodeMetricsTally, noStepTotals } from "./flow-node-metrics-tally.js";
import type { StepTotals } from "./flow-node-metrics-tally.js";
import {
  FlowNodeOccurrenceProjectionStatus,
} from "./flow-node-occurrence-projection.js";
import {
  decodePostgresqlOccurrenceSnapshotRow,
  decodeRegistration,
} from "./flow-node-occurrence-storage.js";
import type { OperateProcessRegistration } from "./incident-contracts.js";
import {
  PostgresqlProjectionReadKind,
  ProjectionNotCurrentError,
  requireProjectionMaximumAge,
  unavailableProjectionRead,
} from "./postgresql-projection-read.js";
import type { PostgresqlProjectionRead } from "./postgresql-projection-read.js";
import { countableHeadersSql, postgresqlStepStatisticsTables } from "./postgresql-step-statistics.js";
import { decodeStepContribution, stepContribution, stoppedColumns } from "./step-contribution.js";
import type { StepContribution } from "./step-contribution.js";

/** How many instances that the totals do not hold one statistics answer takes. */
export const maximumOpenStoredInstances = 1_000;

/**
 * How many instances stored before the statistics were are counted from their histories while recovery has not counted them
 * yet: a history takes several milliseconds, a stored contribution next to nothing.
 */
const maximumUncountedInstances = 100;

/** Configuration for one exact-definition PostgreSQL metrics reader. */
export type PostgresqlFlowNodeMetricsReaderOptions = Readonly<{
  /** Caller-owned runtime. Constructing or closing the reader never changes its lifecycle. */
  runtime: PostgresqlRuntime;
  /** Required positive safe-integer age bound for every nonterminal projection watermark. */
  maxAgeMs: number;
}>;

/**
 * Answers the statistics of one exact definition version from one SQL statement, and so from one PostgreSQL snapshot.
 *
 * The final instances come as stored totals, so that how many there are does not matter. Every other one, at most 1,000,
 * comes with its stored contribution, whose steps must be whole at its revision and seen there within the maximum age, or,
 * where it was stored before the statistics were, with its history. So each counts at one moment of its own. An instance
 * that was ended outside the engine and can be read no more counts with what is retained of it, however old. One whose
 * steps were never read adds nothing and is only told of, until the maximum age has passed since its registration. One of
 * whose steps some can no longer be reached is only told of too, however long ago that was. An
 * empty exact population is available with empty metrics. Other missing, stale, future-dated, incomplete, corrupt, or
 * over-limit retained facts fail closed as `Unavailable`; a database query failure still propagates as infrastructure
 * failure. The result carries the cause of what nobody expects, a stored value no writer leaves, which is judged for
 * every member first, so that it is reported also while another member is only not current. Damage in the history of an
 * instance that is already counted is not seen here. Returned values are detached, and this reader neither owns nor closes
 * the supplied runtime.
 */
export class PostgresqlFlowNodeMetricsReader {
  readonly #runtime: PostgresqlRuntime;
  readonly #maxAgeMs: number;

  constructor(options: PostgresqlFlowNodeMetricsReaderOptions) {
    this.#runtime = options.runtime;
    this.#maxAgeMs = requireProjectionMaximumAge(options.maxAgeMs);
  }

  async read(
    definitionValue: DeployedDefinitionVersion,
  ): Promise<PostgresqlProjectionRead<FlowNodeMetricsResult>> {
    // Stored registrations use this decoder's field order; FNOM-AGGREGATE-01 requires value
    // identity independent of caller key order.
    const definition = decodeDeployedDefinitionVersion(definitionValue, "metrics definition");
    const result = await this.#runtime.query<MetricsReadRow>({
      text: metricsReadSql,
      values: [
        Buffer.from(exactText(definition.processId), "utf8"),
        positiveInput(definition.version),
        exactDigest(definition.source.sha256),
      ],
    });
    try {
      return decodeMetricsRead(result.rows, definition, this.#maxAgeMs);
    } catch (error: unknown) {
      return unavailableProjectionRead(error);
    }
  }
}

/** The answer of the metrics route that `read` amounts to. */
export function flowNodeMetricsAnswer(
  read: PostgresqlProjectionRead<FlowNodeMetricsResult>,
): FlowNodeMetricsAnswer | ProjectionRead<FlowNodeMetricsResult> {
  return read.kind === PostgresqlProjectionReadKind.Available
    ? read.read
    : unavailableFlowNodeMetrics("cause" in read ? read.cause : undefined);
}

const { contributions, population, steps } = postgresqlStepStatisticsTables;
const exactVersion = "process_id = $1 AND definition_version = $2 AND source_sha256 = $3";

/**
 * One more row than the limit tells that there are too many. Keeping the population cut, the totals and every other
 * instance's facts in this statement prevents an instance that is registered or finishes meanwhile from being left out or
 * counted twice. The totals stand in the first row alone, and a history is read only where nothing was counted yet.
 */
const metricsReadSql = `
  WITH statement_clock AS MATERIALIZED (
    SELECT floor(extract(epoch FROM clock_timestamp()) * 1000)::bigint AS now_epoch_ms
  ),
  population_control AS MATERIALIZED (
    SELECT population_head
    FROM bpmn_platform.operate_incident_snapshot_control
    WHERE singleton = true
  ),
  open_population AS MATERIALIZED (
    SELECT p.*
    FROM bpmn_platform.operate_process_instances AS p
    CROSS JOIN population_control AS control
    WHERE p.population_ordinal <= control.population_head
      AND p.process_id = $1
      AND p.definition_version = $2
      AND p.source_sha256 = $3
      AND NOT p.counted
    ORDER BY p.population_ordinal
    LIMIT ${String(maximumOpenStoredInstances + 1)}
  ),
  members AS MATERIALIZED (
    SELECT
      p.*,
      row_number() OVER (ORDER BY p.population_ordinal) AS place,
      contribution.contribution_json,
      (contribution.process_instance_id IS NULL AND ${countableHeadersSql}) IS TRUE AS uncounted,
      execution.identity_json AS execution_identity_json,
      execution.status AS execution_status,
      execution.head_revision AS execution_head_revision,
      execution.producer_head_revision AS execution_producer_head_revision,
      execution.current_json AS execution_current_json,
      execution.last_complete_observed_at_epoch_ms AS execution_observed_at_epoch_ms,
      execution.current_process_status,
      execution.current_stopped,
      occurrence.identity_json AS occurrence_identity_json,
      occurrence.status AS occurrence_status,
      occurrence.head_revision AS occurrence_head_revision,
      occurrence.producer_head_revision AS occurrence_producer_head_revision,
      occurrence.last_complete_observed_at_epoch_ms AS occurrence_observed_at_epoch_ms
    FROM open_population AS p
    LEFT JOIN ${contributions} AS contribution
      ON contribution.process_instance_id = p.process_instance_id
    LEFT JOIN bpmn_platform.operate_execution_publications AS execution
      ON execution.process_instance_id = p.process_instance_id
    LEFT JOIN bpmn_platform.operate_flow_node_occurrence_publications AS occurrence
      ON occurrence.process_instance_id = p.process_instance_id
  ),
  histories AS MATERIALIZED (
    SELECT p.process_instance_id
    FROM members AS p
    WHERE p.uncounted AND (SELECT count(*) FROM members WHERE uncounted) <= ${String(maximumUncountedInstances)}
  )
  SELECT
    clock.now_epoch_ms::text,
    control.population_head::text,
    (SELECT count(*)::text FROM bpmn_platform.operate_process_instances) AS registration_count,
    (
      SELECT count(*)::text
      FROM bpmn_platform.operate_process_instances AS exact
      WHERE exact.population_ordinal <= (SELECT population_head FROM population_control) AND ${exactVersion}
    ) AS exact_population_count,
    CASE WHEN COALESCE(p.place, 1) = 1 THEN (
      SELECT jsonb_build_object(
        'instances', total.instances::text,
        'stopped_by_engine', total.stopped_by_engine::text,
        'ended_outside_engine', total.ended_outside_engine::text,
        'stopped_unknown', total.stopped_unknown::text,
        'without_steps', total.without_steps::text,
        'with_gap', total.with_gap::text,
        'released', total.released::text
      )
      FROM ${population} AS total
      WHERE ${exactVersion}
    ) END AS population_totals,
    CASE WHEN COALESCE(p.place, 1) = 1 THEN COALESCE((
      SELECT jsonb_agg(jsonb_build_object(
        'element_id_hex', encode(total.element_id, 'hex'),
        'open_count', total.open_count::text,
        'completed_count', total.completed_count::text,
        'cancelled_count', total.cancelled_count::text
      ))
      FROM ${steps} AS total
      WHERE ${exactVersion}
    ), '[]'::jsonb) END AS step_totals,
    p.ordinal::text AS registration_ordinal,
    p.population_ordinal::text,
    p.process_instance_id,
    p.process_id,
    p.definition_version::text,
    p.source_sha256,
    p.public_identity_json,
    p.process_locator,
    p.observation,
    p.registered_at_epoch_ms::text,
    p.contribution_json,
    CASE WHEN history.process_instance_id IS NOT NULL THEN p.execution_identity_json END AS execution_identity_json,
    p.execution_status,
    p.execution_head_revision::text,
    p.execution_producer_head_revision::text,
    CASE WHEN history.process_instance_id IS NOT NULL THEN p.execution_current_json END AS execution_current_json,
    p.execution_observed_at_epoch_ms::text,
    p.current_process_status,
    p.current_stopped,
    CASE WHEN history.process_instance_id IS NOT NULL THEN p.occurrence_identity_json END AS occurrence_identity_json,
    p.occurrence_status,
    p.occurrence_head_revision::text,
    p.occurrence_producer_head_revision::text,
    p.occurrence_observed_at_epoch_ms::text,
    history.process_instance_id IS NOT NULL AS with_history,
    CASE WHEN history.process_instance_id IS NOT NULL THEN ${executionGapsSql("p.process_instance_id")} END AS execution_gaps,
    CASE WHEN history.process_instance_id IS NOT NULL THEN COALESCE((
      SELECT jsonb_agg(jsonb_build_object(
        'from_revision', b.from_revision::text,
        'through_revision', b.through_revision::text,
        'command_id_hex', encode(b.command_id, 'hex'),
        'batch_json', b.batch_json
      ) ORDER BY b.from_revision)
      FROM bpmn_platform.operate_execution_publication_batches AS b
      WHERE b.process_instance_id = p.process_instance_id
    ), '[]'::jsonb) END AS execution_batches,
    CASE WHEN history.process_instance_id IS NOT NULL THEN COALESCE((
      SELECT jsonb_agg(jsonb_build_object(
        'revision', r.revision::text,
        'batch_from_revision', r.batch_from_revision::text,
        'record_json', r.record_json
      ) ORDER BY r.revision)
      FROM bpmn_platform.operate_execution_publication_records AS r
      WHERE r.process_instance_id = p.process_instance_id
    ), '[]'::jsonb) END AS execution_records,
    CASE WHEN history.process_instance_id IS NOT NULL THEN COALESCE((
      SELECT jsonb_agg(jsonb_build_object(
        'from_revision', b.from_revision::text,
        'through_revision', b.through_revision::text,
        'command_id_hex', encode(b.command_id, 'hex'),
        'batch_json', b.batch_json
      ) ORDER BY b.from_revision)
      FROM bpmn_platform.operate_flow_node_occurrence_batches AS b
      WHERE b.process_instance_id = p.process_instance_id
    ), '[]'::jsonb) END AS occurrence_batches,
    CASE WHEN history.process_instance_id IS NOT NULL THEN COALESCE((
      SELECT jsonb_agg(jsonb_build_object(
        'start_revision', n.start_revision::text,
        'start_index', n.start_index::text,
        'occurrence_json', n.occurrence_json
      ) ORDER BY n.start_revision, n.start_index)
      FROM bpmn_platform.operate_flow_node_occurrences AS n
      WHERE n.hosting_process_instance_id = p.process_instance_id
    ), '[]'::jsonb) END AS occurrence_rows
  FROM statement_clock AS clock
  LEFT JOIN population_control AS control ON true
  LEFT JOIN members AS p ON true
  LEFT JOIN histories AS history ON history.process_instance_id = p.process_instance_id
  ORDER BY p.population_ordinal ASC NULLS LAST
`;

function decodeMetricsRead(
  rows: readonly MetricsReadRow[],
  definition: DeployedDefinitionVersion,
  maxAgeMs: number,
): PostgresqlProjectionRead<FlowNodeMetricsResult> {
  const first = rows[0];
  if (first === undefined) throw new TypeError("metrics statement returned no context");
  const nowEpochMs = nonnegative(first.now_epoch_ms);
  const populationHead = nonnegative(first.population_head);
  if (nonnegative(first.registration_count) !== populationHead) {
    throw new TypeError("metrics population control drifted");
  }
  const open = first.registration_ordinal === null ? [] : rows;
  if (open.length > maximumOpenStoredInstances) return unavailableProjectionRead();
  const totals = decodeTotals(first);
  if (totals.instances + open.length !== nonnegative(first.exact_population_count)) {
    throw new TypeError("metrics totals and the instances beside them are not the population");
  }

  const ordinals = new Set<number>();
  const members = open.map((row) => {
    const member = decodeMember(row);
    requireExactRegistration(row, member.registration, definition, populationHead, ordinals);
    return { ...member, row };
  });
  const tally = new FlowNodeMetricsTally(totals);
  let observedAfterEpochMs = nowEpochMs;
  for (const { registration, contribution, row } of members) {
    if (registration.observation === "indeterminate") {
      throw new ProjectionNotCurrentError("indeterminate registration cannot prove metrics coverage");
    }
    if (contribution === null) {
      if (!stepsWereNeverRead(row)) throw new ProjectionNotCurrentError("metrics projection pair is not complete and aligned");
      // Nothing is known of it since its registration, so that is how old the answer is, and its age limit is the answer's.
      observedAfterEpochMs = Math.min(observedAfterEpochMs, registeredAt(row, nowEpochMs));
      tally.addUnread();
      continue;
    }
    // Nothing can be added to a final instance or to one with a gap, and rows older than the stamps have none (`PostgresqlExecutionProjectionReader`).
    if (!contribution.final && contribution.gap === undefined) {
      observedAfterEpochMs = Math.min(observedAfterEpochMs, requireCurrentSteps(row, registration, contribution, nowEpochMs));
    }
    tally.add(contribution);
  }
  if (nowEpochMs - observedAfterEpochMs > maxAgeMs) {
    throw new ProjectionNotCurrentError("metrics projection freshness expired");
  }
  return available(tally.result(definition), observedAfterEpochMs, maxAgeMs);
}

function decodeTotals(row: MetricsReadRow): StepTotals {
  const steps = objects(row.step_totals).map((total): StepTotals["steps"][number] => [
    exactByteText(Buffer.from(exactText(total.element_id_hex), "hex")),
    nonnegative(total.open_count), nonnegative(total.completed_count), nonnegative(total.cancelled_count),
  ]);
  if (row.population_totals === null) {
    if (steps.length > 0) throw new TypeError("metrics step totals have no population");
    return noStepTotals;
  }
  const [total] = objects([row.population_totals]);
  return {
    instances: nonnegative(total!.instances),
    stopped: {
      [ProcessStop.StoppedByEngine]: nonnegative(total![stoppedColumns[ProcessStop.StoppedByEngine]]),
      [ProcessStop.EndedOutsideEngine]: nonnegative(total![stoppedColumns[ProcessStop.EndedOutsideEngine]]),
      [ProcessStop.StoppedUnknown]: nonnegative(total![stoppedColumns[ProcessStop.StoppedUnknown]]),
    },
    withoutSteps: nonnegative(total!.without_steps),
    withGap: nonnegative(total!.with_gap),
    released: nonnegative(total!.released),
    steps,
  };
}

/** One instance beside the totals: what it adds, stored or from its history, or `null` where nothing can be counted now. */
function decodeMember(row: MetricsReadRow): Readonly<{ registration: OperateProcessRegistration; contribution: StepContribution | null }> {
  if (row.with_history !== true) {
    return {
      registration: decodeRegistration(row),
      contribution: row.contribution_json === null ? null : decodeStepContribution(row.contribution_json),
    };
  }
  const { registration, execution, occurrence } = decodePostgresqlOccurrenceSnapshotRow(row);
  const current = execution?.current ?? null;
  if ((current?.state.status ?? null) !== row.current_process_status || (current?.stopped ?? null) !== row.current_stopped) {
    throw new TypeError("metrics execution state drifted from redundant columns");
  }
  return { registration, contribution: stepContribution(registration.instance.processInstanceId, execution, occurrence) };
}

/** An execution that was read and has a fault, or steps that were read in part, are not the same as nothing read yet. */
function stepsWereNeverRead(row: MetricsReadRow): boolean {
  return row.occurrence_status === null &&
    (row.execution_status === null || row.execution_status === ExecutionPublicationProjectionStatus.Healthy);
}

function registeredAt(row: MetricsReadRow, nowEpochMs: number): number {
  if (row.registered_at_epoch_ms === null) throw new ProjectionNotCurrentError("metrics registration is older than its stored time");
  const registeredAtEpochMs = nonnegative(row.registered_at_epoch_ms);
  if (registeredAtEpochMs > nowEpochMs) throw new ProjectionNotCurrentError("metrics registration is from the future");
  return registeredAtEpochMs;
}

/**
 * When a running instance was last seen at the revision that `contribution` was counted at, which its steps still stand at.
 * The execution may have gone on since, even to its end: the instance then counts as it was, no longer ago than any other.
 */
function requireCurrentSteps(
  row: MetricsReadRow,
  registration: OperateProcessRegistration,
  { headRevision }: StepContribution,
  nowEpochMs: number,
): number {
  if (
    row.execution_status !== ExecutionPublicationProjectionStatus.Healthy ||
    row.occurrence_status !== FlowNodeOccurrenceProjectionStatus.Healthy ||
    row.execution_head_revision === null || nonnegative(row.execution_head_revision) < headRevision ||
    [row.occurrence_head_revision, row.occurrence_producer_head_revision].some((head) => head === null || nonnegative(head) !== headRevision)
  ) {
    throw new ProjectionNotCurrentError("metrics steps are not whole at the revision they were counted at");
  }
  if (registration.observation === "closed" && nonnegative(row.execution_head_revision) === headRevision) {
    throw new ProjectionNotCurrentError("closed metrics projection pair is not terminal");
  }
  if (row.occurrence_observed_at_epoch_ms === null) throw new ProjectionNotCurrentError("metrics steps were never observed whole");
  const observedAtEpochMs = nonnegative(row.occurrence_observed_at_epoch_ms);
  if (observedAtEpochMs > nowEpochMs) throw new ProjectionNotCurrentError("metrics steps are from the future");
  return observedAtEpochMs;
}

function requireExactRegistration(
  row: MetricsReadRow,
  registration: OperateProcessRegistration,
  definition: DeployedDefinitionVersion,
  populationHead: number,
  ordinals: Set<number>,
): void {
  const populationOrdinal = positive(row.population_ordinal);
  if (
    populationOrdinal > populationHead ||
    ordinals.has(populationOrdinal) ||
    exactByteText(row.process_instance_id) !== registration.instance.processInstanceId ||
    exactByteText(row.process_id) !== definition.processId ||
    positive(row.definition_version) !== definition.version ||
    exactText(row.source_sha256) !== definition.source.sha256 ||
    JSON.stringify(registration.instance.definition) !== JSON.stringify(definition)
  ) {
    throw new TypeError("metrics registration drifted from the exact-definition cut");
  }
  ordinals.add(populationOrdinal);
}

function available(
  value: FlowNodeMetricsResult,
  observedAfterEpochMs: number,
  maxAgeMs: number,
): PostgresqlProjectionRead<FlowNodeMetricsResult> {
  return {
    kind: PostgresqlProjectionReadKind.Available,
    read: {
      value: structuredClone(value),
      freshness: { observedAfterEpochMs, maxAgeMs },
    },
  };
}

function objects(value: unknown): readonly PostgresqlRow[] {
  if (!Array.isArray(value) || value.some((item) => typeof item !== "object" || item === null)) {
    throw new TypeError("metrics totals are invalid");
  }
  return value as readonly PostgresqlRow[];
}

function exactText(value: unknown): string {
  if (typeof value !== "string" || value.length === 0 || !value.isWellFormed()) {
    throw new TypeError("metrics exact text is invalid");
  }
  return value;
}

function exactDigest(value: unknown): string {
  const decoded = exactText(value);
  if (!/^[0-9a-f]{64}$/u.test(decoded)) throw new TypeError("metrics digest is invalid");
  return decoded;
}

function exactByteText(value: unknown): string {
  if (!(value instanceof Uint8Array) || value.byteLength === 0) {
    throw new TypeError("metrics byte text is invalid");
  }
  const decoded = decodeExactText(value);
  if (!Buffer.from(decoded, "utf8").equals(Buffer.from(value))) {
    throw new TypeError("metrics byte text is not exact UTF-8");
  }
  return decoded;
}

function positiveInput(value: unknown): number {
  const decoded = positive(value);
  return decoded;
}

function positive(value: unknown): number {
  const decoded = nonnegative(value);
  if (decoded < 1) throw new TypeError("metrics number is not positive");
  return decoded;
}

function nonnegative(value: unknown): number {
  const decoded = typeof value === "string" && /^(?:0|[1-9][0-9]*)$/u.test(value)
    ? Number(value)
    : typeof value === "bigint" ? Number(value) : value;
  if (typeof decoded !== "number" || !Number.isSafeInteger(decoded) || decoded < 0) {
    throw new TypeError("metrics number is not a nonnegative safe integer");
  }
  return decoded;
}

type MetricsReadRow = PostgresqlRow & Readonly<{
  now_epoch_ms: unknown;
  population_head: unknown;
  registration_count: unknown;
  exact_population_count: unknown;
  population_totals: unknown;
  step_totals: unknown;
  registration_ordinal: unknown;
  population_ordinal: unknown;
  process_instance_id: unknown;
  process_id: unknown;
  definition_version: unknown;
  source_sha256: unknown;
  registered_at_epoch_ms: unknown;
  contribution_json: unknown;
  with_history: unknown;
  execution_status: unknown;
  execution_head_revision: unknown;
  execution_producer_head_revision: unknown;
  execution_observed_at_epoch_ms: unknown;
  occurrence_status: unknown;
  occurrence_head_revision: unknown;
  occurrence_producer_head_revision: unknown;
  occurrence_observed_at_epoch_ms: unknown;
  current_process_status: unknown;
  current_stopped: unknown;
}>;
