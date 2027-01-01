import { Buffer } from "node:buffer";

import {
  decodeDeployedDefinitionVersion,
  ProcessStatus,
  ProcessStop,
  publicAgedReadings,
} from "@bpmn-lean/platform-contracts";
import type {
  DeployedDefinitionVersion,
  FlowNodeMetricsResult,
  ProjectionFreshness,
  ProjectionRead,
} from "@bpmn-lean/platform-contracts";
import type {
  PostgresqlRow,
  PostgresqlRuntime,
} from "@bpmn-lean/platform-postgresql-runtime";
import { decodeExactText } from "@bpmn-lean/platform-postgresql-runtime/exact-text";
import { readingsContextSql } from "@bpmn-lean/platform-recovery-runtime";

import {
  ExecutionPublicationProjectionStatus,
} from "./execution-publication-contracts.js";
import { tooManyForMetrics, unavailableFlowNodeMetrics } from "./flow-node-metrics-aggregation-service.js";
import type { FlowNodeMetricsAnswer } from "./flow-node-metrics-aggregation-service.js";
import { FlowNodeMetricsTally, noStepTotals } from "./flow-node-metrics-tally.js";
import type { StepTotals } from "./flow-node-metrics-tally.js";
import {
  FlowNodeOccurrenceProjectionStatus,
} from "./flow-node-occurrence-projection.js";
import {
  decodeRegistration,
} from "./flow-node-occurrence-storage.js";
import type { OperateProcessRegistration } from "./incident-contracts.js";
import {
  PostgresqlProjectionReadKind,
  ProjectionNotCurrentError,
  requireConfirmedState,
  requireProjectionMaximumAge,
  stateConfirmedAtSql,
  unavailableProjectionRead,
} from "./postgresql-projection-read.js";
import type { PostgresqlProjectionRead } from "./postgresql-projection-read.js";
import { postgresqlStepStatisticsTables } from "./postgresql-step-statistics.js";
import { decodeStepContribution, stoppedColumns } from "./step-contribution.js";
import type { StepContribution } from "./step-contribution.js";

/** How many instances that the totals do not hold one statistics answer takes. */
export const maximumOpenStoredInstances = 1_000;
const oneOpen = "at least one open Process instance of this version";
const notWhole = "The platform has not read the whole history of at least one Process instance of this version yet.";
const nothingKnown = "The platform does not know the steps of any Process instance of this version in full, or cannot date them.";

/** Configuration for one exact-definition PostgreSQL metrics reader. */
export type PostgresqlFlowNodeMetricsReaderOptions = Readonly<{
  /** Caller-owned runtime. Constructing or closing the reader never changes its lifecycle. */
  runtime: PostgresqlRuntime;
  /** From which age on the steps of an instance that has not ended are told as old, and for how long one that nobody read counts as new, a positive safe integer. */
  maxAgeMs: number;
}>;

/**
 * Answers the statistics of one exact definition version from one SQL statement, and so from one PostgreSQL snapshot.
 *
 * The final instances come as stored totals, so that how many there are does not matter. Every other one, at most 1,000,
 * comes with its stored contribution, whose steps must be whole at its revision and confirmed there. So each counts at one moment of its
 * own, however long ago: the age of the answer is that of the oldest one, and `aged` says how many are older than the maximum age. No history is read: while recovery has not counted an instance, there is no answer. An instance
 * that was ended outside the engine and can be read no more counts with what is retained of it, however old. One whose
 * steps were not read in full, or were last confirmed at a time that is not known, as after an update, or still to come, adds nothing and is
 * only told of, so that it does not take away the numbers of the others; where that is so of each, there is no answer, unless all are new. One of whose steps some can no longer be reached is only
 * told of too, however long ago that was. One that is closed without a stored end counts as it was read last. An
 * empty exact population is available with empty metrics. Records of instances that are lost are told of by their number, with
 * every version, since nobody knows which one they ran, until somebody has dealt with the loss. A version goes on telling of those
 * that its totals still count: they may stand in them twice. Other missing, corrupt, or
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
    : unavailableFlowNodeMetrics(read.kind === PostgresqlProjectionReadKind.Unavailable ? read : {});
}

const { contributions, population, steps } = postgresqlStepStatisticsTables;
const exactVersion = "process_id = $1 AND definition_version = $2 AND source_sha256 = $3";

/**
 * One more row than the limit tells that there are too many. Keeping the population cut, the totals and every other
 * instance's facts in this statement prevents an instance that is registered or finishes meanwhile from being left out or
 * counted twice. The totals stand in the first row alone.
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
      execution.status AS execution_status,
      execution.head_revision AS execution_head_revision,
      execution.producer_head_revision AS execution_producer_head_revision,
      occurrence.status AS occurrence_status,
      occurrence.head_revision AS occurrence_head_revision,
      occurrence.producer_head_revision AS occurrence_producer_head_revision,
      execution.current_process_status AS execution_process_status,
      execution.current_stopped AS execution_stopped,
      ${stateConfirmedAtSql("p", "execution")} AS confirmed_at_epoch_ms
    FROM open_population AS p
    LEFT JOIN ${contributions} AS contribution
      ON contribution.process_instance_id = p.process_instance_id
    LEFT JOIN bpmn_platform.operate_execution_publications AS execution
      ON execution.process_instance_id = p.process_instance_id
    LEFT JOIN bpmn_platform.operate_flow_node_occurrence_publications AS occurrence
      ON occurrence.process_instance_id = p.process_instance_id
  )
  SELECT
    clock.now_epoch_ms::text,
    control.population_head::text,
    (SELECT count(*)::text FROM bpmn_platform.operate_process_instances) AS registration_count,
    (SELECT operate_records::text FROM bpmn_platform.lost_instance_records) AS lost_records,
    (SELECT readings.last_answer_at_epoch_ms::text FROM (${readingsContextSql}) AS readings) AS last_answer_at_epoch_ms,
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
    p.execution_status,
    p.execution_process_status,
    p.execution_stopped,
    p.execution_head_revision::text,
    p.execution_producer_head_revision::text,
    p.occurrence_status,
    p.occurrence_head_revision::text,
    p.occurrence_producer_head_revision::text,
    p.confirmed_at_epoch_ms::text
  FROM statement_clock AS clock
  LEFT JOIN population_control AS control ON true
  LEFT JOIN members AS p ON true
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
  const everLost = populationHead - nonnegative(first.registration_count);
  if (everLost < 0) throw new TypeError("metrics population control drifted");
  const open = first.registration_ordinal === null ? [] : rows;
  if (open.length > maximumOpenStoredInstances) return { kind: PostgresqlProjectionReadKind.Unavailable, why: tooManyForMetrics(maximumOpenStoredInstances) };
  const totals = decodeTotals(first);
  // The totals go on counting an instance whose record is lost, also beside itself once it is registered again.
  const withoutRecord = totals.instances + open.length - nonnegative(first.exact_population_count);
  if (withoutRecord < 0 || withoutRecord > everLost) {
    throw new TypeError("metrics totals and the instances beside them are not the population");
  }

  const ordinals = new Set<number>();
  const members = open.map((row) => {
    const member = decodeMember(row);
    requireExactRegistration(row, member.registration, definition, populationHead, ordinals);
    return { ...member, row };
  });
  const tally = new FlowNodeMetricsTally(totals);
  const confirmed: number[] = [];
  let isAnyCounted = totals.instances > 0;
  let isAnyLeftOutForLong = false;
  let observedAfterEpochMs = nowEpochMs;
  for (const { registration, contribution, row } of members) {
    if (registration.observation === "indeterminate") {
      throw new ProjectionNotCurrentError("Nobody knows whether one of the Process instances of this version is still open.");
    }
    // Its steps are stored and only wait to be counted, as those of many after an update: the sum would lack them all.
    if (contribution === null && isNotCounted(row)) throw new ProjectionNotCurrentError(notWhole);
    if (contribution === null || !isKnownInFull(row, registration, contribution, nowEpochMs)) {
      tally.addUnread();
      const newSinceEpochMs = contribution === null ? registrationOfNew(row, nowEpochMs, maxAgeMs) : null;
      // Nothing is known of a new one since its registration. The age of an old one is not that of the sum, which goes on without it.
      if (newSinceEpochMs === null) isAnyLeftOutForLong = true;
      else observedAfterEpochMs = Math.min(observedAfterEpochMs, newSinceEpochMs);
      continue;
    }
    if (!isSettled(contribution)) confirmed.push(requireConfirmedState(row.confirmed_at_epoch_ms, nowEpochMs, oneOpen));
    isAnyCounted = true;
    tally.add(contribution);
  }
  if (isAnyLeftOutForLong && !isAnyCounted) throw new ProjectionNotCurrentError(nothingKnown);
  observedAfterEpochMs = confirmed.reduce((oldest, epochMs) => Math.min(oldest, epochMs), observedAfterEpochMs);
  const aged = publicAgedReadings(confirmed, {
    openInstances: members.filter(({ contribution }) => contribution?.final !== true).length,
    // What is counted was read, so nothing is told as read earlier than that.
    lastReadingEpochMs: confirmed.reduce((last, epochMs) => Math.max(last, epochMs), Math.min(nowEpochMs, nonnegative(first.last_answer_at_epoch_ms))),
    nowEpochMs, maxAgeMs,
  });
  return available(tally.result(definition, { lostRecords: Math.max(nonnegative(first.lost_records), withoutRecord), aged }), { observedAfterEpochMs, nowEpochMs, maxAgeMs });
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

/** One instance beside the totals: what it adds, or `null` where nothing is counted of it. */
function decodeMember(row: MetricsReadRow): Readonly<{ registration: OperateProcessRegistration; contribution: StepContribution | null }> {
  return {
    registration: decodeRegistration(row),
    contribution: row.contribution_json === null ? null : decodeStepContribution(row.contribution_json),
  };
}

/** Whether the stored steps of an instance without a contribution are there to be counted. */
function isNotCounted(row: MetricsReadRow): boolean {
  return row.occurrence_status !== null && row.occurrence_status !== FlowNodeOccurrenceProjectionStatus.Gap && nonnegative(row.occurrence_head_revision) > 0;
}

/** When an instance was registered of which nothing could be read yet, `null` where that is too long ago, or where a fault or nobody tells when. */
function registrationOfNew(row: MetricsReadRow, nowEpochMs: number, maxAgeMs: number): number | null {
  const isWithoutFault = row.occurrence_status === null &&
    (row.execution_status === null || row.execution_status === ExecutionPublicationProjectionStatus.Healthy);
  if (!isWithoutFault || row.registered_at_epoch_ms === null) return null;
  const registeredAtEpochMs = nonnegative(row.registered_at_epoch_ms);
  return registeredAtEpochMs <= nowEpochMs && nowEpochMs - registeredAtEpochMs <= maxAgeMs ? registeredAtEpochMs : null;
}

/** Nothing can be added to a final instance or to one with a gap. */
function isSettled(contribution: StepContribution): boolean {
  return contribution.final || contribution.gap !== undefined;
}

/**
 * Whether the steps of an instance were whole at the revision that `contribution` was counted at, which they still stand at, and were confirmed
 * there at a time that is known. The execution may
 * have gone on since, even to its end: the instance then counts as it was, and so does one that is closed and whose end was never read. One
 * whose end is stored at that revision lacks the end of a step.
 */
function isKnownInFull(row: MetricsReadRow, registration: OperateProcessRegistration, contribution: StepContribution, nowEpochMs: number): boolean {
  if (isSettled(contribution)) return true;
  const { headRevision } = contribution;
  const executionHead = row.execution_head_revision === null ? 0 : nonnegative(row.execution_head_revision);
  const isOver = row.execution_process_status !== ProcessStatus.Running || row.execution_stopped !== null;
  const confirmedAtEpochMs = Number(row.confirmed_at_epoch_ms ?? 0);
  // A time that no writer leaves is none of these: whoever reads it next reports it.
  const isUndated = confirmedAtEpochMs === 0 || confirmedAtEpochMs > nowEpochMs;
  return row.execution_status === ExecutionPublicationProjectionStatus.Healthy && row.occurrence_status === FlowNodeOccurrenceProjectionStatus.Healthy &&
    executionHead >= headRevision && !isUndated &&
    [row.occurrence_head_revision, row.occurrence_producer_head_revision].every((head) => head !== null && nonnegative(head) === headRevision) &&
    !(registration.observation === "closed" && isOver && executionHead === headRevision);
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
  freshness: ProjectionFreshness,
): PostgresqlProjectionRead<FlowNodeMetricsResult> {
  return {
    kind: PostgresqlProjectionReadKind.Available,
    read: {
      value: structuredClone(value),
      freshness,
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
  last_answer_at_epoch_ms: unknown;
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
  execution_status: unknown;
  execution_process_status: unknown;
  execution_stopped: unknown;
  execution_head_revision: unknown;
  execution_producer_head_revision: unknown;
  occurrence_status: unknown;
  occurrence_head_revision: unknown;
  occurrence_producer_head_revision: unknown;
  confirmed_at_epoch_ms: unknown;
}>;
