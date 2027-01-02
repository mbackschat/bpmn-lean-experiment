import { DiagnosedFailure, FailureDiagnosis, UndecodableValueError, maximumCountedHistories, maximumNamedHistories, maximumNamedReleases, maximumReleasedInstances, serializeCanonicalExecutionPublicationValue } from "@bpmn-lean/platform-contracts";
import type { InstanceReleaseAudit } from "@bpmn-lean/platform-contracts";
import type { PostgresqlRow, PostgresqlRuntime, PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";
import { decodeExactText } from "@bpmn-lean/platform-postgresql-runtime/exact-text";

import { ExecutionPublicationProjectionStatus } from "./execution-publication-contracts.js";
import { projectionIdentityFromRegistration } from "./execution-publication-projection.js";
import { FlowNodeOccurrenceStoredValueError } from "./flow-node-occurrence-projection.js";
import { readStoredContribution } from "./flow-node-occurrence-storage.js";
import { namedInstanceSql, readHistoryInstances, readNamedInstances } from "./history-instances.js";
import type { OperateProcessRegistration } from "./incident-contracts.js";
import { byVersion, readingNotedWithinMs, refusedRelease, releasedAskedAgainMs, releasedAskedEveryMs, releasedAskedForMs, unknownInstanceCause } from "./instance-release.js";
import type { InstanceReleaseRepository, InstanceReleaseWrite, InstanceReleaseWritten, StoredInstanceRelease, UnknownInstancesReading } from "./instance-release.js";
import { heldInstance, heldKind, readReleaseAudit, readReleaseRow, readReleases, readUnknownInstances, unknownInstances, whole, wholeOrNull } from "./instance-release-storage.js";
import type { HeldInstance, HeldRegistration } from "./instance-release-storage.js";
import { lockEnginePopulation } from "./postgresql-engine-population-repository.js";
import { loseFlowNodeOccurrences } from "./postgresql-flow-node-occurrence-recovery-storage.js";
import { historyFaultsTable } from "./postgresql-instance-history-state.js";
import { lastReadAtSql } from "./postgresql-projection-read.js";
import { decodePostgresqlOperateRegistration, storedKey } from "./postgresql-process-instance-repository.js";
import { settleStepContribution } from "./postgresql-step-statistics.js";
import { encodePostgresqlByteText } from "./process-instance-values.js";
import { releasedContribution, requireCountedContribution } from "./step-contribution.js";

type UnknownWithoutReleases = Omit<UnknownInstancesReading, "releases" | "unreadableReleases">;

const processes = "bpmn_platform.operate_process_instances";
const executions = "bpmn_platform.operate_execution_publications";
const releases = "bpmn_platform.operate_instance_releases";
const released = "bpmn_platform.operate_released_instances";
const watched = "bpmn_platform.operate_released_instance_watch";
const contributions = "bpmn_platform.operate_step_contributions";
const nowSql = "floor(extract(epoch FROM clock_timestamp()) * 1000)::bigint";

/** Where the store holds the end of the instance whose execution's header is `execution`, by an operator's release too. */
const hasStoredEndSql = `(execution.status IN ('endedOutside', 'released') OR (
  execution.status = 'healthy' AND execution.current_json IS NOT NULL AND execution.head_revision = execution.producer_head_revision
  AND (execution.current_process_status <> 'running' OR execution.current_stopped IS NOT NULL)
))`;

/** The columns of a registration that a decoder needs, and whether the sums hold the instance, of the instance `process`. */
const registrationSql = `process.ordinal, process.process_instance_id, process.process_id, process.definition_version, process.source_sha256, process.public_identity_json,
  process.process_locator, process.observation, process.counted`;

/** The step counts by which the sums hold the instance `instance`, which none of an unknown one does. */
const countedJsonSql = (instance: string) =>
  `CASE WHEN ${instance}.counted THEN (SELECT contribution_json FROM ${contributions} AS contribution WHERE contribution.process_instance_id = ${instance}.process_instance_id) END`;

const lastReadSql = lastReadAtSql("process", "execution");

/** The shared store's releases, in the time of the database. */
export class PostgresqlInstanceReleaseRepository implements InstanceReleaseRepository {
  constructor(private readonly runtime: Pick<PostgresqlRuntime, "query" | "transaction">) {}

  async read(retentionMs: number | null): ReturnType<InstanceReleaseRepository["read"]> {
    const unknown = await this.#unknown(retentionMs);
    const { rows: last } = await this.runtime.query({
      text: `
        SELECT release_id, actor_id, recorded_at_epoch_ms::text, temporal_put_back, instances::text
        FROM ${releases} AS release ORDER BY release.recorded_at_epoch_ms DESC, release.release_id LIMIT ${maximumNamedReleases}
      `,
    });
    return { ...unknown, ...readReleases(last, (stored) => readReleaseRow(withActor(stored))) };
  }

  /**
   * What the store tells of the unknown instances. Where records that cannot be read leave fewer to offer than one release takes, the same
   * statement is asked again for twice as many, so that the counts and the instances are always of one moment.
   */
  async #unknown(retentionMs: number | null): Promise<UnknownWithoutReleases> {
    for (let named = maximumReleasedInstances; ; named *= 2) {
      const reading = await this.#unknownAmong(named, retentionMs);
      if (reading.instances.length === maximumReleasedInstances || named >= reading.unknown) return reading;
    }
  }

  async #unknownAmong(named: number, retentionMs: number | null): Promise<UnknownWithoutReleases> {
    const { rows: [row] } = await this.runtime.query({
      text: `
        WITH unknown AS MATERIALIZED (
          SELECT ${registrationSql}, COALESCE(execution.head_revision, 0) AS head_revision, process.unknown_to_engine_since_epoch_ms AS unknown_since,
            ${lastReadSql} AS last_read,
            COALESCE(process.unknown_to_engine_since_epoch_ms - ${lastReadSql} <= $1::bigint + ${readingNotedWithinMs}, true) AS too_early
          FROM ${processes} AS process
          LEFT JOIN ${executions} AS execution USING (process_instance_id)
          WHERE process.unknown_to_engine_since_epoch_ms IS NOT NULL AND ${hasStoredEndSql} IS NOT TRUE
          ORDER BY process.unknown_to_engine_since_epoch_ms
          LIMIT ${maximumCountedHistories}
        )
        SELECT
          (SELECT count(*) FROM (SELECT 1 FROM ${processes} WHERE history_read_at_epoch_ms IS NOT NULL AND unknown_to_engine_since_epoch_ms IS NULL LIMIT ${maximumCountedHistories}) AS known)::text AS known,
          (SELECT count(*) FROM unknown)::text AS unknown,
          (SELECT count(*) FROM unknown WHERE too_early)::text AS too_early,
          ARRAY(
            SELECT jsonb_build_object(
              'ordinal', ordinal, 'process_instance_id', encode(process_instance_id, 'hex'), 'process_id', encode(process_id, 'hex'), 'definition_version', definition_version,
              'source_sha256', source_sha256, 'public_identity_json', public_identity_json, 'process_locator', encode(process_locator, 'hex'), 'observation', observation,
              'head_revision', head_revision, 'counted', counted, 'counted_json', ${countedJsonSql("unknown")}, 'unknown_since_epoch_ms', unknown_since, 'last_read_at_epoch_ms', last_read
            )::text
            FROM unknown ORDER BY too_early DESC, unknown_since, process_instance_id LIMIT $2::bigint
          ) AS instances,
          (SELECT count(*) FROM (SELECT 1 FROM ${watched} WHERE running_since_epoch_ms IS NOT NULL LIMIT ${maximumCountedHistories}) AS again)::text AS running_again,
          ARRAY(
            SELECT ${namedInstanceSql("watch", "process")} FROM ${watched} AS watch LEFT JOIN ${processes} AS process USING (process_instance_id)
            WHERE watch.running_since_epoch_ms IS NOT NULL ORDER BY watch.running_since_epoch_ms DESC, process.population_ordinal DESC LIMIT ${maximumNamedHistories}
          ) AS first_running_again
      `,
      values: [retentionMs, named],
    });
    if (row === undefined) throw new Error("the unknown instances have no answer");
    const unknown = whole(row.unknown);
    return {
      withoutEnd: Math.min(whole(row.known) + unknown, maximumCountedHistories), unknown, tooEarly: whole(row.too_early),
      ...readUnknownInstances(list(row.instances).map((encoded) => {
        const row = withBytes(JSON.parse(encoded) as PostgresqlRow);
        return { processInstanceId: storedKey(row), row };
      }), heldRegistration),
      runningAgain: readHistoryInstances(whole(row.running_again), readNamedInstances(row.first_running_again)),
    };
  }

  async stored(releaseId: string): ReturnType<InstanceReleaseRepository["stored"]> {
    return await readStored(this.runtime, releaseId);
  }

  async held(processInstanceIds: readonly string[]): ReturnType<InstanceReleaseRepository["held"]> {
    const { nowEpochMs, rows } = await readHeld(this.runtime, processInstanceIds);
    return { nowEpochMs, readings: new Map([...rows].map(([id, { reading }]) => [id, reading])) };
  }

  async noteKnown(processInstanceIds: readonly string[]): Promise<void> {
    if (processInstanceIds.length === 0) return;
    await this.runtime.transaction(async (session) => {
      await lock(session, processInstanceIds);
      await session.query({
        text: `UPDATE ${processes} SET unknown_to_engine_since_epoch_ms = NULL WHERE process_instance_id = ANY($1::bytea[])`,
        values: [processInstanceIds.map(encodePostgresqlByteText)],
      });
    });
  }

  async release(write: InstanceReleaseWrite): Promise<InstanceReleaseWritten> {
    const { releaseId, actorId, request, firstRunId, retentionMs } = write;
    return await this.runtime.transaction(async (session) => {
      // The row of the engine comes first, so that no look can write another finding until the release is through.
      const { known } = await lockEnginePopulation(session);
      if (known === null || known.firstRunId !== firstRunId || known.sameSinceEpochMs === null) return { kind: "unconfirmed" };
      await lock(session, request.processInstanceIds);
      // A repeat of this request may have waited for the lock.
      const stored = await readStored(session, releaseId);
      if (stored !== null) return { kind: "stored", release: stored };
      const { nowEpochMs, rows } = await readHeld(session, request.processInstanceIds);
      const refused = refusedRelease(request, { ...known, sameSinceEpochMs: known.sameSinceEpochMs }, { nowEpochMs, readings: new Map([...rows].map(([id, { reading }]) => [id, reading])) });
      if (refused !== null) return { kind: "refused", refused };
      const { rowCount } = await session.query({
        text: `
          INSERT INTO ${releases} (release_id, actor_id, recorded_at_epoch_ms, first_run_id, temporal_put_back, instances)
          VALUES ($1, $2, $3, $4, $5, $6) ON CONFLICT (release_id) DO NOTHING
        `,
        values: [releaseId, encodePostgresqlByteText(actorId), nowEpochMs, firstRunId, request.temporalPutBack === true, request.processInstanceIds.length],
      });
      if (rowCount !== 1) {
        const other = await readStored(session, releaseId);
        if (other === null) throw new Error("a release that is there cannot be read");
        return { kind: "stored", release: other };
      }
      const damagedCounts: DiagnosedFailure[] = [];
      // Whoever holds the totals of a version waits for no instance, and two releases take the versions in the same order.
      for (const { registration, headRevision, reading } of unknownInstances(rows.values()).toSorted((left, right) => byVersion(left.registration.instance, right.registration.instance))) {
        const damaged = await this.#releaseInstance(session, registration, headRevision);
        if (damaged !== null) damagedCounts.push(damaged);
        await session.query({
          text: `
            INSERT INTO ${released} (process_instance_id, release_id, cause, unknown_since_epoch_ms, last_read_at_epoch_ms) VALUES ($1, $2, $3, $4, $5)
          `,
          values: [encodePostgresqlByteText(registration.instance.processInstanceId), releaseId,
            unknownInstanceCause(reading.unknownSinceEpochMs, reading.lastReadAtEpochMs, retentionMs), reading.unknownSinceEpochMs, reading.lastReadAtEpochMs],
        });
      }
      await session.query({
        text: `INSERT INTO ${watched} (process_instance_id, asks_at_epoch_ms) SELECT released_id, $2::bigint FROM unnest($1::bytea[]) AS released_id`,
        values: [request.processInstanceIds.map(encodePostgresqlByteText), nowEpochMs + releasedAskedEveryMs],
      });
      return { kind: "released", recordedAtEpochMs: nowEpochMs, ...damagedCounts.length === 0 ? {} : { damagedCounts } };
    });
  }

  /** What is stored of the steps stays as it is, damaged or not: nothing here reads it. Their counts are replaced, and damaged ones are told. */
  async #releaseInstance(session: PostgresqlSession, registration: OperateProcessRegistration, headRevision: number): Promise<DiagnosedFailure | null> {
    const { instance } = registration;
    const id = encodePostgresqlByteText(instance.processInstanceId);
    await session.query({
      text: `
        UPDATE ${processes}
        SET observation = 'closed', history_read_at_epoch_ms = NULL, unknown_to_engine_since_epoch_ms = NULL
        WHERE process_instance_id = $1
      `,
      values: [id],
    });
    await session.query({
      text: `
        INSERT INTO ${executions} (process_instance_id, identity_json, status, head_revision) VALUES ($1, $2, $3, 0)
        ON CONFLICT (process_instance_id) DO UPDATE SET status = excluded.status, stop_noticed_at_epoch_ms = NULL
      `,
      values: [id, new TextDecoder().decode(serializeCanonicalExecutionPublicationValue(projectionIdentityFromRegistration(registration))), ExecutionPublicationProjectionStatus.Released],
    });
    await loseFlowNodeOccurrences(session, registration);
    const { processInstanceId } = instance;
    let damaged: DiagnosedFailure | null = null;
    const counts = await readStoredContribution(session, processInstanceId).catch((cause: unknown) => {
      if (!(cause instanceof FlowNodeOccurrenceStoredValueError)) throw cause;
      // The sums hold nothing of it, or `heldRegistration` had refused the instance.
      damaged = new DiagnosedFailure(FailureDiagnosis.StepCountsDamaged, { processInstanceId, cause });
      return null;
    });
    await settleStepContribution(session, instance, counts, releasedContribution(headRevision));
    return damaged;
  }

  async audit(processInstanceId: string): Promise<InstanceReleaseAudit | null> {
    const { rows: [row] } = await this.runtime.query({
      text: `
        SELECT release_id, release.actor_id, release.recorded_at_epoch_ms::text, release.temporal_put_back, cause
        FROM ${released} JOIN ${releases} AS release USING (release_id) WHERE process_instance_id = $1
      `,
      values: [encodePostgresqlByteText(processInstanceId)],
    });
    return row === undefined ? null : readReleaseAudit(withActor(row));
  }

  async dueReleased(limit: number): Promise<readonly string[]> {
    const { rows } = await this.runtime.query({
      text: `
        SELECT watch.process_instance_id
        FROM ${watched} AS watch JOIN ${released} USING (process_instance_id) JOIN ${releases} AS release USING (release_id)
        WHERE watch.asks_at_epoch_ms <= ${nowSql}
          AND (watch.running_since_epoch_ms IS NOT NULL OR watch.answered_at_epoch_ms IS NULL OR watch.answered_at_epoch_ms < release.recorded_at_epoch_ms + ${releasedAskedForMs})
        ORDER BY watch.asks_at_epoch_ms, watch.process_instance_id LIMIT $1
      `,
      values: [limit],
    });
    return rows.map(({ process_instance_id: id }) => decodeExactText(id as Uint8Array));
  }

  async noteReleased(asked: readonly string[], runningAgain: readonly string[], undecided: readonly string[]): Promise<void> {
    await this.runtime.query({
      text: `
        UPDATE ${watched}
        SET asks_at_epoch_ms = ${nowSql} + CASE WHEN process_instance_id = ANY($3::bytea[]) THEN ${releasedAskedAgainMs} ELSE ${releasedAskedEveryMs} END,
          running_since_epoch_ms = CASE
            WHEN process_instance_id = ANY($3::bytea[]) THEN running_since_epoch_ms
            WHEN process_instance_id = ANY($2::bytea[]) THEN coalesce(running_since_epoch_ms, ${nowSql})
          END,
          answered_at_epoch_ms = CASE WHEN process_instance_id = ANY($3::bytea[]) THEN answered_at_epoch_ms ELSE ${nowSql} END
        WHERE process_instance_id = ANY($1::bytea[] || $3::bytea[])
      `,
      values: [asked, runningAgain, undecided].map((ids) => ids.map(encodePostgresqlByteText)),
    });
  }

  async givenUp(limit: number): Promise<readonly string[]> {
    const { rows } = await this.runtime.query({
      text: `
        SELECT process.process_instance_id
        FROM (SELECT process_instance_id FROM ${historyFaultsTable} WHERE part = 'execution' LIMIT ${maximumCountedHistories}) AS fault
        JOIN ${processes} AS process USING (process_instance_id)
        LEFT JOIN ${executions} AS execution USING (process_instance_id)
        WHERE ${hasStoredEndSql} IS NOT TRUE AND process.observation <> 'deleted'
        ORDER BY random() LIMIT $1
      `,
      values: [limit],
    });
    return rows.map(({ process_instance_id: id }) => decodeExactText(id as Uint8Array));
  }

  async noteUnknown(processInstanceIds: readonly string[]): Promise<void> {
    if (processInstanceIds.length === 0) return;
    await this.runtime.transaction(async (session) => {
      await lock(session, processInstanceIds);
      await session.query({
        text: `
          UPDATE ${processes} AS process SET unknown_to_engine_since_epoch_ms = COALESCE(process.unknown_to_engine_since_epoch_ms, ${nowSql})
          WHERE process.process_instance_id = ANY($1::bytea[]) AND process.observation <> 'deleted'
            AND NOT EXISTS (SELECT 1 FROM ${executions} AS execution WHERE execution.process_instance_id = process.process_instance_id AND ${hasStoredEndSql})
        `,
        values: [processInstanceIds.map(encodePostgresqlByteText)],
      });
    });
  }
}

type Reader = Pick<PostgresqlSession, "query">;

/** What a release takes over of an instance from a row with `registrationSql`, `counted_json` and `head_revision`. */
function heldRegistration(row: PostgresqlRow): HeldRegistration {
  if (row.counted === true) requireCountedContribution(row.counted_json);
  return { registration: decodePostgresqlOperateRegistration(row), headRevision: whole(row.head_revision) };
}

/** The row that was told in JSON, whose exact texts stand there as hexadecimal digits. */
function withBytes(row: PostgresqlRow): PostgresqlRow {
  const bytes = (value: unknown) => typeof value === "string" ? Buffer.from(value, "hex") : value;
  return { ...row, process_instance_id: bytes(row.process_instance_id), process_id: bytes(row.process_id), process_locator: bytes(row.process_locator) };
}

/** Keeps every other writer of the instances out until the transaction ends, by a statement of its own before the read (`lockProjectedInstance`). */
async function lock(session: Reader, processInstanceIds: readonly string[]): Promise<void> {
  await session.query({
    text: `SELECT 1 FROM ${processes} WHERE process_instance_id = ANY($1::bytea[]) ORDER BY process_instance_id FOR UPDATE`,
    values: [processInstanceIds.map(encodePostgresqlByteText)],
  });
}

async function readHeld(session: Reader, processInstanceIds: readonly string[]): Promise<Readonly<{ nowEpochMs: number; rows: ReadonlyMap<string, HeldInstance> }>> {
  const { rows: [clock] } = await session.query({ text: `SELECT ${nowSql}::text AS now_epoch_ms` });
  const { rows } = await session.query({
    text: `
      SELECT ${registrationSql}, ${countedJsonSql("process")} AS counted_json, process.unknown_to_engine_since_epoch_ms::text AS unknown_since_epoch_ms,
        (${lastReadSql})::text AS last_read_at_epoch_ms,
        COALESCE(execution.head_revision, 0)::text AS head_revision, execution.status AS execution_status, ${hasStoredEndSql} IS TRUE AS has_stored_end
      FROM ${processes} AS process LEFT JOIN ${executions} AS execution USING (process_instance_id)
      WHERE process.process_instance_id = ANY($1::bytea[]) AND process.observation <> 'deleted'
    `,
    values: [processInstanceIds.map(encodePostgresqlByteText)],
  });
  return { nowEpochMs: whole(clock?.now_epoch_ms), rows: new Map(rows.map((row) => [storedKey(row), heldInstance(() => heldKind({
    isReleased: row.execution_status === ExecutionPublicationProjectionStatus.Released, hasStoredEnd: row.has_stored_end === true,
    unknownSinceEpochMs: wholeOrNull(row.unknown_since_epoch_ms), lastReadAtEpochMs: wholeOrNull(row.last_read_at_epoch_ms),
  }), () => heldRegistration(row))])) };
}

async function readStored(session: Reader, releaseId: string): Promise<StoredInstanceRelease | null> {
  const { rows: [row] } = await session.query({
    text: `
      SELECT release_id, actor_id, recorded_at_epoch_ms::text, temporal_put_back, instances::text,
        ARRAY(SELECT process_instance_id FROM ${released} AS one WHERE one.release_id = release.release_id) AS process_instance_ids
      FROM ${releases} AS release WHERE release_id = $1
    `,
    values: [releaseId],
  });
  if (row === undefined) return null;
  const { actorId, temporalPutBack } = readReleaseRow(withActor(row));
  return {
    releaseId, actorId, temporalPutBack, recordedAtEpochMs: whole(row.recorded_at_epoch_ms),
    processInstanceIds: (row.process_instance_ids as readonly Uint8Array[]).map((id) => decodeExactText(id)),
  };
}

function withActor(row: PostgresqlRow): PostgresqlRow {
  return { ...row, actor_id: actorText(row.actor_id as Uint8Array) };
}

function actorText(stored: Uint8Array): string {
  try {
    return decodeExactText(stored);
  } catch (error: unknown) {
    throw new UndecodableValueError("a stored release has an actor that is no text", { cause: error });
  }
}

function list(value: unknown): readonly string[] {
  if (!Array.isArray(value)) throw new TypeError("a list of the unknown instances is no list");
  return value.map(String);
}
