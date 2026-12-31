import { DatabaseSync } from "node:sqlite";
import type { SQLInputValue, SQLOutputValue } from "node:sqlite";

import { maximumCountedHistories, maximumNamedHistories, maximumNamedReleases, maximumReleasedInstances, serializeCanonicalExecutionPublicationValue } from "@bpmn-lean/platform-contracts";
import type { InstanceReleaseAudit } from "@bpmn-lean/platform-contracts";
import { exactRows } from "@bpmn-lean/platform-recovery-runtime";

import { ProcessInstanceStoredValueError } from "./contracts.js";
import { enginePopulationColumns, readEnginePopulationRow } from "./engine-population-storage.js";
import { ExecutionPublicationProjectionStatus } from "./execution-publication-contracts.js";
import { projectionIdentityFromRegistration } from "./execution-publication-projection.js";
import { FlowNodeOccurrenceProjectionStatus, occurrenceIdentityFromRegistration, occurrenceIdentityText } from "./flow-node-occurrence-projection.js";
import { readHistoryInstances } from "./history-instances.js";
import type { OperateProcessRegistration } from "./incident-contracts.js";
import { readingNotedWithinMs, refusedRelease, releasedAskedAgainMs, releasedAskedEveryMs, releasedAskedForMs, unknownInstanceCause } from "./instance-release.js";
import type { InstanceReleaseRepository, InstanceReleaseWrite, InstanceReleaseWritten, StoredInstanceRelease } from "./instance-release.js";
import { heldInstance, heldKind, readReleaseAudit, readReleaseRow, readReleases, readUnknownInstances, unknownInstances, whole, wholeOrNull } from "./instance-release-storage.js";
import type { HeldInstance, HeldRegistration } from "./instance-release-storage.js";
import { nobodyHeldBack, requireNotHeldBack } from "./process-instance-values.js";
import { initializeOperateSchema } from "./sqlite-operate-schema.js";
import { decodeRegistrationRow } from "./sqlite-process-instance-repository.js";
import { sqliteStepStatisticsTables } from "./sqlite-step-statistics.js";
import { releasedContribution, replaceStepContribution, requireCountedContribution } from "./step-contribution.js";

const hasStoredEndSql = `(execution.status IN ('endedOutside', 'released') OR (
  execution.status = 'healthy' AND execution.current_json IS NOT NULL AND execution.head_revision = execution.producer_head_revision
  AND (json_extract(execution.current_json, '$.state.status') <> 'running' OR json_extract(execution.current_json, '$.stopped') IS NOT NULL)
))`;

const instances = `
  FROM process_instances AS process
  LEFT JOIN execution_publications AS execution USING (process_instance_id)
  LEFT JOIN engine_readings AS reading USING (process_instance_id)
`;

/** The step counts by which the sums hold the instance `process`: here nothing else has a row. */
const countedJsonSql = `(SELECT contribution_json FROM ${sqliteStepStatisticsTables.contributions} AS contribution WHERE contribution.process_instance_id = process.process_instance_id)`;

/** What a release takes over of an instance from a row with the columns of `process_instances`, `counted_json` and `head_revision`. */
function heldRegistration(row: Record<string, SQLOutputValue>): HeldRegistration {
  if (row.counted_json !== null) requireCountedContribution(row.counted_json);
  return { registration: decodeRegistrationRow(row), headRevision: whole(row.head_revision) };
}

/** Local mode's releases, in the time of this process. An instance is found unknown there only when somebody asks for its history. */
export class SqliteInstanceReleaseRepository implements InstanceReleaseRepository {
  readonly #database: DatabaseSync;

  constructor(databaseFile: string, private readonly now: () => number = Date.now, busyTimeoutMs = 5_000, private readonly heldBack = nobodyHeldBack) {
    this.#database = new DatabaseSync(databaseFile);
    this.#database.exec(`PRAGMA busy_timeout = ${String(busyTimeoutMs)}`);
    try {
      initializeOperateSchema(this.#database);
    } catch (error: unknown) {
      this.#database.close();
      throw error;
    }
  }

  close(): void {
    if (this.#database.isOpen) this.#database.close();
  }

  async read(retentionMs: number | null): ReturnType<InstanceReleaseRepository["read"]> {
    return this.#transaction("DEFERRED", () => {
      const withoutEnd = this.#count(`SELECT count(*) AS count FROM (SELECT 1 ${instances} WHERE ${hasStoredEndSql} IS NOT TRUE LIMIT ${String(maximumCountedHistories)})`);
      const unknown = exactRows(this.#database.prepare(`
        SELECT process.*, ${countedJsonSql} AS counted_json, COALESCE(execution.head_revision, 0) AS head_revision, reading.unknown_since_epoch_ms, reading.read_at_epoch_ms AS last_read_at_epoch_ms,
          COALESCE(reading.unknown_since_epoch_ms - reading.read_at_epoch_ms <= ? + ${String(readingNotedWithinMs)}, 1) AS too_early
        ${instances}
        WHERE reading.unknown_since_epoch_ms IS NOT NULL AND ${hasStoredEndSql} IS NOT TRUE
        ORDER BY too_early DESC, reading.unknown_since_epoch_ms, process.process_instance_id LIMIT ${String(maximumCountedHistories)}
      `), retentionMs);
      const again = this.#database.prepare(`
        SELECT released.process_instance_id, process.public_identity_json FROM released_instances AS released LEFT JOIN process_instances AS process USING (process_instance_id)
        WHERE released.running_since_epoch_ms IS NOT NULL ORDER BY released.running_since_epoch_ms DESC, process.ordinal DESC LIMIT ${String(maximumCountedHistories)}
      `).all();
      return {
        withoutEnd, unknown: unknown.length, tooEarly: unknown.filter((row) => row.too_early === 1).length,
        ...readUnknownInstances(unknown.slice(0, maximumReleasedInstances).map((row) => ({ processInstanceId: String(row.process_instance_id), row })), (row) => {
          requireNotHeldBack(this.heldBack, String(row.process_instance_id));
          return heldRegistration(row);
        }),
        ...readReleases(exactRows(this.#database.prepare(`SELECT * FROM instance_releases ORDER BY recorded_at_epoch_ms DESC, release_id LIMIT ${String(maximumNamedReleases)}`)), readReleaseRow),
        runningAgain: readHistoryInstances(again.length, again.slice(0, maximumNamedHistories)
          .map((row) => ({ processInstanceId: String(row.process_instance_id), identityJson: row.public_identity_json })), this.heldBack),
      };
    });
  }

  async stored(releaseId: string): ReturnType<InstanceReleaseRepository["stored"]> {
    return this.#stored(releaseId);
  }

  async held(processInstanceIds: readonly string[]): ReturnType<InstanceReleaseRepository["held"]> {
    return { nowEpochMs: this.now(), readings: new Map([...this.#held(processInstanceIds)].map(([id, { reading }]) => [id, reading])) };
  }

  async noteKnown(processInstanceIds: readonly string[]): Promise<void> {
    this.#transaction("IMMEDIATE", () => {
      const known = this.#database.prepare("UPDATE engine_readings SET unknown_since_epoch_ms = NULL WHERE process_instance_id = ?");
      for (const id of processInstanceIds) known.run(id);
    });
  }

  async release({ releaseId, actorId, request, firstRunId, retentionMs }: InstanceReleaseWrite): Promise<InstanceReleaseWritten> {
    return this.#transaction("IMMEDIATE", () => {
      const { known } = readEnginePopulationRow(this.#database.prepare(`SELECT revision, ${enginePopulationColumns} FROM engine_population`).get());
      if (known === null || known.firstRunId !== firstRunId || known.sameSinceEpochMs === null) return { kind: "unconfirmed" };
      const stored = this.#stored(releaseId);
      if (stored !== null) return { kind: "stored", release: stored };
      const nowEpochMs = this.now();
      const held = this.#held(request.processInstanceIds);
      const refused = refusedRelease(request, { ...known, sameSinceEpochMs: known.sameSinceEpochMs }, { nowEpochMs, readings: new Map([...held].map(([id, { reading }]) => [id, reading])) });
      if (refused !== null) return { kind: "refused", refused };
      this.#database.prepare("INSERT INTO instance_releases VALUES (?, ?, ?, ?, ?, ?)")
        .run(releaseId, actorId, nowEpochMs, firstRunId, Number(request.temporalPutBack === true), request.processInstanceIds.length);
      for (const { registration, headRevision, reading } of unknownInstances(held.values())) {
        this.#releaseInstance(registration, headRevision);
        this.#database.prepare("INSERT INTO released_instances VALUES (?, ?, ?, ?, ?, ?, NULL)").run(
          registration.instance.processInstanceId, releaseId, unknownInstanceCause(reading.unknownSinceEpochMs, reading.lastReadAtEpochMs, retentionMs),
          reading.unknownSinceEpochMs, reading.lastReadAtEpochMs, nowEpochMs + releasedAskedEveryMs);
      }
      return { kind: "released", recordedAtEpochMs: nowEpochMs };
    });
  }

  #releaseInstance(registration: OperateProcessRegistration, headRevision: number): void {
    const { instance } = registration;
    const { processInstanceId: id } = instance;
    this.#database.prepare("UPDATE process_instances SET observation = 'closed' WHERE process_instance_id = ?").run(id);
    this.#database.prepare("DELETE FROM engine_readings WHERE process_instance_id = ?").run(id);
    this.#database.prepare("DELETE FROM noticed_stops WHERE process_instance_id = ?").run(id);
    this.#database.prepare(`
      INSERT INTO execution_publications (process_instance_id, identity_json, status, head_revision) VALUES (?, ?, ?, 0)
      ON CONFLICT (process_instance_id) DO UPDATE SET status = excluded.status
    `).run(id, new TextDecoder().decode(serializeCanonicalExecutionPublicationValue(projectionIdentityFromRegistration(registration))), ExecutionPublicationProjectionStatus.Released);
    this.#database.prepare(`
      INSERT INTO flow_node_occurrence_publications (process_instance_id, identity_json, status, head_revision) VALUES (?, ?, ?, 0)
      ON CONFLICT (process_instance_id) DO UPDATE SET status = excluded.status
    `).run(id, occurrenceIdentityText(occurrenceIdentityFromRegistration(registration)), FlowNodeOccurrenceProjectionStatus.Lost);
    const contribution = this.#database.prepare(`SELECT contribution_json FROM ${sqliteStepStatisticsTables.contributions} WHERE process_instance_id = ?`).get(id);
    const prior = contribution === undefined ? null : String(contribution.contribution_json);
    for (const { text, values } of replaceStepContribution(sqliteStepStatisticsTables, instance, prior, releasedContribution(headRevision))) {
      this.#database.prepare(text).run(Object.fromEntries(values.map((value, index) => [`$${String(index + 1)}`, value as SQLInputValue])));
    }
  }

  async audit(processInstanceId: string): Promise<InstanceReleaseAudit | null> {
    const row = this.#database.prepare(`
      SELECT release.*, released.cause FROM released_instances AS released JOIN instance_releases AS release USING (release_id) WHERE released.process_instance_id = ?
    `).get(processInstanceId);
    return row === undefined ? null : readReleaseAudit(row);
  }

  async dueReleased(limit: number): Promise<readonly string[]> {
    const nowEpochMs = this.now();
    return this.#database.prepare(`
      SELECT released.process_instance_id FROM released_instances AS released JOIN instance_releases AS release USING (release_id)
      WHERE released.asks_at_epoch_ms <= ? AND (released.running_since_epoch_ms IS NOT NULL OR release.recorded_at_epoch_ms > ?)
      ORDER BY released.asks_at_epoch_ms, released.process_instance_id LIMIT ?
    `).all(nowEpochMs, nowEpochMs - releasedAskedForMs, limit).map((row) => String(row.process_instance_id));
  }

  async noteReleased(asked: readonly string[], runningAgain: readonly string[], undecided: readonly string[]): Promise<void> {
    const nowEpochMs = this.now();
    this.#transaction("IMMEDIATE", () => {
      const note = this.#database.prepare("UPDATE released_instances SET asks_at_epoch_ms = ?, running_since_epoch_ms = CASE WHEN ? = 1 THEN coalesce(running_since_epoch_ms, ?) END WHERE process_instance_id = ?");
      for (const id of asked) note.run(nowEpochMs + releasedAskedEveryMs, runningAgain.includes(id) ? 1 : 0, nowEpochMs, id);
      const putOff = this.#database.prepare("UPDATE released_instances SET asks_at_epoch_ms = ? WHERE process_instance_id = ?");
      for (const id of undecided) putOff.run(nowEpochMs + releasedAskedAgainMs, id);
    });
  }

  /** Local mode gives no history up: it reads one whenever somebody asks for it. */
  async givenUp(): Promise<readonly string[]> {
    return [];
  }

  async noteUnknown(processInstanceIds: readonly string[]): Promise<void> {
    if (processInstanceIds.length > 0) throw new Error("local mode gave no history up");
  }

  #stored(releaseId: string): StoredInstanceRelease | null {
    const row = this.#database.prepare("SELECT * FROM instance_releases WHERE release_id = ?").get(releaseId);
    if (row === undefined) return null;
    const { actorId, temporalPutBack } = readReleaseRow(row);
    return {
      releaseId, actorId, temporalPutBack, recordedAtEpochMs: whole(row.recorded_at_epoch_ms),
      processInstanceIds: this.#database.prepare("SELECT process_instance_id FROM released_instances WHERE release_id = ?").all(releaseId).map((one) => String(one.process_instance_id)),
    };
  }

  #held(processInstanceIds: readonly string[]): ReadonlyMap<string, HeldInstance> {
    const read = this.#database.prepare(`
      SELECT process.*, ${countedJsonSql} AS counted_json, COALESCE(execution.head_revision, 0) AS head_revision, execution.status AS execution_status, ${hasStoredEndSql} IS TRUE AS has_stored_end,
        reading.unknown_since_epoch_ms, reading.read_at_epoch_ms
      ${instances} WHERE process.process_instance_id = ?
    `);
    return new Map(processInstanceIds.flatMap((id) => {
      const [row] = exactRows(read, id);
      return row === undefined ? [] : [[id, heldInstance(() => heldKind({
        isReleased: row.execution_status === ExecutionPublicationProjectionStatus.Released, hasStoredEnd: row.has_stored_end === 1,
        unknownSinceEpochMs: wholeOrNull(row.unknown_since_epoch_ms), lastReadAtEpochMs: wholeOrNull(row.read_at_epoch_ms),
      }), () => {
        const refusal = this.heldBack.refusal(id);
        // Also where a mistake keeps it back, since the list does not offer it either.
        if (refusal !== undefined) throw new ProcessInstanceStoredValueError(refusal.cause);
        return heldRegistration(row);
      })] as const];
    }));
  }

  #count(sql: string): number {
    return whole(this.#database.prepare(sql).get()?.count);
  }

  #transaction<T>(mode: "IMMEDIATE" | "DEFERRED", run: () => T): T {
    this.#database.exec(`BEGIN ${mode}`);
    try {
      const result = run();
      this.#database.exec("COMMIT");
      return result;
    } catch (error: unknown) {
      if (this.#database.isTransaction) this.#database.exec("ROLLBACK");
      throw error;
    }
  }
}
