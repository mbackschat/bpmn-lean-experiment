import { DatabaseSync } from "node:sqlite";
import { setImmediate as nextTurn } from "node:timers/promises";

import { decodeDeployedDefinitionVersion, maximumNamedStoppedInstances, ProcessStop } from "@bpmn-lean/platform-contracts";
import type { DeployedDefinitionVersion } from "@bpmn-lean/platform-contracts";
import { exactRows } from "@bpmn-lean/platform-recovery-runtime";

import { ProcessInstanceStoredValueError } from "./contracts.js";
import { maximumOpenInstances } from "./flow-node-metrics-aggregation-service.js";
import type { StepStatisticsCut } from "./flow-node-metrics-aggregation-service.js";
import { noStepTotals } from "./flow-node-metrics-tally.js";
import type { StepTotals } from "./flow-node-metrics-tally.js";
import { sameJson } from "./incident-values.js";
import { nobodyHeldBack } from "./process-instance-values.js";
import { SqliteExecutionPublicationRepository } from "./sqlite-execution-publication-repository.js";
import { readSqliteOccurrences, requireNonnegative } from "./sqlite-flow-node-occurrence-storage.js";
import { initializeOperateSchema } from "./sqlite-operate-schema.js";
import { decodeRegistrationRow } from "./sqlite-process-instance-repository.js";
import { settleSqliteStepContribution, sqliteStepStatisticsTables } from "./sqlite-step-statistics.js";
import { stoppedColumns } from "./step-contribution.js";
import { stoppedInstancesPage } from "./stopped-instance-row.js";
import type { StoppedInstancesPosition } from "./stopped-instance-row.js";
import type { StoppedInstancesReading } from "./stopped-instances-http-routes.js";

const { contributions, population, steps } = sqliteStepStatisticsTables;
const uncountedPerCut = 100;

/** Reads the totals of a definition version that the writers of the projections keep, and the instances beside them. */
export class SqliteStepStatisticsRepository {
  readonly #database: DatabaseSync;

  constructor(databaseFile: string, busyTimeoutMs = 5_000, private readonly heldBack = nobodyHeldBack) {
    this.#database = new DatabaseSync(databaseFile);
    this.#database.exec(`PRAGMA busy_timeout = ${String(busyTimeoutMs)}`);
    try {
      initializeOperateSchema(this.#database);
    } catch (error: unknown) {
      this.#database.close();
      throw error;
    }
  }

  get isOpen(): boolean {
    return this.#database.isOpen;
  }

  close(): void {
    if (this.#database.isOpen) this.#database.close();
  }

  /**
   * Counts at most 100 instances that finished before the statistics were stored, and takes the cut. While there are more of
   * those, the cut has more instances beside the totals than the statistics take, and the next one goes on.
   */
  async cut(definitionValue: DeployedDefinitionVersion): Promise<StepStatisticsCut> {
    const definition = decodeDeployedDefinitionVersion(definitionValue, "statistics definition");
    const exact = [definition.processId, definition.version, definition.source.sha256] as const;
    const uncounted = this.#database.prepare(`
      SELECT ${registrationColumns}
      FROM process_instances AS p
      JOIN execution_publications AS e USING (process_instance_id)
      JOIN flow_node_occurrence_publications AS o USING (process_instance_id)
      WHERE ${exactVersion} AND ${notCounted} AND p.observation = 'closed'
        AND e.status = 'healthy' AND e.current_json IS NOT NULL AND e.producer_head_revision = e.head_revision
        AND (o.status = 'lost' OR (o.status <> 'gap' AND o.head_revision = e.head_revision AND o.producer_head_revision = e.head_revision))
      ORDER BY p.ordinal LIMIT ${String(uncountedPerCut)}
    `).all(...exact).map(decodeRegistrationRow);
    for (const { instance } of uncounted) {
      this.#transaction("IMMEDIATE", () => {
        const execution = SqliteExecutionPublicationRepository.readFrom(this.#database, instance.processInstanceId);
        settleSqliteStepContribution(this.#database, instance, execution,
          readSqliteOccurrences(this.#database, instance.processInstanceId, execution));
      });
      // The histories are read on the server's only thread, and other requests wait for it.
      await nextTurn();
    }
    return this.#transaction("DEFERRED", () => ({
      totals: this.#totals(exact),
      open: this.#database.prepare(`
        SELECT ${registrationColumns}
        FROM process_instances AS p
        WHERE ${exactVersion} AND ${notCounted}
        ORDER BY p.ordinal LIMIT ${String(maximumOpenInstances + 1)}
      `).all(...exact).map((row) => {
        const registration = decodeRegistrationRow(row);
        if (!sameJson(registration.instance.definition, definition)) {
          throw new ProcessInstanceStoredValueError(new TypeError("stored Process-instance definition version drifted"));
        }
        return registration;
      }),
    }));
  }

  /** The stopped instances of all versions, as `readPostgresqlStoppedInstances` counts and names them. */
  async stoppedInstances(after: StoppedInstancesPosition | null = null): Promise<StoppedInstancesReading> {
    const rows = exactRows(this.#database.prepare(`
      SELECT stop.process_instance_id, stop.noticed_at_epoch_ms, process.public_identity_json,
        -- The extraction of a text that is no JSON would fail the whole list.
        CASE WHEN coalesce(json_valid(execution.current_json), 1) THEN coalesce(json_extract(execution.current_json, '$.stopped'), 'endedOutsideEngine') END AS stopped,
        CASE WHEN json_valid(execution.current_json) THEN json_extract(execution.current_json, '$.stopReason') END AS stop_reason
      FROM noticed_stops AS stop
      JOIN execution_publications AS execution USING (process_instance_id)
      JOIN process_instances AS process USING (process_instance_id)
      ${after === null ? "" : "WHERE (stop.noticed_at_epoch_ms, stop.process_instance_id) < (?, ?)"}
      ORDER BY stop.noticed_at_epoch_ms DESC, stop.process_instance_id DESC LIMIT ?
    `), ...(after === null ? [] : [after.noticedAtEpochMs, after.processInstanceId]), maximumNamedStoppedInstances + 1);
    const count = requireNonnegative(this.#database.prepare("SELECT count(*) AS stopped FROM noticed_stops").get()?.stopped, "stopped");
    return stoppedInstancesPage(count, rows.map((row) => ({
      processInstanceId: String(row.process_instance_id), identityJson: row.public_identity_json, stopped: row.stopped, stopReason: row.stop_reason,
      noticedAtEpochMs: row.noticed_at_epoch_ms,
    })), this.heldBack);
  }

  #totals(exact: readonly [string, number, string]): StepTotals {
    const total = this.#database.prepare(`SELECT * FROM ${population} AS p WHERE ${exactVersion}`).get(...exact);
    if (total === undefined) return noStepTotals;
    const count = (column: string) => requireNonnegative(total[column], column);
    return {
      instances: count("instances"),
      stopped: {
        [ProcessStop.StoppedByEngine]: count(stoppedColumns[ProcessStop.StoppedByEngine]),
        [ProcessStop.EndedOutsideEngine]: count(stoppedColumns[ProcessStop.EndedOutsideEngine]),
        [ProcessStop.StoppedUnknown]: count(stoppedColumns[ProcessStop.StoppedUnknown]),
      },
      withoutSteps: count("without_steps"),
      withGap: count("with_gap"),
      released: count("released"),
      steps: this.#database.prepare(`SELECT element_id, open_count, completed_count, cancelled_count FROM ${steps} AS p WHERE ${exactVersion}`)
        .all(...exact).map((row) => [
          new TextDecoder("utf-8", { fatal: true, ignoreBOM: true }).decode(row.element_id as Uint8Array),
          requireNonnegative(row.open_count, "open_count"),
          requireNonnegative(row.completed_count, "completed_count"),
          requireNonnegative(row.cancelled_count, "cancelled_count"),
        ]),
    };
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

const registrationColumns = `p.ordinal, p.process_instance_id, p.process_id, p.definition_version, p.source_sha256,
  p.public_identity_json, p.process_locator, p.observation`;
const exactVersion = "p.process_id = ? AND p.definition_version = ? AND p.source_sha256 = ?";
const notCounted = `NOT EXISTS (SELECT 1 FROM ${contributions} AS counted WHERE counted.process_instance_id = p.process_instance_id)`;
