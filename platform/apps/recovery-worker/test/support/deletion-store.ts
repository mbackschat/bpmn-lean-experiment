/** Ended instances over the real database, and the setting that lets them be deleted. */
import assert from "node:assert/strict";

import type { PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";

import { endAll } from "./deleted-instances-contract.ts";
import { emptyTables, openLists } from "./open-lists.ts";

export const dayMs = 86_400_000;
export const databaseNow = "floor(extract(epoch FROM clock_timestamp()) * 1000)::bigint";

/** What the first release that can delete takes away. */
export const letItBeTurnedOn = "ALTER TABLE bpmn_platform.operate_history_deletion_changes DROP CONSTRAINT operate_history_deletion_changes_not_yet_check";

export function deletionStore(runtime: PostgresqlRuntime) {
  const ask = async (text: string, ...values: unknown[]) => (await runtime.query({ text, values })).rows;
  /** Stores rows without those that they refer to. */
  const unchecked = async (text: string, ...values: unknown[]) => {
    await runtime.transaction(async (session) => {
      await session.query({ text: "SET LOCAL session_replication_role = replica" });
      await session.query({ text, values });
    });
  };
  const empty = async () => {
    await ask(emptyTables);
    for (const table of ["definition_history_days", "operate_history_deletion_changes", "confirmed_process_instances", "operate_instance_releases", "operate_history_deletion_rest", "operate_deleted_instances", "action_history_marks", "operate_sent_commands", "audit_work_events", "audit_incident_events"]) await unchecked(`DELETE FROM bpmn_platform.${table}`);
  };
  /** Turns the deletion on since `hours`, or off. */
  const set = async (isOn: boolean, defaultDays: number | null = null, hours = 1) => {
    await ask(`
      INSERT INTO bpmn_platform.operate_history_deletion_changes (revision, actor_id, changed_at_epoch_ms, is_on, default_days, deletes_from_epoch_ms)
      SELECT COALESCE(max(revision), 0) + 1, 'anna'::bytea, 1, $1::boolean, $2::integer, CASE WHEN $1::boolean THEN ${databaseNow} - $3::bigint END FROM bpmn_platform.operate_history_deletion_changes
    `, isOn, defaultDays, hours * 3_600_000);
  };
  /** What the one version of these instances says of its days. */
  const keep = async (kind: string, days: number | null) => {
    await unchecked("DELETE FROM bpmn_platform.definition_history_days");
    await unchecked(`
      INSERT INTO bpmn_platform.definition_history_days (process_id, version, kind, days, stated, read_again_at_epoch_ms)
      SELECT DISTINCT process_id, definition_version, $1::text, $2::integer, CASE WHEN $1::text = 'notUnderstood' THEN 'a year'::bytea END, CASE WHEN $1::text = 'notRead' THEN 0::bigint END
      FROM bpmn_platform.operate_process_instances
    `, kind, days);
  };
  const endedFor = async (days: number, ...ids: readonly string[]) => {
    await ask(`UPDATE bpmn_platform.operate_process_instances SET ended_at_epoch_ms = ${databaseNow} - $2::bigint WHERE process_instance_id = ANY($1::bytea[])`, ids.map((id) => Buffer.from(id)), days * dayMs);
  };
  /** Instances that began, ended `days` ago and were read whole, with the confirmed rows of their starts. */
  const ended = async (days: number, ...ids: readonly string[]) => {
    const p = openLists(runtime);
    await p.start(...ids);
    await p.turn();
    await endAll(p, ...ids);
    assert.deepEqual(await ask("SELECT encode(process_instance_id, 'escape') AS id FROM bpmn_platform.instance_readings"), [], "the looks themselves delete the readings of what ended");
    await started(...ids);
    await endedFor(days, ...ids);
    return p;
  };
  /** Stores that the starts of these instances were confirmed, which these tests do not go through. */
  const started = async (...ids: readonly string[]) => {
    for (const id of ids) {
      await ask("INSERT INTO bpmn_platform.confirmed_process_instances (process_instance_id, public_instance_json, work_locator, state, operate_pending, work_pending) VALUES ($1, '{}', $1, 'confirmed', false, false)", Buffer.from(id));
    }
  };
  /** What the three records and the reason say of each. */
  const states = async (...ids: readonly string[]) => await Promise.all(ids.map(async (id) => {
    const [row] = await ask(`
      SELECT operate.observation AS operate, work.observation AS work, start.state, held.obstacle
      FROM bpmn_platform.operate_process_instances AS operate LEFT JOIN bpmn_platform.work_processes AS work USING (process_instance_id)
      LEFT JOIN bpmn_platform.confirmed_process_instances AS start USING (process_instance_id) LEFT JOIN bpmn_platform.operate_history_deletion_held_back AS held USING (process_instance_id)
      WHERE process_instance_id = $1
    `, Buffer.from(id));
    return `${String(row?.operate)} ${String(row?.work)} ${String(row?.state)}${row?.obstacle == null ? "" : ` ${String(row.obstacle)}`}`;
  }));
  const again = async () => { await ask("UPDATE bpmn_platform.operate_history_deletion_held_back SET asks_at_epoch_ms = 0 WHERE asks_at_epoch_ms IS NOT NULL"); };

  return { ask, unchecked, empty, set, keep, started, endedFor, ended, states, again };
}
