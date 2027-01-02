/** The incident list over a database of the test, filled as a recovery Worker fills it. */
import assert from "node:assert/strict";

import { PostgresqlOpenIncidents } from "@bpmn-lean/platform-operate";
import type { PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";

import { beginReading } from "../../../../foundation/recovery-runtime/test/support/stored-reading.ts";

/** Asks an engine that gives `answer` about a registered instance, and returns what stores that. */
export async function beginIncidentReading(runtime: PostgresqlRuntime, processInstanceId: string, answer: unknown, maxIncidentsPerProcess = 10): Promise<() => Promise<void>> {
  const open = new PostgresqlOpenIncidents({ maxIncidentsPerProcess });
  return await beginReading(runtime, processInstanceId, async () => {
    const registration = await open.registered(runtime, processInstanceId);
    if (registration === null || "damage" in registration) return assert.fail(`${processInstanceId} is not registered`);
    return [open.prepare(registration, answer)];
  });
}

/** Reads an instance that has what `observed` says and nothing else. */
export async function storeIncidents(runtime: PostgresqlRuntime, processInstanceId: string, observed: object, maxIncidentsPerProcess?: number): Promise<void> {
  const nothing = { status: "observed", incidents: [], heldSteps: [], untakenSteps: { known: true, untaken: [] }, unsupportedIncidents: [] };
  await (await beginIncidentReading(runtime, processInstanceId, { ...nothing, ...observed }, maxIncidentsPerProcess))();
}

/** What the statement of the incident list returns beside the registration of the only open instance, which was read at the instant 999 and has no entry. */
export const readingOfOneInstance = {
  now_epoch_ms: 1_000, has_begun: true, last_answer_at_epoch_ms: 999, deleted_readings: 0, work_action_head: 0, operate_action_head: 0,
  population_head: 1, registration_count: 1, lost_records: 0, lost_task_records: 0, population_ordinal: 1,
  read_at_epoch_ms: 999, unanswered_since_epoch_ms: null, fresh_at_epoch_ms: 999, later_actions: null,
  unsupported_incidents_json: "[]", held_steps_json: "[]", untaken_steps_json: '{"known":true,"untaken":[]}', waiting_steps_json: null, unread_cause: null, unread_since_epoch_ms: null, incident_json: null,
} as const;
