/** Migration 0052 over a database whose lists were filled by rounds, with actions that people did before it and histories that were given up. */
import assert from "node:assert/strict";
import { after, before, test } from "node:test";

import { IncidentSnapshotUnavailableError } from "@bpmn-lean/platform-operate";
import { WorkSnapshotUnavailableError } from "@bpmn-lean/platform-work";

import { migratedDatabase } from "../../../../foundation/postgresql-runtime/test/support/migrated-database.ts";
import { processPublication } from "../../../../modules/operate/test/support/process-instance-repository-contract.ts";
import { registerAsBefore } from "../support/earlier-registrations.ts";
import { openLists } from "../support/open-lists.ts";

const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;

if (baseUrl === undefined) {
  test("the upgrade to the readings of single instances requires the explicit real-database witness", { skip: "BPMN_TEST_POSTGRES_URL is not set" });
} else {
  const database = migratedDatabase(baseUrl, "instance-readings-upgrade");
  const { runtime } = database;
  before(async () => {
    await database.create();
    await database.migrate(51);
  });
  after(async () => { await database.drop(); });

  test("every instance is read anew and told as not read until then, the actions from before are found by their instance, and nothing of the rounds is left", async () => {
    const p = openLists(runtime);
    await registerAsBefore(runtime, processPublication("a"), processPublication("b"));
    const families = ["work.snapshot", "work.replaced-snapshots", "operate.incident-snapshot", "operate.replaced-snapshots", "operate.committed-execution", "operate.flow-node-occurrence"];
    await runtime.query({
      text: `
        INSERT INTO bpmn_platform.recovery_leases (family, item_key, state, attempt_count, failure_code, failure_evidence)
        SELECT family, 'a'::bytea, 'failed', 3, 'producerDivergence', '[]'::bytea FROM unnest($1::text[]) AS family
      `,
      values: [families],
    });
    // "a" had a completed task and a Retry, and each has an event from before the engine answered. Of a second Retry nobody knows the outcome.
    await runtime.query({ text: `
      INSERT INTO bpmn_platform.work_completions (action_id, actor_id, hosting_process_instance_id, task_process_instance_id, element_id, activation, claim_generation,
        binding_json, state, result_json, submission_started_at)
      VALUES ('done', 'ada', 'a', 'a', 'Review', 1, 1, '{}', 'committed', '{}', clock_timestamp());
      INSERT INTO bpmn_platform.work_audit_outbox (ordinal, event_id, action_id, action_outcome, event_json, delivered)
      VALUES (1, 'w1', 'done', 'reserved', '{}', true), (2, 'w2', 'done', 'committed', '{}', true);
      INSERT INTO bpmn_platform.operate_incident_actions (action_id, actor_id, hosting_process_instance_id, incident_process_instance_id, incident_element_id,
        incident_activation, incident_generation, action_kind, binding_json, state, result_json)
      VALUES ('retried', 'otto', 'a', 'a', 'Pay', 1, 1, 'retryIncident', '{}', 'committed', '{}'), ('lost', 'otto', 'a', 'a', 'Pay', 1, 2, 'retryIncident', '{}', 'indeterminate', '{}');
      INSERT INTO bpmn_platform.operate_incident_action_audit_outbox (ordinal, event_id, action_id, action_outcome, event_json, delivered)
      VALUES (1, 'o1', 'retried', 'reserved', '{}', true), (2, 'o2', 'retried', 'committed', '{}', true), (3, 'o3', 'lost', 'indeterminate', '{}', false);
      UPDATE bpmn_platform.work_audit_source_head SET head = 2;
      UPDATE bpmn_platform.operate_incident_action_audit_source_head SET head = 3;
    ` });

    await database.migrate();
    assert.deepEqual((await runtime.query({ text: "SELECT DISTINCT family FROM bpmn_platform.recovery_leases" })).rows, []);
    const faults = async () => (await runtime.query({ text: "SELECT convert_from(process_instance_id, 'UTF8') AS id, part, code FROM bpmn_platform.operate_history_faults ORDER BY part" })).rows.map((row) => Object.values(row));
    const givenUpBefore = [["a", "execution", "producerDivergence"], ["a", "steps", "producerDivergence"]];
    assert.deepEqual(await faults(), givenUpBefore);
    assert.deepEqual((await runtime.query({ text: "SELECT table_name FROM information_schema.tables WHERE table_schema = 'bpmn_platform' AND table_name LIKE '%snapshot_generation%'" })).rows, []);
    assert.deepEqual((await runtime.query({ text: `
      SELECT source, ordinal::int AS ordinal, convert_from(hosting_process_instance_id, 'UTF8') AS instance, action_kind AS kind
      FROM bpmn_platform.committed_instance_actions ORDER BY source
    ` })).rows, [{ source: "operate", ordinal: 2, instance: "a", kind: "retryIncident" }, { source: "work", ordinal: 2, instance: "a", kind: "completeTask" }]);
    await assert.rejects(runtime.query({ text: `
      INSERT INTO bpmn_platform.work_audit_outbox (ordinal, event_id, action_id, action_outcome, event_json, delivered) VALUES (3, 'w3', 'later', 'committed', '{}', false)
    ` }), "a committed action without its instance would never be found");
    assert.deepEqual((await runtime.query({ text: `
      SELECT source, ordinal::int AS ordinal, convert_from(hosting_process_instance_id, 'UTF8') AS instance FROM bpmn_platform.possible_instance_changes ORDER BY source, ordinal
    ` })).rows, [{ source: "operate", ordinal: 2, instance: "a" }, { source: "operate", ordinal: 3, instance: "a" }, { source: "work", ordinal: 2, instance: "a" }]);

    const [incidents, work] = p.lists();
    await assert.rejects(incidents.read(), IncidentSnapshotUnavailableError);
    await assert.rejects(work.read(), WorkSnapshotUnavailableError);
    assert.equal(await p.look(), null);
    for (const list of [incidents, work]) assert.deepEqual((await list.read()).unread.map(({ cause, processInstances }) => [cause, processInstances]), [["notReadYet", 2]], list.name);
    assert.deepEqual(await p.turn(), ["a", "b"]);
    // Nothing that was done before a reading makes it out of date.
    for (const list of [incidents, work]) assert.deepEqual([(await list.read()).told, (await list.read()).unread], [["a", "b"], []], list.name);
    assert.deepEqual([await p.turn(), await p.readOn(), await faults(), p.givenUp, p.reported], [[], [], givenUpBefore, [], []], "what was given up stays so");
  });
}
