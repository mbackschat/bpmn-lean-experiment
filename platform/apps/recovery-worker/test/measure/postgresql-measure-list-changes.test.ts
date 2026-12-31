/** What a look at a shared list and a finished entry cost PostgreSQL at 10,000 open instances. A measurement that never lands. */
import assert from "node:assert/strict";
import { after, before, test } from "node:test";

import { PostgresqlIncidentActionRepository } from "@bpmn-lean/platform-operate";
import type { BoundIncidentAction } from "@bpmn-lean/platform-operate";
import type { PostgresqlQuery, PostgresqlRuntime, PostgresqlSession } from "@bpmn-lean/platform-postgresql-runtime";
import { PostgresqlWorkRepository } from "@bpmn-lean/platform-work";
import type { WorkCompletionBinding, WorkTaskReference } from "@bpmn-lean/platform-work";

import { migratedDatabase } from "../../../../foundation/postgresql-runtime/test/support/migrated-database.ts";
import { incidentAudit } from "../../../../modules/operate/test/support/incident-action-repository-contract.ts";
import { processPublication } from "../../../../modules/operate/test/support/process-instance-repository-contract.ts";
import { claimInput, completionAudit, completionBinding } from "../../../../modules/work/test/support/work-repository-contract.ts";
import { failedEffect, snapshotLists } from "../postgresql/support/snapshot-lists.ts";

const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;
const [open, claimed, ended, earlierEvents, looks] = [10_000, 1_000, 200, 100_000, 20];
const outboxes = ["work", "operate_incident_action"];

if (baseUrl === undefined) {
  test("the measurement requires the explicit real-database witness", { skip: "BPMN_TEST_POSTGRES_URL is not set" });
} else {
  const { runtime, create, migrate, drop } = migratedDatabase(baseUrl, "measure-changes");
  const asked: PostgresqlQuery[] = [];
  const noting = (session: PostgresqlSession): PostgresqlSession => ({
    query: async (query) => { asked.push(query); return await session.query(query); },
  });
  const noted: PostgresqlRuntime = {
    ...noting(runtime),
    transaction: async (run) => await runtime.transaction(async (session) => await run(noting(session))),
    withDedicatedSession: runtime.withDedicatedSession.bind(runtime),
    databaseClockEpochMs: runtime.databaseClockEpochMs.bind(runtime),
    close: runtime.close.bind(runtime),
  };
  const { start, lists } = snapshotLists(noted);
  const id = (number: number) => `i-${String(number).padStart(6, "0")}`;
  const ids = Array.from({ length: open }, (_, number) => id(number));

  before(async () => {
    await create();
    await migrate();
  });
  after(drop);

  /** Ten at a time. */
  async function each<Item>(items: readonly Item[], run: (item: Item) => Promise<unknown>): Promise<void> {
    for (let first = 0; first < items.length; first += 10) await Promise.all(items.slice(first, first + 10).map(run));
  }

  const taskOf = (instance: string): WorkTaskReference =>
    ({ hostingProcessInstanceId: instance, taskId: { processInstanceId: instance, elementId: "Review", activation: 1 } });
  async function claim(instance: string): Promise<void> {
    const task = taskOf(instance);
    const own = <Event extends object>(event: Event) => ({ ...event, ...task });
    const { audit: { claimed: taken, idempotent, conflict }, ...input } = claimInput(`claim-${instance}`, "ada", 0, `claim-${instance}`);
    await new PostgresqlWorkRepository(noted).claimTask({ ...input, task, audit: { claimed: own(taken), idempotent: own(idempotent), conflict: own(conflict) } });
  }
  async function complete(instance: string): Promise<void> {
    const repository = new PostgresqlWorkRepository(noted);
    const binding: WorkCompletionBinding = { ...completionBinding(`complete-${instance}`), actorId: "ada", task: taskOf(instance) };
    await repository.reserveCompletion({ binding, audit: completionAudit(binding, "reserved") });
    await repository.beginCompletionSubmission(binding.actionId, binding);
    await repository.recordCompletionOutcome({ binding, audit: completionAudit(binding, "committed"), outcome: { kind: "committed" } });
  }
  async function retry(instance: string): Promise<void> {
    const repository = new PostgresqlIncidentActionRepository(noted);
    const { instance: hostingInstance, locator } = processPublication(instance);
    const { incident } = failedEffect(instance);
    const interaction = { kind: "retryIncident", incidentId: incident.id } as const;
    const actionId = `retry-${instance}`;
    const binding: BoundIncidentAction = { actionId, actorId: "otto", hostingInstance, locator, incident, interaction };
    await repository.reserve(binding, incidentAudit(binding, "reserved"));
    await repository.beginSubmission(actionId, binding);
    await repository.recordOutcome(binding, { state: "committed", actionId, interaction }, incidentAudit(binding, "committed"));
  }

  const ms = (value: number) => `${value.toFixed(1)} ms`;
  async function timed(run: () => Promise<unknown>): Promise<string> {
    const times: number[] = [];
    for (let look = 0; look < looks; look += 1) {
      const from = performance.now();
      await run();
      times.push(performance.now() - from);
    }
    times.sort((left, right) => left - right);
    return `median ${ms(times[looks >> 1]!)}, longest ${ms(times.at(-1)!)}`;
  }
  /** The plan as PostgreSQL carried it out. What the statement changed is taken back. */
  async function plan({ text, values }: PostgresqlQuery): Promise<string> {
    let lines = "";
    await assert.rejects(runtime.transaction(async (session) => {
      const { rows } = await session.query({ text: `EXPLAIN (ANALYZE, BUFFERS) ${text}`, ...(values === undefined ? {} : { values }) });
      lines = rows.map((row) => String(row["QUERY PLAN"])).join("\n");
      throw new Error("taken back");
    }), /taken back/u);
    return lines;
  }
  const last = (part: string): PostgresqlQuery => {
    const query = asked.findLast(({ text }) => text.includes(part));
    assert.ok(query, part);
    return query;
  };

  test("the statement of a look, and those of a finished entry", { timeout: 900_000 }, async (context) => {
    await each(ids, async (instance) => { await start(instance); });
    // An event of an incident action refers to its action, and the action to its instance. A Work event refers to nothing.
    for (let from = 1; from < earlierEvents; from += 10_000) await runtime.query({
      text: `INSERT INTO bpmn_platform.operate_incident_actions (action_id, actor_id, hosting_process_instance_id, incident_process_instance_id,
          incident_element_id, incident_activation, incident_generation, action_kind, binding_json, state, result_json)
        SELECT convert_to('a' || number, 'UTF8'), 'otto', instance, instance, 'Pay', 1, 1, 'retryIncident', '{}', 'committed', '{}'
        FROM generate_series(${from}, ${from + 9_999}) AS number, convert_to('i-' || lpad((number % ${open})::text, 6, '0'), 'UTF8') AS instance`,
    });
    for (const outbox of outboxes) {
      for (let from = 1; from < earlierEvents; from += 10_000) await runtime.query({
        text: `INSERT INTO bpmn_platform.${outbox}_audit_outbox (ordinal, event_id, action_id, action_outcome, event_json, delivered)
          SELECT number, convert_to('e' || number, 'UTF8'), convert_to('a' || number, 'UTF8'), 'committed', '{}', true FROM generate_series(${from}, ${from + 9_999}) AS number`,
      });
      await runtime.query({ text: `UPDATE bpmn_platform.${outbox}_audit_source_head SET head = ${earlierEvents}` });
    }
    for (const list of lists()) {
      for (let keys = await list.list(); keys.length > 0; keys = await list.list()) await each(keys, async (key) => {
        const answer = await list.prepare(key);
        if ("apply" in answer && answer.apply !== undefined) await runtime.transaction(answer.apply);
      });
    }
    await each(ids.slice(0, claimed), claim);
    const { rows: tables } = await runtime.query({ text: "SELECT tablename FROM pg_tables WHERE schemaname = 'bpmn_platform'" });
    for (const { tablename } of tables) await runtime.query({ text: `VACUUM (ANALYZE) bpmn_platform.${String(tablename)}` });

    for (const [index, name, finish, removal] of [
      [1, "tasks", complete, "DELETE FROM bpmn_platform.work_snapshot_tasks"],
      [0, "incidents", retry, "DELETE FROM bpmn_platform.operate_incident_snapshot_incidents"],
    ] as const) {
      const [unshared, shared] = [lists()[index], lists({ sharedForMs: 1_800_000 })[index]];
      // The list of incidents tells the first 1,000 of them.
      const look = async (left: number) => { assert.equal((await shared.read()).told.length, name === "tasks" ? left : 1_000); };
      await look(open);
      context.diagnostic(`${name}: a whole reading of ${open}: ${await timed(async () => await unshared.read())}`);
      let done = 0;
      for (const finished of [0, 20, 500]) {
        await each(ids.slice(done, finished), finish);
        done = finished;
        await look(open - finished);
        const changes = last("AS changed ON true");
        context.diagnostic(`${name}: ${finished} finished since: the statement ${await timed(async () => await runtime.query(changes))}; the whole look ${await timed(async () => await shared.read())}`);
        context.diagnostic(await plan(changes));
      }
      await each(ids.slice(-ended), unshared.end);
      await look(open - 500 - ended);
      const changes = last("AS changed ON true");
      context.diagnostic(`${name}: and ${ended} ended: the statement ${await timed(async () => await runtime.query(changes))}; the whole look ${await timed(async () => await shared.read())}`);
      context.diagnostic(await plan(changes));

      const before = asked.length;
      await finish(id(501));
      const statements = asked.slice(before).filter(({ text }) => /snapshot|_processes|process_instances/u.test(text));
      context.diagnostic(`${name}: one more finished asks ${asked.length - before} statements, of which about the list or the registration: ${statements.length}`);
      const deletion = last(removal);
      context.diagnostic(`${name}: the removal\n${await plan({ ...deletion, values: deletion.values!.map((value) =>
        Buffer.isBuffer(value) ? Buffer.from(value.toString("utf8").replaceAll(id(501), id(502))) : value) })}`);
    }
  });
}
