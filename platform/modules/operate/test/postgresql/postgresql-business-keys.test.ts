/** The business keys of instances: kept with a registration and with the steps that tell of a called instance, and read by the list of tasks. */
import assert from "node:assert/strict";
import { after, before, beforeEach, test } from "node:test";

import { PostgresqlProcessInstanceRepository } from "@bpmn-lean/platform-operate";
import type { OperateProcessRegistration } from "@bpmn-lean/platform-operate";
import type { PostgresqlQuery, PostgresqlRow, PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";

import { explainFor, waysToPlan } from "../../../../foundation/postgresql-runtime/test/support/general-plan.ts";
import { seedInPortions } from "../../../../foundation/postgresql-runtime/test/support/seed-in-portions.ts";
import { firstPage, pageOf, registration } from "../execution-publication-fixture.ts";
import { nestedOccurrenceFirstPage } from "../flow-node-occurrence-fixture.ts";
import { createOperateTestRuntime, migrateOperateDatabase, resetOperateDatabase } from "./postgresql-operate-test-support.ts";
import { observeExecution, observeOccurrence } from "./postgresql-projection-fixture.ts";

const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;

if (baseUrl === undefined) {
  test("the business keys require the explicit real-database witness", { skip: "BPMN_TEST_POSTGRES_URL is not set" });
} else {
  const runtime = createOperateTestRuntime(baseUrl, "operate-business-keys");
  const instances = new PostgresqlProcessInstanceRepository(runtime);
  before(async () => { await migrateOperateDatabase(baseUrl); });
  beforeEach(async () => { await resetOperateDatabase(runtime); });
  after(async () => {
    await resetOperateDatabase(runtime);
    await runtime.close();
  });

  const { definition } = registration.instance;
  const publication = (processInstanceId: string) => ({ instance: { processInstanceId, definition }, locator: `locator:${processInstanceId}` });
  const read = async (...asked: readonly (readonly [hosting: string, own: string])[]) =>
    await instances.readBusinessKeys(asked.map(([hostingProcessInstanceId, processInstanceId]) => ({ hostingProcessInstanceId, processInstanceId })));
  const started = (id: string, businessKey = "4711") => ({ hostingProcessInstanceId: id, processInstanceId: id, processId: definition.processId, businessKey });

  test("a started instance has its key at once, two may share one, and one found before its start was told gets it with that", async () => {
    await instances.recordConfirmed({ ...publication("first"), businessKey: "4711" });
    await instances.recordConfirmed({ ...publication("first"), businessKey: "4711" });
    await instances.recordConfirmed(publication("without"));
    await instances.takeUp(publication("found"), false, false);
    assert.deepEqual(await read(["first", "first"], ["without", "without"], ["found", "found"], ["unknown", "unknown"]), { keys: [started("first")], damaged: 0 });
    await runtime.transaction(async (session) => { await instances.recordConfirmed(session, { ...publication("found"), businessKey: "4711" }); });
    assert.deepEqual(await read(["found", "found"]), { keys: [started("found")], damaged: 0 });
    assert.deepEqual(await read(), { keys: [], damaged: 0 });
  });

  test("a search by the exact key finds the instances that have it or call one that has it, with the other filters and page by page", async () => {
    const longest = "\u{1F680}".repeat(256);
    await instances.recordConfirmed({ ...publication("first"), businessKey: "B-1" });
    await instances.recordConfirmed({ ...publication("longest"), businessKey: longest });
    await instances.recordConfirmed(publication("without"));
    const exact: OperateProcessRegistration = { ...publication("host"), ordinal: await instances.recordConfirmed({ ...publication("host"), businessKey: "4711" }), observation: "active" };
    await observeExecution(runtime, exact, pageOf(firstPage(), "host"));
    await observeOccurrence(runtime, exact, pageOf(nestedOccurrenceFirstPage(), "host"));
    const search = async (query: object) => (await instances.search({ limit: 10, ...query })).map(({ instance: { processInstanceId } }) => processInstanceId);
    assert.deepEqual(await search({ businessKey: "B-1" }), ["host", "first"]);
    assert.deepEqual(await search({ businessKey: "B-1", processInstanceId: "first" }), ["first"]);
    assert.deepEqual(await search({ businessKey: "B-1", beforeOrdinal: exact.ordinal }), ["first"]);
    assert.deepEqual(await search({ businessKey: longest }), ["longest"]);
    for (const businessKey of ["B-", "b-1", "B-1 ", "B-1\u0000"]) assert.deepEqual(await search({ businessKey }), []);
    assert.deepEqual(await instances.findCalledWithBusinessKey(["first", "host", "without"], "B-1"), [
      { hostingProcessInstanceId: "host", processInstanceId: "called-instance-1", processId: "Called", businessKey: "B-1" },
    ]);
  });

  /** A repository, and the statement that it sent last. */
  const observing = () => {
    let sent: PostgresqlQuery | undefined;
    const observed = new PostgresqlProcessInstanceRepository({
      query: async <Row extends PostgresqlRow>(query: PostgresqlQuery) => { sent = query; return await runtime.query<Row>(query); },
    } as PostgresqlRuntime);
    return { observed, asked: () => sent! };
  };

  /** What the identities begin with, about as long as those of the engine. */
  const [later, called] = [`later-${"0".repeat(60)}-`, `called-${"0".repeat(80)}-`];

  /** 50,000 started instances, the first with the key 4711 and each other one with a key of its own and a called instance that has one. */
  const seedKeys = async (): Promise<void> => {
    await instances.recordConfirmed({ ...publication("first"), businessKey: "4711" });
    await seedInPortions({ first: 2, last: 50_000, rowsEach: 3 }, async (from, to) => {
      const values = ["first", from, to];
      await runtime.query({
        text: `
          INSERT INTO bpmn_platform.operate_process_instances (
            process_instance_id, process_id, definition_version, source_sha256, public_identity_json, process_locator, observation, population_ordinal
          ) SELECT convert_to('${later}' || number, 'UTF8'), process_id, definition_version, source_sha256, public_identity_json, process_locator, observation, number
            FROM bpmn_platform.operate_process_instances CROSS JOIN generate_series($2::bigint, $3::bigint) AS number
            WHERE process_instance_id = convert_to($1, 'UTF8')
        `,
        values,
      });
      await runtime.query({
        text: `
          INSERT INTO bpmn_platform.operate_business_keys (hosting_process_instance_id, process_instance_id, process_id, business_key)
          SELECT convert_to('${later}' || number, 'UTF8'), convert_to('${later}' || number, 'UTF8'), process_id, convert_to('order-' || number, 'UTF8')
          FROM bpmn_platform.operate_business_keys CROSS JOIN generate_series($2::bigint, $3::bigint) AS number
          WHERE hosting_process_instance_id = convert_to($1, 'UTF8')
        `,
        values,
      });
      await runtime.query({
        text: `
          INSERT INTO bpmn_platform.operate_business_keys (hosting_process_instance_id, process_instance_id, process_id, business_key)
          SELECT convert_to('${later}' || number, 'UTF8'), convert_to('${called}' || number, 'UTF8'), process_id, convert_to('payment-' || number, 'UTF8')
          FROM bpmn_platform.operate_business_keys CROSS JOIN generate_series($2::bigint, $3::bigint) AS number
          WHERE hosting_process_instance_id = convert_to($1, 'UTF8')
        `,
        values,
      });
    });
    for (const table of ["process_instances", "business_keys"]) await runtime.query({ text: `ANALYZE bpmn_platform.operate_${table}` });
  };

  test("among 50,000 instances with a key each the whole search goes by the key's index and reads neither table through", async () => {
    await seedKeys();
    const { observed, asked } = observing();
    assert.deepEqual((await observed.search({ businessKey: "4711", limit: 50 })).map(({ instance }) => instance.processInstanceId), ["first"]);
    for (const way of waysToPlan(asked())) {
      const plan = JSON.stringify(await runtime.transaction(async (session) => await explainFor(way, session, "COSTS", asked())));
      assert.match(plan, /"Index Name":"operate_business_keys_digest_idx"/u, way);
      assert.doesNotMatch(plan, /"Node Type":"Seq Scan"[^{}]*"Relation Name":"operate_(?:business_keys|process_instances)"/u, `${way}: ${plan}`);
    }
  });

  test("the keys of 20,000 instances, as a search among 10,000 tasks asks for them, are read by the primary key and never by the whole table", async (context) => {
    await seedKeys();
    const { observed, asked } = observing();
    const instancesAsked = Array.from({ length: 10_000 }, (_, index) => String(index * 5 + 2)).flatMap((number) =>
      [later, called].map((own) => ({ hostingProcessInstanceId: `${later}${number}`, processInstanceId: `${own}${number}` })));
    const readMs: number[] = [];
    for (let turn = 0; turn < 5; turn += 1) {
      const from = performance.now();
      const { keys, damaged } = await observed.readBusinessKeys(instancesAsked);
      readMs.push(Math.round(performance.now() - from));
      assert.deepEqual([keys.length, damaged], [20_000, 0]);
    }
    for (const way of waysToPlan(asked())) {
      const { Plan: plan, "Execution Time": executionMs } = await runtime.transaction(async (session) => await explainFor(way, session, "ANALYZE", asked())) as Readonly<Record<string, unknown>>;
      const inAll = JSON.stringify(plan);
      context.diagnostic(JSON.stringify({ evidence: "business-keys-of-a-search", asked: 20_000, stored: 99_999, readMs, way, executionMs }));
      assert.match(inAll, /"Index Name":"operate_business_keys_pkey"/u, way);
      assert.doesNotMatch(inAll, /"Seq Scan"/u, way);
    }
  });

  test("a called instance has the key its call gave it, and a damaged row keeps nobody from the others", async () => {
    const exact: OperateProcessRegistration = { ...publication("host"), ordinal: await instances.recordConfirmed({ ...publication("host"), businessKey: "\u0000 \u{1F680}" }), observation: "active" };
    await observeExecution(runtime, exact, pageOf(firstPage(), "host"));
    await observeOccurrence(runtime, exact, pageOf(nestedOccurrenceFirstPage(), "host"));
    const called = { hostingProcessInstanceId: "host", processInstanceId: "called-instance-1", processId: "Called", businessKey: "B-1" };
    const both = async () => {
      const { keys, damaged } = await read(["host", "host"], ["host", "called-instance-1"]);
      return { keys: keys.toSorted((left, right) => left.processId === "Called" ? 1 : right.processId === "Called" ? -1 : 0), damaged };
    };
    assert.deepEqual(await both(), { keys: [started("host", "\u0000 \u{1F680}"), called], damaged: 0 });
    await runtime.query({ text: "UPDATE bpmn_platform.operate_business_keys SET business_key = '\\xff'::bytea WHERE process_id <> convert_to('Called', 'UTF8')" });
    assert.deepEqual(await both(), { keys: [called], damaged: 1 });
  });
}
