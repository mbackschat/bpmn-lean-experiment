/** The business keys of instances: kept with a registration and with the steps that tell of a called instance, and read by the list of tasks. */
import assert from "node:assert/strict";
import { after, before, beforeEach, test } from "node:test";

import { PostgresqlProcessInstanceRepository } from "@bpmn-lean/platform-operate";
import type { OperateProcessRegistration } from "@bpmn-lean/platform-operate";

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
