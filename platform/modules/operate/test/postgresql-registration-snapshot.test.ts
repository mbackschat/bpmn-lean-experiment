/** A registration is what the caller handed over at the call, whatever becomes of its object while a connection is awaited. */
import assert from "node:assert/strict";
import { test } from "node:test";

import { PostgresqlProcessInstanceRepository } from "@bpmn-lean/platform-operate";
import type { PostgresqlQuery } from "@bpmn-lean/platform-postgresql-runtime";

import { registration } from "./execution-publication-fixture.ts";

test("a start is recorded as it was handed over, also where its object changes before the transaction begins", async () => {
  const written: unknown[] = [];
  const session = {
    query: async ({ text, values }: PostgresqlQuery) => {
      if (text.includes("FOR UPDATE")) return { rows: [{ population_head: 0 }], rowCount: 1 };
      written.push(...(values ?? []).flat().map((value) => value instanceof Uint8Array ? Buffer.from(value).toString() : value));
      if (text.includes("FOR SHARE")) return { rows: [], rowCount: 0 };
      throw new Error("seen enough");
    },
  };
  const connected = Promise.withResolvers<void>();
  const repository = new PostgresqlProcessInstanceRepository({
    transaction: async (run: (value: typeof session) => Promise<unknown>) => { await connected.promise; return await run(session); },
  } as never);
  const publication = { instance: { ...registration.instance, processInstanceId: "handed-over" }, locator: "handed-over-locator", businessKey: "" };
  const refused = repository.recordConfirmed(publication);
  Object.assign(publication, { businessKey: "K-88" });
  connected.resolve();
  await assert.rejects(refused, TypeError, "the empty key of the call, not the later one");

  const start = { instance: { ...registration.instance, processInstanceId: "handed-over" }, locator: "handed-over-locator" };
  const recorded = repository.recordConfirmed(start);
  Object.assign(start.instance, { processInstanceId: "changed" });
  Object.assign(start, { locator: "changed-locator" });
  await assert.rejects(recorded, /seen enough/u);
  assert.ok(written.includes("handed-over") && written.includes("handed-over-locator"));
  assert.ok(!written.some((value) => typeof value === "string" && value.includes("changed")));
});
