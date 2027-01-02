/** A registration as PostgreSQL would give it, damaged in every way a decoder knows: it is told as damaged, and a mistake in the program is not. */
import assert from "node:assert/strict";
import { test } from "node:test";

import { PostgresqlOpenTasks } from "@bpmn-lean/platform-work";

import { noForms, noKeys } from "./support/stored-open-tasks.ts";
import { publication } from "./support/work-repository-contract.ts";

const instance = { ...publication.instance, processInstanceId: "one" };
const identity = JSON.stringify(instance);
const sound = { process_instance_id: Buffer.from("one"), public_instance_json: identity, work_locator: Buffer.from("locator"), observation: "active" };

test("a registration with any damage is told as damaged, and one that is sound is given", async () => {
  const tasks = new PostgresqlOpenTasks({ maxTasks: 1, catalogs: noForms, ...noKeys });
  const registered = async (row: object) => await tasks.registered({ query: async () => ({ rows: [row] }) } as never, "one");
  assert.deepEqual(await registered(sound), { instance, locator: "locator", observation: "active" });
  const [unreadable, contradicting] = ["WorkRepositoryStoredValueError", "WorkRepositoryIntegrityError"];
  for (const [name, over, error] of [
    ["a key that is no text", { process_instance_id: Buffer.from([0xff]) }, unreadable],
    ["a locator that is no text", { work_locator: Buffer.from([0xff]) }, unreadable],
    ["an empty locator", { work_locator: Buffer.alloc(0) }, unreadable],
    ["no locator", { work_locator: null }, unreadable],
    ["an identity that is cut", { public_instance_json: identity.slice(0, 20) }, unreadable],
    ["an identity without its members", { public_instance_json: "{}" }, unreadable],
    ["an identity in another writing", { public_instance_json: ` ${identity}` }, unreadable],
    ["an empty identity", { public_instance_json: "" }, unreadable],
    ["no identity", { public_instance_json: null }, unreadable],
    ["the identity of another instance", { public_instance_json: JSON.stringify({ ...instance, processInstanceId: "other" }) }, contradicting],
    ["an unknown observation", { observation: "lost" }, unreadable],
  ] as const) {
    const damaged = await registered({ ...sound, ...over });
    assert.ok(damaged !== null && "damage" in damaged, name);
    assert.equal((damaged.damage as Error).name, error, name);
  }
  for (const column of ["public_instance_json", "work_locator"]) {
    const mistake = new RangeError("a mistake in a decoder");
    await assert.rejects(registered(Object.defineProperty({ ...sound }, column, { get: () => { throw mistake; } })), mistake, column);
  }
});

test("a mistake while an identity is decoded is not told as damage", async (t) => {
  const mistake = new RangeError("a mistake in a decoder");
  t.mock.method(JSON, "stringify", () => { throw mistake; });
  const session = { query: async () => ({ rows: [sound] }) } as never;
  await assert.rejects(new PostgresqlOpenTasks({ maxTasks: 1, catalogs: noForms, ...noKeys }).registered(session, "one"), mistake);
});
