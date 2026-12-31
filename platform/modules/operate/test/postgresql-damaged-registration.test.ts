/** A registration as PostgreSQL would give it, damaged in every way a decoder knows: it is told as damaged, and a mistake in the program is not. */
import assert from "node:assert/strict";
import { test } from "node:test";

import { FailureDiagnosis } from "@bpmn-lean/platform-contracts";
import { PostgresqlInstanceReleaseRepository, PostgresqlOpenIncidents } from "@bpmn-lean/platform-operate";

import { registration } from "./execution-publication-fixture.ts";

const instance = { ...registration.instance, processInstanceId: "one" };
const identity = JSON.stringify(instance);
const sound = {
  ordinal: "1", process_instance_id: Buffer.from("one"), process_id: Buffer.from(instance.definition.processId), definition_version: String(instance.definition.version),
  source_sha256: instance.definition.source.sha256, public_identity_json: identity, process_locator: Buffer.from("locator"), observation: "active",
};
const damages: Readonly<Record<string, object>> = {
  "a locator that is no text": { process_locator: Buffer.from([0xff]) },
  "an empty locator": { process_locator: Buffer.alloc(0) },
  "no locator": { process_locator: null },
  "an identity that is cut": { public_identity_json: identity.slice(0, 20) },
  "an identity without its members": { public_identity_json: "{}" },
  "an identity in another writing": { public_identity_json: ` ${identity}` },
  "no identity": { public_identity_json: null },
  "the identity of another instance": { public_identity_json: JSON.stringify({ ...instance, processInstanceId: "other" }) },
  "another process": { process_id: Buffer.from("Other") },
  "another version": { definition_version: "7" },
  "another file": { source_sha256: "0".repeat(64) },
  "no place": { ordinal: "0" },
  "an unknown observation": { observation: "lost" },
};

test("a registration with any damage is told as damaged, and one that is sound is given", async () => {
  const incidents = new PostgresqlOpenIncidents({ maxIncidentsPerProcess: 1 });
  const registered = async (row: object) => await incidents.registered({ query: async () => ({ rows: [row] }) } as never, "one");
  assert.deepEqual(await registered(sound), { ordinal: 1, instance, locator: "locator", observation: "active" });
  for (const [name, over] of Object.entries(damages)) {
    const damaged = await registered({ ...sound, ...over });
    assert.ok(damaged !== null && "damage" in damaged && (damaged.damage as Error).name === "ProcessInstanceStoredValueError", name);
  }
  const mistake = new RangeError("a mistake in a decoder");
  await assert.rejects(registered(Object.defineProperty({ ...sound }, "process_locator", { get: () => { throw mistake; } })), mistake);
});

test("an unknown instance with any damage a release would meet is counted and told, and the others are offered", async (t) => {
  const listed = (row: object) => JSON.stringify(Object.fromEntries(Object.entries({ ...sound, head_revision: 0, unknown_since_epoch_ms: 5, last_read_at_epoch_ms: null, ...row })
    .map(([column, value]) => [column, Buffer.isBuffer(value) ? value.toString("hex") : value])));
  const first = { process_instance_id: Buffer.from("first"), public_identity_json: JSON.stringify({ ...instance, processInstanceId: "first" }) };
  const read = async (instances: readonly string[]) => await new PostgresqlInstanceReleaseRepository({ query: async ({ text }: { text: string }) => ({
    rows: text.includes("running_again") ? [{ known: "0", unknown: "2", too_early: "0", instances, running_again: "0", first_running_again: [] }] : [],
  }) } as never).read(null);
  const also = { "no head": { head_revision: -1 }, "a time that is no date": { unknown_since_epoch_ms: Number.MAX_SAFE_INTEGER } };
  for (const [name, over] of Object.entries({ ...damages, ...also })) {
    const { instances, unreadable } = await read([listed(over), listed(first)]);
    assert.deepEqual([instances.map((one) => one.instance.processInstanceId), unreadable.map(({ diagnosis, processInstanceId }) => [diagnosis, processInstanceId])],
      [["first"], [[FailureDiagnosis.InstanceIdentityUnreadable, "one"]]], name);
  }
  const key = await read([listed({ process_instance_id: Buffer.from([0xff]) }), listed(first)]);
  assert.deepEqual([key.instances.length, key.unreadable.map(({ processInstanceId }) => processInstanceId)], [1, ["bytes ff"]]);
  const rows = [listed(first)];
  const mistake = new RangeError("a mistake in a decoder");
  t.mock.method(JSON, "stringify", () => { throw mistake; });
  await assert.rejects(read(rows), mistake);
});
