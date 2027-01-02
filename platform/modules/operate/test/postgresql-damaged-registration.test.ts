/** A registration as PostgreSQL would give it, damaged in every way a decoder knows: it is told as damaged, and a mistake in the program is not. */
import assert from "node:assert/strict";
import { test } from "node:test";

import { FailureDiagnosis } from "@bpmn-lean/platform-contracts";
import { PostgresqlInstanceReleaseRepository, PostgresqlOpenIncidents } from "@bpmn-lean/platform-operate";

import { mistake, withMistakeAt } from "../../../contracts/test/support/mistaken-decoder.ts";
import { registration } from "./execution-publication-fixture.ts";
import { knownEngine } from "./support/engine-population-repository-contract.ts";
import { hour, write } from "./support/instance-release-repository-contract.ts";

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
  await assert.rejects(registered(Object.defineProperty({ ...sound }, "process_locator", { get: () => { throw mistake; } })), mistake);
});

test("an unknown instance with any damage a release would meet is counted and told, and the others are offered", async () => {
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
  const rows = [listed({}), listed(first)];
  const beside = await withMistakeAt("one", async () => await read(rows));
  assert.deepEqual([beside.instances.map((one) => one.instance.processInstanceId), beside.unreadable.map(({ diagnosis, processInstanceId, cause }) => [diagnosis, processInstanceId, cause])],
    [["first"], [[FailureDiagnosis.RecordNotUnderstood, "one", mistake]]]);
});

test("a release needs the stored step counts only of an instance that the sums hold", async () => {
  const known = { ...knownEngine, sameSinceEpochMs: 0 };
  const now = 10 * hour;
  const mistake = new RangeError("a mistake in a decoder");
  const release = async (counted: boolean, counts: object) => {
    const written: string[] = [];
    const query = async ({ text, values = [] }: Readonly<{ text: string; values?: readonly unknown[] }>) => {
      if (text.includes("FOR SHARE")) return { rows: [{ revision: 1, first_run_id: known.firstRunId, recorded_at_epoch_ms: 1, same_since_epoch_ms: 0, seen_run_started_at_epoch_ms: 1, seen_history_length: 1, seen_at_epoch_ms: 1, older_since_epoch_ms: null }] };
      if (text.includes("AS now_epoch_ms")) return { rows: [{ now_epoch_ms: String(now) }] };
      if (text.includes("AS has_stored_end")) {
        return { rows: [{ ...sound, head_revision: "0", execution_status: null, has_stored_end: false, unknown_since_epoch_ms: "0", last_read_at_epoch_ms: null, counted, counted_json: counted ? "{}" : null }] };
      }
      if (/^\s*SELECT contribution_json/u.test(text)) return { rows: [counts] };
      if (text.includes("operate_step_population_totals")) written.push(`sums ${JSON.stringify(values.slice(3))}`);
      if (text.includes("INTO bpmn_platform.operate_step_contributions")) written.push(`counts ${String(values[1])}`);
      return { rows: [], rowCount: 1 };
    };
    const repository = new PostgresqlInstanceReleaseRepository({ query, transaction: async (run: (session: unknown) => unknown) => await run({ query }) } as never);
    return { answer: await repository.release(write(["one"], { firstRunId: known.firstRunId })), written };
  };
  const { answer, written } = await release(false, { contribution_json: "{}" });
  assert.deepEqual(answer.kind === "released" && answer.damagedCounts?.map(({ diagnosis, processInstanceId }) => [diagnosis, processInstanceId]), [[FailureDiagnosis.StepCountsDamaged, "one"]]);
  assert.deepEqual(written, ['counts {"headRevision":0,"final":true,"stopped":null,"steps":null,"gap":true,"released":true}', "sums [1,0,0,0,0,1,1]"]);
  assert.deepEqual(await release(true, { contribution_json: "{}" }),
    { answer: { kind: "refused", refused: { reason: "unknownInstancesChanged", changed: [{ processInstanceId: "one", why: "unreadable" }] } }, written: [] }, "nobody could take it out of the sums");
  for (const text of ["null", "[]", "{", "{}", '{"headRevision":-1,"final":false,"stopped":null,"steps":[]}', '{"headRevision":1,"final":false,"stopped":null,"steps":[["a",1]]}']) {
    assert.equal((await release(false, { contribution_json: text })).answer.kind, "released", text);
  }
  const whole = await release(false, { contribution_json: '{"headRevision":1,"final":false,"stopped":null,"steps":[["a",1,0,0]]}' });
  assert.deepEqual([whole.answer, whole.written.length], [{ kind: "released", recordedAtEpochMs: now }, 2], "counts that can be read are nothing to tell");
  await assert.rejects(release(false, { get contribution_json() { throw mistake; } }), mistake);
});
