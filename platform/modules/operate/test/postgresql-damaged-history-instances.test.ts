/** The lists of the shared store that name instances beside their count, over rows as PostgreSQL would give them, of which some are damaged. */
import assert from "node:assert/strict";
import { test } from "node:test";

import { FailureDiagnosis } from "@bpmn-lean/platform-contracts";
import { PostgresqlInstanceReleaseRepository, readPostgresqlHistoryLosses } from "@bpmn-lean/platform-operate";
import type { HistoryInstancesReading } from "@bpmn-lean/platform-operate";

import { mistake, withMistakeAt } from "../../../contracts/test/support/mistaken-decoder.ts";
import { registration } from "./execution-publication-fixture.ts";

const instance = (processInstanceId: string) => ({ ...registration.instance, processInstanceId });
const listed = (key: string, identity: unknown) => JSON.stringify({ process_instance_id: Buffer.from(key).toString("hex"), public_identity_json: identity });
const rows = [
  listed("sound", JSON.stringify(instance("sound"))), listed("cut", '{"processInst'), listed("other", JSON.stringify(instance("sound"))), listed("without a record", null),
  listed("last", JSON.stringify(instance("last"))),
];
const told = ({ count, first, damaged }: HistoryInstancesReading) =>
  [count, first.map(({ processInstanceId }) => processInstanceId), damaged?.map(({ diagnosis, processInstanceId }) => [diagnosis, processInstanceId])];
const passedOver = [5, ["sound", "last"], ["cut", "other", "without a record"].map((id) => [FailureDiagnosis.InstanceRecordDamaged, id])];

test("a damaged record leaves only its own instance out of the incomplete histories, and the count stays", async () => {
  const row = { with_gap: "5", first_with_gap: rows, refused: "5", first_refused: rows, at_risk: "0", oldest_read_at: null };
  const { withGap, recovery } = await readPostgresqlHistoryLosses({ query: async () => ({ rows: [row] }) } as never, 1);
  assert.deepEqual([told(withGap), told(recovery!.givenUp)], [passedOver, passedOver]);
});

const unknownRow = (id: string, over: object = {}) => {
  const { definition } = registration.instance;
  return JSON.stringify({
    ordinal: 1, process_instance_id: Buffer.from(id).toString("hex"), process_id: Buffer.from(definition.processId).toString("hex"), definition_version: definition.version,
    source_sha256: definition.source.sha256, public_identity_json: JSON.stringify(instance(id)), process_locator: Buffer.from("locator").toString("hex"), observation: "active",
    head_revision: 0, unknown_since_epoch_ms: 5, last_read_at_epoch_ms: null, ...over,
  });
};

test("a damaged record leaves only its own instance out of the released ones that run again, and the unknown ones stay", async () => {
  const row = { known: "0", unknown: "1", too_early: "1", instances: [unknownRow("gone")], running_again: "5", first_running_again: rows };
  const repository = new PostgresqlInstanceReleaseRepository({ query: async ({ text }: { text: string }) => ({ rows: text.includes("running_again") ? [row] : [] }) } as never);
  const { runningAgain, instances } = await repository.read(null);
  assert.deepEqual([told(runningAgain), instances.length], [passedOver, 1]);
});

test("unknown instances whose records cannot be read take no place of the 200 that are offered", async () => {
  const ids = (kind: string, count: number) => Array.from({ length: count }, (_, index) => `${kind} ${String(index)}`);
  const read = async (stored: readonly string[]) => {
    const asked: number[] = [];
    const { unknown, instances, unreadable } = await new PostgresqlInstanceReleaseRepository({ query: async ({ text, values }: { text: string; values: readonly number[] }) => {
      if (!text.includes("running_again")) return { rows: [] };
      asked.push(values[1]!);
      const row = { known: "0", unknown: String(stored.length), too_early: "0", instances: stored.slice(0, values[1]), running_again: "0", first_running_again: [] };
      return { rows: [row] };
    } } as never).read(null);
    return { unknown, offered: instances.map(({ instance: { processInstanceId } }) => processInstanceId), leftOut: unreadable.map(({ processInstanceId }) => processInstanceId), asked };
  };
  const rowsOf = (damaged: number, sound: number) => [...ids("damaged", damaged).map((id) => unknownRow(id, { public_identity_json: "{" })), ...ids("sound", sound).map((id) => unknownRow(id))];
  assert.deepEqual(await read(rowsOf(0, 201)), { unknown: 201, offered: ids("sound", 200), leftOut: [], asked: [200] }, "a list without a damaged record is read once");
  assert.deepEqual(await read(rowsOf(1, 1)), { unknown: 2, offered: ["sound 0"], leftOut: ["damaged 0"], asked: [200] });
  assert.deepEqual(await read(rowsOf(1, 201)), { unknown: 202, offered: ids("sound", 200), leftOut: ["damaged 0"], asked: [200, 400] });
  assert.deepEqual(await read(rowsOf(450, 2)), { unknown: 452, offered: ids("sound", 2), leftOut: ids("damaged", 450), asked: [200, 400, 800] });
});

test("a past release whose actor or time cannot be read leaves only itself out, and so does one at which the program makes a mistake", async () => {
  const id = (last: number) => `0d9f6b54-6f0e-4a5b-9a53-${String(last).padStart(12, "0")}`;
  const release = (last: number, over: object = {}) =>
    ({ release_id: id(last), actor_id: Buffer.from("olga"), recorded_at_epoch_ms: "1000", temporal_put_back: false, instances: "2", ...over });
  const read = async (last: readonly object[]) => await new PostgresqlInstanceReleaseRepository({ query: async ({ text }: { text: string }) => ({
    rows: text.includes("running_again") ? [{ known: "0", unknown: "0", too_early: "0", instances: [], running_again: "0", first_running_again: [] }] : last,
  }) } as never).read(null);
  const { releases, unreadableReleases } = await read([
    release(1), release(2, { actor_id: Buffer.from([0xff]) }), release(3, { recorded_at_epoch_ms: "9007199254740991" }), release(4, { instances: "201" }), release(5),
  ]);
  assert.deepEqual(releases.map(({ releaseId }) => releaseId), [id(1), id(5)]);
  assert.deepEqual(unreadableReleases.map(({ diagnosis, entry }) => [diagnosis, entry]),
    [2, 3, 4].map((last) => [FailureDiagnosis.InstanceReleaseDamaged, { kind: "instanceRelease", releaseId: id(last) }]));
  const beside = await read([release(5), Object.defineProperty(release(1), "instances", { enumerable: true, get: () => { throw mistake; } })]);
  assert.deepEqual([beside.releases.length, beside.unreadableReleases.map(({ diagnosis, entry, cause }) => [diagnosis, entry, cause])],
    [1, [[FailureDiagnosis.RecordNotUnderstood, { kind: "instanceRelease", releaseId: id(1) }, mistake]]]);
});

test("a mistake at one instance leaves it alone out of the incomplete histories and is not told as damage", async () => {
  const row = { with_gap: "2", first_with_gap: [rows[0], rows[4]], refused: "0", first_refused: [], at_risk: "0", oldest_read_at: null };
  const { withGap } = await withMistakeAt("sound", async () => await readPostgresqlHistoryLosses({ query: async () => ({ rows: [row] }) } as never, 1));
  assert.deepEqual(told(withGap), [2, ["last"], [[FailureDiagnosis.RecordNotUnderstood, "sound"]]]);
});
