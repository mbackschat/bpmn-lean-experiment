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

test("a damaged record leaves only its own instance out of the released ones that run again, and the unknown ones stay", async () => {
  const { definition } = registration.instance;
  const unknown = JSON.stringify({
    ordinal: 1, process_instance_id: Buffer.from("gone").toString("hex"), process_id: Buffer.from(definition.processId).toString("hex"), definition_version: definition.version,
    source_sha256: definition.source.sha256, public_identity_json: JSON.stringify(instance("gone")), process_locator: Buffer.from("locator").toString("hex"), observation: "active",
    head_revision: 0, unknown_since_epoch_ms: 5, last_read_at_epoch_ms: null,
  });
  const row = { known: "0", unknown: "1", too_early: "1", instances: [unknown], running_again: "5", first_running_again: rows };
  const repository = new PostgresqlInstanceReleaseRepository({ query: async ({ text }: { text: string }) => ({ rows: text.includes("running_again") ? [row] : [] }) } as never);
  const { runningAgain, instances } = await repository.read(null);
  assert.deepEqual([told(runningAgain), instances.length], [passedOver, 1]);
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
