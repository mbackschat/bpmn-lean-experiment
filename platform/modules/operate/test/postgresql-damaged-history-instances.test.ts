/** The lists of the shared store that name instances beside their count, over rows as PostgreSQL would give them, of which some are damaged. */
import assert from "node:assert/strict";
import { test } from "node:test";

import { FailureDiagnosis } from "@bpmn-lean/platform-contracts";
import { PostgresqlInstanceReleaseRepository, readPostgresqlHistoryLosses } from "@bpmn-lean/platform-operate";
import type { HistoryInstancesReading } from "@bpmn-lean/platform-operate";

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
  const unknown = JSON.stringify({ process_instance_id: Buffer.from("gone").toString("hex"), public_identity_json: JSON.stringify(instance("gone")), unknown_since_epoch_ms: 5, last_read_at_epoch_ms: null });
  const row = { known: "0", unknown: "1", too_early: "1", instances: [unknown], running_again: "5", first_running_again: rows };
  const repository = new PostgresqlInstanceReleaseRepository({ query: async ({ text }: { text: string }) => ({ rows: text.includes("running_again") ? [row] : [] }) } as never);
  const { runningAgain, instances } = await repository.read(null);
  assert.deepEqual([told(runningAgain), instances.length], [passedOver, 1]);
});
