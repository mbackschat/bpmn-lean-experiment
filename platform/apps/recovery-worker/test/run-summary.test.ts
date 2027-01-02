import assert from "node:assert/strict";
import test from "node:test";

import { RecoveryWorkerFamily, recoveryWorkerFamilies } from "../dist/family-loops.js";
import { createRecoveryRunSummary } from "../dist/run-summary.js";

const nothing = { claimed: 0, completed: 0, retried: 0, permanentlyFailed: 0, leaseLost: 0, errors: 0 };
const minute = 60_000;

function summary() {
  const lines: string[] = [];
  const clock = { ms: 1_000 };
  return { lines, clock, report: createRecoveryRunSummary({ writeLine: (line) => lines.push(line), now: () => clock.ms }) };
}

test("a day of rounds with work writes one line in five minutes, however many rounds there are", () => {
  const { lines, clock, report } = summary();
  for (let round = 0; round < 24 * 60 * 60; round += 1) {
    clock.ms += 1_000;
    for (const family of recoveryWorkerFamilies) void report({ family, run: { ...nothing, claimed: 100, completed: 100 } });
  }
  assert.equal(lines.length, 24 * 12);
  const bytes = lines.reduce((sum, line) => sum + Buffer.byteLength(line), 0);
  assert.ok(bytes < 1_000_000, `${String(bytes)} bytes in a day in which every family worked in every second`);
});

test("the line adds up what each family did since the last one, and names no other family and no zero", () => {
  const { lines, clock, report } = summary();
  void report({ family: RecoveryWorkerFamily.InstancesReading, run: { ...nothing, claimed: 3, completed: 2, retried: 1 } });
  void report({ family: RecoveryWorkerFamily.InstancesReading, run: { ...nothing, claimed: 2, permanentlyFailed: 1, leaseLost: 1 } });
  void report({ family: RecoveryWorkerFamily.DefinitionsSchedule, run: { ...nothing, claimed: 1, errors: 1 } });
  assert.deepEqual(lines, [], "the first line comes after the first five minutes");
  clock.ms += 5 * minute;
  void report({ family: RecoveryWorkerFamily.WorkAudit, run: nothing });
  assert.deepEqual(lines, [`${JSON.stringify({
    event: "recoverySummary", seconds: 300, families: {
      "instances.reading": { claimed: 5, completed: 2, retried: 1, permanentlyFailed: 1, leaseLost: 1 },
      "definitions.schedule": { claimed: 1 },
    },
  })}\n`]);

  clock.ms += 5 * minute;
  void report({ family: RecoveryWorkerFamily.WorkAudit, run: { ...nothing, claimed: 1, completed: 1 } });
  assert.deepEqual(JSON.parse(lines[1]!), { event: "recoverySummary", seconds: 300, families: { "work.audit": { claimed: 1, completed: 1 } } });
});

test("a family that fails for days writes nothing here while it takes nothing up, and one line in five minutes while it does", () => {
  for (const [claimed, expected] of [[0, 0], [1, 2 * 24 * 12]] as const) {
    const { lines, clock, report } = summary();
    for (let round = 0; round < 2 * 24 * 60 * 12; round += 1) {
      clock.ms += 5_000;
      void report({ family: RecoveryWorkerFamily.DefinitionsSchedule, run: { ...nothing, claimed, retried: claimed } });
    }
    assert.equal(lines.length, expected);
  }
});

test("a time without work has no line, and the next line tells how long it covers", () => {
  const { lines, clock, report } = summary();
  for (let round = 0; round < 60; round += 1) {
    clock.ms += minute;
    void report({ family: RecoveryWorkerFamily.InstancesReading, run: nothing });
  }
  assert.deepEqual(lines, []);
  void report({ family: RecoveryWorkerFamily.InstancesReading, run: { ...nothing, claimed: 1, completed: 1 } });
  assert.deepEqual(lines.map((line) => JSON.parse(line).seconds), [3_600]);
});
