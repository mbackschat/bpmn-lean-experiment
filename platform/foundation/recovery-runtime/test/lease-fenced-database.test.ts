import assert from "node:assert/strict";
import { test } from "node:test";

import {
  LeaseMutationResult,
  RecoveryLeaseLostError,
  leaseFencedDatabase,
  recoveryBackoffMs,
} from "../dist/index.js";

const session = { query: async () => ({ rows: [], rowCount: 0 }) };

test("a fenced transaction runs inside the lease and returns its result", async () => {
  const seen: unknown[] = [];
  const fenced = leaseFencedDatabase(session as never, {
    applyWhileOwned: async (apply) => {
      await apply(session as never);
      return LeaseMutationResult.Applied;
    },
  });
  assert.equal(await fenced.transaction(async (inner) => { seen.push(inner); return "written"; }), "written");
  assert.deepEqual(seen, [session]);
});

test("a lost lease writes nothing and says so", async () => {
  let ran = false;
  const fenced = leaseFencedDatabase(session as never, { applyWhileOwned: async () => LeaseMutationResult.LeaseLost });
  await assert.rejects(fenced.transaction(async () => { ran = true; }), RecoveryLeaseLostError);
  assert.equal(ran, false);
});

test("a failure inside a fenced transaction reaches its caller", async () => {
  const fenced = leaseFencedDatabase(session as never, {
    applyWhileOwned: async (apply) => {
      await apply(session as never);
      return LeaseMutationResult.Applied;
    },
  });
  await assert.rejects(fenced.transaction(async () => { throw new Error("no"); }), /^Error: no$/u);
});

test("the back-off doubles with every attempt up to its ceiling and never falls below the retry delay", () => {
  assert.deepEqual([1, 2, 3, 4].map((attempt) => recoveryBackoffMs(1_000, attempt)), [1_000, 2_000, 4_000, 8_000]);
  assert.equal(recoveryBackoffMs(1_000, 11), 900_000);
  assert.equal(recoveryBackoffMs(1_000, Number.MAX_SAFE_INTEGER), 900_000);
  assert.equal(recoveryBackoffMs(3_600_000, 1), 3_600_000);
  assert.equal(recoveryBackoffMs(3_600_000, 9), 3_600_000);
  assert.equal(recoveryBackoffMs(0, 5), 0);
});
