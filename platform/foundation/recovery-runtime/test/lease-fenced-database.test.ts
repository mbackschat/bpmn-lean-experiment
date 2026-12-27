import assert from "node:assert/strict";
import { test } from "node:test";

import {
  LeaseMutationResult,
  RecoveryLeaseLostError,
  leaseFencedDatabase,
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
