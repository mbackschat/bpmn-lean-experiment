import { test } from "node:test";

import type { PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";

import { dueReadingsContract, walkWithTheJudge } from "./support/due-readings-contract.ts";
import { sqlitePlatform } from "./support/sqlite-platform.ts";

const over = async (exercise: (runtime: PostgresqlRuntime, putBack: (sinceEpochMs: number) => Promise<void>) => Promise<void>): Promise<void> => {
  const runtime = await sqlitePlatform();
  try {
    await exercise(runtime, async (since) => {
      await runtime.query({ text: "DELETE FROM bpmn_platform.operate_engine_population" });
      await runtime.query({ text: "INSERT INTO bpmn_platform.operate_engine_population (older_since_epoch_ms) VALUES ($1)", values: [since] });
    });
  } finally {
    await runtime.close();
  }
};

for (const [name, exercise] of Object.entries(dueReadingsContract)) test(name, async () => { await over(exercise); });

test("whatever happens to the instances, those are due that a walk through all of them finds", async () => {
  await over(async (runtime, putBack) => { await walkWithTheJudge(runtime, putBack, 1, 300); });
});
