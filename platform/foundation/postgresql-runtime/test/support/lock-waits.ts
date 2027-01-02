import assert from "node:assert/strict";
import { setTimeout as wait } from "node:timers/promises";

import type { PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";

/** Resolves once a session of this database waits for a lock, which shows that it waits and is not only slow. */
export async function untilOneWaits(runtime: PostgresqlRuntime): Promise<void> {
  for (const until = Date.now() + 1_500; Date.now() < until; await wait(10)) {
    const { rows } = await runtime.query({
      text: "SELECT 1 FROM pg_stat_activity WHERE datname = current_database() AND backend_type = 'client backend' AND wait_event_type = 'Lock'",
    });
    if (rows.length > 0) return;
  }
  assert.fail("no session waits for a lock");
}
