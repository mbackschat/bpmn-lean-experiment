/** The incident list over a database of the test, filled as a recovery Worker fills it. */
import assert from "node:assert/strict";

import { PostgresqlOpenIncidents } from "@bpmn-lean/platform-operate";
import type { PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";

import { beginReading } from "../../../../foundation/recovery-runtime/test/support/stored-reading.ts";

/** Asks an engine that gives `answer` about a registered instance, and returns what stores that. */
export async function beginIncidentReading(runtime: PostgresqlRuntime, processInstanceId: string, answer: unknown, maxIncidentsPerProcess = 10): Promise<() => Promise<void>> {
  const open = new PostgresqlOpenIncidents({ maxIncidentsPerProcess });
  return await beginReading(runtime, processInstanceId, async () => {
    const registration = await open.registered(runtime, processInstanceId);
    if (registration === null || "damage" in registration) return assert.fail(`${processInstanceId} is not registered`);
    return [open.prepare(registration, answer)];
  });
}

/** Reads an instance that has what `observed` says and nothing else. */
export async function storeIncidents(runtime: PostgresqlRuntime, processInstanceId: string, observed: object, maxIncidentsPerProcess?: number): Promise<void> {
  const nothing = { status: "observed", incidents: [], heldSteps: [], untakenSteps: { known: true, untaken: [] }, unsupportedIncidents: [] };
  await (await beginIncidentReading(runtime, processInstanceId, { ...nothing, ...observed }, maxIncidentsPerProcess))();
}
