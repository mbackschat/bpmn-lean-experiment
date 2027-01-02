/** The task list over a database of the test, filled as a recovery Worker fills it. */
import assert from "node:assert/strict";

import type { PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import { PostgresqlOpenTasks } from "@bpmn-lean/platform-work";
import type { OpenWorkAnswer, PostgresqlOpenTasksOptions } from "@bpmn-lean/platform-work";

import { beginReading, emptyReadings } from "../../../../foundation/recovery-runtime/test/support/stored-reading.ts";

/** Empties the tables of the Work module. */
export const emptyWork = `
  ${emptyReadings};
  TRUNCATE bpmn_platform.work_snapshot_control, bpmn_platform.work_audit_outbox, bpmn_platform.work_completions, bpmn_platform.work_actions,
    bpmn_platform.work_claims, bpmn_platform.work_processes;
  UPDATE bpmn_platform.work_audit_source_head SET head = 0 WHERE singleton = true;
  INSERT INTO bpmn_platform.work_snapshot_control (singleton, population_head) VALUES (true, 0)
`;

export const noForms: PostgresqlOpenTasksOptions["catalogs"] = { readHumanTaskCatalog: async () => null, readCalledDefinition: async () => null };

/** For tasks of which no instance has a business key. */
export const noKeys: Pick<PostgresqlOpenTasksOptions, "callersWithin" | "readBusinessKeys"> = { readBusinessKeys: async () => ({ keys: [], damaged: 0 }), callersWithin: () => [] };

/** Asks an engine that gives `answer` about a registered instance, and returns what stores that. */
export async function beginTaskReading(
  runtime: PostgresqlRuntime, processInstanceId: string, answer: OpenWorkAnswer, { catalogs = noForms, maxTasks = 10, ...keys }: Partial<PostgresqlOpenTasksOptions> = {},
): Promise<() => Promise<void>> {
  const open = new PostgresqlOpenTasks({ ...noKeys, catalogs, maxTasks, ...keys });
  return await beginReading(runtime, processInstanceId, async () => {
    const registration = await open.registered(runtime, processInstanceId);
    if (registration === null || "damage" in registration) return assert.fail(`${processInstanceId} is not registered`);
    return [await open.prepare(registration, answer, false)];
  });
}

/** Reads an instance that has `openUserTasks`. */
export async function storeOpenTasks(
  runtime: PostgresqlRuntime, processInstanceId: string, openUserTasks: readonly unknown[], options?: Partial<PostgresqlOpenTasksOptions>,
): Promise<void> {
  await (await beginTaskReading(runtime, processInstanceId, { status: "open", openUserTasks, unsupportedTasks: [] }, options))();
}
