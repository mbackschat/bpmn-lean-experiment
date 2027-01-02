/**
 * The reading of the product over an engine stand-in that tells the tasks that the trial wants. It also runs in a checkout of the release before the
 * pages, so what only the new one has is taken from its modules by name.
 */
import { setTimeout as pause } from "node:timers/promises";

import { instanceCallersWithin } from "@bpmn-lean/platform-engine-gateway";
import * as operate from "@bpmn-lean/platform-operate";
import type { PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import { PostgresqlOpenTasks } from "@bpmn-lean/platform-work";

import { openLists, readingFamily } from "../support/open-lists.ts";

const { InstanceReading } = await import(new URL("../../dist/instance-reading.js", import.meta.url).href) as typeof import("../../src/instance-reading.ts");

/** A task of an instance: `activation` is its number among all that the instance ever had. */
export type ToldTask = Readonly<{ activation: number; group: string }>;

/** The groups of the trial: a third of all tasks is for the first one and the rest for 20 others. An instance is named by the template that it was copied from. */
export const templates = 30;
export const groupOf = (id: string): string => {
  const [template] = id.split("-");
  if (template === "r0") return "group-rare";
  if (template === "crowd") return "group-crowd";
  const number = Number(template!.slice(1));
  // Those of the reading beside the release before have no template, and there all tasks are for the first group.
  if (Number.isNaN(number)) return "group-0";
  return number < templates / 3 ? "group-0" : `group-${String(number - templates / 3 + 1)}`;
};

/** As the recovery Worker of the product has them unless somebody sets them (`config.ts`). */
const mostOfInstance = 1_000;

export function readingOver(runtime: PostgresqlRuntime, tasksOf: (id: string) => readonly ToldTask[], answersIn: () => number = () => 0) {
  const lists = openLists(runtime, () => performance.now());
  const read = async (asked: Parameters<typeof lists.read>[0]) => {
    const answer = await lists.read(asked);
    const delayMs = answersIn();
    if (delayMs > 0) await pause(delayMs);
    const { work } = answer as unknown as { work: { status: string } };
    if (work.status !== "open") return answer;
    const openUserTasks = tasksOf(asked.processInstanceId).map(({ activation, group }) => ({
      id: { processInstanceId: asked.processInstanceId, elementId: "Review", activation }, name: "Review", state: "active", metadata: { assignment: { candidates: [{ kind: "group", id: group }] } },
    }));
    return { ...answer, work: { ...work, openUserTasks } } as unknown as typeof answer;
  };
  const { readPostgresqlBusinessKeys } = operate;
  const reading = new InstanceReading({
    database: runtime, family: readingFamily, longestWaitMs: 300_000, engine: { read }, candidateLimit: 1_000, reportFailure: (error) => { lists.reported.push(error); },
    incidents: new operate.PostgresqlOpenIncidents({ maxIncidentsPerProcess: mostOfInstance }), candidates: lists.candidates, history: lists.history,
    tasks: new PostgresqlOpenTasks({
      maxTasks: mostOfInstance, catalogs: { readHumanTaskCatalog: async () => null, readCalledDefinition: async () => null },
      // A release before the pages takes no notice of these two.
      readBusinessKeys: readPostgresqlBusinessKeys, callersWithin: instanceCallersWithin,
    }),
    monotonicMs: () => performance.now(),
  });
  /** One reading from its question to the end of the transaction that stores it. */
  const readOnce = async (id: string): Promise<void> => {
    const outcome = await reading.handle({ itemKey: Buffer.from(id), leftBehind: false, attempt: 1 }, {
      deadlineEpochMs: Date.now() + 30_000,
      applyWhileOwned: async () => { throw new Error("nothing of the trial is stored in parts"); },
    });
    if (!("apply" in outcome) || outcome.apply === undefined) throw new Error(`the reading of ${id} stored nothing: ${JSON.stringify(outcome)}`);
    await runtime.transaction(async (session) => { await outcome.apply!(session); });
  };
  return { lists, reading, readOnce };
}
