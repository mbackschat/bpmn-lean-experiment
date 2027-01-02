/** One server of the trial as a process of its own: it reads pages for its people and writes the answers, or asks the statement alone to tell how long it takes. */
import { setTimeout as pause } from "node:timers/promises";

import { createPostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";

import { answer, readPage } from "./list-pages.sketch.ts";
import type { Person } from "./list-pages.sketch.ts";

export type ServerTask = Readonly<{
  connectionString: string; people: readonly Person[]; size: number; isKept: boolean; seconds: number;
  /** `people`: each looks every 5 seconds. `all`: as many looks as it can, 8 at once. `clock`: 10 statements a second and nothing with their rows. */
  how: "people" | "all" | "clock";
}>;
export type Look = Readonly<{ at: number; ms: number }>;
export type ServerReport = Readonly<{ looks: readonly Look[]; nothing: readonly Look[]; hidden: number; cpuMs: number; tookMs: number; bytes: number; failures: readonly string[] }>;

const task = JSON.parse(process.argv[2]!) as ServerTask;
// As the product's server has it.
const runtime = createPostgresqlRuntime({
  connectionString: task.connectionString, applicationName: `pages-${task.how}`, maxConnections: 16, connectionTimeoutMs: 5_000, idleTimeoutMs: 30_000, queryTimeoutMs: 5_000,
  statementTimeoutMs: 5_000, lockTimeoutMs: 2_000, idleInTransactionSessionTimeoutMs: 5_000,
});
const kept = task.isKept ? new Map() : null;
const [looks, nothing, failures]: [Look[], Look[], string[]] = [[], [], []];
let [hidden, bytes] = [0, 0];

async function look(person: Person): Promise<void> {
  const began = performance.now();
  try {
    const rows = await readPage(runtime, person, task.size, null);
    if (task.how !== "clock") {
      const answered = answer(person, rows, task.size, kept);
      hidden += answered.hidden;
      bytes += answered.json.length;
    }
    looks.push({ at: Date.now(), ms: performance.now() - began });
  } catch (error: unknown) {
    failures.push(String(error).slice(0, 300));
  }
}

await runtime.query({ text: "SELECT 1" });
const [beganAt, cpuBefore] = [performance.now(), process.cpuUsage()];
const endsAt = Date.now() + task.seconds * 1_000;
// A statement that always fails would otherwise fill the log of the run: one try wrote 1.2 GB (2 January 2027).
const isOver = (): boolean => Date.now() >= endsAt || failures.length >= 50;
if (task.how === "clock") {
  for (let index = 0; !isOver(); index += 1) {
    await look(task.people[index % task.people.length]!);
    const began = performance.now();
    await runtime.query({ text: "SELECT 1" });
    nothing.push({ at: Date.now(), ms: performance.now() - began });
    await pause(100);
  }
} else if (task.how === "people") {
  await Promise.all(task.people.map(async (person, index) => {
    await pause(5_000 * index / task.people.length);
    while (!isOver()) {
      await look(person);
      await pause(5_000);
    }
  }));
} else {
  let next = 0;
  await Promise.all(Array.from({ length: 8 }, async () => { while (!isOver()) await look(task.people[(next += 1) % task.people.length]!); }));
}
const cpu = process.cpuUsage(cpuBefore);
await runtime.close();
await new Promise<void>((resolve) => {
  process.send!({ looks, nothing, hidden, bytes, failures: failures.slice(0, 5), cpuMs: (cpu.user + cpu.system) / 1_000, tookMs: performance.now() - beganAt } satisfies ServerReport, undefined, undefined, () => { resolve(); });
});
process.exit(0);
