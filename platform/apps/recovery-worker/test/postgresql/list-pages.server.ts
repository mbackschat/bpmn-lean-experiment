/** One server of the trial as a process of its own: it reads pages for its people and writes the answers, or asks the statement alone to tell how long it takes. */
import { setTimeout as pause } from "node:timers/promises";

import { createPostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";

import { answer, joinStored, readPage, readStoredPage } from "./list-pages.sketch.ts";
import type { Person } from "./list-pages.sketch.ts";

/** What a server makes of a page: it decodes each task, or only those that it has not kept, or joins their stored texts (the second form). */
export type Form = "decoded" | "kept" | "stored";
export type ServerTask = Readonly<{
  connectionString: string; people: readonly Person[]; size: number; form: Form; seconds: number;
  /** `people`: each looks every 5 seconds. `all`: as many looks as it can, 8 at once. `clock`: 10 times a second the statement of each of the two forms, for 500 and for 100 tasks, and nothing with their rows. */
  how: "people" | "all" | "clock";
}>;
export type Look = Readonly<{ at: number; ms: number }>;
export type ServerReport = Readonly<{
  looks: readonly Look[]; storedLooks: readonly Look[]; nothing: readonly Look[]; hidden: number; unusable: number;
  cpuMs: number; tookMs: number; bytes: number; failures: readonly string[];
}>;

const task = JSON.parse(process.argv[2]!) as ServerTask;
// As the product's server has it.
const runtime = createPostgresqlRuntime({
  connectionString: task.connectionString, applicationName: `pages-${task.how}`, maxConnections: 16, connectionTimeoutMs: 5_000, idleTimeoutMs: 30_000, queryTimeoutMs: 5_000,
  statementTimeoutMs: 5_000, lockTimeoutMs: 2_000, idleInTransactionSessionTimeoutMs: 5_000,
});
const kept = task.form === "kept" ? new Map() : null;
const [looks, storedLooks, nothing, failures]: [Look[], Look[], Look[], string[]] = [[], [], [], []];
let [hidden, unusable, bytes] = [0, 0, 0];

async function look(person: Person): Promise<void> {
  const began = performance.now();
  try {
    if (task.form === "stored") {
      const joined = joinStored(person, await readStoredPage(runtime, person, task.size, null), task.size);
      hidden += joined.hidden;
      unusable += joined.ofOtherForm + joined.damaged;
      bytes += joined.json.length;
    } else {
      const answered = answer(person, await readPage(runtime, person, task.size, null), task.size, kept);
      hidden += answered.hidden;
      bytes += answered.json.length;
    }
    looks.push({ at: Date.now(), ms: performance.now() - began });
  } catch (error: unknown) {
    failures.push(String(error).slice(0, 300));
  }
}

async function timed(into: Look[], ask: () => Promise<unknown>): Promise<void> {
  const began = performance.now();
  try {
    await ask();
    into.push({ at: Date.now(), ms: performance.now() - began });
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
    const person = task.people[index % task.people.length]!;
    await timed(looks, async () => await readPage(runtime, person, 500, null));
    await timed(storedLooks, async () => await readStoredPage(runtime, person, 100, null));
    await timed(nothing, async () => await runtime.query({ text: "SELECT 1" }));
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
  process.send!({ looks, storedLooks, nothing, hidden, unusable, bytes, failures: failures.slice(0, 5), cpuMs: (cpu.user + cpu.system) / 1_000, tookMs: performance.now() - beganAt } satisfies ServerReport, undefined, undefined, () => { resolve(); });
});
process.exit(0);
