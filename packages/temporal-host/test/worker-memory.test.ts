/**
 * How many Workflows an engine's Worker keeps in memory, as it says itself at its start and as the operators' guide does
 * (`docs/ARCHITECTURE.md`, The memory of an engine Worker). The figure is the SDK's own choice, by the heap that Node gives it, so a
 * new version of either may change it without a word. The Workers here are the SDK's own up to the core, which needs a server.
 */
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { readFile } from "node:fs/promises";
import { totalmem } from "node:os";
import { test, type TestContext } from "node:test";
import v8 from "node:v8";

import { DefaultLogger, Runtime, type LogEntry, type NativeConnection, type WorkerOptions } from "@temporalio/worker";
import { toNativeWorkerOptions } from "@temporalio/worker/lib/worker-options";

const { EngineWorker } = await import(new URL("../dist/engine-worker.js", import.meta.url).href) as typeof import("../src/engine-worker.ts");

const mebibyte = 1_048_576;
const logged: LogEntry[] = [];
Runtime.install({ logger: new DefaultLogger("INFO", (entry) => { logged.push(entry); }) });

type Prepared = Readonly<{ options: Parameters<typeof toNativeWorkerOptions>[0] }>;

/** What a Worker of `options` says as it is created, and the figure that the core is given. */
async function created(options: Partial<WorkerOptions> = {}): Promise<Readonly<{ said: readonly LogEntry[]; kept: number }>> {
  logged.length = 0;
  let kept: number | undefined;
  const core = { create: async (_runtime: unknown, prepare: () => Promise<Prepared>) => {
    const prepared = await prepare();
    kept = toNativeWorkerOptions(prepared.options).maxCachedWorkflows;
    return [{}, prepared];
  } };
  // The class has it from the SDK's, so one of its own stands before that.
  Object.defineProperty(EngineWorker, "nativeWorkerCtor", { value: core, configurable: true });
  try {
    await EngineWorker.create({ connection: { plugins: [], referenceHolders: new Set() } as unknown as NativeConnection, taskQueue: "the-queue", identity: "the-worker", ...options });
  } finally {
    Reflect.deleteProperty(EngineWorker, "nativeWorkerCtor");
  }
  assert.ok(kept !== undefined, "the SDK asked the core for a Worker");
  return { said: [...logged], kept };
}

/** The heap in MiB that Node allows, as the SDK is told for as long as `work` runs. */
async function withHeap<T>(context: TestContext, heapMiB: number, work: () => Promise<T>): Promise<T> {
  const own = v8.getHeapStatistics();
  const told = context.mock.method(v8, "getHeapStatistics", () => ({ ...own, heap_size_limit: heapMiB * mebibyte }));
  try {
    return await work();
  } finally {
    told.mock.restore();
  }
}

const guide = (await readFile(new URL("../../../docs/ARCHITECTURE.md", import.meta.url), "utf8")).split("### The memory of an engine Worker")[1]!.split("\n### ")[0]!;
const figure = (text: string): number => Number(text.replace(",", ""));
/** The guide's table: the memory, the heap that Node then allows in MiB, and the Workflows that a Worker keeps with it. */
const rows = [...guide.matchAll(/^\| (?<memory>[^|]+) \| (?<heap>[\d,]+) MiB \| (?<kept>[\d,]+) \|$/gmu)]
  .map(({ groups }) => ({ memory: groups!["memory"]!, heapMiB: figure(groups!["heap"]!), kept: figure(groups!["kept"]!) }));

test("an engine's Worker says in one line how many Workflows it keeps, by the figure that the core is given", async () => {
  for (const [options, expected] of [[{}, null], [{ maxCachedWorkflows: 50 }, 50], [{ maxCachedWorkflows: 1 }, 2]] as const) {
    const { said, kept } = await created(options);
    if (expected !== null) assert.equal(kept, expected, "the SDK takes no single one");
    const lines = said.filter(({ message }) => message.includes("in memory"));
    assert.deepEqual(lines.map(({ level, message }) => [level, message]), [["INFO",
      `This engine Worker keeps up to ${String(kept)} Workflows in memory (Node.js may use ${String(Math.round(v8.getHeapStatistics().heap_size_limit / mebibyte))} MiB of heap)`]]);
    assert.equal(lines[0]!.meta, undefined, "nothing beside the sentence, which the logger would spread over further lines: no Task Queue, no identity");
  }
});

test("the operators' guide names for each heap the number of Workflows that the installed SDK keeps, and quotes the Worker's line", async (context) => {
  assert.equal(rows.length, 4);
  for (const { memory, heapMiB, kept } of rows) {
    const made = await withHeap(context, heapMiB, () => created());
    assert.equal(made.kept, kept, `${memory}: the SDK's rule changed (worker-options.ts, addDefaultWorkerOptions), and with it the guide's table and the migration guide`);
    if (memory === "4 to under 15 GiB") assert.ok(guide.includes(`\`${made.said.find(({ message }) => message.includes("in memory"))?.message ?? "no line"}\``), "the line as it is written");
  }
});

test("the installed Node allows the heap that the operators' guide names for a computer of this size", (context) => {
  const constrained = process.constrainedMemory();
  const gibibytes = (constrained > 0 ? Math.min(totalmem(), constrained) : totalmem()) / 1_024 ** 3;
  const memory = gibibytes >= 15 ? "15 GiB and more" : gibibytes >= 4 ? "4 to under 15 GiB" : null;
  if (memory === null) { context.skip(`the table has no row for ${String(gibibytes)} GiB`); return; }
  // Without what this process was told of its own heap.
  const { NODE_OPTIONS: _ignored, ...env } = process.env;
  const { stdout } = spawnSync(process.execPath, ["-p", "require('node:v8').getHeapStatistics().heap_size_limit"], { env, encoding: "utf8", timeout: 10_000 });
  assert.equal(Math.round(Number(stdout) / mebibyte), rows.find((row) => row.memory === memory)?.heapMiB, `${memory}: V8's rule changed (heap.cc, MaxOldGenerationSizeFromPhysicalMemory), and with it the guide's table`);
});
