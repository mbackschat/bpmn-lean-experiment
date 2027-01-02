/**
 * Guard 16 over the TypeScript kernel's unit cases (#108): every kernel unit test reaches the kernel through
 * `packages/kernel/test/lean-paired.ts`, which records each case it runs as a `kernelRun --batch` case with the TypeScript
 * answer. The kernel's unit tests are those of `packages/kernel/test` and the unit tests of this package that reach the
 * helper, through their own imports or their support modules'; guard 16 lets no other unit test reach the kernel but
 * under a `guard-exception(16)` mark. This test runs them with recording on, replays every recorded case through the Lean
 * kernel and requires Lean's answer to equal the TypeScript one, so kernel behavior that only a unit test reaches is still
 * held to Lean. A disagreement is listed with the unit test that recorded it and the first differing path, never
 * adjusted away.
 */
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { createReadStream } from "node:fs";
import { mkdir, mkdtemp, readdir, readFile, rm, writeFile } from "node:fs/promises";
import { tmpdir } from "node:os";
import path from "node:path";
import { createInterface } from "node:readline";
import { test } from "node:test";

import { firstValueDisagreement } from "@bpmn-lean/differential";

import { reachesPairedHelper } from "../../../scripts/kernel-guards-pairing.ts";
import { pipelineTestTimeoutMs } from "../../../scripts/pipeline-budget.ts";
import { runCommand } from "../../../scripts/run-command.ts";
import { runLeanKernelBatch } from "./kernel-targets.ts";
import { projectRoot } from "./pipeline-target-support.ts";

type Recorded = Readonly<{ file: string; test: string; case: Readonly<{ entry: string }>; expected: unknown }>;

/** Cases per Lean process: bounds one process's output while keeping process start-up off the per-case cost. */
const batchSize = 500;

const unitTests = path.join(projectRoot, "packages/kernel/test");
const differentialTests = path.join(projectRoot, "packages/differential/test");

/**
 * The unit test files that run kernel cases: every one of `packages/kernel/test`, and this package's that reach the helper
 * by their relative imports, transitively, as guard 16 reads a support module's reach as its test's.
 */
async function unitTestFiles(): Promise<ReadonlyArray<string>> {
  // Guard 15 times the capacity witnesses apart (`kernelTestGroups`); Lean answers them as it answers the rest.
  const kernel = (await readdir(unitTests)).filter((file) => file.endsWith(".test.ts") || file.endsWith(".capacity-test.ts")).sort()
    .map((file) => path.join(unitTests, file));
  const differential: string[] = [];
  for (const file of (await readdir(differentialTests)).filter((name) => name.endsWith(".test.ts")).sort()) {
    const full = path.join(differentialTests, file);
    if (reachesPairedHelper(projectRoot, path.relative(projectRoot, full).split(path.sep).join("/"), await readFile(full, "utf8"))) differential.push(full);
  }
  assert.ok(kernel.length > 0 && differential.length > 0, "no kernel unit test or no differential unit test imports the helper");
  return [...kernel, ...differential];
}

/**
 * Every case the unit tests record, once each, in recording order, in batches of `batchSize`. The recorded cases and
 * Lean's answers together exceed the heap the memory brake leaves one process (2026-12-22), so a batch is read, answered
 * and compared before the next, and a case is known again by its digest.
 */
async function* recordedBatches(directory: string): AsyncGenerator<ReadonlyArray<Recorded>> {
  const files = await unitTestFiles();
  await mkdir(directory, { recursive: true });
  // The runner marks its own children with NODE_TEST_CONTEXT; a nested `node --test` that inherits it reports to this
  // runner instead of running its files.
  const { NODE_TEST_CONTEXT: _context, ...environment } = process.env;
  await runCommand(process.execPath, ["--test", "--test-concurrency=1", ...files], {
    cwd: projectRoot,
    env: { ...environment, KERNEL_LEAN_PAIRS: directory },
    timeoutMs: pipelineTestTimeoutMs(),
  });
  const seen = new Set<string>();
  let batch: Recorded[] = [];
  for (const file of (await readdir(directory)).filter((name) => name.endsWith(".jsonl")).sort()) {
    for await (const line of createInterface({ input: createReadStream(path.join(directory, file), "utf8"), crlfDelay: Infinity })) {
      if (line === "") continue;
      const entry = JSON.parse(line) as Recorded;
      const key = createHash("sha256").update(JSON.stringify(entry.case)).digest("base64");
      if (seen.has(key)) continue;
      seen.add(key);
      batch.push(entry);
      if (batch.length === batchSize) {
        yield batch;
        batch = [];
      }
    }
  }
  if (batch.length > 0) yield batch;
}

/**
 * A refusal or harness error by its stable code, the first `codec.`, `population-`, `fixture-` or `batch-` token: the
 * detail after a code is each codec's own wording (Lean names `Kernel.` types, TypeScript prefixes the input it read),
 * so only the code is the contract, as in `kernel-behavior-oracle.integration-test.ts`. A message with no code is kept
 * whole behind `uncoded: `, so two different uncoded errors never compare equal.
 */
function stableCode(message: unknown): unknown {
  if (typeof message !== "string") return message;
  return /(?:codec\.[A-Za-z]+|(?:population|fixture|batch)-[a-z-]+)/u.exec(message)?.[0] ?? `uncoded: ${message}`;
}

/** A batch answer with its harness error, or its codec refusal, reduced to the stable code. */
function comparable(answer: unknown): unknown {
  if (typeof answer !== "object" || answer === null) return answer;
  const { error, answer: value } = answer as Readonly<{ error?: unknown; answer?: unknown }>;
  if (error !== undefined) return { error: stableCode(error) };
  if (typeof value === "object" && value !== null && "refusal" in value) {
    return { answer: { ...value, refusal: stableCode((value as Readonly<{ refusal: unknown }>).refusal) } };
  }
  return answer;
}

/** Each recorded case whose Lean answer differs from its TypeScript one, with the unit test and the first differing path. */
export function pairingDisagreements(cases: ReadonlyArray<Recorded>, lean: ReadonlyArray<unknown>): ReadonlyArray<string> {
  assert.equal(lean.length, cases.length, "Lean answered a different number of cases");
  return cases.flatMap((entry, index) => {
    const difference = firstValueDisagreement(comparable(entry.expected), comparable(lean[index]), "case");
    return difference === null ? [] : [
      `${entry.file} › ${entry.test} (${entry.case.entry}): ${difference.path}: TypeScript ${JSON.stringify(difference.expected)}, ` +
        `Lean ${JSON.stringify(difference.actual)}`,
    ];
  });
}

test("the Lean kernel answers every case the TypeScript kernel's unit tests run as TypeScript does", {
  timeout: pipelineTestTimeoutMs() * 2,
}, async (t) => {
  const directory = await mkdtemp(path.join(tmpdir(), "bpmn-kernel-unit-pairs-"));
  try {
    const casesPath = path.join(directory, "batch.json");
    const entries = new Map<string, number>();
    const disagreements: string[] = [];
    for await (const batch of recordedBatches(path.join(directory, "recorded"))) {
      await writeFile(casesPath, JSON.stringify(batch.map((entry) => entry.case)), "utf8");
      disagreements.push(...pairingDisagreements(batch, await runLeanKernelBatch(casesPath, batch.length)));
      for (const entry of batch) entries.set(entry.case.entry, (entries.get(entry.case.entry) ?? 0) + 1);
    }
    t.diagnostic(`recorded cases ${String([...entries.values()].reduce((sum, count) => sum + count, 0))}: ${[...entries].map(([entry, count]) => `${entry} ${String(count)}`).join(", ")}`);
    assert.ok((entries.get("hostView") ?? 0) > 0 && (entries.get("decode") ?? 0) > 0, "the unit suite recorded no run or no decode");
    assert.deepEqual(disagreements, []);
  } finally {
    await rm(directory, { recursive: true, force: true });
  }
});

// Guard 23: a seeded wrong answer must be listed, or a comparison that passes everything passes.
test("the pairing comparison lists a case whose Lean answer differs", () => {
  const recorded = (expected: unknown): Recorded =>
    ({ file: "seeded.test.ts", test: "seeded", case: { entry: "evaluate" }, expected });
  assert.deepEqual(pairingDisagreements([recorded({ answer: { value: 1 } }), recorded({ answer: { value: 2 } })],
    [{ answer: { value: 1 } }, { answer: { value: 3 } }]),
  ["seeded.test.ts › seeded (evaluate): case.answer.value: TypeScript 2, Lean 3"]);
});

// Two uncoded harness errors are equal only when their messages are, or any harness failure would pass for any other.
test("the pairing comparison lists two different uncoded harness errors", () => {
  const recorded = (expected: unknown): Recorded =>
    ({ file: "seeded.test.ts", test: "seeded", case: { entry: "hostView" }, expected });
  assert.deepEqual(pairingDisagreements([recorded({ error: "stack overflow" }), recorded({ error: "codec.malformed: Program" })],
    [{ error: "out of memory" }, { error: "codec.malformed: Kernel.Program" }]),
  ["seeded.test.ts › seeded (hostView): case.error: TypeScript \"uncoded: stack overflow\", Lean \"uncoded: out of memory\""]);
});
