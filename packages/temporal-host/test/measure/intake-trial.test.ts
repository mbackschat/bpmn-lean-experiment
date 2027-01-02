/** What stopped or hid a trial before: a model that the reader refuses, and a part without a result that was called green. Needs no server. */
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { mkdtempSync, readFileSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import path from "node:path";
import { test } from "node:test";

import { modelsOfIntake, paid, standing, waiter } from "./throughput-model.ts";

for (const [name, model] of Object.entries(modelsOfIntake)) test(`the reader takes the model ${name}`, async () => { assert.ok(await model()); });
test("a model may be called as its own Event is", async () => { assert.ok(await waiter(paid, "Waits")); assert.ok(await standing()); });
for (const program of ["intake-hangs", "intake-stops", "intake-full", "intake-silent", "intake-crowd", "intake-entries"]) test(`${program} deploys no model of its own`, () => {
  const text = readFileSync(new URL(`${program}.ts`, import.meta.url), "utf8");
  const taken = /import \{([^}]*)\} from "\.\/throughput-model\.ts"/u.exec(text)?.[1]?.split(",").map((name) => name.trim()) ?? [];
  for (const maker of ["waiter", "ordinary", "standing", "person", "growing"]) assert.ok(!taken.includes(maker), maker);
  assert.ok(!text.includes("wireProgram"));
  for (const [, kind] of text.matchAll(/World\.open\("[^"]+", "([^"]+)"/gu)) assert.ok(["key", "plain"].includes(kind!), kind);
  // More names than one would have models with a suffix.
  assert.doesNotMatch(text, /\bnames:/u);
});

const script = new URL("../../../../.github/trial-part.mjs", import.meta.url).pathname;
function job(command: string, environment: Readonly<Record<string, string>>): { readonly status: number; readonly lines: readonly string[] } {
  const folder = mkdtempSync(path.join(tmpdir(), "trial-part-"));
  try {
    const run = (...args: readonly string[]) => spawnSync(process.execPath, [script, ...args], { encoding: "utf8", timeout: 20_000, env: { PATH: process.env["PATH"], RUNNER_TEMP: folder, ...environment } });
    const [part, end] = [run("part", "P", "10", "0", "0", command), run("end", "P")];
    return { status: Math.max(part.status ?? 99, end.status ?? 99), lines: [part.stdout.split("\n").find((line) => line.startsWith("READING P: ")) ?? "", end.stdout.trim()] };
  } finally { rmSync(folder, { recursive: true }); }
}
for (const [what, command] of [["nothing", "echo READING something"], ["a result that is not whole", "echo 'RESULT SMALL ROUND: NOT WHOLE, WHAT WAITS FOR IT DOES NOT RUN: []'"], ["one whole result and one that failed", "echo 'RESULT A: WHOLE'; echo 'RESULT B: FAILED no server'"]] as const) {
  test(`a part that writes ${what} has measured nothing, and the job's last line says so`, () => {
    const { status, lines } = job(command, { EXPECTS_RESULT: "1" });
    assert.equal(status, 0, "the job stays green");
    for (const line of lines) assert.match(line, /^READING P: NOT MEASURED/u);
  });
}
test("a part with a result is green, whatever the result says of the design, and one of tests needs none", () => {
  for (const environment of [{ EXPECTS_RESULT: "1" }, {}]) assert.match(job("EXPECTS_RESULT" in environment ? "echo 'RESULT A: {\"word\":\"REFUTED\"}'" : "true", environment).lines[0] ?? "", /^READING P: GREEN/u);
});
