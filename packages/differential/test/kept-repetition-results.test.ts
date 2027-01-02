/**
 * How a model keeps the result of every repetition, where neither engine fills a loop's output collection (CIB-LIM-0001):
 * the way that the migration guide and the notice about such a list name, on its scenario `parallel-kept-results`.
 */
import assert from "node:assert/strict";
import { readFile, readdir } from "node:fs/promises";
import { fileURLToPath } from "node:url";
import { test } from "node:test";

import { runScenario } from "../../kernel/test/lean-paired.ts";
import { scenarioKernelInput } from "./scenario-discovery.ts";

const path = fileURLToPath(new URL("../../../scenarios/open-rows/multi-instance-sub-process/parallel-kept-results.scenario.json", import.meta.url));

type Value = { value: string };
type Schedule = { profile: string; bpmn: Parameters<typeof scenarioKernelInput>[1]; stimuli: { action?: { values: { value: Value }[] } }[] };

/** The outcome of each completion of a review, and the text of the results after the last, with the values `texts` in place of the schedule's. */
async function kept(texts?: readonly string[], under?: string) {
  const schedule = JSON.parse(await readFile(path, "utf8")) as Schedule;
  const profile = under ?? schedule.profile;
  const reviews = schedule.stimuli.flatMap(({ action }) => action?.values ?? []);
  texts?.forEach((value, index) => { reviews[index]!.value.value = value; });
  const input = await scenarioKernelInput(path, schedule.bpmn, profile);
  assert.ok(input.kind !== "refused", JSON.stringify(input));
  const { trace } = runScenario(input.program, { ...schedule, profile }) as unknown as
    Readonly<{ trace: ReadonlyArray<Readonly<{ kind: string; outcome?: string; variables?: ReadonlyArray<Readonly<{ name: string; value: Value }>> }>> }>;
  return {
    outcomes: trace.filter(({ kind }) => kind === "command").map(({ outcome }) => outcome).slice(1, 4),
    verdicts: trace.findLast(({ kind }) => kind === "state")?.variables?.find(({ name }) => name === "verdicts")?.value.value,
  };
}

test("a repeated Sub-Process whose task adds its result to a text keeps every result, in the order of the completions", async () => {
  const profiles = new URL("../../../profiles/", import.meta.url);
  const unfilled: string[] = [];
  for (const { name } of (await readdir(profiles, { withFileTypes: true })).filter((entry) => entry.isDirectory())) {
    const { bpmn } = JSON.parse(await readFile(new URL(`${name}/profile.json`, profiles), "utf8")) as { bpmn: { relationships: string[] } };
    if (bpmn.relationships.includes("CIB-LIM-0001")) unfilled.push(name);
  }
  assert.ok(unfilled.length > 1, "every profile that fills no output collection");
  for (const profile of unfilled) {
    assert.deepEqual(await kept(undefined, profile), { outcomes: ["committed", "committed", "committed"], verdicts: "good;bad;good;" }, profile);
  }
});

test("the results together take what one text takes, and the completion that goes past it is not taken", async () => {
  const { outcomes, verdicts } = await kept(["x".repeat(4_000), "y".repeat(4_189), "z"]);
  assert.deepEqual([outcomes, verdicts?.length], [["committed", "committed", "unsupported"], 8_191]);
});
