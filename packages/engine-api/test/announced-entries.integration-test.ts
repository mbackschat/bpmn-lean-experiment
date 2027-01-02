/**
 * What a definition announces that a completion of a User Task needs (`definitionUserTasks`) against what the kernel does, over every
 * User Task that a discovered scenario opens and over the models of `announced-entries-models.ts`: with a completion that brings nothing,
 * one that brings every entry and one that lacks a single entry, with what it makes of the values that stand in for them, and in the
 * models with the entries that are gone afterwards. The platform tells a person by the announcement alone which entries are missing and
 * what is replaced by what, so one that says too little lets a completion fail or an entry vanish without a word, one that says too much
 * asks for an entry nobody needs or that the engine refuses.
 *
 * A completion with every entry is refused only by the task itself (`FailureTag.Rejected`), and every such refusal is a difference. A step
 * behind the task may fail with these entries, which are no real values; that rolls the completion back and says nothing of the task.
 *
 * Left out: population scenarios, whose instances run beside others; the types of the entries.
 */
import assert from "node:assert/strict";
import { test } from "node:test";
import { isDeepStrictEqual } from "node:util";

import { decodeProgram, firingStimulusFromJson, hooks, hostView, step, type State } from "@bpmn-lean/kernel";
import { admit } from "@bpmn-lean/kernel/admission";

import { pipelineTestTimeoutMs } from "../../../scripts/pipeline-budget.ts";
import { DiscoveredKind, discoverScenarios, scenarioKernelInput } from "../../differential/test/scenario-discovery.ts";
import { comparedModel, comparison, definitionUserTasks, writtenUserTasks } from "./announced-entries-comparison.ts";
import { announcedModels, type TrialKind } from "./announced-entries-models.ts";

test("a definition announces exactly the User Tasks that a scenario opens, the entries without which the engine refuses to complete each, and what stands in for them", {
  timeout: pipelineTestTimeoutMs(),
}, async (t) => {
  const { differences, trials, failingBehind, compared } = comparison();
  const opened = new Set<string>();
  const announced = new Set<string>();
  const notTried = { refused: 0, notAdmitted: 0 };
  for (const scenario of await discoverScenarios()) {
    if (scenario.kind !== DiscoveredKind.Scenario) continue;
    const { document, relativePath } = scenario;
    const input = await scenarioKernelInput(relativePath, document.bpmn, document.profile);
    if (input.kind === "refused") {
      notTried.refused += 1;
      continue;
    }
    const decoded = decodeProgram(input.program);
    if (!decoded.ok || admit(decoded.value) !== null) {
      notTried.notAdmitted += 1;
      continue;
    }
    const program = decoded.value;
    const tasks = new Map(definitionUserTasks(program).map((task) => [task.elementId, task]));
    const place = (elementId: string): string => `${document.bpmn.relativePath} ${elementId}`;
    for (const elementId of tasks.keys()) announced.add(place(elementId));
    const written = writtenUserTasks(program);
    if (!isDeepStrictEqual([...tasks.keys()].sort(), written)) differences.push(`${relativePath} announces the User Tasks ${JSON.stringify([...tasks.keys()].sort())}, and its model writes ${JSON.stringify(written)}`);
    let state: State | null = null;
    for (const item of document.stimuli) {
      const stimulus = firingStimulusFromJson(item);
      if (!stimulus.ok) break;
      const [command, firing] = stimulus.value;
      const outcome = step(hooks, program, state, firing);
      if (!outcome.ok) continue;
      state = outcome.value;
      for (const { id, view } of hostView(program, state).openWaits) {
        if (view.userTask === null) continue;
        const where = `${relativePath} after ${command}: ${id.element}`;
        const task = tasks.get(id.element);
        if (task === undefined) {
          differences.push(`${where} is announced by no definition`);
          continue;
        }
        opened.add(place(id.element));
        compared(program, state, id, { task, file: program }, where);
      }
    }
  }
  assert.deepEqual(differences, []);
  t.diagnostic(`trials ${JSON.stringify(trials)}, not tried ${JSON.stringify({ ...notTried, failingBehind: failingBehind.length })}`);
  const never = [...announced].filter((task) => !opened.has(task)).sort();
  t.diagnostic(`${never.length} of ${announced.size} announced User Tasks are opened by no scenario and were not tried, the first: ${never.slice(0, 10).join("; ")}`);
  // Wrong copies of these tasks go unseen, so they stay the lesser part.
  assert.ok(failingBehind.length <= trials.copies, `a step fails behind ${failingBehind.length} tasks, and only the copies of ${trials.copies} were compared: ${failingBehind.join("; ")}`);
  // The models of the next test cover a stand-in, which no scenario has to.
  for (const [kind, count] of Object.entries(trials)) assert.ok(count > 0 || kind === "standInCovered" || kind === "losses", `no scenario tries ${kind}`);
});

test("what a definition announces of a User Task holds wherever the task stands and whatever its instance holds", { timeout: 60_000 }, async (t) => {
  const compared = comparison();
  for (const model of announcedModels) await comparedModel(model, compared);
  assert.deepEqual(compared.differences, []);
  assert.deepEqual(compared.failingBehind, [], "nothing behind a task of the models fails");
  t.diagnostic(`trials ${JSON.stringify(compared.trials)} in ${announcedModels.length} models`);
  const models: Record<TrialKind, number> = { nothingNeeded: 0, alwaysRefused: 0, itemOfRepeatedTask: 0, standInMissing: 0, standInPresent: 0, standInCovered: 0 };
  for (const { kind } of announcedModels) models[kind] += 1;
  for (const [kind, count] of Object.entries(models)) assert.ok(count >= 3, `${count} models try ${kind}`);
  const withStandIns = models.standInMissing + models.standInPresent + models.standInCovered;
  assert.ok(compared.trials.losses >= announcedModels.length - models.itemOfRepeatedTask, `${compared.trials.losses} instances were looked through for what is lost`);
  assert.ok(compared.trials.copies >= withStandIns, `the copies of ${compared.trials.copies} tasks were compared, and ${withStandIns} models make some`);
});
