/**
 * An instance that asks its decision before and after a new version brings another table, and one of the new version. The
 * memory host and a Temporal server run the same steps.
 */
import assert from "node:assert/strict";
import { setTimeout as delay } from "node:timers/promises";

import {
  EngineDefinitionStartStatus,
  EngineOpenWorkStatus,
  EnginePublicationStatus,
  completeWork,
  engineProcessLocatorForCanonicalProcess,
  observeEngineProcessExecution,
  observeOpenWork,
  startBpmnDefinitionVersion,
  type EngineHost,
  type EngineProfile,
} from "@bpmn-lean/engine-api";

import { deployed, limits, scenarioBytes, sha256 } from "./support.ts";

const encoded = (text: string): Uint8Array => new TextEncoder().encode(text);
const nodes = ["Register", "First", "Review", "Second", "Confirm"] as const;
const model = encoded(`<?xml version="1.0" encoding="UTF-8"?>
<definitions xmlns="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:camunda="http://camunda.org/schema/1.0/bpmn" id="D" targetNamespace="urn:t">
<process id="Bonuses" isExecutable="true"><startEvent id="Start"/><userTask id="Register"/><userTask id="Review"/><userTask id="Confirm"/><endEvent id="End"/>
${["First", "Second"].map((id) => `<businessRuleTask id="${id}" camunda:decisionRef="customerBonus" camunda:mapDecisionResult="singleEntry" camunda:resultVariable="${id}"/>`).join("")}
${["Start", ...nodes].map((source, at) => `<sequenceFlow id="F${String(at)}" sourceRef="${source}" targetRef="${nodes[at] ?? "End"}"/>`).join("")}
</process></definitions>`);

/** What `First` and `Second` got in an instance of the first version, and `First` in one of the second; `suffix` tells the instances from other journeys'. */
export async function changedTableJourney(host: EngineHost, profile: EngineProfile, suffix: string):
  Promise<Readonly<{ earlier: readonly unknown[]; later: readonly unknown[] }>> {
  const locatorOf = (instance: string) => engineProcessLocatorForCanonicalProcess(host.population.population, instance);
  const saved = new TextDecoder().decode(await scenarioBytes("open-rows/decision-files/as-the-editor-saves-it.dmn"));
  const version = async (number: number, gold: number) => {
    const bytes = encoded(saved.replace("<text>5</text>", `<text>${String(gold)}</text>`));
    return deployed({ host, bytes: model, sourceId: "bonuses", expectedSha256: await sha256(model), profile, expectedProcessId: "Bonuses", version: number,
      resources: [{ name: "bonus.dmn", bytes, sha256: await sha256(bytes) }], limits });
  };
  type Version = Awaited<ReturnType<typeof version>>;
  const start = async (request: Version, processInstanceId: string) => {
    const started = await startBpmnDefinitionVersion({ ...request, processInstanceId, initialVariables: [{ name: "customerClass", value: { kind: "string", value: "gold" } }] });
    assert.equal(started.status, EngineDefinitionStartStatus.Started, JSON.stringify(started));
  };
  const complete = async (instance: string, elementId: string) => {
    const work = await observeOpenWork({ host, locator: locatorOf(instance), hostingProcessInstanceId: instance });
    assert.deepEqual(work.status === EngineOpenWorkStatus.Open && work.openUserTasks.map((task) => task.id.elementId), [elementId]);
    const result = await completeWork({ host, locator: locatorOf(instance), hostingProcessInstanceId: instance,
      completion: { commandId: `${instance}-${elementId}`, taskId: { processInstanceId: instance, elementId, activation: 1 }, values: [] } }, Infinity);
    assert.equal(result.kind === "semantic" ? result.outcome : result.kind, "committed");
  };
  const bonuses = async (request: Version, instance: string): Promise<readonly unknown[]> => {
    // An answer reaches no further than its Run, and only the page at the head has the state; one batch a page makes the
    // memory host, which has a chain in one piece, answer in parts as well.
    const observe = (afterRevision: number) => observeEngineProcessExecution({ host, locator: locatorOf(instance), processInstanceId: instance, afterRevision, limit: 1,
      definition: { ref: { definitionKey: "Bonuses", version: request.version, sha256: request.expectedSha256 }, profile: profile.id, sourceOverlay: null } });
    let after = 0;
    let page = await observe(after);
    for (const stop = Date.now() + 20_000; Date.now() < stop;) {
      if (page.status === EnginePublicationStatus.Available) {
        const through = page.batches.at(-1)?.throughRevision;
        if (page.current !== null || through === undefined) break;
        after = through;
        page = await observe(after);
      } else if (page.status === EnginePublicationStatus.Unavailable) {
        // While an earlier Run is read the answer is that nothing can be told yet.
        await delay(50);
        page = await observe(after);
      } else break;
    }
    if (page.status !== EnginePublicationStatus.Available || page.current === null) return assert.fail(JSON.stringify(page));
    const { variables } = page.current.state;
    return ["First", "Second"].flatMap((task) => variables.filter(({ name }) => name === task).map(({ value }) => (value.kind === "integer" ? value.value : value)));
  };

  const [earlier, later] = [`earlier-${suffix}`, `later-${suffix}`];
  const first = await version(1, 5);
  await start(first, earlier);
  await complete(earlier, "Register");
  const second = await version(2, 7);
  await start(second, later);
  await complete(later, "Register");
  await complete(earlier, "Review");
  return { earlier: await bonuses(first, earlier), later: await bonuses(second, later) };
}
