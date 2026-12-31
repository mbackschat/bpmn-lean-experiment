/**
 * What happens inside the copy of a called process that a version carries from another deployment, under the CIB profile, whose Calls
 * name a process by its key: a Message, a Timer and an incident reach it as they reach a process of the caller's own document. And
 * why a version that reads and compiles by itself has no program with the called processes: the words a person reads.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import {
  EngineDefinitionCompilationStatus, EngineDefinitionStartStatus, EngineDeploymentStatus, EngineIncidentObservationStatus, EngineIncidentOperationKind, EngineMessagePublicationMode, EnginePopulationCommandStatus,
  EnginePopulationResolutionKind, compileDefinitionForDeployment, engineProcessLocatorForCanonicalProcess, engineProcessWorkflowId, observeEngineProcessIncidents, publishEngineMessage, registerEngineDeployment,
  startBpmnDefinitionVersion, submitEngineIncidentOperation, type EngineProfile,
} from "@bpmn-lean/engine-api";
import type { JsonValue } from "@bpmn-lean/temporal-host/host";

import { carried, version } from "./caller-models.ts";
import { cibProfile, deployed, limits, standardProfile, testHost, testPopulation, type TestHost } from "./support.ts";

const profile = await cibProfile();
const call = (key: string): string => `<callActivity id="Call${key}" calledElement="${key}"/>`;

/** The Process `key` that takes `nodes` one after the other; `head` stands before it in the document. The CIB profile deploys only a process with a time to live. */
function model(key: string, nodes: readonly string[], head = "", options = { living: true }): Uint8Array {
  const all = [`<startEvent id="S"/>`, ...nodes, `<endEvent id="E"/>`];
  const ids = all.map((node) => /id="(\w+)"/u.exec(node)![1]!);
  return new TextEncoder().encode(`<?xml version="1.0" encoding="UTF-8"?><definitions xmlns="http://www.omg.org/spec/BPMN/20100524/MODEL"
    xmlns:o="urn:other" xmlns:camunda="http://camunda.org/schema/1.0/bpmn" id="D" targetNamespace="urn:test">${head}
    <process id="${key}" isExecutable="true"${options.living ? ` camunda:historyTimeToLive="P1D"` : ""}>${all.join("")}
    ${ids.slice(1).map((target, index) => `<sequenceFlow id="F${String(index)}" sourceRef="${ids[index]!}" targetRef="${target}"/>`).join("")}</process></definitions>`);
}
const message = (name: string): string => `<message id="Message_1" name="${name}"/>`;
const catching = `<intermediateCatchEvent id="Paid"><messageEventDefinition messageRef="Message_1"/></intermediateCatchEvent>`;
const hour = `<intermediateCatchEvent id="Hour"><timerEventDefinition><timeDuration>PT1H</timeDuration></timerEventDefinition></intermediateCatchEvent>`;
const record = `<serviceTask id="Record" implementation="urn:bpmn-lean:effect:probe-v1" camunda:delegateExpression="\${bpmnLeanEffectHandler}"/>`;
const user = (id: string): string => `<userTask id="${id}"/>`;

const locator = engineProcessLocatorForCanonicalProcess(testPopulation, "I");
const workflowId = engineProcessWorkflowId(testPopulation, "I");

/** An instance of a caller whose called process is `nodes`, with a newer version of that process deployed since. */
async function inside(...nodes: readonly string[]): Promise<TestHost> {
  const host = testHost();
  await deployed(await version(host, "Check", 1, model("Check", nodes, message("paid")), profile));
  const request = await deployed(await version(host, "Order", 1, model("Order", [call("Check"), user("After")]), profile));
  await deployed(await version(host, "Check", 2, model("Check", [user("Newer")]), profile));
  assert.deepEqual(await carried(host, 2), [["Check", 1, 1]]);
  const started = await startBpmnDefinitionVersion({ ...request, processInstanceId: "I", initialVariables: [] });
  assert.equal(started.status, EngineDefinitionStartStatus.Started, JSON.stringify(started));
  return host;
}

/** The one open wait of the instance, which stands in version 1 of the called process unless it is back in the caller. */
async function wait(host: TestHost, elementId: string) {
  const [open, ...others] = (await host.processes.hostView(workflowId)).view!.openWaits;
  assert.ok(open !== undefined && others.length === 0);
  const { version: number } = (open.definition ?? { version: null }) as { readonly version: number | null };
  assert.deepEqual([open.id.elementId, number], [elementId, elementId === "After" ? null : 1]);
  return open;
}

test("a Message by its name reaches the wait inside a copy, and one to the called process's own version does not", async () => {
  const host = await inside(catching);
  await wait(host, "Paid");
  const publish = async (commandId: string, definitionKey: string | null) => {
    const answer = await publishEngineMessage({ host, commandId, message: { kind: "name", name: "paid" },
      definition: definitionKey === null ? null : { kind: "currentVersion", definitionKey }, criteria: [], payload: null, variables: [], businessKey: null,
      mode: EngineMessagePublicationMode.ExecutionsOnly });
    assert.ok(answer.status === EnginePopulationCommandStatus.Resolved, JSON.stringify(answer));
    return answer.result.resolution.kind;
  };
  assert.equal(await publish("to the called process", "Check"), EnginePopulationResolutionKind.NoMatch);
  assert.equal(await publish("by name", null), EnginePopulationResolutionKind.Committed);
  await wait(host, "After");
});

test("a Timer inside a copy fires at its date and the caller goes on", async () => {
  const host = await inside(hour);
  const { id } = await wait(host, "Hour");
  const fired = await host.processes.arrive(workflowId, { kind: "timerFire", commandId: "fire", occurrence: { ...id }, logicalTimeMs: 3_601_000 });
  assert.equal(fired.outcome, "committed", JSON.stringify(fired));
  await wait(host, "After");
});

test("an incident inside a copy names the called process's element, and its retry goes on there", async () => {
  const host = await inside(record);
  const { id } = await wait(host, "Record");
  const result = async (commandId: string, outcome: JsonValue) => {
    const arrived = await host.processes.arrive(workflowId, { kind: "effectResult", commandId, occurrence: { ...id }, outcome });
    assert.equal(arrived.outcome, "committed", JSON.stringify(arrived));
  };
  // CIB's three default retries: the third failed run raises the incident.
  for (const run of [1, 2, 3]) await result(`fail-${String(run)}`, { kind: "technicalFailure" });
  const observed = await observeEngineProcessIncidents({ host, locator, hostingProcessInstanceId: "I" });
  assert.ok(observed.status === EngineIncidentObservationStatus.Observed);
  assert.deepEqual(observed.incidents.map((incident) => [incident.id, incident.detail.kind]), [[id, "incident"]]);
  const retried = await submitEngineIncidentOperation({ host, locator, hostingProcessInstanceId: "I",
    operation: { kind: EngineIncidentOperationKind.RetryIncident, commandId: "retry", incident: { occurrence: id, generation: 1 } } }, Infinity);
  assert.deepEqual(retried, { kind: "semantic", commandId: "retry", outcome: "committed", code: null });
  await result("done", { kind: "success", outputs: [] });
  await wait(host, "After");
});

/** Why the version is none the engine can register. */
async function refusal(host: TestHost, key: string, bytes: Uint8Array, under: EngineProfile = profile, number = 1): Promise<Readonly<{ code: string; evidence: string }>> {
  const before = await host.population.deploymentIds();
  const result = await registerEngineDeployment(await version(host, key, number, bytes, under));
  assert.ok(result.status === EngineDeploymentStatus.CalledUnfit, JSON.stringify(result));
  assert.deepEqual(await host.population.deploymentIds(), before);
  return result.failure;
}

test("a program that is too large only with the processes it calls is refused with the share of each", async () => {
  const host = testHost();
  const large = (key: string, ...more: readonly string[]) => model(key, [...Array.from({ length: 130 }, (_, index) => user(`${key}_${String(index)}`)), ...more]);
  await deployed(await version(host, "Check", 1, large("Check"), profile));
  await deployed(await version(host, "Alone", 1, large("Alone"), profile));
  await deployed(await version(host, "Pay", 1, model("Pay", [call("Check")]), profile));
  const refused = await refusal(host, "Order", large("Order", call("Pay")));
  assert.equal(refused.code, "host.capacity.program");
  const told = /^`Order` and the processes it calls need (\d+) KiB; the engine takes 192 KiB\. `Order`: (\d+) KiB\. `Pay` version 1: 2 KiB\. `Check` version 1 \(called by `Pay`\): (\d+) KiB\. Split a process, or call fewer\.$/u.exec(refused.evidence);
  const [whole, own, called] = (told ?? assert.fail(refused.evidence)).slice(1).map(Number) as [number, number, number];
  assert.ok(whole > 192 && own > called && Math.abs(whole - own - called - 2) <= 2, refused.evidence);
});

test("an identifier that is too long only as a part of the caller is refused with its process and what to do", async () => {
  const host = testHost();
  const long = "L".repeat(254);
  await deployed(await version(host, "Check", 1, model("Check", [user(long)]), profile));
  assert.deepEqual(await refusal(host, "Order", model("Order", [call("Check")])), { code: "host.capacity.elementIdentifier",
    evidence: `The identifier ${long} in the file of \`Check\` version 1 has 254 characters. In a file that others call it can have at most 250. ` +
      "Shorten it, deploy `Check` again, then `Order`." });
  await deployed(await version(host, "Check", 2, model("Check", [user("Short")]), profile));
  await deployed(await version(host, "Order", 1, model("Order", [call("Check")]), profile));
});

test("a file whose own identifiers the engine cannot take is refused before it is stored, with the identifier and its length", async () => {
  const host = testHost();
  const refusalOf = async (bytes: Uint8Array) => {
    const compiled = await compileDefinitionForDeployment({ host, bytes, sourceId: "s", profile, limits });
    assert.equal(compiled.status, EngineDefinitionCompilationStatus.Rejected);
    return compiled.status === EngineDefinitionCompilationStatus.Rejected ? [compiled.diagnostics[0].code, compiled.diagnostics[0].evidence] : null;
  };
  const long = (length: number): string => "L".repeat(length);
  const told = (kind: string) => `The ${kind} ${long(256)} has 256 characters. The engine takes at most 255.`;
  assert.deepEqual(await refusalOf(model("Check", [user(long(256))])), ["host.capacity.elementIdentifier", told("identifier")]);
  assert.deepEqual(await refusalOf(model("Check", [catching.replaceAll("Message_1", long(256))], message("paid").replaceAll("Message_1", long(256)))), ["host.capacity.elementIdentifier", told("identifier")]);
  assert.deepEqual(await refusalOf(model("Check", [catching], message(long(256)))),
    ["host.capacity.elementIdentifier", `The name ${long(256)} of a Message or Signal has 256 characters. The engine takes at most 255.`]);
  assert.deepEqual(await refusalOf(model(long(256), [user("T")])), ["host.population.processKeyBound", told("process identifier")]);
  const most = await compileDefinitionForDeployment({ host, bytes: model(long(255), [user(`T${long(254)}`)]), sourceId: "s", profile, limits });
  assert.equal(most.status, EngineDefinitionCompilationStatus.Accepted);
  await deployed(await version(host, long(255), 1, model(long(255), [user(`T${long(254)}`)]), profile));
});

test("a Message renamed in the called process is refused with both names, and with the process to deploy again, which cures it", async () => {
  const host = testHost();
  await deployed(await version(host, "Check", 1, model("Check", [catching], message("paid")), profile));
  await deployed(await version(host, "Order", 1, model("Order", [call("Check")]), profile));
  await deployed(await version(host, "Check", 2, model("Check", [catching], message("settled")), profile));
  const shop = model("Shop", [call("Order"), call("Check")]);
  assert.deepEqual(await refusal(host, "Shop", shop), { code: "host.call.messageId", evidence:
    "`Shop` and the processes it calls use the id Message_1 for two different Messages: \"paid\" in `Check` version 1 and \"settled\" in `Check` version 2. " +
    "`Order` still has the older version. Deploy `Order` again, then `Shop`." });
  await deployed(await version(host, "Order", 2, model("Order", [call("Check")]), profile));
  await deployed(await version(host, "Shop", 1, shop, profile));
  assert.deepEqual(await carried(host, 5), [["Check", 2, 3], ["Order", 2, 4]]);
});

test("two files that give one Message id two meanings are told which file to change", async () => {
  const host = testHost();
  await deployed(await version(host, "Check", 1, model("Check", [catching], message("paid")), profile));
  await deployed(await version(host, "Bill", 1, model("Bill", [catching], message("billed")), profile));
  assert.match((await refusal(host, "Order", model("Order", [catching, call("Check")], message("ordered")))).evidence,
    /: "ordered" in `Order` and "paid" in `Check` version 1\. Give the Message in `Order` an id of its own\.$/u);
  assert.match((await refusal(host, "Shop", model("Shop", [call("Check"), call("Bill")]))).evidence,
    /: "paid" in `Check` version 1 and "billed" in `Bill` version 1\. Give the Message in `Bill` an id of its own\. Deploy `Bill`, then `Shop`\.$/u);
});

test("a called process of other profile options or of another namespace is refused by name", async () => {
  const host = testHost();
  await deployed(await version(host, "Check", 1, model("Check", [user("T")]), { ...profile, relations: profile.relations.filter((each) => each !== "CIB-EXT-0050") }));
  assert.match((await refusal(host, "Order", model("Order", [call("Check")]))).evidence, /^`Check` version 1 was deployed with other profile options than `Order`/u);
  const standard = testHost();
  await deployed(await version(standard, "Check", 1, model("Check", [user("T")], "", { living: false }), standardProfile));
  assert.match((await refusal(standard, "Order", model("Order", [call("o:Check").replace("Callo:Check", "Call")], "", { living: false }), standardProfile)).evidence,
    /^The newest process `Check` \(version 1\) is in the namespace urn:test; `Order` calls the one in the namespace urn:other\. To call this one, add `xmlns:called="urn:test"` /u);
});

test("a refusal inside a copy names the process and version, and a process called again is told by the way to it", async () => {
  const host = testHost();
  await deployed(await version(host, "Order", 1, model("Order", [user("T")]), profile));
  await deployed(await version(host, "Check", 1, model("Check", [call("Order")]), profile));
  await deployed(await version(host, "Shop", 1, model("Shop", [call("Check")]), profile));
  const again = await refusal(host, "Order", model("Order", [call("Shop")]), profile, 2);
  assert.deepEqual(again, { code: "work.call.rootProcess", evidence: "`Order` calls `Shop` version 1, which calls `Check` version 1, and `Check` calls `Order`. " +
    "The engine cannot run a process that is called again by a process it calls, also when an older version of `Order` is meant. Remove one of the calls." });
});
