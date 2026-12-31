/** Versions that call processes of other files: what their sender is told, and in which order the engine gets them. */
import assert from "node:assert/strict";
import { test } from "node:test";

import { CallerGateway } from "@bpmn-lean/platform-engine-gateway/testing";
import { DefinitionRegistrationStatus, definitionCalledOvertakenCode } from "@bpmn-lean/platform-engine-gateway";
import { DefinitionHttpRoutes, DefinitionStartService, versionReplacedCode } from "@bpmn-lean/platform-definitions";

import { decisionPlatform, profile, standardReading, text } from "./support/decision-file-platform.ts";

type Process = Readonly<{ id: string; calls?: readonly string[] }>;

function file(...processes: readonly Process[]): Uint8Array {
  const body = processes.map(({ id, calls = [] }) => {
    const calling = calls.map((called, at) => `<callActivity id="${id}_C${String(at)}" calledElement="${called}"/>`);
    const nodes = [`<startEvent id="${id}_S"/>`, ...calling, `<endEvent id="${id}_E"/>`];
    const ids = [`${id}_S`, ...calls.map((_called, at) => `${id}_C${String(at)}`), `${id}_E`];
    const flows = ids.slice(1).map((target, at) => `<sequenceFlow id="${id}_F${String(at)}" sourceRef="${ids[at]!}" targetRef="${target}"/>`);
    return `<process id="${id}" isExecutable="true">${[...nodes, ...flows].reduce((all, one) => all + one)}</process>`;
  }).reduce((all, one) => all + one);
  return text(`<?xml version="1.0" encoding="UTF-8"?><definitions xmlns="http://www.omg.org/spec/BPMN/20100524/MODEL" ` +
    `id="D" targetNamespace="urn:t">${body}</definitions>`);
}

/** A platform whose engine fails the next registrations of a process in the ways given, and what its senders and its operator are told. */
function platform() {
  const { deployment, engine, definitions, starts, host } = decisionPlatform(undefined, CallerGateway);
  const failing = new Map<string, (() => never)[]>();
  const asked: string[] = [];
  const register = engine.registerDefinitionVersion.bind(engine);
  engine.registerDefinitionVersion = async (request) => {
    asked.push(`${request.expectedProcessId}/${String(request.version)}`);
    failing.get(request.expectedProcessId)?.shift()?.();
    return await register(request);
  };
  const reported: unknown[] = [];
  const routes = new DefinitionHttpRoutes(deployment, starts as DefinitionStartService, { maxSourceBytes: 1_048_576, reportInternalFailure: (failure) => { reported.push(failure); } });
  const deploy = async (bytes: Uint8Array, semanticProfile = profile.id): Promise<readonly [status: number, told: string]> => {
    const response = await routes.handle(new Request(`http://localhost/api/v1/definitions?sourceId=s&semanticProfile=${encodeURIComponent(semanticProfile)}`, {
      method: "POST", headers: { "content-type": "application/xml" }, body: Uint8Array.from(bytes) }));
    const body = await response!.json() as Readonly<{
      status?: string; error?: Readonly<{ code: string; message: string }>;
      notices?: readonly Readonly<{ code: string; element: string; detail: string }>[]; diagnostics?: readonly Readonly<{ code: string; evidence: string }>[];
    }>;
    return [response!.status, body.error !== undefined ? `${body.error.code}: ${body.error.message}` : body.status === "rejected" ? `${body.diagnostics![0]!.code}: ${body.diagnostics![0]!.evidence}`
      : (body.notices ?? []).filter(({ code }) => code === "platform.calls").map(({ element, detail }) => `${element} calls ${detail}`).toString()];
  };
  const state = async (processId: string, version: number) => await definitions.engineRegistration({ processId, version });
  const down = (): never => { throw new Error("engine unavailable"); };
  return { deployment, engine, definitions, deploy, state, failing, asked, reported, down, host };
}
const unreported = { reportFailure: (error: unknown): never => { throw error; } };

test("a caller of a process that is not deployed is refused with the way out, and stored under no number", async () => {
  const { deploy, definitions } = platform();
  assert.deepEqual(await deploy(file({ id: "Order", calls: ["Check"] })),
    [422, "work.call.calledProcessMissing: `Order` calls the process `Check`, which is not deployed. Deploy `Check` first, then `Order` again."]);
  assert.deepEqual([...(await definitions.storedNumbers("Order")).all], []);
});

test("a deployment tells the versions that it calls for good, by the engine's numbers and the sender's file where that is another", async () => {
  const { deploy } = platform();
  assert.deepEqual(await deploy(file({ id: "Check" })), [201, ""]);
  assert.deepEqual(await deploy(file({ id: "Order", calls: ["Check"] })), [201, "Order version 1 calls Check version 1"]);
  assert.deepEqual(await deploy(file({ id: "Order", calls: ["Check"] })), [201, "Order version 2 calls Check version 1"]);
  assert.deepEqual(await deploy(file({ id: "Credit" }, { id: "Score" })), [201, ""]);
  assert.deepEqual(await deploy(file({ id: "Shop", calls: ["Order", "Score"] })),
    [201, "Shop version 1 calls Order version 2 and Score version 1 (your upload 1 of Credit)"]);
});

test("a caller waits for a pending version of what it calls, is told so without troubling the operator, and is taken after it", async () => {
  const { deploy, deployment, state, failing, asked, reported, down } = platform();
  failing.set("Check", [down]);
  assert.deepEqual(await deploy(file({ id: "Check" })),
    [409, "versionPending: Version 1 of `Check` is saved. Whether the engine has taken it is not known yet. It is tried again by itself; do not send the file again."]);
  assert.equal(reported.length, 1);
  assert.deepEqual(await deploy(file({ id: "Order", calls: ["Check"] })),
    [409, "versionPending: Version 1 of `Order` is saved. It calls the process `Check`, of which the engine has not taken version 1 yet, and waits for it. " +
      "It is tried again by itself; do not send the file again."]);
  assert.deepEqual([reported.length, asked], [1, ["Check/1"]]);
  await deployment.reconcileAll(unreported);
  assert.deepEqual([await state("Check", 1), await state("Order", 1)], [{ state: "registered" }, { state: "registered" }]);
  assert.deepEqual(asked, ["Check/1", "Check/1", "Order/1"]);
});

test("a version overtaken by other deployments is told as saved", async () => {
  const { deploy, engine, state } = platform();
  engine.registerDefinitionVersion = async () => ({ status: DefinitionRegistrationStatus.NotTaken, code: definitionCalledOvertakenCode });
  assert.deepEqual(await deploy(file({ id: "Order" })),
    [409, "versionPending: Version 1 of `Order` is saved. The engine has not taken it yet, because other files were deployed at the same time. " +
      "It is tried again by itself; do not send the file again."]);
  assert.equal(await state("Order", 1), null);
});

/** A pending caller whose called process then came with other profile options, which the engine refuses for that alone. */
async function unfitCaller() {
  const made = platform();
  made.failing.set("Check", [made.down]);
  await made.deploy(file({ id: "Check" }), standardReading);
  assert.equal((await made.deploy(file({ id: "Order", calls: ["Check"] })))[0], 409);
  await made.deployment.reconcileAll(unreported);
  assert.deepEqual([await made.state("Check", 1), await made.state("Order", 1)], [{ state: "registered" }, null]);
  return made;
}

test("a version refused for what it calls stays pending, and a deployment that ends the reason brings it into use", async () => {
  const { deploy, deployment, state } = await unfitCaller();
  assert.equal((await deploy(file({ id: "Check" })))[0], 201);
  await deployment.reconcileAll(unreported);
  assert.deepEqual(await state("Order", 1), { state: "registered" });
});

test("a version that keeps the call is refused with the reason, and one without it passes the earlier version and ends it", async () => {
  const { deploy, deployment, state, asked } = await unfitCaller();
  assert.deepEqual(await deploy(file({ id: "Order", calls: ["Check"] }, { id: "Extra" })),
    [422, "host.call.crossDeployment: `Check` version 1 was deployed with other profile options than `Order` has now. Deploy `Check` again with the profile of `Order`, then `Order`."]);
  assert.equal(await state("Order", 1), null, "no refusal is recorded for it");
  assert.deepEqual(await deploy(file({ id: "Order" })), [201, ""]);
  assert.deepEqual([await state("Order", 1), await state("Order", 2)], [{ state: "refused", code: versionReplacedCode }, { state: "registered" }]);
  asked.length = 0;
  await deployment.reconcileAll(unreported);
  assert.deepEqual(asked, [], "it is never sent after the version that passed it");
});

test("two pending versions that call each other wait for neither", async () => {
  const { definitions, deployment, asked, state, deploy } = platform();
  assert.equal((await deploy(file({ id: "A" })))[0], 201);
  assert.equal((await deploy(file({ id: "B" })))[0], 201);
  const pending = await definitions.get({ processId: "A", version: 1 });
  const other = await definitions.get({ processId: "B", version: 1 });
  await definitions.allocateNext(pending!, null, [], 0, undefined, { declared: ["A"], called: ["B"] });
  await definitions.allocateNext(other!, null, [], 0, undefined, { declared: ["B"], called: ["A"] });
  asked.length = 0;
  await deployment.reconcileAll(unreported);
  assert.deepEqual([...asked].sort(), ["A/2", "B/2"]);
  assert.deepEqual([await state("A", 2), await state("B", 2)], [{ state: "registered" }, { state: "registered" }]);
});

test("a repeated recovery tells each failure once", async () => {
  const { deploy, deployment, failing, down } = platform();
  failing.set("Check", Array.from({ length: 30 }, () => down));
  await deploy(file({ id: "Check" }));
  const reported: unknown[] = [];
  for (let round = 0; round < 3; round += 1) await deployment.reconcileAll({ reportFailure: (error) => { reported.push(error); } });
  assert.equal(reported.length, 1);
});
