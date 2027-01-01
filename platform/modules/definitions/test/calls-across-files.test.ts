/** Versions that call processes of other files: what their sender is told, and in which order the engine gets them. */
import assert from "node:assert/strict";
import { mkdtemp, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { DatabaseSync } from "node:sqlite";
import { test, type TestContext } from "node:test";

import { DiagnosedFailure, FailureDiagnosis, calledDefinitionPath, decodeCalledDefinitionResponse, decodeDefinitionCallersResponse, decodeDefinitionCallsResponse, decodeDefinitionDeployResult, decodeDefinitionVersionListResponse, definitionCallersPath, definitionCallsPath, definitionVersionsPath } from "@bpmn-lean/platform-contracts";
import type { DefinitionCallsResponse, DeploymentNotice, PublicCalledProcess, PublicCallersInForce, PublicProcessVersion } from "@bpmn-lean/platform-contracts";
import { DefinitionRegistrationStatus, definitionCalledOvertakenCode } from "@bpmn-lean/platform-engine-gateway";
import { DefinitionHttpRoutes, DefinitionRegistrationUndecidedError, DefinitionStartService, readCalledDefinition, readCalledDefinitionToKeep, versionReplacedCode } from "@bpmn-lean/platform-definitions";

import { callingFile as file, type CallingProcess as Process } from "./support/calling-files.ts";
import { decisionPlatform, profile, standardReading } from "./support/decision-file-platform.ts";

/** A platform whose engine fails the next registrations of a process in the ways given, and what its senders and its operator are told. */
function platform(engineHost?: Parameters<typeof decisionPlatform>[0], databaseFile?: string) {
  const { deployment, engine, definitions, starts, host, told } = decisionPlatform(engineHost, databaseFile);
  const failing = new Map<string, (() => never)[]>();
  const asked: string[] = [];
  const register = engine.registerDefinitionVersion.bind(engine);
  engine.registerDefinitionVersion = async (request) => {
    asked.push(`${request.expectedProcessId}/${String(request.version)}`);
    failing.get(request.expectedProcessId)?.shift()?.();
    return await register(request);
  };
  const reported: unknown[] = [];
  const routes = new DefinitionHttpRoutes(deployment, starts as DefinitionStartService, { operator: () => ({ actorId: "olga" }), maxSourceBytes: 1_048_576, reportInternalFailure: (failure) => { reported.push(failure); } });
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
  const calls = async (processId: string, version: number): Promise<DefinitionCallsResponse> => {
    const response = await routes.handle(new Request(`http://localhost${definitionCallsPath(processId, version)}`));
    assert.equal(response!.status, 200);
    return decodeDefinitionCallsResponse(await response!.json());
  };
  const callers = async (processId: string, version: number, cursor: string | null): Promise<PublicCallersInForce> => {
    const response = await routes.handle(new Request(`http://localhost${definitionCallersPath(processId, version, cursor)}`));
    assert.equal(response!.status, 200);
    return decodeDefinitionCallersResponse(await response!.json()).callersInForce;
  };
  const answer = async (bytes: Uint8Array): Promise<Readonly<{ status: string; callersBehind?: number | null; notices?: readonly DeploymentNotice[] }>> => {
    const response = await routes.handle(new Request(`http://localhost/api/v1/definitions?sourceId=s&semanticProfile=${encodeURIComponent(profile.id)}`, {
      method: "POST", headers: { "content-type": "application/xml" }, body: Uint8Array.from(bytes) }));
    return decodeDefinitionDeployResult(await response!.json());
  };
  return { deployment, engine, definitions, routes, calls, callers, answer, deploy, state, failing, asked, reported, told, down, host };
}
/** The recorded end of a version that something later replaced. */
const replaced = (evidence: string) => ({ state: "refused", code: versionReplacedCode, evidence });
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
  failing.set("Check", [down, down]);
  assert.deepEqual(await deploy(file({ id: "Check" })),
    [409, "versionPending: Version 1 of `Check` is saved. Whether the engine has taken it is not known yet. It is tried again by itself; do not send the file again. This can take up to five minutes."]);
  assert.equal(reported.length, 1);
  assert.deepEqual(await deploy(file({ id: "Order", calls: ["Check"] })),
    [409, "versionPending: Version 1 of `Order` is saved. It calls the process `Check`, of which the engine has not taken version 1 yet, and waits for it. " +
      "It is tried again by itself; do not send the file again. This can take up to five minutes. The page of version 1 tells how it stands."]);
  assert.deepEqual([reported.length, asked], [1, ["Check/1", "Check/1"]], "it is asked for once more first");
  await deployment.reconcileAll(unreported);
  assert.deepEqual([await state("Check", 1), await state("Order", 1)], [{ state: "registered" }, { state: "registered" }]);
  assert.deepEqual(asked, ["Check/1", "Check/1", "Check/1", "Order/1"]);
});

test("a version stored while the engine's population ended is no matter of waiting", async () => {
  const { deploy, failing } = platform();
  failing.set("Check", [() => { throw new DiagnosedFailure(FailureDiagnosis.EnginePopulationGone); }]);
  assert.deepEqual(await deploy(file({ id: "Check" })),
    [409, "versionPending: Version 1 of `Check` is saved. The engine has not taken it yet, and waiting alone does not change that: whoever operates this platform has to " +
      "look at its log. Do not send the file again."]);
});

test("a caller that waits for a process whose Message name has no place left is told what frees one, and not to ask the operator", async () => {
  const { deploy, failing } = platform();
  const full = () => { throw new DefinitionRegistrationUndecidedError({ processId: "Check", version: 1 }, "full", FailureDiagnosis.EngineRegistrationUndecided, "No place is left for `Checked`."); };
  failing.set("Check", [full, full]);
  await deploy(file({ id: "Check" }));
  assert.deepEqual(await deploy(file({ id: "Order", calls: ["Check"] })),
    [409, "versionPending: Version 1 of `Order` is saved. It calls the process `Check`, of which the engine has not taken version 1 yet, and waits for it. No place is left for `Checked`. " +
      "Deploy a new version of one of them that does not begin with it; the version that waits is then taken by itself, which can take up to five minutes. " +
      "A new version of `Check` would wait too. To go on at once, deploy the model under another process ID and give the Message another name there. The page of version 1 tells how it stands."]);
});

test("a process that is neither deployed nor on its way is refused at once, also beside one that is", async () => {
  const { deploy, definitions, failing, down } = platform();
  failing.set("Check", [down]);
  await deploy(file({ id: "Check" }));
  assert.deepEqual(await deploy(file({ id: "Order", calls: ["Check", "Missing"] })),
    [422, "work.call.calledProcessMissing: `Order` calls the process `Missing`, which is not deployed. Deploy `Missing` first, then `Order` again."]);
  assert.deepEqual([...(await definitions.storedNumbers("Order")).all], []);
});

/** `Check` 1 is in use where `isFirst`, and a later one waits for good: `Score`, which it calls, came with other profile options. */
async function heldBack(isFirst: boolean) {
  const made = platform();
  if (isFirst) assert.equal((await made.deploy(file({ id: "Check" })))[0], 201);
  made.failing.set("Score", [made.down, made.down]);
  await made.deploy(file({ id: "Score" }), standardReading);
  assert.equal((await made.deploy(file({ id: "Check", calls: ["Score"] })))[0], 409);
  const told: unknown[] = [];
  const round = async () => { await made.deployment.reconcileAll({ reportFailure: (error) => { told.push(error); } }); };
  await round();
  return { ...made, told, round, version: isFirst ? 2 : 1 };
}
const otherOptions = (caller: string) => "`Score` version 1 was deployed with other profile options than `" + caller + "` has now. Deploy `Score` again with the profile of `" + caller + "`, then `" + caller + "`.";

test("a version refused for its calls tells the last reason, once to the operator, and nothing waits for it", async () => {
  const { deploy, calls, told, round, asked, version, answer, routes } = await heldBack(true);
  const { state, waitsFor, refusal } = await calls("Check", version);
  const listed = decodeDefinitionVersionListResponse(await (await routes.handle(new Request(`http://localhost${definitionVersionsPath("Check")}`)))!.json());
  assert.deepEqual([listed.versions.map((one) => one.version), listed.pending], [[1, 2], [2]]);
  assert.deepEqual([state, waitsFor, refusal], ["pending", null, { code: "host.call.options", evidence: otherOptions("Check") }]);
  assert.deepEqual(told.map((error) => error instanceof DiagnosedFailure && error.diagnosis), [FailureDiagnosis.EngineCallsUnfit]);
  asked.length = 0;
  await round();
  assert.deepEqual([told.length, asked], [1, ["Check/2"]], "one question a round, and the same reason is no news");
  assert.deepEqual(await deploy(file({ id: "Order", calls: ["Check"] })), [201, "Order version 1 calls Check version 1"]);
  const { notices } = await answer(file({ id: "Order", calls: ["Check"] }));
  assert.deepEqual(notices, [{ code: "platform.calls", element: "Order version 2", detail: "Check version 1" }, { code: "platform.calledHeldBack", element: "Check",
    detail: "Version 2 of `Check` is saved but not in use, because the engine cannot take it with the processes it calls. The page of that version tells why." }]);
  assert.equal((await deploy(file({ id: "Score" })))[0], 201);
  await round();
  assert.deepEqual([(await calls("Check", version)).state, (await calls("Check", version)).refusal], ["registered", null], "what ended the reason brings it into use");
});

test("a caller of a process whose only version is held back is refused with the name of that version", async () => {
  const { deploy, definitions } = await heldBack(false);
  assert.deepEqual(await deploy(file({ id: "Order", calls: ["Check"] })), [422, "work.call.calledProcessMissing: `Order` calls the process `Check`, which is not deployed. " +
    "Deploy `Check` first, then `Order` again. Version 1 of `Check` is saved but not in use, because the engine cannot take it with the processes it calls. The page of that version tells why."]);
  assert.deepEqual([...(await definitions.storedNumbers("Order")).all], []);
});

test("a version that waits is told on the page of the one it waits for, also through another", async () => {
  const { deploy, calls, failing, down, deployment, state } = platform();
  failing.set("Check", [down, down, down]);
  await deploy(file({ id: "Check" }));
  await deploy(file({ id: "Order", calls: ["Check"] }));
  await deploy(file({ id: "Shop", calls: ["Order"] }));
  assert.deepEqual((await calls("Check", 1)).pendingCallers, { listed: [{ processId: "Order", version: 1 }], more: 0 });
  assert.deepEqual((await calls("Order", 1)).pendingCallers, { listed: [{ processId: "Shop", version: 1 }], more: 0 });
  await deployment.reconcileAll(unreported);
  assert.deepEqual(await state("Shop", 1), { state: "registered" }, "one round takes the whole chain");
});

test("a version that a later one passed while a round asked for it comes into force no more", async () => {
  const { deploy, deployment, engine, state } = await unfitCaller();
  const register = engine.registerDefinitionVersion.bind(engine);
  engine.registerDefinitionVersion = async (request) => {
    if (request.expectedProcessId === "Order" && request.version === 1) {
      engine.registerDefinitionVersion = register;
      for (const id of ["Order", "Check"]) assert.deepEqual(await deploy(file({ id })), [201, ""]);
    }
    return await register(request);
  };
  await deployment.reconcileAll(unreported);
  assert.deepEqual([await state("Order", 1), await state("Order", 2)], [replaced("The engine has version 2 of `Order` already."), { state: "registered" }]);
  assert.deepEqual(await deploy(file({ id: "Shop", calls: ["Order"] })), [201, "Shop version 1 calls Order version 1 (your upload 2)"]);
});

test("a version still pending in a restored store, whose engine has a later one, is not put above it", async () => {
  const { deploy, deployment, definitions } = await unfitCaller();
  for (const id of ["Order", "Check"]) assert.deepEqual(await deploy(file({ id })), [201, ""]);
  // The store as it was before the last two deployments, over the engine that has them.
  definitions.listPendingEngineRegistrations = async () => [{ processId: "Order", version: 1 }];
  definitions.pendingProcesses = async () => [{ processId: "Order", version: 1, declared: ["Order"], called: ["Check"], refusal: null }];
  definitions.storedNumbers = async () => ({ all: new Set([1]), refused: new Set() });
  const recorded: unknown[] = [];
  definitions.recordEngineRegistration = async ({ processId, version }, registration) => { recorded.push([processId, version, registration]); };
  await deployment.reconcileAll(unreported);
  assert.deepEqual(recorded, [["Order", 1, replaced("The engine has version 2 of `Order` already.")]]);
});

test("a version that the platform lost comes back with the calls it has, also where the process that it calls no longer fits it", async () => {
  const { deploy, host } = platform();
  for (const process of [{ id: "Check" }, { id: "Order", calls: ["Check"] }]) assert.equal((await deploy(file(process)))[0], 201);
  assert.equal((await deploy(file({ id: "Check" }), standardReading))[0], 201);
  const emptied = platform(host);
  assert.deepEqual(await emptied.deploy(file({ id: "Order", calls: ["Check"] })), [201, "Order version 1 calls Check version 1"]);
  assert.deepEqual(await emptied.state("Order", 1), { state: "registered" });
  // The same file once more is a new version, which does take the newest of what it calls.
  assert.deepEqual(await emptied.deploy(file({ id: "Order", calls: ["Check"] })),
    [422, "host.call.options: `Check` version 2 was deployed with other profile options than `Order` has now. Deploy `Check` again with the profile of `Order`, then `Order`."]);
});

test("a version overtaken by other deployments is told as saved", async () => {
  const { deploy, engine, state } = platform();
  engine.registerDefinitionVersion = async () => ({ status: DefinitionRegistrationStatus.NotTaken, code: definitionCalledOvertakenCode });
  assert.deepEqual(await deploy(file({ id: "Order" })),
    [409, "versionPending: Version 1 of `Order` is saved. The engine has not taken it yet, because other files were deployed at the same time. " +
      "It is tried again by itself; do not send the file again. This can take up to five minutes."]);
  assert.equal(await state("Order", 1), null);
});

test("a version that a standing engine does not take asks for whoever operates the platform", async () => {
  const { deploy, engine } = platform();
  for (const [index, code] of ["host.population.actionFailed", "host.population.shardLost"].entries()) {
    engine.registerDefinitionVersion = async () => ({ status: DefinitionRegistrationStatus.NotTaken, code });
    assert.deepEqual(await deploy(file({ id: `Order${String(index)}` })), [409, `versionPending: Version 1 of \`Order${String(index)}\` is saved. The engine has not taken it yet, and ` +
      "waiting alone does not change that: whoever operates this platform has to look at its log. Do not send the file again."]);
  }
});

/** A pending caller whose called process then came with other profile options, which the engine refuses for that alone. */
async function unfitCaller(databaseFile?: string) {
  const made = platform(undefined, databaseFile);
  made.failing.set("Check", [made.down, made.down]);
  await made.deploy(file({ id: "Check" }), standardReading);
  assert.equal((await made.deploy(file({ id: "Order", calls: ["Check"] })))[0], 409);
  await made.deployment.reconcileAll({ reportFailure: () => undefined });
  assert.deepEqual([await made.state("Check", 1), await made.state("Order", 1)], [{ state: "registered" }, null]);
  return made;
}

test("a version refused for what it calls stays pending, and a deployment that ends the reason brings it into use", async () => {
  const { deploy, deployment, state } = await unfitCaller();
  assert.equal((await deploy(file({ id: "Check" })))[0], 201);
  await deployment.reconcileAll(unreported);
  assert.deepEqual(await state("Order", 1), { state: "registered" });
});

test("stored words of a refusal that cannot be read count as none, and the next question to the engine writes them again", async (context) => {
  const root = await mkdtemp(join(tmpdir(), "bpmn-lean-refusal-"));
  context.after(async () => { await rm(root, { recursive: true, force: true }); });
  const databaseFile = join(root, "definitions.sqlite");
  const { asked, calls, deploy, deployment, state } = await unfitCaller(databaseFile);
  const { refusal } = await calls("Order", 1);
  assert.equal(refusal?.code, "host.call.options");
  const database = new DatabaseSync(databaseFile);
  database.exec(`UPDATE definition_processes SET refusal_json = '["a code alone"]' WHERE process_id = 'Order'`);
  database.close();
  assert.equal((await calls("Order", 1)).refusal, null);
  asked.length = 0;
  const told: unknown[] = [];
  await deployment.reconcileAll({ reportFailure: (error) => { told.push(error); } });
  assert.deepEqual([asked, (await calls("Order", 1)).refusal], [["Order/1"], refusal]);
  assert.ok(told.every((error) => !(error instanceof DiagnosedFailure) || error.diagnosis === FailureDiagnosis.EngineCallsUnfit), "no damage is told");
  assert.equal((await deploy(file({ id: "Check" })))[0], 201);
  await deployment.reconcileAll(unreported);
  assert.deepEqual(await state("Order", 1), { state: "registered" });
});

test("a version that keeps the call is refused with the reason, and one without it passes the earlier version and ends it", async () => {
  const { deploy, deployment, state, asked } = await unfitCaller();
  assert.deepEqual(await deploy(file({ id: "Order", calls: ["Check"] }, { id: "Extra" })),
    [422, "host.call.options: `Check` version 1 was deployed with other profile options than `Order` has now. Deploy `Check` again with the profile of `Order`, then `Order`."]);
  assert.equal(await state("Order", 1), null, "no refusal is recorded for it");
  assert.deepEqual(await deploy(file({ id: "Order" })), [201, ""]);
  assert.deepEqual([await state("Order", 1), await state("Order", 2)], [replaced("Version 2 of `Order`, which was sent later, is in use already."), { state: "registered" }]);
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

/** `Order 1`, and with the file it came with where that has another number or name. */
const name = ({ processId, version, upload }: PublicProcessVersion): string =>
  `${processId} ${String(version)}${upload === null ? " (unknown)" : upload.processId === processId && upload.version === version ? "" : ` (${upload.processId} ${String(upload.version)})`}`;
const way = (path: readonly PublicProcessVersion[]): string => path.map(name).reduce((all, one) => `${all} > ${one}`);

/** The example of the design: `Order` calls `Check`, which calls `Score`, and there is a second `Score`. */
async function chain() {
  const made = platform();
  for (const processes of [{ id: "Score" }, { id: "Check", calls: ["Score"] }, { id: "Order", calls: ["Check"] }, { id: "Score" }]) {
    assert.equal((await made.deploy(file(processes)))[0], 201);
  }
  return made;
}

test("a version tells the way to each version that it calls, what is newer and which files to deploy in which order", async () => {
  const { calls, deploy } = await chain();
  const order = async (version: number) => {
    const { state, numbers, calls: own } = await calls("Order", version);
    return [state, numbers, own!.listed.map(({ path, available }) => [way(path), available]), own!.changes.listed, own!.steps.listed.map(({ processId }) => processId)];
  };
  assert.deepEqual(await order(1), ["registered", [{ processId: "Order", version: 1, newest: 1 }], [["Check 1", null], ["Check 1 > Score 1", 2]],
    [], ["Check", "Order"]], "alone it would still reach the first Score");
  assert.equal((await deploy(file({ id: "Check", calls: ["Score"] })))[0], 201);
  assert.deepEqual((await order(1)).slice(2), [[["Check 1", 2], ["Check 1 > Score 1", 2]],
    [{ processId: "Check", from: [1], to: [2] }, { processId: "Score", from: [1], to: [2] }], ["Order"]]);
  assert.equal((await deploy(file({ id: "Order", calls: ["Check"] })))[0], 201);
  assert.deepEqual((await order(2)).slice(2), [[["Check 2", null], ["Check 2 > Score 2", null]], [], []]);
});

test("the answer to a deployment counts the processes in use that call an older version, and says where it could not", async () => {
  const { deployment, definitions, ...made } = platform();
  const answered = async (...processes: readonly Process[]) => {
    const { status, callersBehind } = await made.answer(file(...processes));
    assert.equal(status, "deployed");
    return callersBehind;
  };
  assert.deepEqual([await answered({ id: "Check" }), await answered({ id: "Order", calls: ["Check"] }), await answered({ id: "Return", calls: ["Order"] })], [undefined, undefined, undefined]);
  assert.equal(await answered({ id: "Check" }), 2, "one of them through the other");
  assert.equal(await answered({ id: "Order", calls: ["Check"] }), 1);
  definitions.callersInForce = async () => { throw new Error("the store does not answer"); };
  assert.equal(await answered({ id: "Check" }), null, "the version is deployed all the same");
});

test("a called process is deployed before its callers through every step of a chain, one that two of them call once", async () => {
  const { calls, deploy } = platform();
  for (const processes of [{ id: "Rate" }, { id: "Score", calls: ["Rate"] }, { id: "Check", calls: ["Score"] }, { id: "Price", calls: ["Score"] }, { id: "Order", calls: ["Price", "Check"] }, { id: "Rate" }]) {
    assert.equal((await deploy(file(processes)))[0], 201);
  }
  const steps = (await calls("Order", 1)).calls!.steps.listed.map(({ processId }) => processId);
  assert.deepEqual([steps[0], steps.slice(1, 3).sort(), steps.slice(3)], ["Score", ["Check", "Price"], ["Order"]]);
  for (const id of steps) await deploy(file({ id, calls: id === "Score" ? ["Rate"] : id === "Order" ? ["Price", "Check"] : ["Score"] }));
  const { listed, steps: none } = (await calls("Order", 2)).calls!;
  assert.deepEqual([listed.map(({ path, available }) => [name(path.at(-1)!), available]).sort(), none.listed],
    [[["Check 2", null], ["Price 2", null], ["Rate 2", null], ["Score 2", null]], []], "followed in this order, everything is the newest");
});

test("a process tells the versions in use that call it, those behind first, apart from the older ones that a start can still name", async () => {
  const { calls, deploy } = await chain();
  const callers = async (processId: string, version: number) => {
    const { callersInForce, olderCallers } = await calls(processId, version);
    return [callersInForce.listed.map(({ caller, path, available, changes, steps }) =>
      [name(caller), way(path), available, changes.listed.map(({ processId: changed, from, to }) => `${changed} ${String(from)}>${String(to)}`), steps.listed.map((step) => step.processId)]),
      olderCallers.listed.map(({ caller, called }) => [name(caller), called.map(name)]), callersInForce.behind, olderCallers.more];
  };
  const behind = [[["Check 1", "Score 1", 2, ["Score 1>2"], ["Check"]], ["Order 1", "Check 1 > Score 1", 2, [], ["Check", "Order"]]], [], 2, 0];
  assert.deepEqual(await callers("Score", 2), behind);
  assert.deepEqual(await callers("Score", 1), behind, "the same on every version of the process");
  await deploy(file({ id: "Check", calls: ["Score"] }));
  assert.deepEqual(await callers("Score", 2), [[["Order 1", "Check 1 > Score 1", 2, ["Check 1>2", "Score 1>2"], ["Order"]], ["Check 2", "Score 2", null, [], []]], [["Check 1", ["Score 1"]]], 1, 0]);
  assert.deepEqual(await callers("Order", 1), [[], [], 0, 0]);
});

test("a call through a neighbour in the called file is told as the way, in both directions", async () => {
  const { calls, deploy } = platform();
  await deploy(file({ id: "Score" }));
  await deploy(file({ id: "P", calls: ["Q"] }, { id: "Q", calls: ["Score"] }));
  assert.deepEqual(await deploy(file({ id: "Shop", calls: ["P"] })), [201, "Shop version 1 calls P version 1"]);
  await deploy(file({ id: "Score" }));
  const shop = (await calls("Shop", 1)).calls!;
  assert.deepEqual(shop.listed.map(({ path, available }) => [way(path), available]), [["P 1", null], ["P 1 > Q 1 (P 1) > Score 1", 2]]);
  assert.deepEqual([shop.changes.listed, shop.steps.listed], [[], [{ processId: "P", file: "P" }, { processId: "Shop", file: "Shop" }]]);
  const p = (await calls("P", 1)).calls!;
  assert.deepEqual(p.listed.map(({ caller, path }) => [name(caller), way(path)]), [["Q 1 (P 1)", "Score 1"]], "told as the call of the process that makes it");
  assert.deepEqual(p.steps, { listed: [{ processId: "P", file: "P" }], more: 0, cycle: null }, "a call within the file goes round nothing");
  assert.deepEqual((await calls("Score", 1)).callersInForce.listed.map(({ caller, path }) => [name(caller), way(path)]),
    [["P 1", "Q 1 (P 1) > Score 1"], ["Q 1 (P 1)", "Score 1"], ["Shop 1", "P 1 > Q 1 (P 1) > Score 1"]]);
});

test("a call counts as in force by the process that makes it, and not by its neighbour in the file", async () => {
  const { calls, deploy } = platform();
  await deploy(file({ id: "Check" }));
  await deploy(file({ id: "Order", calls: ["Check"] }, { id: "Util" }));
  await deploy(file({ id: "Order" }));
  const { numbers, calls: own } = await calls("Order", 1);
  assert.deepEqual(numbers, [{ processId: "Order", version: 1, newest: 2 }, { processId: "Util", version: 1, newest: 1 }]);
  assert.deepEqual(own!.listed.map(({ caller, path }) => [name(caller), way(path)]), [["Order 1", "Check 1"]]);
  const { callersInForce, olderCallers } = await calls("Check", 1);
  assert.deepEqual([callersInForce.total, olderCallers.listed.map(({ caller }) => name(caller))], [0, ["Order 1"]]);
});

test("files that call each other are told as such, since no order of deployments ends it", async () => {
  const { calls, deploy } = platform();
  await deploy(file({ id: "Util" }));
  await deploy(file({ id: "Check", calls: ["Util"] }));
  await deploy(file({ id: "Order", calls: ["Check"] }, { id: "Util" }));
  const cycle = { processId: "Util", file: "Order", calledFrom: "Check" };
  assert.deepEqual((await calls("Order", 1)).calls!.steps, { listed: [], more: 0, cycle });
  const [check] = (await calls("Order", 1)).callersInForce.listed;
  assert.deepEqual([name(check!.caller), check!.available, check!.steps.listed, check!.steps.cycle], ["Check 1", 2, [], cycle], "the same advice from the other side");
  assert.deepEqual((await calls("Check", 1)).calls!.steps.cycle, cycle);
});

test("a file with two processes that are behind is one step", async () => {
  const { calls, deploy } = platform();
  await deploy(file({ id: "Rate" }));
  await deploy(file({ id: "A", calls: ["Rate"] }, { id: "B", calls: ["Rate"] }));
  await deploy(file({ id: "Order", calls: ["B", "A"] }));
  await deploy(file({ id: "Rate" }));
  assert.deepEqual((await calls("Order", 1)).calls!.steps.listed.map((step) => step.file), ["A", "Order"]);
});

test("an identifier that is too long with the number of the called version is told to the sender, and nothing is stored", async () => {
  const { deploy, definitions } = platform();
  const long = "x".repeat(252);
  assert.equal((await deploy(file({ id: "Check", calls: [] }, { id: long })))[0], 201);
  await deploy(file({ id: "Inner" }));
  const [status, told] = await deploy(file({ id: "Order", calls: [long] }));
  assert.equal(status, 422, told);
  assert.match(told, /^host\.capacity\.elementIdentifier: /u);
  assert.deepEqual([...(await definitions.storedNumbers("Order")).all], []);
});

test("a called version whose file this platform does not have is told as unknown, and one of another file by that file", async () => {
  const { calls, deploy, definitions } = platform();
  await deploy(file({ id: "Credit" }, { id: "Score" }));
  await deploy(file({ id: "Order", calls: ["Score"] }));
  assert.deepEqual((await calls("Order", 1)).calls!.listed.map(({ path }) => way(path)), ["Score 1 (Credit 1)"]);
  assert.deepEqual((await calls("Credit", 1)).callersInForce.listed.map(({ caller, path }) => [name(caller), way(path)]), [["Order 1", "Score 1 (Credit 1)"]]);
  definitions.storedSources = async () => new Map([["[\"Credit\",1]", "f".repeat(64)]]);
  assert.deepEqual((await calls("Order", 1)).calls!.listed.map(({ path }) => way(path)), ["Score 1 (unknown)"], "another file under the same number is not it");
});

test("a version that waits tells for what, one whose calls the engine lost says so, and one not stored is not found", async () => {
  const { calls, deploy, definitions, failing, down, routes, deployment } = platform();
  failing.set("Check", [down, down]);
  await deploy(file({ id: "Check" }));
  await deploy(file({ id: "Order", calls: ["Check"] }));
  const { state, waitsFor, calls: none } = await calls("Order", 1);
  assert.deepEqual([state, waitsFor, none!.listed], ["pending", { processId: "Check", file: "Check", version: 1 }, []]);
  await deployment.reconcileAll(unreported);
  const record = await definitions.registeredProcesses({ processId: "Order", version: 1 });
  definitions.registeredProcesses = async () => ({ ...record!, calls: null });
  assert.equal((await calls("Order", 1)).calls, null);
  assert.equal((await routes.handle(new Request(`http://localhost${definitionCallsPath("Order", 9)}`)))!.status, 404);
});

test("each list ends at its bound and says how many more there are, and the callers in force go on behind it", async () => {
  const { calls, callers, deploy, definitions, routes } = platform();
  await deploy(file({ id: "Check" }));
  for (const query of ["?cursor=v1.AA", "?cursor=x", "?after=1", "?cursor=v1.AA&cursor=v1.AA"]) {
    assert.equal((await routes.handle(new Request(`http://localhost${definitionCallersPath("Check", 1)}${query}`)))!.status, 400);
  }
  await deploy(file({ id: "Order", calls: ["Check"] }));
  const order = (await definitions.get({ processId: "Order", version: 1 }))!;
  const own = (await definitions.registeredProcesses({ processId: "Order", version: 1 }))!;
  for (let at = 0; at < 51; at += 1) {
    for (const version of [1, 2]) {
      const processId = `Caller_${String(at).padStart(2, "0")}`;
      const stored = await definitions.allocateNext({ ...order, processId }, null, []);
      await definitions.recordEngineRegistration(stored, { state: "registered" }, { numbers: [{ processId, version }],
        calls: own.calls!.map((call) => ({ ...call, caller: { processId, version, deployedAs: { processId, version, sourceSha256: order.source.sha256 } } })) });
    }
  }
  const { callersInForce, olderCallers } = await calls("Check", 1);
  assert.deepEqual([callersInForce.listed.length, callersInForce.total, callersInForce.behind, olderCallers.listed.length, olderCallers.more], [50, 52, 0, 50, 1]);
  const next = await callers("Check", 1, callersInForce.nextCursor);
  assert.deepEqual([next.listed.map(({ caller }) => caller.processId), next.total, next.nextCursor], [["Caller_50", "Order"], 52, null]);
  await deploy(file({ id: "Check" }));
  assert.deepEqual([(await calls("Check", 1)).callersInForce.behind, (await callers("Check", 2, null)).listed.length], [52, 50]);
  assert.equal((await calls("Caller_50", 2)).calls!.listed.length, 1, "one beyond the bound is found on its own page");
});

test("the version that the engine names with a called task leads to the file it came with, through every call, and no further", async () => {
  const { deploy, definitions } = await chain();
  const order = { processId: "Order", version: 1 };
  const [check, score] = [(await definitions.get({ processId: "Check", version: 1 }))!, (await definitions.get({ processId: "Score", version: 1 }))!];
  const identityOf = ({ processId, version, source, semanticProfile }: typeof check) => ({ processId, version, sourceSha256: source.sha256, semanticProfile });
  const named = (processId: string, version: number, sourceSha256: string) => ({ processId, version, sourceSha256 });
  assert.deepEqual(await readCalledDefinition(definitions, order, named("Check", 1, check.source.sha256)), identityOf(check));
  assert.deepEqual(await readCalledDefinition(definitions, order, named("Score", 1, score.source.sha256)), identityOf(score), "a call of the called one");
  assert.deepEqual(await readCalledDefinition(definitions, order, named("Inner", 1, check.source.sha256)), identityOf(check), "another process of that file");
  assert.deepEqual(await readCalledDefinition(definitions, order, named("Inner", 1, score.source.sha256)), identityOf(score), "of each called file by its checksum");
  assert.equal(await readCalledDefinition(definitions, order, named("Check", 1, "f".repeat(64))), null);
  assert.equal(await readCalledDefinition(definitions, order, named("Check", 2, "f".repeat(64))), null);
  assert.equal(await readCalledDefinition(definitions, { processId: "Order", version: 9 }, named("Check", 1, check.source.sha256)), null);
  const get = definitions.get.bind(definitions);
  definitions.get = async (reference) => reference.processId === "Check" ? null : await get(reference);
  assert.equal(await readCalledDefinition(definitions, order, named("Check", 1, check.source.sha256)), null, "a lost file");
  definitions.get = get;
  // The first number belongs to another file's second process.
  await deploy(file({ id: "Credit" }, { id: "Rate" }));
  await deploy(file({ id: "Return", calls: ["Rate"] }));
  const credit = (await definitions.get({ processId: "Credit", version: 1 }))!;
  assert.deepEqual(await readCalledDefinition(definitions, { processId: "Return", version: 1 }, named("Rate", 1, credit.source.sha256)), identityOf(credit));
});

test("the page of a step in a called process gets the version whose file it came with, by its checksum, and learns where the platform has none", async () => {
  const { deploy, definitions, routes } = await chain();
  const [check, score] = [(await definitions.get({ processId: "Check", version: 1 }))!, (await definitions.get({ processId: "Score", version: 1 }))!];
  const ask = async (called: PublicCalledProcess, processId = "Order", version = 1) => {
    const response = (await routes.handle(new Request(`http://localhost${calledDefinitionPath(processId, version, called)}`)))!;
    return response.status === 200 ? decodeCalledDefinitionResponse(await response.json()) : response.status;
  };
  const found = async (called: PublicCalledProcess) => {
    const answer = await ask(called);
    assert.ok(typeof answer === "object");
    assert.deepEqual(answer.called, called);
    return answer.definition === null ? null : [answer.definition.processId, answer.definition.version, answer.definition.source.sha256];
  };
  const [ofCheck, ofScore] = [check.source.sha256, score.source.sha256];
  assert.deepEqual(await found({ processId: "Check", version: 1, sourceSha256: ofCheck }), ["Check", 1, ofCheck]);
  await deploy(file({ id: "Check" }));
  assert.deepEqual(await found({ processId: "Check", version: 1, sourceSha256: ofCheck }), ["Check", 1, ofCheck], "a newer version changes nothing");
  assert.deepEqual(await found({ processId: "Inner", version: 1, sourceSha256: ofCheck }), ["Check", 1, ofCheck], "another process of that file");
  assert.deepEqual(await found({ processId: "Score", version: 1, sourceSha256: ofScore }), ["Score", 1, ofScore], "called by the called one");
  assert.equal(await found({ processId: "Check", version: 1, sourceSha256: "f".repeat(64) }), null);
  assert.equal(await ask({ processId: "Check", version: 1, sourceSha256: ofCheck }, "Order", 9), 404);
  const get = definitions.get.bind(definitions);
  definitions.get = async (reference) => reference.processId === "Check" ? null : await get(reference);
  assert.equal(await found({ processId: "Check", version: 1, sourceSha256: ofCheck }), null, "a lost file");
  const path = calledDefinitionPath("Order", 1, { processId: "Check", version: 1, sourceSha256: ofCheck });
  for (const [method, url, status] of [["POST", path, 405], ["GET", `${path}?find=x`, 400], ["GET", path.replace("/1/" + ofCheck, "/0/" + ofCheck), 400]] as const) {
    assert.equal((await routes.handle(new Request(`http://localhost${url}`, { method })))!.status, status, url);
  }
});

test("a caller sent right after the way was cleared calls the version that was held back until then", async () => {
  const { deploy, state, asked } = await heldBack(true);
  assert.equal((await deploy(file({ id: "Score" })))[0], 201);
  asked.length = 0;
  assert.deepEqual(await deploy(file({ id: "Order", calls: ["Check"] })), [201, "Order version 1 calls Check version 2"]);
  assert.deepEqual([asked, await state("Check", 2)], [["Check/2", "Order/1"], { state: "registered" }]);
});

test("without an older version such a caller is taken instead of being refused, after every version on the way in its order", async () => {
  const { deploy, deployment, failing, down, asked } = platform();
  failing.set("Score", [down, down, down]);
  await deploy(file({ id: "Score" }), standardReading);
  assert.equal((await deploy(file({ id: "Check", calls: ["Score"] })))[0], 409);
  assert.equal((await deploy(file({ id: "Order", calls: ["Score", "Check"] })))[0], 409);
  await deployment.reconcileAll({ reportFailure: () => undefined });
  assert.equal((await deploy(file({ id: "Score" })))[0], 201);
  asked.length = 0;
  assert.equal((await deploy(file({ id: "Shop", calls: ["Order"] })))[0], 201);
  assert.deepEqual(asked, ["Check/1", "Order/1", "Shop/1"]);
});

test("a caller is taken with an earlier version whose reason ended, while the reason of the latest one stands", async () => {
  const { deploy, deployment, failing, down } = platform();
  for (const called of ["Check", "Score"]) {
    failing.set(called, [down, down]);
    await deploy(file({ id: called }), standardReading);
  }
  for (const called of ["Check", "Score"]) assert.equal((await deploy(file({ id: "Order", calls: [called] })))[0], 409);
  await deployment.reconcileAll({ reportFailure: () => undefined });
  assert.equal((await deploy(file({ id: "Check" })))[0], 201);
  assert.deepEqual(await deploy(file({ id: "Shop", calls: ["Order"] })), [201, "Shop version 1 calls Order version 1"]);
});

test("a version that the engine takes after its sender's caller stopped waiting is not told as held back beside the call of it", async () => {
  const { deploy, answer, definitions } = await heldBack(true);
  assert.equal((await deploy(file({ id: "Score" })))[0], 201);
  const before = await definitions.pendingProcesses();
  definitions.pendingProcesses = async () => before;
  assert.deepEqual((await answer(file({ id: "Order", calls: ["Check"] }))).notices, [{ code: "platform.calls", element: "Order version 1", detail: "Check version 2" }]);
});

test("a lost version brought back under its number puts no version that waits into use", async () => {
  const first = platform();
  await first.deploy(file({ id: "Check" }));
  const order = file({ id: "Order", calls: ["Check"] });
  await first.deploy(order);
  const { deploy, deployment, failing, down, asked, state } = platform(first.host);
  failing.set("Score", [down, down]);
  await deploy(file({ id: "Score" }), standardReading);
  assert.equal((await deploy(file({ id: "Check", calls: ["Score"] })))[0], 409);
  await deployment.reconcileAll({ reportFailure: () => undefined });
  assert.equal((await deploy(file({ id: "Score" })))[0], 201);
  asked.length = 0;
  const { status } = await deployment.deploy({ bytes: order, decisionFiles: [], sourceId: "s", semanticProfile: profile.id, expectedSha256: undefined, asVersion: 1 });
  assert.deepEqual([status, asked, await state("Check", 2)], ["deployed", ["Order/1"], null]);
});

test("a caller that waits behind a version which only an operator can help is told that", async () => {
  const { deploy, failing } = platform();
  const gone = (): never => { throw new DiagnosedFailure(FailureDiagnosis.EnginePopulationGone); };
  failing.set("Check", [gone, gone, gone]);
  assert.equal((await deploy(file({ id: "Check" })))[0], 409);
  const words = (caller: string, called: string) => `versionPending: Version 1 of \`${caller}\` is saved. It calls the process \`${called}\`, of which the engine has not taken version 1 yet, and waits for it, ` +
    "and waiting alone does not change that: whoever operates this platform has to look at its log. Do not send the file again. The page of version 1 tells how it stands.";
  assert.deepEqual(await deploy(file({ id: "Order", calls: ["Check"] })), [409, words("Order", "Check")]);
  assert.deepEqual(await deploy(file({ id: "Shop", calls: ["Order"] })), [409, words("Shop", "Order")], "also behind another that waits");
});

test("a version held back ends once a file sent later has brought one of its processes into force, and names that file", async () => {
  const { deploy, state, calls, round, asked } = await heldBack(false);
  assert.equal((await deploy(file({ id: "Bundle" }, { id: "Check" })))[0], 201);
  assert.equal((await deploy(file({ id: "Score" })))[0], 201);
  asked.length = 0;
  await round();
  const evidence = "Version 1 of `Bundle`, which was sent later and contains `Check`, is in use already.";
  assert.deepEqual([asked, await state("Check", 1)], [[], replaced(evidence)]);
  const page = await calls("Check", 1);
  assert.deepEqual([page.state, page.refusal], ["refused", { code: versionReplacedCode, evidence }]);
  assert.deepEqual(await deploy(file({ id: "Shop", calls: ["Check"] })), [201, "Shop version 1 calls Check version 1 (your upload 1 of Bundle)"]);
});

test("a file of several processes that ends since one of them was replaced says how to use the others", async () => {
  const { deploy, deployment, failing, down, state } = platform();
  failing.set("Score", [down, down]);
  await deploy(file({ id: "Score" }), standardReading);
  assert.equal((await deploy(file({ id: "Bundle", calls: ["Score"] }, { id: "Check" })))[0], 409);
  await deployment.reconcileAll({ reportFailure: () => undefined });
  assert.equal((await deploy(file({ id: "Check" })))[0], 201);
  assert.equal((await deploy(file({ id: "Score" })))[0], 201);
  await deployment.reconcileAll(unreported);
  assert.deepEqual(await state("Bundle", 1), replaced("Version 1 of `Check`, which was sent later, is in use already. To use the other processes of this file, send it again without `Check`."));
});

test("a file sent earlier with one of its processes ends no version held back", async () => {
  const made = platform();
  assert.equal((await made.deploy(file({ id: "Bundle" }, { id: "Check" })))[0], 201);
  made.failing.set("Score", [made.down, made.down]);
  await made.deploy(file({ id: "Score" }), standardReading);
  assert.equal((await made.deploy(file({ id: "Check", calls: ["Score"] })))[0], 409);
  await made.deployment.reconcileAll({ reportFailure: () => undefined });
  assert.equal((await made.deploy(file({ id: "Score" })))[0], 201);
  await made.deployment.reconcileAll(unreported);
  assert.deepEqual(await made.state("Check", 1), { state: "registered" });
  assert.deepEqual(await made.deploy(file({ id: "Shop", calls: ["Check"] })), [201, "Shop version 1 calls Check version 2 (your upload 1)"]);
});

/** A platform whose versions so far are from before it kept their processes, over the engine that has them. */
async function updated(context: TestContext, ...files: readonly (readonly Process[])[]) {
  const root = await mkdtemp(join(tmpdir(), "bpmn-lean-calls-update-"));
  context.after(async () => { await rm(root, { recursive: true, force: true }); });
  const made = platform(undefined, join(root, "definitions.sqlite"));
  for (const processes of files) assert.equal((await made.deploy(file(...processes)))[0], 201);
  const store = new DatabaseSync(join(root, "definitions.sqlite"));
  store.exec("DELETE FROM definition_reached_processes; DELETE FROM definition_newest_processes; DELETE FROM definition_processes");
  store.close();
  return made;
}

test("a process from before the update shows a caller deployed after it, as one from after it does", async (context) => {
  const { deploy, calls } = await updated(context, [{ id: "Check" }]);
  const empty = await calls("Check", 1);
  assert.deepEqual([empty.numbers, empty.callersInForce.total, empty.areProcessesKnown], [[], 0, true]);
  assert.deepEqual(await deploy(file({ id: "Order", calls: ["Check"] })), [201, "Order version 1 calls Check version 1"]);
  const { numbers, calls: own, callersInForce } = await calls("Check", 1);
  assert.deepEqual([numbers, own?.listed, callersInForce.total, callersInForce.behind, callersInForce.listed.map(({ path }) => way(path))],
    [[{ processId: "Check", version: 1, newest: 1 }], [], 1, 0, ["Check 1"]]);
  assert.equal((await deploy(file({ id: "Check" })))[0], 201);
  assert.deepEqual([(await calls("Check", 1)).numbers, (await calls("Check", 2)).callersInForce.behind], [[{ processId: "Check", version: 1, newest: 2 }], 1]);
});

test("the callers of a second process are told on every version from before the update, unless its file cannot be read any more", async (context) => {
  const { deploy, calls, callers } = await updated(context, [{ id: "Credit" }, { id: "Score" }], [{ id: "Credit" }, { id: "Score" }]);
  assert.equal((await deploy(file({ id: "Order", calls: ["Score"] })))[0], 201);
  assert.equal((await deploy(file({ id: "Shop", calls: ["Credit"] })))[0], 201);
  for (const version of [2, 1]) {
    const { callersInForce, areProcessesKnown } = await calls("Credit", version);
    assert.deepEqual([callersInForce.listed.map(({ caller }) => caller.processId), areProcessesKnown], [["Order", "Shop"], true], String(version));
    assert.equal((await callers("Credit", version, null)).total, 2);
  }
  assert.deepEqual((await calls("Credit", 2)).numbers.map(({ processId, version }) => [processId, version]).toSorted(), [["Credit", 2], ["Score", 2]], "one caller after the other tells its number");
  const unreadable = await updated(context, [{ id: "Credit" }, { id: "Score" }]);
  unreadable.engine.readDefinitionNotices = async () => null;
  assert.equal((await unreadable.deploy(file({ id: "Order", calls: ["Score"] })))[0], 201);
  assert.deepEqual([(await unreadable.calls("Credit", 1)).areProcessesKnown, (await unreadable.calls("Order", 1)).areProcessesKnown], [false, true]);
});

/** A platform over a file, and a change of its rows as a fault of the disk makes one. */
async function onDisk(context: TestContext) {
  const root = await mkdtemp(join(tmpdir(), "bpmn-lean-calls-damaged-"));
  context.after(async () => { await rm(root, { recursive: true, force: true }); });
  const made = platform(undefined, join(root, "definitions.sqlite"));
  const damage = (sql: string): void => {
    const store = new DatabaseSync(join(root, "definitions.sqlite"));
    store.exec(sql);
    store.close();
  };
  const named = () => made.told.flatMap((error) => error instanceof DiagnosedFailure && error.entry !== undefined ? [error.entry] : []);
  return { ...made, damage, named };
}

test("a caller whose stored calls cannot be read is counted and named to the operator, on the page, in its next part and after a later version", async (context) => {
  const { answer, calls, callers, damage, named, told } = await onDisk(context);
  for (const processes of [[{ id: "Check" }], [{ id: "Order", calls: ["Check"] }], [{ id: "Shop", calls: ["Check"] }]] as const) assert.equal((await answer(file(...processes))).status, "deployed");
  const order = { kind: "callsOfVersion", processId: "Order", version: 1 };
  // An entry that points nowhere, and calls that lack the one for which the index names the caller.
  for (const stored of ['{"files":[],"processes":[],"calls":[[7,"C",8,0]]}', '{"files":[],"processes":[],"calls":[]}']) {
    damage(`UPDATE definition_processes SET calls_json = '${stored}' WHERE process_id = 'Order'`);
    for (const part of [(await calls("Check", 1)).callersInForce, await callers("Check", 1, null)]) {
      assert.deepEqual([part.total, part.unnamed, part.listed.map(({ caller }) => caller.processId)], [2, 1, ["Shop"]], stored);
    }
    assert.deepEqual([...new Set(named().map((entry) => JSON.stringify(entry)))], [JSON.stringify(order)]);
    told.length = 0;
  }
  assert.equal((await answer(file({ id: "Check" }))).callersBehind, 2, "whoever deploys is told of every caller");
  assert.equal((await answer(file({ id: "Order", calls: ["Check"] }))).status, "deployed");
  const { callersInForce, olderCallers } = await calls("Check", 1);
  assert.deepEqual([callersInForce.unnamed, callersInForce.listed.map(({ caller }) => caller.processId).toSorted(), olderCallers], [undefined, ["Order", "Shop"], { listed: [], more: 0, unnamed: 1 }]);
});

test("what to deploy is told as unknown where the calls of a version on the way cannot be read, and never as nothing", async (context) => {
  const { answer, calls, damage } = await onDisk(context);
  for (const processes of [[{ id: "Score" }], [{ id: "Check", calls: ["Score"] }], [{ id: "Order", calls: ["Check"] }], [{ id: "Score" }]] as const) assert.equal((await answer(file(...processes))).status, "deployed");
  const stepsNow = async () => [(await calls("Order", 1)).calls!.steps, ...(await calls("Score", 2)).callersInForce.listed.map(({ steps }) => steps)];
  const known = (await stepsNow()).map(({ listed, isUnknown }) => [listed.map(({ processId }) => processId), isUnknown]);
  assert.deepEqual(known, [[["Check", "Order"], undefined], [["Check"], undefined], [["Check", "Order"], undefined]]);
  damage(`UPDATE definition_processes SET direct_json = '["Score","none"]' WHERE process_id = 'Check'`);
  const unknown = { listed: [], more: 0, cycle: null, isUnknown: true };
  assert.deepEqual(await stepsNow(), [unknown, unknown, unknown]);
});

test("a process identifier that makes too long ones is refused with the reason, and nothing is stored", async () => {
  const { deploy, definitions, reported } = platform();
  const id = "P".repeat(254);
  assert.deepEqual(await deploy(file({ id })), [422, `host.capacity.elementIdentifier: The identifier ${id}_S has 256 characters. The engine takes at most 255.`]);
  assert.deepEqual([[...(await definitions.storedNumbers(id)).all], reported], [[], []]);
});

test("a called file that was lost and sent again as a new version still gives a task its form", async () => {
  const { deploy, host, definitions } = platform();
  assert.equal((await deploy(file({ id: "Check" })))[0], 201);
  assert.equal((await deploy(file({ id: "Order", calls: ["Check"] })))[0], 201);
  const restored = platform(host);
  assert.equal((await restored.deploy(file({ id: "Order", calls: ["Check"] })))[0], 201);
  const lost = (await definitions.get({ processId: "Check", version: 1 }))!;
  const called = { processId: "Check", version: 1, sourceSha256: lost.source.sha256 };
  const hosting = { processId: "Order", version: 1 };
  assert.equal(await readCalledDefinition(restored.definitions, hosting, called), null);
  const stored = await restored.definitions.allocateNext(lost, null, [], 2);
  assert.deepEqual([stored.version, (await readCalledDefinition(restored.definitions, hosting, called))?.version], [3, 3]);
});

test("whoever keeps the file of a called task waits for what the engine told of the calling version, and for nothing else", async () => {
  const { definitions } = await chain();
  const order = (await definitions.get({ processId: "Order", version: 1 }))!;
  const check = (await definitions.get({ processId: "Check", version: 1 }))!;
  const called = { processId: "Check", version: 1, sourceSha256: check.source.sha256 };
  assert.equal((await readCalledDefinitionToKeep(definitions, order, called))?.processId, "Check");
  const pending = await definitions.allocateNext(order, null, []);
  await assert.rejects(readCalledDefinitionToKeep(definitions, pending, called), /not stored yet/u);
  // The answer is stored right after the first look for it.
  const listPending = definitions.listPendingEngineRegistrations.bind(definitions);
  definitions.listPendingEngineRegistrations = async (processId) => {
    await definitions.recordEngineRegistration(pending, { state: "registered" }, await definitions.registeredProcesses(order));
    return await listPending(processId);
  };
  assert.equal((await readCalledDefinitionToKeep(definitions, pending, called))?.processId, "Check");
  for (const hosting of [order, { processId: "Order", version: 9 }]) {
    assert.equal(await readCalledDefinitionToKeep(definitions, hosting, { ...called, sourceSha256: "f".repeat(64) }), null, "nobody will ever store it");
  }
});
