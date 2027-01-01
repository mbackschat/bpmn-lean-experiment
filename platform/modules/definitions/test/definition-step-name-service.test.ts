/** The names of steps, by the file that each process of an instance came with. */
import assert from "node:assert/strict";
import { test } from "node:test";
import { setImmediate } from "node:timers/promises";

import { DefinitionStepNameService } from "@bpmn-lean/platform-definitions";
import { DiagnosedFailure, FailureDiagnosis } from "@bpmn-lean/platform-contracts";

import { callingFile } from "./support/calling-files.ts";
import type { CallingProcess } from "./support/calling-files.ts";
import { decisionPlatform, profile, text } from "./support/decision-file-platform.ts";

/** What one answer tells of `steps`: the names, `null` for a step without one, and why the others have none. */
const told = async (service: DefinitionStepNameService, ...steps: Parameters<ReturnType<DefinitionStepNameService["forAnswer"]>["stepNames"]>[0]) =>
  (await service.forAnswer().stepNames(steps)).map((step) => "name" in step ? step.name : step.unknown);

/** The identity that the kernel gives an instance which `call` started in `caller`. */
const called = (caller: string, call: string): string => `call:${String(Buffer.byteLength(caller))}:${caller}:${String(Buffer.byteLength(call))}:${call}:1`;

/** A file whose processes all begin with the step `Begin_<process>`, named as given, so that a test can spell one of them like another file's. */
function file(names: Readonly<Record<string, string>>, ...processes: readonly CallingProcess[]): Uint8Array {
  let xml = new TextDecoder().decode(callingFile(...processes));
  for (const [id, name] of Object.entries(names)) xml = xml.replace(`id="${id}"`, `id="${id}" name="${name}"`);
  return text(xml);
}

/** `Order` calls `Check` of another file, which calls `Inner` of its own file and `Score` of a third one. */
async function platform() {
  const { deployment, artifacts, definitions } = decisionPlatform();
  const deploy = async (bytes: Uint8Array) => {
    const result = await deployment.deploy({ bytes, decisionFiles: [], sourceId: "s", semanticProfile: profile.id, expectedSha256: undefined, asVersion: null });
    assert.equal(result.status, "deployed", JSON.stringify(result.diagnostics));
  };
  await deploy(file({ Score_S: "Score begins" }, { id: "Score" }));
  await deploy(file({ Check_S: "Check begins", Inner_S: "Inner &amp; begins" }, { id: "Check", calls: ["Inner", "Score"] }, { id: "Inner" }));
  await deploy(file({ Order_S: "Order begins", Order_C0: "Check the credit" }, { id: "Order", calls: ["Check"] }));
  await deploy(file({ Check_S: "A newer name" }, { id: "Check" }));
  const [order, check, score] = await Promise.all(["Order", "Check", "Score"].map(async (processId) => (await definitions.get({ processId, version: 1 }))!));
  const reported: DiagnosedFailure[] = [];
  const state = { reads: 0, isAway: false, nowMs: 0 };
  const store = { ...artifacts, get: async (digest: string) => {
    state.reads += 1;
    if (state.isAway) throw new Error("the store is away");
    return await artifacts.get(digest);
  } };
  const made = (over: Readonly<{ artifacts?: typeof store; waitMs?: number }> = {}) =>
    new DefinitionStepNameService({ repository: definitions, artifacts: store, nowMs: () => state.nowMs, reportFailure: (failure) => { reported.push(failure); }, ...over });
  const step = (processInstanceId: string, elementId: string, definition = order!) => ({ definition, hostingProcessInstanceId: "o", processInstanceId, elementId });
  return { definitions, artifacts, state, reported, made, step, store, order: order!, check: check!, score: score! };
}

const inCheck = called("o", "Order_C0");
const inInner = called(inCheck, "Check_C0");
const inScore = called(inCheck, "Check_C1");

test("a step has the name of the file that its process came with, through every call, and a file is read once", async () => {
  const { made, step, state, reported } = await platform();
  const service = made();
  const steps = [step("o", "Order_S"), step("o", "Order_C0"), step("o", "Order_E"), step("o", "Gone"), step(inCheck, "Check_S"), step(inInner, "Inner_S"), step(inScore, "Score_S")];
  const names = ["Order begins", "Check the credit", null, null, "Check begins", "Inner & begins", "Score begins"];
  assert.deepEqual(await told(service, ...steps), names);
  assert.deepEqual(await told(service, ...steps.toReversed()), names.toReversed());
  assert.deepEqual([state.reads, reported], [3, []]);
});

test("a called step never gets the name that its caller's file has for the same identifier", async () => {
  const { made, step } = await platform();
  assert.deepEqual(await told(made(), step(inCheck, "Order_S"), step(called("other", "Order_C0"), "Check_S"), step(called("o", "Order_C9"), "Order_S")), [null, "lost", "lost"]);
});

test("of a version stored before its calls were, only the steps of its own file can be told", async () => {
  const { made, step, definitions, check } = await platform();
  const registered = definitions.registeredProcesses.bind(definitions);
  definitions.registeredProcesses = async (reference) => ({ ...(await registered(reference))!, calls: null });
  const inOwnFile = called("o", "Check_C0");
  assert.deepEqual(await told(made(), step(inOwnFile, "Inner_S", check), step(called("o", "Check_C1"), "Score_S", check), step(inCheck, "Check_S"), step("o", "Order_S")),
    ["Inner & begins", "lost", "lost", "Order begins"]);
});

test("another file under the number of a version gives no name, and the file is found where it was stored again", async () => {
  const { made, step, definitions, order } = await platform();
  const elsewhere = { ...order, source: { ...order.source, sha256: "f".repeat(64) } };
  assert.deepEqual(await told(made(), step("o", "Order_S", elsewhere), step(inCheck, "Check_S", elsewhere)), ["lost", "lost"]);
  await definitions.allocateNext(order, null, [], 2);
  const get = definitions.get.bind(definitions);
  definitions.get = async (reference) => reference.processId === "Order" && reference.version === 1 ? null : await get(reference);
  assert.deepEqual(await told(made(), step("o", "Order_S"), step(inCheck, "Check_S")), ["Order begins", "lost"]);
});

test("a damaged file is reported once and takes no other name away, and it is not read again for ten minutes", async () => {
  const { made, step, state, reported, artifacts, store, check } = await platform();
  const service = made({ artifacts: { ...store, get: async (digest: string) => {
    state.reads += 1;
    return digest === check.source.sha256 ? null : await artifacts.get(digest);
  } } });
  const look = async () => await told(service, step(inCheck, "Check_S"), step("o", "Order_S"));
  assert.deepEqual([await look(), await look()], [["lost", "Order begins"], ["lost", "Order begins"]]);
  assert.deepEqual([state.reads, reported.map(({ diagnosis }) => diagnosis)], [2, [FailureDiagnosis.StepNamesUnreadable]]);
  state.nowMs = 10 * 60_000;
  await look();
  assert.deepEqual([state.reads, reported.length], [3, 1]);
});

test("a store that is away is reported once for each time and asked again only after ten seconds, and what was read stays", async () => {
  const { made, step, state, reported } = await platform();
  const service = made();
  const look = async () => await told(service, step("o", "Order_S"), step(inCheck, "Check_S"));
  state.isAway = true;
  assert.deepEqual([await look(), await look()], [["notYet", "notYet"], ["notYet", "notYet"]]);
  assert.deepEqual([state.reads, reported.length], [2, 1]);
  state.isAway = false;
  state.nowMs = 9_999;
  assert.deepEqual([await look(), state.reads], [["notYet", "notYet"], 2]);
  state.nowMs = 10_000;
  assert.deepEqual(await look(), ["Order begins", "Check begins"]);
  state.isAway = true;
  assert.deepEqual([await told(service, step(inScore, "Score_S"), step("o", "Order_S")), reported.length], [["notYet", "Order begins"], 2]);
});

test("a list waits no longer than its time, and what was read meanwhile is there for the next look", { timeout: 20_000 }, async (context) => {
  const { made, step, store, check } = await platform();
  const { promise: slow, resolve } = Promise.withResolvers<void>();
  const service = made({ waitMs: 20, artifacts: { ...store, get: async (digest: string) => {
    if (digest === check.source.sha256) {
      // The time of the look is over only now, when the first file is read, however long that took.
      context.mock.timers.tick(20);
      await slow;
    }
    return await store.get(digest);
  } } });
  context.mock.timers.enable({ apis: ["setTimeout"] });
  const look = async () => await told(service, step("o", "Order_S"), step(inCheck, "Check_S"), step(inScore, "Score_S"));
  assert.deepEqual(await look(), ["Order begins", "notYet", "notYet"]);
  resolve();
  // No look waits or asks the store until all is read, as the one before ran out of its time.
  let names = await look();
  for (; names.includes("notYet"); names = await look()) {
    context.signal.throwIfAborted();
    await setImmediate();
  }
  assert.deepEqual(names, ["Order begins", "Check begins", "Score begins"]);
});

test("one answer waits two seconds in all for a silent store, and for ten seconds no other one waits at all", { timeout: 20_000 }, async (context) => {
  const { made, step, state, store } = await platform();
  const service = made({ artifacts: { ...store, get: async (digest: string) => {
    state.reads += 1;
    return state.isAway ? await new Promise<never>(() => {}) : await store.get(digest);
  } } });
  assert.deepEqual(await told(service, step("o", "Order_S")), ["Order begins"]);
  state.isAway = true;
  context.mock.timers.enable({ apis: ["setTimeout"] });
  const answer = service.forAnswer();
  const first = answer.stepNames([step(inCheck, "Check_S")]);
  context.mock.timers.tick(2_000);
  assert.deepEqual(await first, [{ unknown: "notYet" }]);
  // The clock stands still from here, so whatever waited would never answer.
  assert.deepEqual(await answer.stepNames([step(inScore, "Score_S")]), [{ unknown: "notYet" }]);
  assert.deepEqual(await told(service, step(inCheck, "Check_S"), step("o", "Order_S")), ["notYet", "Order begins"]);
  state.nowMs = 10_000;
  const later = told(service, step(inCheck, "Check_S"));
  context.mock.timers.tick(2_000);
  assert.deepEqual(await later, ["notYet"]);
});
