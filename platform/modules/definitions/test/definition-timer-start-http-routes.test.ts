import assert from "node:assert/strict";
import test from "node:test";
import type { TestContext } from "node:test";

import {
  decodeDefinitionDeployResult, decodeTimerStartApiResponse, decodeTimerStartChangeApiResponse, decodeTimerStartListApiResponse, definitionTimerStartPath, timerStartsPath,
  withoutPerson,
} from "@bpmn-lean/platform-contracts";
import type { InPersonsTime } from "@bpmn-lean/platform-contracts";
import { recordingInternalFailures, unexpectedInternalFailure } from "@bpmn-lean/platform-contracts/testing";
import { DefinitionHttpRoutes, DefinitionTimerStartHttpRoutes } from "@bpmn-lean/platform-definitions";

import { profile } from "./support/decision-file-platform.ts";
import { hourMs, nightly, processId, timerEngine, timerInstallation } from "./support/timer-start-platform.ts";

async function begin(context: TestContext, operator: () => { actorId: string } | null = () => ({ actorId: "olga" }), inPersonsTime: InPersonsTime = withoutPerson) {
  const clock = { nowMs: Date.parse("2027-01-01T00:00:00.000Z") };
  const engine = timerEngine(clock);
  const installation = await timerInstallation(context, clock);
  const platform = installation.open(installation.file, engine, undefined, inPersonsTime);
  const routes = new DefinitionTimerStartHttpRoutes({ timers: platform.service, operator, reportInternalFailure: unexpectedInternalFailure });
  const send = async (method: string, path: string, body?: unknown): Promise<Response> => {
    const response = await routes.handle(new Request(`http://test${path}`, {
      method, ...(body === undefined ? {} : { body: JSON.stringify(body), headers: { "content-type": "application/json" } }),
    }));
    assert.ok(response !== null);
    return response;
  };
  return { clock, engine, platform, send, routes };
}

const told = async (response: Response) => decodeTimerStartChangeApiResponse(await response.json());

test("the operations group reads the timers and changes one on the revision it read", async (context) => {
  const { platform, send } = await begin(context);
  await platform.deploy(nightly("one"));
  const listed = await send("GET", timerStartsPath());
  assert.equal(listed.status, 200);
  const list = decodeTimerStartListApiResponse(await listed.json());
  assert.ok("timerStarts" in list);
  assert.deepEqual([list.more, list.timerStarts.map(({ version, state }) => [version, state])], [false, [[1, "active"]]]);
  const held = await send("PUT", definitionTimerStartPath(processId, 1), { state: "held", revision: 1 });
  assert.equal(held.status, 200);
  const answer = await told(held);
  assert.ok("timerStart" in answer);
  assert.deepEqual([answer.timerStart.state, answer.timerStart.setBy.actorId, answer.alsoHeld], ["held", "olga", []]);
});

test("a change that cannot be made says why and what to wait for", async (context) => {
  const { engine, platform, send } = await begin(context);
  await platform.deploy(nightly("one"));
  const refusal = async (version: number, state: string, revision: number): Promise<readonly [number, string]> => {
    const response = await send("PUT", definitionTimerStartPath(processId, version), { state, revision });
    const answer = await told(response);
    assert.ok("error" in answer);
    return [response.status, answer.error.message];
  };
  assert.deepEqual(await refusal(1, "held", 7), [409, "Somebody changed this timer meanwhile. Nothing was changed now."]);
  assert.equal((await refusal(2, "held", 1))[0], 404);
  engine.silent = true;
  assert.equal((await send("PUT", definitionTimerStartPath(processId, 1), { state: "held", revision: 1 })).status, 200);
  const [status, message] = await refusal(1, "active", 2);
  assert.equal(status, 409);
  assert.match(message, /engine has not confirmed yet/u);
  const { source, semanticProfile, startCapabilities } = (await platform.definitions.listVersions(processId))[0]!;
  await platform.definitions.allocateNext({ processId, source, semanticProfile, startCapabilities, sourceOverlay: null }, null, [], 0, platform.service.ofNewVersion(null, null));
  assert.match((await refusal(2, "active", 1))[1], /has not registered this version yet/u);
  engine.silent = false;
  await platform.deploy(nightly("three"));
  assert.match((await refusal(1, "held", 2))[1], /That of version 3|that of version 3/u);
});

test("a timer that had ended is not told as ended for good while the engine does not answer whether it runs again", async (context) => {
  let isImpatient = false;
  const { clock, engine, platform, send } = await begin(context, undefined,
    async (work, late) => isImpatient ? await Promise.race([work(Infinity), new Promise<void>((resolve) => { setImmediate(resolve); }).then(late)]) : await work(Infinity));
  await platform.deploy(nightly("one", "<timeDuration>PT1M</timeDuration>"));
  clock.nowMs += hourMs;
  await engine.run();
  await platform.service.settle(processId);
  const { state, revision } = await platform.timer(1);
  assert.equal(state, "finished");
  const held = async () => {
    const response = await send("PUT", definitionTimerStartPath(processId, 1), { state: "held", revision });
    const answer = await told(response);
    assert.ok("error" in answer);
    return [response.status, answer.error.code, answer.error.message, response.headers.get("retry-after")];
  };
  const unasked = [503, "engineUnanswered",
    "This timer had ended when the engine last told of it, and the engine does not answer now, so nobody can say whether it runs again. Nothing was changed. Try again in a moment.", "5"];
  const ended = [409, "conflict", "This timer has ended and starts nothing more. Nothing was changed.", null];
  assert.deepEqual(await held(), ended);
  engine.silent = true;
  assert.deepEqual(await held(), unasked, "the call of the engine failed");
  engine.silent = false;
  isImpatient = true;
  const { read } = engine.timers;
  engine.timers.read = async () => await new Promise<never>(() => undefined);
  assert.deepEqual(await held(), unasked, "the person's time was over");
  engine.timers.read = async () => { throw new TypeError("a fault"); };
  assert.deepEqual(await held(), ended, "a fault of the program ends by no waiting");
  engine.timers.read = read;
  assert.deepEqual(await held(), ended);
});

test("the timer of one version is told with the revision a change must name, and a refusal for another one leads there", async (context) => {
  const { platform, send } = await begin(context);
  await platform.deploy(nightly("one"));
  await platform.change(1, "held", 1);
  const refused = await send("PUT", definitionTimerStartPath(processId, 1), { state: "active", revision: 1 });
  assert.equal(refused.status, 409);
  const response = await send("GET", refused.headers.get("location") ?? "");
  const answer = decodeTimerStartApiResponse(await response.json());
  assert.ok("timerStart" in answer);
  assert.deepEqual([response.status, answer.timerStart.state, answer.timerStart.revision], [200, "held", 2]);
  assert.equal((await send("PUT", definitionTimerStartPath(processId, 1), { state: "active", revision: answer.timerStart.revision })).status, 200);
  assert.equal((await send("GET", definitionTimerStartPath(processId, 2))).status, 404);
});

test("the answer to a deployment tells the timer as the operations group reads it ever after", async (context) => {
  const { engine, platform } = await begin(context);
  await platform.deploy(nightly("one"));
  const { source, semanticProfile, startCapabilities } = (await platform.definitions.listVersions(processId))[0]!;
  const waiting = await platform.definitions.allocateNext({ processId, source, semanticProfile, startCapabilities, sourceOverlay: null }, null, [], 0, platform.service.ofNewVersion(null, null));
  await platform.change(1, "held", 1);
  engine.silent = true;
  const told = await platform.service.followRegistration(waiting);
  assert.deepEqual([told?.setBy.by, told?.setBy.actorId], ["operator", "olga"]);
  assert.deepEqual(told, await platform.service.get(waiting));
});

test("others than the operations group are told nothing, and a request that is no change changes nothing", async (context) => {
  const outside = await begin(context, () => null);
  assert.equal((await outside.send("GET", timerStartsPath())).status, 403);
  assert.equal((await outside.send("GET", definitionTimerStartPath(processId, 1))).status, 403);
  assert.equal((await outside.send("PUT", definitionTimerStartPath(processId, 1), { state: "held", revision: 1 })).status, 403);
  const { platform, routes, send } = await begin(context);
  await platform.deploy(nightly("one"));
  const path = definitionTimerStartPath(processId, 1);
  for (const body of [{ state: "replaced", revision: 1 }, { state: "held" }, { state: "held", revision: 0 }, { state: "held", revision: 1, force: true }]) {
    assert.equal((await send("PUT", path, body)).status, 400);
  }
  assert.equal((await send("PUT", `${path}?force=1`, { state: "held", revision: 1 })).status, 400);
  assert.equal((await send("GET", `${timerStartsPath()}?all=1`)).status, 400);
  const method = await send("DELETE", path);
  assert.deepEqual([method.status, method.headers.get("allow")], [405, "GET, PUT"]);
  assert.equal((await routes.handle(new Request(`http://test${path}`, { method: "PUT", body: "held", headers: { "content-type": "text/plain" } })))?.status, 415);
  assert.equal(await routes.handle(new Request("http://test/api/v1/definitions")), null);
  assert.equal((await platform.timer(1)).revision, 1);
});

test("a failure is reported and answered without its reason", async () => {
  const { reports, reporter: reportInternalFailure } = recordingInternalFailures();
  const routes = new DefinitionTimerStartHttpRoutes({
    timers: { list: async () => { throw new Error("secret"); }, get: async () => { throw new Error("secret"); }, change: async () => { throw new Error("secret"); }, markDone: async () => { throw new Error("secret"); } }, operator: () => ({ actorId: "olga" }), reportInternalFailure,
  });
  const response = await routes.handle(new Request(`http://test${timerStartsPath()}`));
  assert.equal(response?.status, 500);
  assert.ok(!(await response.text()).includes("secret"));
  assert.equal(reports.length, 1);
});

test("a deployment chooses the state in the part timerStart and is told the timer it got", async (context) => {
  const { platform } = await begin(context);
  const routes = new DefinitionHttpRoutes(platform.deployment, undefined as never, { operator: () => ({ actorId: "olga" }), maxSourceBytes: 1_048_576, reportInternalFailure: unexpectedInternalFailure });
  const deploy = async (timerStart: string | null, name: string) => {
    const form = new FormData();
    form.set("bpmn", new Blob([Uint8Array.from(nightly(name))], { type: "application/xml" }), "nightly.bpmn");
    if (timerStart !== null) form.set("timerStart", timerStart);
    const response = await routes.handle(new Request(`http://test/api/v1/definitions?sourceId=s&semanticProfile=${encodeURIComponent(profile.id)}`, { method: "POST", body: form }));
    assert.equal(response?.status, 201);
    const result = decodeDefinitionDeployResult(await response.json());
    assert.ok(result.status === "deployed");
    return result.timerStart;
  };
  assert.deepEqual([(await deploy("held", "one"))?.state, (await deploy(null, "two"))?.setBy.by, (await deploy("active", "three"))?.state], ["held", "inherited", "active"]);
});
