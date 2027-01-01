/** What people add to a timer: that they are done with dates it started nothing for, and the instances they start by hand beside it. */
import assert from "node:assert/strict";
import { DatabaseSync } from "node:sqlite";
import test from "node:test";
import type { TestContext } from "node:test";

import {
  FailureDiagnosis, TimerStartWish, decodeTimerStartApiResponse, definitionVersionStartPath, definitionTimerStartDonePath, serializeDefinitionVersionStartCommand,
} from "@bpmn-lean/platform-contracts";
import { unexpectedInternalFailure } from "@bpmn-lean/platform-contracts/testing";
import { DefinitionHttpRoutes, DefinitionTimerStartHttpRoutes } from "@bpmn-lean/platform-definitions";

import { hourMs, nightly, processId, timerEngine, timerInstallation } from "./support/timer-start-platform.ts";

const beganMs = Date.parse("2027-01-01T00:00:00.000Z");

async function begin(context: TestContext) {
  const clock = { nowMs: beganMs };
  const engine = timerEngine(clock);
  const installation = await timerInstallation(context, clock);
  const platform = installation.open(installation.file, engine);
  /** The engine stands still for some hours, so that its timer passes over all dates but one. */
  const standsStill = async (hours: number): Promise<void> => {
    clock.nowMs += hours * hourMs;
    await engine.run();
    await platform.service.settle(processId);
  };
  await platform.deploy(nightly("one"));
  await engine.run();
  return { clock, engine, installation, platform, standsStill };
}

const missed = (failures: readonly string[]): number => failures.filter((failure) => failure.includes(FailureDiagnosis.TimerStartMissed)).length;

test("dates without an instance are told in the log once, are done up to the count somebody saw, and the next one opens them again", async (context) => {
  const { platform, standsStill } = await begin(context);
  await standsStill(4);
  const [skipped] = (await platform.timer(1)).notMade;
  assert.deepEqual([skipped?.reason, skipped?.count, skipped?.done], ["skipped", 3, null]);
  assert.equal(missed(platform.failures), 1);
  await standsStill(3);
  assert.deepEqual([(await platform.timer(1)).notMade[0]?.count, missed(platform.failures)], [5, 1]);
  const mark = async (count: number, actorId = "olga") => await platform.service.markDone({ processId, version: 1 }, { reason: "skipped", refusal: null, count, actorId });
  assert.equal((await mark(3)).kind, "marked");
  assert.deepEqual((await platform.timer(1)).notMade[0]?.done, { count: 3, actorId: "olga", at: new Date(beganMs + 7 * hourMs).toISOString() });
  assert.equal((await platform.repository.list(1))[0]?.marks.length, 1);
  assert.equal((await mark(5)).kind, "marked");
  assert.equal((await mark(4, "otto")).kind, "marked", "fewer dates than are done already");
  assert.deepEqual([(await platform.timer(1)).notMade[0]?.done?.count, (await platform.timer(1)).notMade[0]?.done?.actorId], [5, "olga"]);
  assert.equal((await mark(6)).kind, "otherCount");
  assert.equal((await platform.service.markDone({ processId, version: 1 }, { reason: "answerLost", refusal: null, count: 1, actorId: "olga" })).kind, "otherCount");
  assert.equal((await platform.service.markDone({ processId, version: 2 }, { reason: "skipped", refusal: null, count: 1, actorId: "olga" })).kind, "notFound");
  await standsStill(1);
  assert.equal(missed(platform.failures), 1, "a date that started its instance opens nothing");
  await standsStill(2);
  assert.deepEqual([(await platform.timer(1)).notMade[0]?.count, missed(platform.failures)], [6, 2]);
});

test("a timer with open dates comes first in the list, and one whose dates are done does not", async (context) => {
  const { platform, standsStill } = await begin(context);
  await platform.deploy(nightly("other", undefined, "Another"));
  await standsStill(4);
  const order = async (): Promise<readonly string[]> => (await platform.list()).map((timer) => timer.processId);
  assert.deepEqual(await order(), [processId, "Another"]);
  await platform.service.markDone({ processId, version: 1 }, { reason: "skipped", refusal: null, count: 3, actorId: "olga" });
  assert.deepEqual(await order(), ["Another", processId]);
});

test("the marks end with the counts they were made of: at a timer that began anew every date is open", async (context) => {
  const { clock, installation, platform, standsStill } = await begin(context);
  await standsStill(5);
  await platform.service.markDone({ processId, version: 1 }, { reason: "skipped", refusal: null, count: 4, actorId: "olga" });
  const empty = timerEngine(clock);
  await installation.open(`${installation.file}.other`, empty).deploy(nightly("one"), TimerStartWish.Held);
  const anew = installation.open(installation.file, empty);
  await anew.service.settle(processId);
  assert.deepEqual((await anew.repository.ofProcess(processId)).timers[0]?.marks, []);
  await anew.change(1, TimerStartWish.Active, (await anew.timer(1)).revision);
  await empty.run();
  clock.nowMs += 3 * hourMs;
  await empty.run();
  await anew.service.settle(processId);
  assert.deepEqual((await anew.timer(1)).notMade.map(({ count, done }) => [count, done]), [[2, null]]);
});

test("the operations group marks dates as done, and is told when the counts are others", async (context) => {
  const { platform, standsStill } = await begin(context);
  await standsStill(4);
  const send = async (body: unknown, operator: { actorId: string } | null = { actorId: "olga" }) => {
    const routes = new DefinitionTimerStartHttpRoutes({ timers: platform.service, operator: () => operator, reportInternalFailure: unexpectedInternalFailure });
    const response = await routes.handle(new Request(`http://test${definitionTimerStartDonePath(processId, 1)}`, {
      method: "POST", body: JSON.stringify(body), headers: { "content-type": "application/json" },
    }));
    assert.ok(response !== null);
    return { status: response.status, answer: decodeTimerStartApiResponse(await response.json()) };
  };
  const done = { reason: "skipped", refusal: null, count: 3 };
  assert.equal((await send(done, null)).status, 403);
  assert.equal((await send({ ...done, count: 0 })).status, 400);
  const tooMany = await send({ ...done, count: 9 });
  assert.deepEqual([tooMany.status, "error" in tooMany.answer && tooMany.answer.error.message], [409, "The counts of this timer began anew meanwhile. Nothing was marked as done."]);
  const { status, answer } = await send(done);
  assert.deepEqual([status, "timerStart" in answer && answer.timerStart.notMade[0]?.done?.actorId], [200, "olga"]);
});

test("a version replaced before the update that brought the timers can still be started by hand", async (context) => {
  const { clock, engine, installation, platform } = await begin(context);
  await platform.deploy(nightly("two"));
  const file = installation.backup(installation.file);
  const before = new DatabaseSync(file);
  before.exec("DROP TABLE definition_starts_by_hand; DROP TABLE definition_timer_start_marks; DROP TABLE definition_timer_starts; PRAGMA user_version = 9");
  before.close();
  const updated = installation.open(file, engine);
  assert.deepEqual((await updated.list()).map(({ version }) => version), [2]);
  const routes = new DefinitionHttpRoutes(updated.deployment, updated.starts, { operator: () => ({ actorId: "olga" }), maxSourceBytes: 1_048_576, reportInternalFailure: unexpectedInternalFailure, actorId: () => "olga" });
  for (const version of [1, 2]) {
    const response = await routes.handle(new Request(`http://test${definitionVersionStartPath(processId, version, "by-hand")}`, {
      method: "PUT", body: Uint8Array.from(serializeDefinitionVersionStartCommand({ initialVariables: [] })), headers: { "content-type": "application/json" },
    }));
    assert.equal(response?.status, 201, `version ${version}`);
  }
  assert.equal(clock.nowMs, beganMs);
  assert.equal((await updated.timer(2)).lastStartByHand?.actorId, "olga");
});

test("a version that only a timer starts can be started by hand, which is told with who asked and leaves its next date", async (context) => {
  const { clock, engine, platform } = await begin(context);
  await platform.service.settle(processId);
  const { nextDueAt } = await platform.timer(1);
  const routes = new DefinitionHttpRoutes(platform.deployment, platform.starts, { operator: () => ({ actorId: "olga" }), maxSourceBytes: 1_048_576, reportInternalFailure: unexpectedInternalFailure, actorId: () => "olga" });
  const start = async (startId: string): Promise<number | undefined> => (await routes.handle(new Request(`http://test${definitionVersionStartPath(processId, 1, startId)}`, {
    method: "PUT", body: Uint8Array.from(serializeDefinitionVersionStartCommand({ initialVariables: [] })), headers: { "content-type": "application/json" },
  })))?.status;
  assert.equal(await start("one"), 201);
  clock.nowMs += 1_000;
  assert.equal(await start("one"), 200, "the same start again");
  const timer = await platform.timer(1);
  assert.deepEqual(timer.lastStartByHand, { state: "started", processInstanceId: JSON.stringify([processId, 1, "one"]), actorId: "olga", at: new Date(beganMs).toISOString() });
  assert.equal(timer.nextDueAt, nextDueAt);
  await platform.change(1, TimerStartWish.Held, 1);
  assert.equal(await start("two"), 201, "a held timer refuses no start by hand");
  clock.nowMs += hourMs;
  assert.equal(await engine.run(), 0);
});
