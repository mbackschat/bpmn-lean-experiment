import assert from "node:assert/strict";
import { test } from "node:test";

import { historyDeletionBodyByteLimit, historyDeletionChangePath, historyDeletionPath } from "@bpmn-lean/platform-contracts";
import type { HistoryDeletionWish } from "@bpmn-lean/platform-contracts";
import { recordingInternalFailures } from "@bpmn-lean/platform-contracts/testing";
import { OperationsAuthorizationPolicy } from "@bpmn-lean/platform-identity-policy";
import { HistoryDeletionHttpRoutes, HistoryDeletionService } from "@bpmn-lean/platform-operate";
import type { HistoryDeletionChange, HistoryDeletionCount, HistoryDeletionRepository } from "@bpmn-lean/platform-operate";

const [hour, day] = [3_600_000, 86_400_000];
const begin = Date.UTC(2027, 0, 2, 10);

/** One store behind any number of servers, each with a switch of its own. */
function installation({ canBeTurnedOn = true, counted = null as HistoryDeletionCount | null } = {}) {
  const stored: HistoryDeletionChange[] = [];
  const clock = { now: begin };
  const repository: HistoryDeletionRepository = {
    changes: async (limit) => ({ changes: stored.toReversed().slice(0, limit), nowEpochMs: clock.now }),
    add: async (change) => {
      if (stored.some(({ revision }) => revision === change.revision)) return false;
      stored.push(change);
      return true;
    },
    counted: async () => counted,
  };
  return { stored, clock, repository, service: () => new HistoryDeletionService({ repository, canBeTurnedOn }) };
}

/** The setting after each of `wishes`, an hour apart, as the hours from the beginning at which something may be deleted. */
async function startsAfter(...wishes: readonly HistoryDeletionWish[]): Promise<readonly (number | null)[]> {
  const { service, clock } = installation();
  const starts: (number | null)[] = [];
  for (const [index, wish] of wishes.entries()) {
    clock.now = begin + index * hour;
    const answer = await service().change("anna", index + 1, wish);
    assert.ok(answer.kind === "changed");
    starts.push(answer.change.deletesFromEpochMs === null ? null : (answer.change.deletesFromEpochMs - begin) / hour);
  }
  return starts;
}

const on = (defaultDays: number | null = null) => ({ isOn: true, defaultDays });
const off = (defaultDays: number | null = null) => ({ isOn: false, defaultDays });

test("turning the deletion on holds 24 hours later, and turning it off at once", async () => {
  assert.deepEqual(await startsAfter(on(), off(), on()), [24, null, 26]);
  assert.deepEqual(await startsAfter(off(5), on(5)), [null, 25]);
});

test("a default that lets more go waits 24 hours anew, and one that lets less go does not", async () => {
  assert.deepEqual(await startsAfter(on(90), on(30)), [24, 25], "shorter");
  assert.deepEqual(await startsAfter(on(), on(3_650)), [24, 25], "set where there was none");
  assert.deepEqual(await startsAfter(on(1), on(0)), [24, 25], "0 is the shortest, and not none");
  assert.deepEqual(await startsAfter(on(30), on(90), on(), on()), [24, 24, 24, 24], "longer, taken away, and the same again");
});

test("of two operators who saw the same setting the second changes nothing, and a change sent twice is made once", async () => {
  const { service, stored } = installation();
  const [one, other] = [service(), service()];
  const both = await Promise.all([one.change("anna", 1, off(90)), other.change("ben", 1, on())]);
  assert.deepEqual(both.map(({ kind }) => kind), ["changed", "conflict"]);
  assert.deepEqual(await other.change("anna", 1, off(90)), both[0], "its answer was lost");
  assert.deepEqual(await one.change("anna", 1, off(30)), { kind: "conflict" });
  assert.deepEqual([await one.change("anna", 3, on()), await one.change("ben", 1, off(90))], [{ kind: "conflict" }, { kind: "conflict" }]);
  assert.deepEqual(stored.map(({ revision, actorId, defaultDays }) => [revision, actorId, defaultDays]), [[1, "anna", 90]]);
});

test("a release that cannot delete takes a default and nobody's wish to turn the deletion on", async () => {
  const { service, stored } = installation({ canBeTurnedOn: false });
  assert.deepEqual(await service().change("anna", 1, on(90)), { kind: "notAvailable" });
  assert.equal((await service().change("anna", 1, off(90))).kind, "changed");
  assert.deepEqual(stored.map(({ isOn, deletesFromEpochMs }) => [isOn, deletesFromEpochMs]), [[false, null]]);
});

const count: HistoryDeletionCount = { countedAtEpochMs: begin, revision: 0, due: 8_400, dueSoon: 3_100, withoutDays: 4, notUnderstood: { instances: 120, versions: [{ processId: "Order", version: 4 }] }, notRead: { instances: 2, versions: [] }, notWhole: 1 };

function routes({ groups = ["operators"], deletion = installation({ counted: count }).service() as Pick<HistoryDeletionService, "read" | "change"> | null } = {}) {
  const internal = recordingInternalFailures();
  const handled = new HistoryDeletionHttpRoutes({
    actors: { resolveActor: () => ({ id: "anna", groups }) }, authorization: new OperationsAuthorizationPolicy("operators"), deletion, reportInternalFailure: internal.reporter,
  });
  const ask = async (path: string, init: RequestInit = {}) => {
    const response = await handled.handle(new Request(`http://platform.example${path}`, init));
    return response === null ? null : { status: response.status, body: await response.json() as Record<string, unknown> & { error?: { code: string } } };
  };
  const change = async (revision: number, body: string, type = "application/json") => await ask(historyDeletionChangePath(revision), { method: "PUT", body, headers: { "content-type": type } });
  return { ask, change, reports: internal.reports };
}
const code = (answer: Awaited<ReturnType<ReturnType<typeof routes>["ask"]>>) => answer && [answer.status, answer.body.error?.code];

test("the operations group reads the setting, its changes and the count, and makes a change", async () => {
  const { ask, change } = routes();
  const { countedAtEpochMs: _, ...numbers } = count;
  const counted = { ...numbers, countedAt: "2027-01-02T10:00:00.000Z" };
  assert.deepEqual(await ask(historyDeletionPath()), { status: 200, body: { deletion: { canBeTurnedOn: true, changes: [], counted } } });
  const made = { revision: 1, actorId: "anna", changedAt: "2027-01-02T10:00:00.000Z", isOn: true, defaultDays: 90, deletesFrom: "2027-01-03T10:00:00.000Z" };
  assert.deepEqual(await change(1, JSON.stringify(on(90))), { status: 200, body: made });
  assert.deepEqual(await ask(historyDeletionPath()), { status: 200, body: { deletion: { canBeTurnedOn: true, changes: [made], counted } } });
  assert.deepEqual(code(await change(1, JSON.stringify(off()))), [409, "conflict"]);
});

test("nobody else reads or changes it, and local mode says that it deletes nothing", async () => {
  const other = routes({ groups: ["clerks"] });
  assert.deepEqual([code(await other.ask(historyDeletionPath())), code(await other.change(1, JSON.stringify(on())))], [[403, "forbidden"], [403, "forbidden"]]);
  const local = routes({ deletion: null });
  assert.deepEqual([await local.ask(historyDeletionPath()), code(await local.change(1, JSON.stringify(off(1))))], [{ status: 200, body: { deletion: null } }, [409, "deletionNotAvailable"]]);
  const notYet = routes({ deletion: installation({ canBeTurnedOn: false }).service() });
  assert.deepEqual(code(await notYet.change(1, JSON.stringify(on()))), [409, "deletionNotAvailable"]);
});

test("a request that says something else is refused, and a store that fails is told and answered", async () => {
  const { ask, change, reports } = routes();
  assert.equal(await ask("/api/v1/incidents"), null);
  assert.deepEqual(code(await ask(`${historyDeletionPath()}?x=1`)), [400, "invalidRequest"]);
  assert.deepEqual(code(await ask(historyDeletionPath(), { method: "DELETE" })), [405, "methodNotAllowed"]);
  assert.deepEqual(code(await change(1, "{}")), [400, "invalidRequest"]);
  assert.deepEqual(code(await change(1, JSON.stringify(on()), "text/plain")), [415, "unsupportedMediaType"]);
  assert.deepEqual(code(await change(1, " ".repeat(historyDeletionBodyByteLimit + 1))), [413, "payloadTooLarge"]);
  assert.equal(reports.length, 0);
  const broken = routes({ deletion: { read: async () => { throw new Error("private detail"); }, change: async () => { throw new Error("private detail"); } } });
  const answers = [await broken.ask(historyDeletionPath()), await broken.change(1, JSON.stringify(off()))];
  assert.deepEqual([answers.map(code), broken.reports.length], [[[500, "internalFailure"], [500, "internalFailure"]], 2]);
  assert.doesNotMatch(JSON.stringify(answers), /private detail/u);
});
