import assert from "node:assert/strict";
import { test } from "node:test";

import {
  decodeHistoryDeletionApiResponse, decodeHistoryDeletionChangeApiResponse, decodeHistoryDeletionWish, decodePublicHistoryDeletion,
  historyDeletionChangePath, historyDeletionPath, letsMoreGo, matchHistoryDeletionChangePath, matchHistoryDeletionPath, maximumCountedHistories, maximumHistoryDays,
} from "@bpmn-lean/platform-contracts";

const at = "2027-01-02T10:00:00.000Z";
const off = { revision: 2, actorId: "anna", changedAt: at, isOn: false, defaultDays: 90, deletesFrom: null };
const on = { ...off, revision: 3, isOn: true, deletesFrom: "2027-01-03T10:00:00.000Z" };
const counted = { countedAt: at, revision: 3, due: 8_400, dueSoon: maximumCountedHistories, withoutDays: 12, notUnderstood: { instances: 120, versions: [{ processId: "Order", version: 4 }] }, notRead: { instances: 2, versions: [{ processId: "Bill", version: 1 }] }, notWhole: 7 };
const answer = { deletion: { canBeTurnedOn: false, changes: [on, off], counted } };

test("the setting with its changes and the last count are read as they are, and local mode has neither", () => {
  for (const whole of [answer, { deletion: { ...answer.deletion, counted: { ...counted, notUnderstood: { instances: 1, versions: [] } } } }, { deletion: null }, { deletion: { canBeTurnedOn: true, changes: [], counted: null } }]) assert.deepEqual(decodePublicHistoryDeletion(whole), whole);
  assert.deepEqual(decodeHistoryDeletionApiResponse({ error: { code: "forbidden", message: "no" } }), { error: { code: "forbidden", message: "no" } });
  assert.deepEqual(decodeHistoryDeletionChangeApiResponse(on), on);
  for (const code of ["conflict", "deletionNotAvailable"]) assert.deepEqual(decodeHistoryDeletionChangeApiResponse({ error: { code, message: "no" } }), { error: { code, message: "no" } });
  assert.throws(() => decodeHistoryDeletionApiResponse({ error: { code: "deletionNotAvailable", message: "no" } }), TypeError);
});

test("an answer that contradicts itself is refused", () => {
  const withCount = (change: object) => ({ deletion: { ...answer.deletion, counted: { ...counted, ...change } } });
  for (const wrong of [
    {}, { deletion: {} }, { ...answer, more: 1 }, { deletion: { ...answer.deletion, canBeTurnedOn: 1 } },
    ...[[off, on], [on, { ...off, revision: 1 }], [{ ...on, deletesFrom: null }], [{ ...off, deletesFrom: at }], [{ ...off, actorId: "" }], Array.from({ length: 21 }, (_, index) => ({ ...off, revision: 30 - index }))]
      .map((changes) => ({ deletion: { ...answer.deletion, changes } })),
    withCount({ due: maximumCountedHistories + 1 }), withCount({ notWhole: -1 }), withCount({ notUnderstood: { instances: 0, versions: counted.notUnderstood.versions } }),
    withCount({ countedAt: "today" }), withCount({ notRead: 2 }), withCount({ notRead: { instances: 20, versions: Array.from({ length: 11 }, (_, index) => ({ processId: "Bill", version: index + 1 })) } }), withCount({ withoutDays: null }),
  ]) assert.throws(() => decodePublicHistoryDeletion(wrong), TypeError, JSON.stringify(wrong));
});

test("a wish names both what is wanted and the days, and no days that a model could not name", () => {
  for (const wish of [{ isOn: true, defaultDays: null }, { isOn: false, defaultDays: 0 }, { isOn: false, defaultDays: maximumHistoryDays }]) assert.deepEqual(decodeHistoryDeletionWish(wish), wish);
  for (const wrong of [null, {}, { isOn: true }, { isOn: "true", defaultDays: null }, { isOn: true, defaultDays: "90" }, { isOn: true, defaultDays: -1 }, { isOn: true, defaultDays: 1.5 }, { isOn: true, defaultDays: maximumHistoryDays + 1 }, { isOn: true, defaultDays: 1, more: 1 }]) {
    assert.throws(() => decodeHistoryDeletionWish(wrong), TypeError, JSON.stringify(wrong));
  }
});

test("a wish lets more go where it turns the deletion on or makes the default shorter, and nowhere else", () => {
  const wish = (isOn: boolean, defaultDays: number | null) => ({ isOn, defaultDays });
  for (const [before, next, expected] of [
    [wish(false, null), wish(true, null), true], [wish(true, 90), wish(true, 30), true], [wish(true, null), wish(true, 3_650), true], [wish(true, 1), wish(true, 0), true],
    [wish(true, 30), wish(true, 90), false], [wish(true, 30), wish(true, null), false], [wish(true, 30), wish(false, 0), false], [wish(false, 90), wish(false, 1), false],
  ] as const) assert.equal(letsMoreGo(before, next), expected, JSON.stringify([before, next]));
});

test("the paths take no query, and a change is named by its number", () => {
  assert.equal(matchHistoryDeletionPath(historyDeletionPath()), true);
  assert.equal(matchHistoryDeletionPath(historyDeletionChangePath(1)), false);
  assert.throws(() => matchHistoryDeletionPath(`${historyDeletionPath()}?all=1`), TypeError);
  assert.equal(matchHistoryDeletionChangePath(historyDeletionChangePath(12)), 12);
  assert.equal(matchHistoryDeletionChangePath(historyDeletionPath()), null);
  for (const wrong of ["", "0", "01", "-1", "1?x=1", "1/2", "99999999999999999999"]) assert.throws(() => matchHistoryDeletionChangePath(`${historyDeletionPath()}/changes/${wrong}`), TypeError, wrong);
});
