/** When another attempt may begin: what holds a place, and how many questions count against the engine while it is slow, silent, or silent about some. */
import assert from "node:assert/strict";
import { test } from "node:test";

import { RecoveryPlaces } from "../dist/recovery-places.js";

const ordinary = () => ({ places: 4 });

/** Begins as many as there is room for. */
function fill(places: RecoveryPlaces, group: ReturnType<typeof ordinary>, nowMs: number) {
  const begun = [];
  while (places.hasRoom(group, nowMs)) begun.push(places.begin(group, "item", nowMs));
  return begun;
}

test("an attempt leaves its place after half a second, and twice as many as there are places count", () => {
  const places = new RecoveryPlaces(100);
  const group = ordinary();
  assert.deepEqual([fill(places, group, 0).length, fill(places, group, 499).length, fill(places, group, 500).length, fill(places, group, 1_499).length], [4, 0, 4, 0]);
  assert.equal(places.inPlace("item", 999), 4);
  assert.equal(places.inPlace("item", 1_000), 0);
});

test("while none is answered one more begins each second, so that silent ones do not hide that the engine answers others", () => {
  const places = new RecoveryPlaces(100);
  const group = ordinary();
  fill(places, group, 0);
  fill(places, group, 500);
  const begunAt = [];
  for (let now = 501; now <= 4_500; now += 1) for (const _ of fill(places, group, now)) begunAt.push(now);
  assert.deepEqual(begunAt, [1_500, 2_500, 3_500, 4_500]);
});

test("the next one begins at once after the last was answered, though as many count as may, and after an older one it does not", () => {
  const places = new RecoveryPlaces(100);
  const group = ordinary();
  fill(places, group, 0);
  const older = fill(places, group, 500).at(-1)!;
  const [last] = fill(places, group, 1_500);
  assert.equal(places.hasRoom(group, 1_600), false);
  places.end(last!, true);
  const [next] = fill(places, group, 1_600);
  assert.ok(next !== undefined);
  places.end(older, false);
  const other = places.begin(group, "item", 1_650);
  places.end(other, false);
  assert.equal(places.hasRoom(group, 1_700), false, "one without an answer makes no room");
});

test("an attempt counts no longer once two that began after it were answered, and not before", () => {
  const places = new RecoveryPlaces(100);
  const group = ordinary();
  const silent = fill(places, group, 0);
  const [first, second, third] = fill(places, group, 500);
  places.end(third!, false);
  assert.equal(fill(places, group, 600).length, 1, "only the place of the one that ended is free");
  places.end(first!, true);
  assert.equal(fill(places, group, 600).length, 1);
  places.end(second!, true);
  // The four silent ones were overtaken twice now, so all the places are to be had.
  assert.equal(fill(places, group, 1_100).length, 4);
  for (const one of silent) places.end(one, false);
});

test("whether items of a kind get answers is told by the one that began last and ended or is late, not by an older one that ends later", () => {
  const places = new RecoveryPlaces(100);
  const group = ordinary();
  const [older, newer] = [places.begin(group, "item", 0), places.begin(group, "item", 5_000)];
  const other = places.begin(group, "other", 6_000);
  assert.deepEqual([places.isAnswered("item", 499), places.isAnswered("item", 500), places.isAnswered("none", 500)], [null, false, null]);
  places.end(newer, true);
  places.end(other, false);
  places.end(older, false);
  assert.deepEqual([places.isAnswered("item", 7_000), places.isAnswered("other", 7_000)], [true, false]);
  const last = places.begin(group, "item", 7_000);
  assert.deepEqual([places.isAnswered("item", 7_499), places.isAnswered("item", 7_500)], [true, false]);
  places.end(last, true);
  assert.equal(places.isAnswered("item", 15_000), true);
});

test("an engine that answers slowly and in order is never asked more than twice as many questions as there are places", () => {
  const places = new RecoveryPlaces(100);
  const group = ordinary();
  const underWay: [number, ReturnType<RecoveryPlaces["begin"]>][] = [];
  let [most, answered] = [0, 0];
  for (let now = 0; now < 60_000; now += 10) {
    while (underWay[0] !== undefined && underWay[0][0] <= now) { places.end(underWay.shift()![1], true); answered += 1; }
    for (const one of fill(places, group, now)) underWay.push([now + 1_000, one]);
    most = Math.max(most, underWay.length);
  }
  assert.ok(most <= 8 + 1, `${String(most)} questions at once`);
  assert.ok(answered >= 59 * 7, `${String(answered)} answers in a minute`);
});

test("the groups have places of their own, and no more attempts are under way than are allowed in all", () => {
  const places = new RecoveryPlaces(5);
  const [group, beside] = [ordinary(), { places: 1 }];
  const begun = fill(places, group, 0);
  assert.equal(fill(places, beside, 0).length, 1);
  assert.deepEqual([fill(places, group, 5_000).length, fill(places, beside, 5_000).length], [0, 0]);
  places.end(begun[0]!, false);
  assert.equal(fill(places, group, 5_000).length, 1);
});

test("where as many are allowed as there are places, a late one keeps its place", () => {
  const places = new RecoveryPlaces(4);
  const group = ordinary();
  fill(places, group, 0);
  assert.equal(fill(places, group, 7_000).length, 0);
});

test("it tells when time alone may make room", () => {
  const places = new RecoveryPlaces(100);
  const group = ordinary();
  assert.equal(places.nextChangeInMs(0), Infinity);
  fill(places, group, 0);
  assert.equal(places.nextChangeInMs(100), 400);
  fill(places, group, 500);
  // At 1,000 they are late and at 1,500 one more may begin.
  assert.deepEqual([places.nextChangeInMs(600), places.nextChangeInMs(1_000)], [400, 500]);
});
