/**
 * A chain's bookkeeping of the hand-offs it offers the population ingress (the cold audit's A1): its emit barrier waits
 * for the ingress's answer, accepted or deferred, never for room, so no Update stays in flight while the ingress is full;
 * it offers every unanswered emit in commit order, a deferral included; and a Run that hands its deferred emits back names
 * them, so exactly those are offered again, while a stale deferral from that Run leaves its emit unanswered.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import type { UnsettledEmit } from "../src/population-contract.ts";

const offers = await import(new URL("../dist/emit-offers.js", import.meta.url).href) as typeof import("../src/emit-offers.ts");
const { chainCapacity, chainRolloverDue } = await import(new URL("../dist/capacity.js", import.meta.url).href) as
  typeof import("../src/capacity.ts");

/** The emit of the commit that reached `revision`; every input here carries one command identifier, which names none. */
const emit = (revision: number, accepted = false): UnsettledEmit =>
  ({ revision, commandId: "same", held: { instanceId: "I", intents: [] }, accepted });
const revisions = (emits: readonly UnsettledEmit[]) => emits.map((held) => held.revision);

test("a deferral answers the emit barrier, and every later emit is still offered, in commit order", () => {
  const emits = [emit(1), emit(2), emit(3)];
  assert.equal(offers.allAnswered(emits, offers.noOffers), false);
  const first = offers.offered(emits, offers.noOffers, 1, { kind: "deferred", run: "X" });
  assert.deepEqual(revisions(offers.dueOffers(first.emits, first.offers)), [2, 3], "the deferral holds back no later emit");
  const second = offers.offered(first.emits, first.offers, 2, { kind: "accepted" });
  const third = offers.offered(second.emits, second.offers, 3, { kind: "deferred", run: "X" });
  assert.ok(offers.allAnswered(third.emits, third.offers), "every emit answered, one accepted and two deferred");
  assert.deepEqual(third.emits.map((held) => held.accepted), [false, true, false], "only acceptance is carried");
});

test("a hand-back names the emits it returns, and only those are offered again, to the next Run", () => {
  const emits = [emit(1), emit(2)];
  let state = offers.offered(emits, offers.noOffers, 1, { kind: "deferred", run: "X" });
  state = offers.offered(state.emits, state.offers, 2, { kind: "deferred", run: "X" });
  // Run X accepted the first before it rolled over, so it hands back the second only.
  const handed = offers.handedBack(state.offers, { run: "X", revisions: [2] });
  assert.deepEqual(handed.handedBack, "X");
  assert.deepEqual(revisions(offers.dueOffers(state.emits, handed)), [2]);
  const stale = offers.offered(state.emits, handed, 2, { kind: "deferred", run: "X" });
  assert.deepEqual(revisions(offers.dueOffers(stale.emits, stale.offers)), [2], "a deferral by the Run that handed it back is void");
  const next = offers.offered(stale.emits, stale.offers, 2, { kind: "deferred", run: "Y" });
  assert.ok(offers.allAnswered(next.emits, next.offers), "the next Run's deferral answers it");
});

test("a deferral of an emit still owed awaits room, and all are offered again in commit order", () => {
  const emits = [emit(1), emit(2)];
  let state = offers.offered(emits, offers.noOffers, 1, { kind: "deferred", run: "X" });
  assert.equal(offers.awaitsRoom(state.emits, offers.noOffers), false);
  assert.equal(offers.awaitsRoom(state.emits, state.offers), true);
  assert.equal(offers.awaitsRoom(state.emits.slice(1), state.offers), false, "it was settled");
  state = offers.offered(state.emits, state.offers, 2, { kind: "deferred", run: "X" });
  assert.deepEqual(revisions(offers.dueOffers(state.emits, offers.offeredAgain(state.offers))), [1, 2]);
});

test("a chain that offers again by itself offers its first emit alone, and all of them once another ingress Run refuses that", () => {
  const emits = [emit(1, true), emit(2), emit(3)];
  let state = offers.offered(emits, offers.noOffers, 2, { kind: "deferred", run: "X" });
  state = offers.offered(state.emits, state.offers, 3, { kind: "deferred", run: "X" });
  const again = offers.firstAgain(state.emits, state.offers);
  assert.deepEqual([revisions(offers.dueOffers(state.emits, again)), offers.waitingAt(state.emits, again)], [[2], "X"]);
  const same = offers.offered(state.emits, again, 2, { kind: "deferred", run: "X" });
  assert.ok(offers.allAnswered(same.emits, same.offers), "they still wait there");
  const other = offers.offered(state.emits, again, 2, { kind: "earlierFirst" });
  assert.deepEqual([revisions(offers.dueOffers(other.emits, other.offers)), offers.waitingAt(other.emits, other.offers)], [[2, 3], null]);
});

test("an offer names the Run that holds the chain's others, and a Run that does not hold them is offered those first", () => {
  const emits = [emit(1), emit(2), emit(3)];
  let state = offers.offered(emits, offers.noOffers, 1, { kind: "deferred", run: "X" });
  assert.equal(offers.waitingAt(state.emits, offers.noOffers), null);
  assert.equal(offers.waitingAt(state.emits, state.offers), "X");
  state = offers.offered(state.emits, state.offers, 2, { kind: "earlierFirst" });
  assert.deepEqual([revisions(offers.dueOffers(state.emits, state.offers)), offers.waitingAt(state.emits, state.offers)], [[1, 2, 3], null]);
  state = offers.offered(state.emits, state.offers, 1, { kind: "deferred", run: "Y" });
  assert.equal(offers.waitingAt(state.emits, state.offers), "Y");
  assert.equal(offers.waitingAt(state.emits.slice(1), state.offers), null, "the one that waited settled");
});

test("a verdict for an emit that settled or was accepted meanwhile changes nothing", () => {
  const emits = [emit(1, true)];
  assert.deepEqual(offers.offered(emits, offers.noOffers, 1, { kind: "deferred", run: "X" }), { emits, offers: offers.noOffers });
  assert.deepEqual(offers.offered([], offers.noOffers, 1, { kind: "accepted" }), { emits: [], offers: offers.noOffers });
});

test("a chain Run continues as new by its Update count alone, so wakes never take it to Temporal's limit", () => {
  const usage = { historyEvents: 10, historyBytes: 0, continueAsNewSuggested: false, updates: chainCapacity.updatesPerRun, retainedPublicationBytes: 0, stepWeightBytes: 0 };
  assert.equal(chainRolloverDue(chainCapacity.updatesPerRun, usage, 1_000), true, "whatever came of the Updates");
  assert.equal(chainRolloverDue(0, { ...usage, updates: 0, historyEvents: 1_000 }, 1_000), false,
    "a Run that took nothing never rolls over for its own history, which would chain Runs without progress");
  assert.equal(chainRolloverDue(1, { ...usage, updates: 0, historyEvents: 1_000 }, 1_000), true);
});
