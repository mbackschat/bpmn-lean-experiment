/** The steps no Worker has taken: one instance's reading, and what a list of incidents tells of them over all instances. */
import assert from "node:assert/strict";
import test from "node:test";

import {
  decodePublicIncidentSnapshot,
  decodeUntakenStepsReading,
  publicUntakenSteps,
  untakenHandlersShown,
} from "@bpmn-lean/platform-contracts";
import type { UntakenSteps, UntakenStepsReading } from "@bpmn-lean/platform-contracts";

function hosting(processInstanceId: string, version = 1) {
  return {
    processInstanceId,
    definition: {
      processId: "Order", version, semanticProfile: "profile", sourceOverlay: null,
      startCapabilities: { messageStarts: [], timerStarts: [] },
      source: { kind: "bpmnSource", id: "source", sha256: "a".repeat(64), byteLength: 1, declaredEncoding: null, decodedAs: "UTF-8" },
    },
  } as const;
}

const at = (minute: number): string => new Date(Date.UTC(2026, 11, 28, 1, minute)).toISOString();
const ship = { protocol: "urn:p", operation: "ship" };
const own = (...elementIds: readonly [string, ...string[]]) =>
  elementIds.map((elementId) => ({ elementId, calledProcessId: null })) as unknown as UntakenSteps["elements"];
const steps = (over: Partial<UntakenSteps> = {}): UntakenSteps =>
  ({ handler: ship, reason: "notTaken", steps: 1, since: at(30), elements: own("Ship"), among: false, ...over });
const reading = (...untaken: readonly UntakenSteps[]): UntakenStepsReading => ({ known: true, untaken });
const of = (...readings: readonly (readonly [string, UntakenStepsReading | null, number?, true?])[]) =>
  publicUntakenSteps(readings.map(([id, one, version, mayBeOver]) => ({ hostingInstance: hosting(id, version), reading: one, ...(mayBeOver && { mayBeOver }) })));

test("the instances of one handler are one line: its steps, its longest wait and where to look, the longest wait first", () => {
  const told = of(
    ["a", reading(steps({ steps: 2 }), steps({ handler: null, since: at(20), elements: own("Sum") }))],
    ["b", reading(steps({ since: at(10), elements: own("Pack", "Ship"), among: true })), 2],
    ["c", reading(steps({ since: at(10), reason: "nextAttemptNotTaken" }))],
    ["d", reading(steps({ since: at(25), reason: "unanswered" }))],
  )!;
  assert.deepEqual(told.handlers.map(({ handler, reason, steps: count, instances, since, example }) => [handler?.operation ?? null, reason, count, instances, since, example.processInstanceId]), [
    ["ship", "nextAttemptNotTaken", 1, 1, at(10), "c"],
    ["ship", "notTaken", 3, 2, at(10), "b"],
    [null, "notTaken", 1, 1, at(20), "a"],
    ["ship", "unanswered", 1, 1, at(25), "d"],
  ]);
  const place = { processId: "Order", version: 2, calledProcessId: null, among: true };
  assert.deepEqual(told.handlers[1]?.places, [{ ...place, version: 1, elementId: "Ship", among: false }, { ...place, elementId: "Pack" }, { ...place, elementId: "Ship" }]);
  assert.deepEqual([told.handlers[1]?.morePlaces, told.moreHandlers, told.unknownInstances], [0, 0, 0]);
  const snapshot = { incidents: [], untakenSteps: told };
  assert.deepEqual(decodePublicIncidentSnapshot(snapshot), snapshot);
});

test("a step of a called Process is a place of its own beside the hosting Process's step of the same name", () => {
  const called = { elementId: "Ship", calledProcessId: "Delivery" };
  const told = of(["a", reading(steps({ elements: [...own("Ship"), called], among: true }))], ["b", reading(steps({ elements: [called] }))])!;
  const place = { processId: "Order", version: 1, elementId: "Ship" };
  assert.deepEqual(told.handlers[0]?.places, [{ ...place, calledProcessId: null, among: true }, { ...place, calledProcessId: "Delivery", among: false }]);
  const snapshot = { incidents: [], untakenSteps: told };
  assert.deepEqual(decodePublicIncidentSnapshot(snapshot), snapshot);
});

test("a line names three places and counts the others, and a list a hundred lines", () => {
  const places = of(["a", reading(steps({ steps: 5, elements: own("E", "D", "C", "B", "A") }))])!.handlers[0]!;
  assert.deepEqual([places.places.map(({ elementId }) => elementId), places.morePlaces], [["A", "B", "C"], 2]);
  assert.equal(untakenHandlersShown, 100);
  const many = of(["a", reading(...Array.from({ length: 103 }, (_, index) => steps({ handler: { protocol: "urn:p", operation: String(index) }, since: at(103 - index) })))])!;
  assert.deepEqual([many.handlers.length, many.moreHandlers, many.handlers[0]?.handler?.operation], [100, 3, "102"]);
  assert.deepEqual(decodePublicIncidentSnapshot({ incidents: [], untakenSteps: many }).untakenSteps, many);
  assert.throws(() => decodePublicIncidentSnapshot({ incidents: [], untakenSteps: { ...many, handlers: many.handlers.slice(1) } }), TypeError);
});

test("a line says of how many of its instances the steps may be over, and only where there are any", () => {
  const told = of(["a", reading(steps()), 1, true], ["b", reading(steps())], ["c", reading(steps(), steps({ handler: null })), 1, true])!;
  assert.deepEqual(told.handlers.map(({ instances, mayBeOverInstances }) => [instances, mayBeOverInstances]), [[3, 2], [1, 1]]);
  const snapshot = { incidents: [], untakenSteps: told };
  assert.deepEqual(decodePublicIncidentSnapshot(snapshot), snapshot);
  assert.ok(!("mayBeOverInstances" in of(["b", reading(steps())])!.handlers[0]!));
  for (const wrong of [0, 4, true]) {
    const untakenSteps = { ...told, handlers: [{ ...told.handlers[0], mayBeOverInstances: wrong }, told.handlers[1]] };
    assert.throws(() => decodePublicIncidentSnapshot({ incidents: [], untakenSteps }), TypeError);
  }
});

test("what is not known of an instance is counted and never passes for none, a reading that was never stored included", () => {
  assert.equal(of(["a", reading()]), null);
  assert.deepEqual(of(["a", reading()], ["b", null], ["c", { known: false, untaken: [] }]), { handlers: [], moreHandlers: 0, unknownInstances: 2 });
  const partly = of(["a", { known: false, untaken: [steps()] }])!;
  assert.deepEqual([partly.handlers.length, partly.unknownInstances], [1, 1]);
  assert.throws(() => decodePublicIncidentSnapshot({ incidents: [], untakenSteps: { handlers: [], moreHandlers: 0, unknownInstances: 0 } }), TypeError);
  const scripts = { ...partly.handlers[0], handler: null, reason: "unanswered" };
  assert.throws(() => decodePublicIncidentSnapshot({ incidents: [], untakenSteps: { ...partly, handlers: [scripts] } }), /must name who does not answer/u);
});

test("a reading has fixed words and exact fields", () => {
  const valid = { known: false, untaken: [steps(), steps({ handler: null, reason: "nextAttemptNotTaken" }), steps({ handler: null, reason: "notBegun" }), steps({ reason: "unanswered" }), steps({ reason: "workerLost" })] };
  assert.deepEqual(decodeUntakenStepsReading(valid), valid);
  for (const invalid of [
    null, [], { untaken: [] }, { known: 1, untaken: [] },
    ...[{ reason: "busy" }, { reason: "unanswered", handler: null }, { reason: "workerLost", handler: null }, { steps: 0 }, { since: "today" }, { elements: [] }, { elements: own("A", "A") }, { elements: ["A"] }, { elements: [{ elementId: "A" }] }, { handler: { protocol: "p" } }, { worker: "w" }]
      .map((over) => ({ known: true, untaken: [{ ...steps(), ...over }] })),
  ]) assert.throws(() => decodeUntakenStepsReading(invalid), TypeError, JSON.stringify(invalid));
});
