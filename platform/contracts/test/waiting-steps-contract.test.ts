/** The steps that are due and wait: one instance's reading, and what the list of incidents tells of them, an entry for each instance. */
import assert from "node:assert/strict";
import test from "node:test";

import {
  awaitedCallsTold,
  awaitedStepsNamed,
  decodePublicIncidentSnapshot,
  decodeWaitingStepsReading,
  publicWaitingSteps,
  waitingInstancesShown,
  waitingStepsNotKnown,
} from "@bpmn-lean/platform-contracts";
import type { WaitingStepsReading } from "@bpmn-lean/platform-contracts";

function hosting(processInstanceId: string) {
  return {
    processInstanceId,
    definition: {
      processId: "Order", version: 1, semanticProfile: "profile", sourceOverlay: null,
      startCapabilities: { messageStarts: [], timerStarts: [] },
      source: { kind: "bpmnSource", id: "source", sha256: "a".repeat(64), byteLength: 1, declaredEncoding: null, decodedAs: "UTF-8" },
    },
  } as const;
}

const at = (minute: number): string => new Date(Date.UTC(2026, 11, 31, 9, minute)).toISOString();
const run = (elementId: string, activation = 1) => ({ processInstanceId: "order-1", elementId, activation });
const due = (elementId: string, minute: number) => ({ occurrence: run(elementId), dueAt: at(minute) });
const runs = (...elementIds: string[]) => elementIds.map((id, index) => run(id, index + 1)) as unknown as WaitingStepsReading["awaitedCalls"];
const reading = (over: Partial<WaitingStepsReading> = {}): WaitingStepsReading =>
  ({ first: due("Remind", 12), moreSteps: 0, awaitedCalls: runs("Book"), moreAwaitedCalls: 0, ...over });
const numbered = <Item>(count: number, item: (number: string) => Item): Item[] => Array.from({ length: count }, (_, index) => item(String(1000 + index)));
const named = ({ awaitedSteps, moreAwaitedCalls }: NonNullable<ReturnType<typeof publicWaitingSteps>>["instances"][number]) =>
  [awaitedSteps.map(({ occurrence }) => occurrence.elementId), moreAwaitedCalls];

test("a reading of one instance is read as it is written, and nothing beside it", () => {
  const written = reading({ awaitedCalls: [{ ...run("Book"), role: "job" }, run("Ship")], moreSteps: 3, moreAwaitedCalls: 2 });
  assert.equal(JSON.stringify(decodeWaitingStepsReading(structuredClone(written))), JSON.stringify(written));
  for (const damaged of [
    { ...written, extra: 1 }, { ...written, first: null }, { ...written, awaitedCalls: [] }, { ...written, moreSteps: -1 }, { ...written, moreAwaitedCalls: 0.5 },
    { ...written, awaitedCalls: numbered(awaitedCallsTold + 1, (number) => run(`C${number}`)) }, { ...written, awaitedCalls: [{ ...run("Book"), role: "other" }] },
    { ...written, first: { ...due("Remind", 12), dueAt: "2026-12-31T09:12:00Z" } }, { ...written, first: { ...due("Remind", 12), occurrence: { elementId: "Remind" } } },
    { first: written.first, moreSteps: 0, awaitedCalls: written.awaitedCalls },
  ]) {
    assert.throws(() => decodeWaitingStepsReading(damaged), JSON.stringify(damaged).slice(0, 200));
  }
});

test("each instance has one entry, that of the step due first first, with a few of the steps it waits for and the count of the other runs", () => {
  assert.equal(publicWaitingSteps([{ hostingInstance: hosting("order-1"), reading: undefined }]), null);
  const told = publicWaitingSteps([
    { hostingInstance: hosting("order-2"), reading: reading({ first: due("Later", 30) }) },
    { hostingInstance: hosting("order-1"), mayBeOver: true, reading: reading({ first: due("First", 10), moreSteps: 4, awaitedCalls: runs("A", "B", "C", "D", "E"), moreAwaitedCalls: 7 }) },
  ]);
  assert.deepEqual(told?.instances.map(({ hostingInstance, occurrence, moreSteps, mayBeOver }) => [hostingInstance.processInstanceId, occurrence.elementId, moreSteps, mayBeOver ?? false]),
    [["order-1", "First", 4, true], ["order-2", "Later", 0, false]]);
  assert.deepEqual(told?.instances.map(named), [[["A", "B", "C"].slice(0, awaitedStepsNamed), 5 - awaitedStepsNamed + 7], [["Book"], 0]]);
  assert.deepEqual([told?.moreInstances, told?.notKnown, told?.moreNotKnown], [0, [], 0]);
  // A step is named once however often it runs, and its other runs are counted.
  const [entry] = publicWaitingSteps([{ hostingInstance: hosting("order-1"), reading: reading({ awaitedCalls: runs("Book", "Book") }) }])!.instances;
  assert.deepEqual(named(entry!), [["Book"], 1]);
});

test("it shows as many instances as it may, those of which nothing can be told apart, and counts the rest", () => {
  const told = publicWaitingSteps([
    ...numbered(waitingInstancesShown + 2, (number) => ({ hostingInstance: hosting(`order-${number}`), reading: reading({ moreSteps: 70 }) })),
    ...numbered(waitingInstancesShown + 3, (number) => ({ hostingInstance: hosting(`bad-${number}`), reading: waitingStepsNotKnown })),
  ]);
  assert.deepEqual([told?.instances.length, told?.moreInstances, told?.notKnown.length, told?.moreNotKnown], [waitingInstancesShown, 2, waitingInstancesShown, 3]);
  const snapshot = { incidents: [], waitingSteps: told };
  assert.deepEqual(decodePublicIncidentSnapshot(structuredClone(snapshot)), snapshot);
  const alone = publicWaitingSteps([{ hostingInstance: hosting("bad"), reading: waitingStepsNotKnown }]);
  assert.deepEqual(decodePublicIncidentSnapshot({ incidents: [], waitingSteps: structuredClone(alone) }).waitingSteps, alone);
});

test("the list of incidents takes the waiting steps with their names, and refuses a list that no server writes", () => {
  const told = publicWaitingSteps([
    { hostingInstance: hosting("order-1"), reading: reading({ first: due("First", 10) }) },
    { hostingInstance: hosting("order-2"), reading: reading({ first: due("Third", 40) }) },
    { hostingInstance: hosting("order-3"), reading: waitingStepsNotKnown },
    { hostingInstance: hosting("order-4"), reading: waitingStepsNotKnown },
  ])!;
  const [first, third] = told.instances;
  assert.ok(first !== undefined && third !== undefined);
  const withNames = { ...told, instances: [{ ...first, stepName: "Remind warehouse", awaitedSteps: [{ occurrence: run("Book"), stepName: "Book carrier" }] }, third] };
  assert.deepEqual(decodePublicIncidentSnapshot({ incidents: [], waitingSteps: withNames }).waitingSteps, withNames);
  for (const [label, waitingSteps] of Object.entries({
    empty: { instances: [], moreInstances: 0, notKnown: [], moreNotKnown: 0 },
    backwards: { ...told, instances: [third, first] },
    twice: { ...told, instances: [first, first] },
    notKnownTwice: { ...told, notKnown: [told.notKnown[0], told.notKnown[0]] },
    nameless: { ...told, instances: [{ ...first, stepName: "" }] },
    noStep: { ...told, instances: [{ ...first, awaitedSteps: [] }] },
    tooManyNamed: { ...told, instances: [{ ...first, awaitedSteps: numbered(awaitedStepsNamed + 1, (number) => ({ occurrence: run(`S${number}`) })) }] },
    tooMany: { ...told, instances: numbered(waitingInstancesShown + 1, (number) => ({ ...first, hostingInstance: hosting(`order-${number}`) })) },
    tooManyNotKnown: { ...told, notKnown: numbered(waitingInstancesShown + 1, (number) => hosting(`bad-${number}`)) },
  })) {
    assert.throws(() => decodePublicIncidentSnapshot({ incidents: [], waitingSteps }), label);
  }
});
