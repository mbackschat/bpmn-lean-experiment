/** The steps that are due and wait: one instance's reading, and what the list of incidents tells of them, an entry for each instance. */
import assert from "node:assert/strict";
import test from "node:test";

import {
  awaitedCallsTold,
  awaitedStepsNamed,
  decodePublicIncidentSnapshot,
  decodePublicInstanceWaitingSteps,
  decodeWaitingStepsReading,
  instanceWaitingStepsPath,
  matchInstanceWaitingStepsPath,
  publicWaitingSteps,
  waitingInstancesShown,
  waitingStepsNotKnown,
  waitingStepsTold,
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
const runs = (...elementIds: string[]) => elementIds.map((id, index) => run(id, index + 1));
type Step = WaitingStepsReading["steps"][number];
const waits = (elementId: string, minute: number): Step => ({ occurrence: run(elementId), dueAt: at(minute), cause: "calls" });
const follows = (elementId: string, minute: number): Step => ({ occurrence: run(elementId), dueAt: at(minute), cause: "earlierDates", follows: run("Remind") });
const places = (elementId: string, minute: number): Step => ({ occurrence: run(elementId), dueAt: at(minute), cause: "freePlace", follows: run("Remind"), followsDueAt: at(40) });
const signals = (elementId: string, minute: number): Step => ({ occurrence: run(elementId), dueAt: at(minute), cause: "earlierSignals" });
const reading = (over: Partial<WaitingStepsReading> = {}): WaitingStepsReading =>
  ({ steps: [waits("Remind", 12)], moreSteps: 0, awaitedCalls: runs("Book"), moreAwaitedCalls: 0, ...over });
const without = (over: Partial<WaitingStepsReading>): WaitingStepsReading => reading({ awaitedCalls: [], ...over });
const numbered = <Item>(count: number, item: (number: string) => Item): Item[] => Array.from({ length: count }, (_, index) => item(String(1000 + index)));
const named = (entry: NonNullable<ReturnType<typeof publicWaitingSteps>>["instances"][number]) =>
  entry.cause === "calls" ? [entry.awaitedSteps.map(({ occurrence }) => occurrence.elementId), entry.moreAwaitedCalls] : entry.cause;

test("a reading of one instance is read as it is written, and nothing beside it", () => {
  const written = reading({ steps: [waits("Remind", 12), follows("Close", 13), signals("Tell", 13)], awaitedCalls: [{ ...run("Book"), role: "job" }, run("Ship")], moreSteps: 3, moreAwaitedCalls: 2 });
  assert.equal(JSON.stringify(decodeWaitingStepsReading(structuredClone(written))), JSON.stringify(written));
  const [step] = written.steps;
  for (const damaged of [
    { ...written, extra: 1 }, { ...written, steps: [] }, { ...written, steps: [null] }, { ...written, moreSteps: -1 }, { ...written, moreAwaitedCalls: 0.5 },
    { ...written, steps: numbered(waitingStepsTold + 1, () => step) }, { ...written, steps: [waits("Remind", 13), waits("Close", 12)] },
    { ...written, awaitedCalls: numbered(awaitedCallsTold + 1, (number) => run(`C${number}`)) }, { ...written, awaitedCalls: [{ ...run("Book"), role: "other" }] },
    { ...written, steps: [{ ...step, dueAt: "2026-12-31T09:12:00Z" }] }, { ...written, steps: [{ ...step, occurrence: { elementId: "Remind" } }] },
    { steps: written.steps, moreSteps: 0, awaitedCalls: written.awaitedCalls },
  ]) {
    assert.throws(() => decodeWaitingStepsReading(damaged), JSON.stringify(damaged).slice(0, 200));
  }
});

test("each step says why it waits, and no cause takes what belongs to another", () => {
  const written = without({ steps: [follows("Close", 13), signals("Tell", 14), places("Ask", 15)] });
  assert.equal(JSON.stringify(decodeWaitingStepsReading(structuredClone(written))), JSON.stringify(written));
  const [dates, told, place] = written.steps;
  const { cause: _cause, ...unsaid } = waits("Remind", 12);
  for (const wrong of [
    { ...waits("Remind", 12), follows: run("Remind") }, { ...told, follows: run("Remind") }, { ...dates, follows: undefined }, { ...dates, follows: { ...run("Remind"), elementId: "" } },
    { ...dates, cause: "earlierSignals" }, { ...told, cause: "earlierDates" }, { ...told, cause: "other" }, unsaid,
    { ...place, cause: "earlierDates" }, { ...dates, cause: "freePlace" }, { ...place, followsDueAt: "2026-12-31T09:12:00Z" },
  ]) {
    assert.throws(() => decodeWaitingStepsReading(reading({ steps: [wrong as Step] })), JSON.stringify(wrong));
  }
  // A step that waits for calls needs a call to be told of.
  for (const damaged of [without({ steps: [waits("Remind", 12)] }), without({ steps: [signals("Tell", 14)], moreAwaitedCalls: 1 })]) {
    assert.throws(() => decodeWaitingStepsReading(damaged), JSON.stringify(damaged));
  }
});

test("an entry tells why the step due first waits, and counts all others", () => {
  for (const [step, why] of [[follows("Close", 12), { cause: "earlierDates", follows: { occurrence: run("Remind") } }],
    [places("Close", 12), { cause: "freePlace", follows: { occurrence: run("Remind") }, followsDueAt: at(40) }], [signals("Close", 12), { cause: "earlierSignals" }]] as const) {
    const told = publicWaitingSteps([{ hostingInstance: hosting("order-1"), reading: reading({ steps: [step, waits("Later", 20)], moreSteps: 2 }) }])!;
    assert.deepEqual(told.instances, [{ ...why, hostingInstance: hosting("order-1"), occurrence: run("Close"), dueAt: at(12), moreSteps: 3 }]);
    assert.deepEqual(decodePublicIncidentSnapshot({ incidents: [], waitingSteps: structuredClone(told) }).waitingSteps, told);
    const [entry] = told.instances;
    for (const wrong of [
      { ...entry, awaitedSteps: [{ occurrence: run("Book") }] }, { ...entry, moreAwaitedCalls: 0 }, { ...entry, cause: "calls" }, { ...entry, cause: "other" },
      why.cause !== "earlierSignals" ? { ...entry, follows: undefined } : { ...entry, follows: { occurrence: run("Remind") } },
    ]) {
      assert.throws(() => decodePublicIncidentSnapshot({ incidents: [], waitingSteps: { ...told, instances: [wrong] } }), JSON.stringify(wrong).slice(0, 200));
    }
  }
});

test("each instance has one entry, that of the step due first first, with a few of the steps it waits for and the count of the other runs", () => {
  assert.equal(publicWaitingSteps([{ hostingInstance: hosting("order-1"), reading: undefined }]), null);
  const told = publicWaitingSteps([
    { hostingInstance: hosting("order-2"), reading: reading({ steps: [waits("Later", 30)] }) },
    { hostingInstance: hosting("order-1"), mayBeOver: true, reading: reading({ steps: [waits("First", 10), signals("Second", 11)], moreSteps: 3, awaitedCalls: runs("A", "B", "C", "D", "E"), moreAwaitedCalls: 7 }) },
  ]);
  assert.deepEqual(told?.instances.map(({ hostingInstance, occurrence, moreSteps, mayBeOver }) => [hostingInstance.processInstanceId, occurrence.elementId, moreSteps, mayBeOver ?? false]),
    [["order-1", "First", 4, true], ["order-2", "Later", 0, false]]);
  assert.deepEqual(told?.instances.map(named), [[["A", "B", "C"].slice(0, awaitedStepsNamed), 5 - awaitedStepsNamed + 7], [["Book"], 0]]);
  assert.deepEqual([told?.moreInstances, told?.notKnown, told?.moreNotKnown], [0, [], 0]);
  // A step is named once however often it runs, and its other runs are counted.
  const [entry] = publicWaitingSteps([{ hostingInstance: hosting("order-1"), reading: reading({ awaitedCalls: runs("Book", "Book") }) }])!.instances;
  assert.deepEqual(named(entry!), [["Book"], 1]);
});

test("the answer about one instance says when the engine was asked, and nothing of one that was not read", () => {
  for (const answer of [{ readAt: at(30), waitingSteps: reading() }, { readAt: at(30), waitingSteps: null }, { readAt: at(30), waitingSteps: waitingStepsNotKnown }, { readAt: null, waitingSteps: null }] as const) {
    assert.deepEqual(decodePublicInstanceWaitingSteps(structuredClone(answer)), answer);
  }
  for (const damaged of [{ readAt: null, waitingSteps: reading() }, { readAt: null, waitingSteps: waitingStepsNotKnown }, { readAt: "soon", waitingSteps: null }, { readAt: at(30) }, { readAt: at(30), waitingSteps: {} }]) {
    assert.throws(() => decodePublicInstanceWaitingSteps(damaged), JSON.stringify(damaged));
  }
  assert.equal(instanceWaitingStepsPath("order/1"), "/api/v1/process-instances/order%2F1/waiting-steps");
  assert.equal(matchInstanceWaitingStepsPath("/api/v1/process-instances/order%2F1/waiting-steps"), "order/1");
  assert.equal(matchInstanceWaitingStepsPath("/api/v1/process-instances/order/execution"), null);
  assert.throws(() => matchInstanceWaitingStepsPath("/api/v1/process-instances/order/waiting-steps?x=1"));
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
    { hostingInstance: hosting("order-1"), reading: reading({ steps: [waits("First", 10)] }) },
    { hostingInstance: hosting("order-2"), reading: reading({ steps: [waits("Third", 40)] }) },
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
