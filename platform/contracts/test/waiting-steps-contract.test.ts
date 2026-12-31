/** The steps that are due and wait for a call to end: one instance's reading, and what the list of incidents tells of them over all instances. */
import assert from "node:assert/strict";
import test from "node:test";

import {
  awaitedStepsNamed,
  decodePublicIncidentSnapshot,
  decodeWaitingStepsReading,
  publicWaitingSteps,
  waitingStepsShown,
} from "@bpmn-lean/platform-contracts";
import type { WaitingStep, WaitingStepsReading } from "@bpmn-lean/platform-contracts";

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
const run = (elementId: string, processInstanceId = "order-1") => ({ processInstanceId, elementId, activation: 1 });
const due = (elementId: string, minute: number): WaitingStep => ({ occurrence: run(elementId), dueAt: at(minute) });
const reading = (over: Partial<WaitingStepsReading> = {}): WaitingStepsReading =>
  ({ awaitedCalls: [run("Book")], steps: [due("Remind", 12)], moreSteps: 0, ...over });
const listed = (entries: Parameters<typeof publicWaitingSteps>[0]) => publicWaitingSteps(entries);

test("a reading of one instance is read as it is written, and nothing beside it", () => {
  const written = reading({ awaitedCalls: [{ ...run("Book"), role: "job" }, run("Ship", "called")], moreSteps: 3 });
  assert.equal(JSON.stringify(decodeWaitingStepsReading(structuredClone(written))), JSON.stringify(written));
  for (const damaged of [
    { ...written, extra: 1 }, { ...written, steps: [] }, { ...written, steps: [due("Remind", 12), due("Remind", 13)] }, { ...written, awaitedCalls: [] }, { ...written, moreSteps: -1 },
    { ...written, steps: [{ ...due("Remind", 12), dueAt: "2026-12-31T09:12:00Z" }] }, { ...written, steps: [{ ...due("Remind", 12), occurrence: { elementId: "Remind" } }] },
    { awaitedCalls: written.awaitedCalls, steps: written.steps },
  ]) {
    assert.throws(() => decodeWaitingStepsReading(damaged), JSON.stringify(damaged));
  }
});

test("the list begins with the step that was due first, names a few of the calls it waits for and counts the others", () => {
  assert.equal(listed([{ hostingInstance: hosting("order-1"), reading: undefined }]), null);
  const calls = ["A", "B", "C", "D", "E"].map((id) => run(id)) as unknown as WaitingStepsReading["awaitedCalls"];
  const told = listed([
    { hostingInstance: hosting("order-2"), reading: reading({ steps: [due("Later", 30)] }) },
    { hostingInstance: hosting("order-1"), mayBeOver: true, reading: reading({ awaitedCalls: calls, steps: [due("First", 10), due("Third", 40)] }) },
  ]);
  assert.deepEqual(told?.steps.map(({ hostingInstance, occurrence, mayBeOver }) => [hostingInstance.processInstanceId, occurrence.elementId, mayBeOver ?? false]),
    [["order-1", "First", true], ["order-2", "Later", false], ["order-1", "Third", true]]);
  assert.equal(told?.moreSteps, 0);
  const named = ({ awaitedSteps, moreAwaitedSteps, severalCalls }: NonNullable<typeof told>["steps"][number]) =>
    [awaitedSteps.map(({ occurrence }) => occurrence.elementId), moreAwaitedSteps, severalCalls ?? false];
  assert.deepEqual(told?.steps.slice(0, 2).map(named), [[["A", "B", "C"].slice(0, awaitedStepsNamed), 5 - awaitedStepsNamed, true], [["Book"], 0, false]]);
  // Each step once, however often it was called.
  const again = { ...run("Book"), activation: 2 };
  const [entry] = listed([{ hostingInstance: hosting("order-1"), reading: reading({ awaitedCalls: [run("Book"), again] }) }])!.steps;
  assert.deepEqual(named(entry), [["Book"], 0, true]);
});

test("it shows as many as it may and counts the rest, those that the engine did not list too", () => {
  const many = Array.from({ length: waitingStepsShown }, (_, index) => due(`Step_${String(index)}`, index % 60));
  const told = listed([
    { hostingInstance: hosting("order-1"), reading: reading({ steps: many as unknown as WaitingStepsReading["steps"], moreSteps: 7 }) },
    { hostingInstance: hosting("order-2"), reading: reading({ moreSteps: 2 }) },
  ]);
  assert.deepEqual([told?.steps.length, told?.moreSteps], [waitingStepsShown, 7 + 2 + 1]);
  const snapshot = { incidents: [], waitingSteps: told };
  assert.deepEqual(decodePublicIncidentSnapshot(structuredClone(snapshot)), snapshot);
});

test("the list of incidents takes the waiting steps with their names, and refuses a list that no server writes", () => {
  const told = listed([{ hostingInstance: hosting("order-1"), reading: reading({ steps: [due("First", 10), due("Third", 40)] }) }])!;
  const [first, third] = told.steps;
  assert.ok(first !== undefined && third !== undefined);
  const named = { ...told, steps: [{ ...first, stepName: "Remind warehouse", awaitedSteps: [{ occurrence: run("Book"), stepName: "Book carrier" }] }, third] };
  assert.deepEqual(decodePublicIncidentSnapshot({ incidents: [], waitingSteps: named }).waitingSteps, named);
  for (const [label, waitingSteps] of Object.entries({
    empty: { steps: [], moreSteps: 0 },
    backwards: { ...told, steps: [third, first] },
    twice: { ...told, steps: [first, first] },
    nameless: { ...told, steps: [{ ...first, stepName: "" }] },
    noCall: { ...told, steps: [{ ...first, awaitedSteps: [] }] },
    saysNotSeveral: { ...told, steps: [{ ...first, severalCalls: false }] },
    tooMany: { moreSteps: 0, steps: Array.from({ length: waitingStepsShown + 1 }, (_, index) => ({ ...first, occurrence: run(`S${String(1000 + index)}`) })) },
  })) {
    assert.throws(() => decodePublicIncidentSnapshot({ incidents: [], waitingSteps }), label);
  }
});
