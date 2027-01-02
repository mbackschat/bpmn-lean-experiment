/**
 * The units of one step the host runs the kernel for (`chainCapacity.closureUnits`): past them no step fits what an input may
 * publish, so the host refuses it there with that bound's code instead of having the kernel run it to the end first, which
 * can outlast the time Temporal gives a Workflow Task.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import type { JsonValue } from "../src/port.ts";
import { wireProgram } from "./fixtures/boundary-sequence.ts";
import { flows, model, timer } from "./fixtures/service-tasks.ts";

const { kernelPort } = await import(new URL("../dist/kernel-port.js", import.meta.url).href) as typeof import("../src/kernel-port.ts");
const { populationPort } = await import(new URL("../dist/population-port.js", import.meta.url).href) as typeof import("../src/population-port.ts");
const { chainCapacity } = await import(new URL("../dist/capacity.js", import.meta.url).href) as typeof import("../src/capacity.ts");
const { appendJournal, lastInputBytes, openLog } = await import(new URL("../dist/publication.js", import.meta.url).href) as typeof import("../src/publication.ts");

const manual = (id: string): string => `<bpmn:manualTask id="${id}"/>`;
const link = (kind: "Throw" | "Catch"): string =>
  `<bpmn:intermediate${kind}Event id="${kind}"><bpmn:linkEventDefinition name="on"/></bpmn:intermediate${kind}Event>`;
/** Two processes that never come to rest, the second through a Link Event. */
const cycling = [manual("A"), manual("B"), flows(["Start", "A"], ["A", "B"], ["B", "A"])];
const cycle = await model(...cycling);
const linked = await model(manual("A"), link("Throw"), link("Catch"), flows(["Start", "A"], ["A", "Throw"], ["Catch", "A"]));

/** `program` with a budget of `closureSteps` units of its own. */
const budgeted = (program: JsonValue, closureSteps: number) => {
  const read = structuredClone(program) as { options: { bounds: { closureSteps: number } } };
  read.options.bounds.closureSteps = closureSteps;
  return kernelPort.decodeProgram(read as unknown as JsonValue);
};
const started = (program: JsonValue, closureSteps: number) =>
  kernelPort.step(budgeted(program, closureSteps), null, kernelPort.decodeStimulus({ kind: "start", commandId: "start", instanceId: "I", variables: [], at: 0 }).input);
const byHost = { committed: false, rejected: false, outcome: "unsupported", code: "host.capacity.publicationBatch", capacity: true };
const byKernel = { ...byHost, code: "closure-bound", capacity: false };

test("a step past the host's units is refused as one that outgrows its publication", async () => {
  assert.deepEqual(started(cycle, chainCapacity.closureUnits + 1), byHost);
  const timed = await wireProgram("message", [], cycling.join(""), null, { starting: timer("PT1S") });
  const request = { startEvent: "Start", instanceId: "I", variables: [], businessKey: null, trigger: null, issuer: null };
  assert.deepEqual(populationPort.populationStart(budgeted(timed, chainCapacity.closureUnits + 1), request, 0),
    { kind: "failed", failure: populationPort.capacityFailure("host.capacity.publicationBatch") });
});

test("a program's own lower budget stays the kernel's refusal", () => {
  assert.deepEqual(started(cycle, chainCapacity.closureUnits), byKernel);
});

test("a program with a Link Event keeps its whole budget, since a Link Event publishes nothing", () => {
  assert.deepEqual(started(linked, chainCapacity.closureUnits + 1), byKernel);
});

test("no step of so many units would fit what an input may publish, each transition as short as one can be", () => {
  const shortest = { cause: "", element: null, started: [], ended: [] } as never;
  const before = openLog({ revision: 0, sourceTypes: [] });
  const log = appendJournal(before, "", Array.from({ length: chainCapacity.closureUnits }, () => shortest));
  assert.ok(lastInputBytes(before, log).all > chainCapacity.inputPublicationBytes);
});
