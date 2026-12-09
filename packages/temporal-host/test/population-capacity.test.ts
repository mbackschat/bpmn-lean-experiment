/**
 * The population ingress's stated capacities reached through the real kernel port (T48): each count is refused with
 * its own code, never first with `host.capacity.continuation`, on an ingress that carries nothing else.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { kernelProfileOptions, readKernelProgram } from "@bpmn-lean/bpmn-source";
import type { Program, State } from "@bpmn-lean/kernel";

import type { PopulationChain } from "../src/population-memory.ts";
import type { JsonValue } from "../src/port.ts";

const population = await import(new URL("../dist/population.js", import.meta.url).href) as typeof import("../src/population.ts");
const binding = await import(new URL("../dist/population-port.js", import.meta.url).href) as typeof import("../src/population-port.ts");
const timerLedger = await import(new URL("../dist/population-timers.js", import.meta.url).href) as typeof import("../src/population-timers.ts");
const { MemoryPopulation, heldChains } = await import(new URL("../dist/population-memory.js", import.meta.url).href) as
  typeof import("../src/population-memory.ts");
const { kernelPort } = await import(new URL("../dist/kernel-port.js", import.meta.url).href) as typeof import("../src/kernel-port.ts");
const { chainCapacity } = await import(new URL("../dist/capacity.js", import.meta.url).href) as typeof import("../src/capacity.ts");
const carry = await import(new URL("../dist/population-carry.js", import.meta.url).href) as typeof import("../src/population-carry.ts");
const { populationCapacity } = population;

const frame = { population: "P", config: { scheduling: "external", effectStartToCloseMs: 60_000, historyEventBudget: null }, rolloverEvents: null,
  continuationBytes: chainCapacity.continuationBytes, queryBytes: chainCapacity.queryBytes } as import("../src/population-carry.ts").IngressFrame;

const hourMs = 3_600_000;

async function program(xml: string): Promise<Program> {
  const read = await readKernelProgram({
    bytes: new TextEncoder().encode(xml), overlay: null, profile: "test-profile", limits: { maxBytes: 1_048_576, parserDeadlineMs: 1_000 },
  }, kernelProfileOptions([]));
  if (read.kind !== "read") throw new Error(`reader refused ${read.code}`);
  return kernelPort.decodeProgram(JSON.parse(JSON.stringify(read.program)) as JsonValue);
}

/** A process an unbounded hourly cycle starts, which ends at once, so no chain stays registered. */
const hourlyXml = `<?xml version="1.0" encoding="UTF-8"?>
<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:xsi="http://www.w3.org/2001/XMLSchema-instance" id="D"
  targetNamespace="urn:t">
  <bpmn:process id="Hourly" isExecutable="true">
    <bpmn:startEvent id="EveryHour"><bpmn:timerEventDefinition><bpmn:timeCycle xsi:type="bpmn:tFormalExpression">R/PT1H</bpmn:timeCycle></bpmn:timerEventDefinition></bpmn:startEvent>
    <bpmn:sequenceFlow id="f1" sourceRef="EveryHour" targetRef="E"/><bpmn:endEvent id="E"/>
  </bpmn:process>
</bpmn:definitions>`;

function resolutionOf(answered: { readonly answer: JsonValue } | { readonly refused: string }): JsonValue {
  if ("refused" in answered) throw new Error(`the ingress refused the command: ${answered.refused}`);
  return (answered.answer as { resolution: JsonValue }).resolution;
}

function hourlyPopulation(continuationBytes: number) {
  return new MemoryPopulation(binding.populationPort, kernelPort.hostView, populationCapacity.receivers,
    heldChains(new Map<string, PopulationChain<Program, State>>()), { ...frame, continuationBytes });
}

function fire(memory: ReturnType<typeof hourlyPopulation>, index: number, atMs = index * hourMs): JsonValue {
  const firing = { commandId: `fire-${String(index)}-${String(atMs)}`, deploymentId: 1, startEvent: "EveryHour", dueMs: index * hourMs };
  return resolutionOf(memory.command(firing.commandId, "timerStart", firing, firing.commandId, atMs));
}

const started = (resolution: JsonValue): boolean => (resolution as { entries?: { kind: string }[] }).entries?.[0]?.kind === "started";

// A list of consumed occurrences grew by one per firing until the continuation bound refused the 3,829th (T48); the
// bound here leaves 48 KiB beside the answer reserve, which such a list would fill within about 800 firings.
test("an hourly Timer start fired in order keeps one ledger entry, so the continuation bound never refuses it", async () => {
  const memory = hourlyPopulation(carry.answerReserve(frame) + 49_152);
  memory.deploy("d", "digest", await program(hourlyXml), 0);
  for (let index = 1; index <= 1_500; index += 1) assert.ok(started(fire(memory, index)), `firing ${String(index)}`);
  assert.equal(timerLedger.timerLedgerEntries(memory.ingress.timers), 1);
  assert.deepEqual(fire(memory, 750, 1_500 * hourMs), { kind: "rejected", code: "timer-start-occurrence-consumed" });
});

test("a firing that would list a 4,097th ledger entry is refused with the ledger's code, and one that closes the gap is not", async () => {
  const memory = hourlyPopulation(frame.continuationBytes);
  memory.deploy("d", "digest", await program(hourlyXml), 0);
  // Occurrences 3 to 4,096 were consumed while 1 and 2 were not: the start's entry and 4,094 listed occurrences.
  const above = Array.from({ length: 4_094 }, (_, index) => (index + 3) * hourMs);
  memory.ingress = { ...memory.ingress, timers: [{ deploymentId: 1, startEvent: "EveryHour", watermark: null, above }] };
  assert.ok(started(fire(memory, 2, 4_100 * hourMs)), "the 4,096th entry is held");
  assert.equal(timerLedger.timerLedgerEntries(memory.ingress.timers), populationCapacity.timerOccurrences);
  assert.deepEqual(fire(memory, 4_098, 4_100 * hourMs), { kind: "rejected", code: population.timerLedgerCapacityCode });
  assert.ok(started(fire(memory, 1, 4_100 * hourMs)), "the first occurrence moves the watermark past every listed one");
  assert.equal(timerLedger.timerLedgerEntries(memory.ingress.timers), 1);
});
