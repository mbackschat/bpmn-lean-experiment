/**
 * Event definitions the BPMN 2.0.2 tables do not list for their position (`UnlistedTrigger`, `UnlistedThrow`), and Event
 * Sub-Processes without a triggered start, read from BPMN under every catalog profile's own relations and refused at
 * admission there, whatever the profile selects (AD7). The reader carries each form; no profile can admit one.
 */
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { readdirSync } from "node:fs";
import { test } from "node:test";

import { kernelAdmission, readCaseSource } from "./kernel-program.ts";

const profiles = readdirSync(new URL("../../../profiles/", import.meta.url), { withFileTypes: true })
  .filter((entry) => entry.isDirectory()).map((entry) => entry.name);

const definitions = (body: string): Uint8Array => new TextEncoder().encode(`<?xml version="1.0" encoding="UTF-8"?>
<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:xsi="http://www.w3.org/2001/XMLSchema-instance"
  id="Definitions_Unlisted" targetNamespace="urn:bpmn-lean:test:unlisted">
<bpmn:message id="M" name="M"/>
<bpmn:process id="Process_Unlisted" isExecutable="true">${body}</bpmn:process></bpmn:definitions>`);

/** `S -> X -> E`, `X` being `node`. */
const through = (node: string): string => `<bpmn:startEvent id="S"/>${node}<bpmn:endEvent id="E"/>
  <bpmn:sequenceFlow id="f1" sourceRef="S" targetRef="X"/><bpmn:sequenceFlow id="f2" sourceRef="X" targetRef="E"/>`;
/** `S -> E`, with `start` and `end` the definitions of each. */
const direct = (start: string, end: string): string => `<bpmn:startEvent id="S">${start}</bpmn:startEvent>
  <bpmn:endEvent id="E">${end}</bpmn:endEvent><bpmn:sequenceFlow id="f1" sourceRef="S" targetRef="E"/>`;
/** A User Task `X` with a boundary `B` carrying `definitions`, which leads to its own End. */
const attached = (definitions: string): string => through(`<bpmn:userTask id="X"/>`) +
  `<bpmn:boundaryEvent id="B" attachedToRef="X">${definitions}</bpmn:boundaryEvent><bpmn:endEvent id="BE"/>
  <bpmn:sequenceFlow id="fb" sourceRef="B" targetRef="BE"/>`;
/** `S -> E` beside an Event Sub-Process holding `starts`, each leading to its own End. */
const handler = (...starts: string[]): string => direct("", "") +
  `<bpmn:subProcess id="H" triggeredByEvent="true">${starts.map((start, index) =>
    `${start.replace(/^<bpmn:startEvent/u, `<bpmn:startEvent id="HS${index}"`)}<bpmn:endEvent id="HE${index}"/>
    <bpmn:sequenceFlow id="h${index}" sourceRef="HS${index}" targetRef="HE${index}"/>`).join("")}</bpmn:subProcess>`;

const timer = `<bpmn:timerEventDefinition><bpmn:timeDuration>PT1S</bpmn:timeDuration></bpmn:timerEventDefinition>`;
const conditional = `<bpmn:conditionalEventDefinition><bpmn:condition xsi:type="bpmn:tFormalExpression">\${a}</bpmn:condition></bpmn:conditionalEventDefinition>`;
const link = `<bpmn:linkEventDefinition name="L"/>`;
const terminate = `<bpmn:terminateEventDefinition/>`;

const cases: ReadonlyArray<readonly [description: string, body: string, code: string]> = [
  ["an intermediate catch Event without a definition", through(`<bpmn:intermediateCatchEvent id="X"/>`), "event.catch.withoutDefinition"],
  ["a catch Terminate", through(`<bpmn:intermediateCatchEvent id="X">${terminate}</bpmn:intermediateCatchEvent>`), "event.catch.terminate"],
  ["a catch Timer without a time", through(`<bpmn:intermediateCatchEvent id="X"><bpmn:timerEventDefinition/></bpmn:intermediateCatchEvent>`),
    "timer.withoutTime"],
  ["a Multiple catch with a Link", through(`<bpmn:intermediateCatchEvent id="X"><bpmn:messageEventDefinition messageRef="M"/>${link}</bpmn:intermediateCatchEvent>`),
    "event.multipleDefinitions"],
  ["a process start with a Terminate", direct(terminate, ""), "start.terminate"],
  ["a process start with a Link", direct(link, ""), "start.link"],
  ["a boundary without a definition", attached(""), "boundary.withoutDefinition"],
  ["a boundary Terminate", attached(terminate), "boundary.terminate"],
  ["a boundary Link", attached(link), "boundary.link"],
  ["a Timer End Event", direct("", timer), "throw.timer"],
  ["a Conditional End Event", direct("", conditional), "throw.condition"],
  ["a Link End Event", direct("", link), "throw.link"],
  ["an intermediate Timer throw", through(`<bpmn:intermediateThrowEvent id="X">${timer}</bpmn:intermediateThrowEvent>`), "throw.timer"],
  ["an intermediate Conditional throw", through(`<bpmn:intermediateThrowEvent id="X">${conditional}</bpmn:intermediateThrowEvent>`), "throw.condition"],
  ["an Event Sub-Process whose start has no definition", handler(`<bpmn:startEvent isInterrupting="false"/>`),
    "scope.eventSubProcess.withoutTrigger"],
  ["an Event Sub-Process started by a Terminate", handler(`<bpmn:startEvent isInterrupting="false">${terminate}</bpmn:startEvent>`), "start.terminate"],
  ["an Event Sub-Process started by a Link", handler(`<bpmn:startEvent isInterrupting="false">${link}</bpmn:startEvent>`), "start.link"],
  // BPMN 2.0.2 Table 10.86: an Event Sub-Process MUST have a single start Event; the refusal does not depend on which comes first.
  ["an Event Sub-Process with a None start before a Timer start",
    handler(`<bpmn:startEvent/>`, `<bpmn:startEvent isInterrupting="false">${timer}</bpmn:startEvent>`), "start.subProcessCombination"],
  ["an Event Sub-Process with a Timer start before a None start",
    handler(`<bpmn:startEvent isInterrupting="false">${timer}</bpmn:startEvent>`, `<bpmn:startEvent/>`), "start.subProcessCombination"],
];

async function admission(body: string, profile: string) {
  const bytes = definitions(body);
  const sha256 = createHash("sha256").update(bytes).digest("hex");
  return kernelAdmission(await readCaseSource({ relativePath: "inline.bpmn", bytes, sha256, overlay: null }, profile));
}

test("the profile catalog is read", () => assert.ok(profiles.length >= 3, profiles.join(", ")));

for (const [description, body, code] of cases) {
  test(`${description} is refused as ${code} under every profile`, async () => {
    for (const profile of profiles) assert.deepEqual(await admission(body, profile), { status: "rejected", refusal: code }, profile);
  });
}

test("an Event Sub-Process without a start Event is refused under every profile", async () => {
  // Without a start it declares no `isInterrupting` and reads as interrupting, so a profile that refuses an interrupting
  // Event Sub-Process at a level without outflow refuses the program for that first; every other profile names the
  // missing trigger.
  const refusals = new Set<string>();
  for (const profile of profiles) {
    const admitted = await admission(handler(), profile);
    assert.equal(admitted.status, "rejected", profile);
    refusals.add((admitted as { refusal: string }).refusal);
  }
  assert.ok(refusals.has("scope.eventSubProcess.withoutTrigger"), [...refusals].join(", "));
  assert.deepEqual([...refusals].filter((code) => code !== "scope.eventSubProcess.withoutTrigger" && code !== "profile.abnormalScopeEnd.withoutOutflow"), []);
});
