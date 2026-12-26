/**
 * Flow forms BPMN 2.0.2 forbids, read from BPMN under every catalog profile's own relations. Six of them pinned CIB
 * deploys and runs as themselves (CIB-EXT-0053..0057): each is refused at admission under a profile that does not select
 * its relation and admitted under one that does. A Sequence Flow that is not immediate and a Mixed Gateway that does not
 * both merge and split CIB never reads (CIB-LIM-0073, CIB-LIM-0069): they are refused under every profile. Each form has
 * a control that differs from it only in the forbidden fact and is admitted under every profile, so the fact alone
 * decides.
 */
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { readdirSync, readFileSync } from "node:fs";
import { test } from "node:test";

import { kernelAdmission, profileKernelOptions, readCaseSource } from "./kernel-program.ts";

const profileRoot = new URL("../../../profiles/", import.meta.url);
const profiles = readdirSync(profileRoot, { withFileTypes: true }).filter((entry) => entry.isDirectory()).map((entry) => entry.name);

/** Whether `profile` selects the register relation `relation`. */
function selects(profile: string, relation: string): boolean {
  const document = JSON.parse(readFileSync(new URL(`${profile}/profile.json`, profileRoot), "utf8")) as { bpmn?: { relationships?: string[] } };
  return document.bpmn?.relationships?.includes(relation) ?? false;
}

/** A process body, or one written for the condition language of the profile's evaluator. */
type Form = string | ((profile: string) => string);

const definitions = (body: string): Uint8Array => new TextEncoder().encode(`<?xml version="1.0" encoding="UTF-8"?>
<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:xsi="http://www.w3.org/2001/XMLSchema-instance"
  id="Definitions_Forbidden" targetNamespace="urn:bpmn-lean:test:forbidden">
<bpmn:message id="M" name="M"/><bpmn:process id="Process_Forbidden" isExecutable="true">${body}</bpmn:process></bpmn:definitions>`);

const flow = (id: string, source: string, target: string, attributes = ""): string =>
  `<bpmn:sequenceFlow id="${id}" sourceRef="${source}" targetRef="${target}" ${attributes}/>`;

/** The condition `a` in the language the profile's evaluator reads, so the condition itself is admitted. */
const conditionOf = (profile: string): string => profileKernelOptions(profile).evaluator === "juel"
  ? `<bpmn:conditionExpression xsi:type="bpmn:tFormalExpression">\${a}</bpmn:conditionExpression>`
  : `<bpmn:conditionExpression xsi:type="bpmn:tFormalExpression" language="urn:bpmn-lean:expression:simple-boolean:v1">isPresent(a)</bpmn:conditionExpression>`;

/** `S -> X -> E`, the User Task `X` leaving through the conditioned `f2`, and through `f3` to `E2` when `sibling`. */
const conditionedFrom = (sibling: boolean) => (profile: string): string => `<bpmn:startEvent id="S"/><bpmn:userTask id="X"/>
  <bpmn:endEvent id="E"/>${sibling ? `<bpmn:endEvent id="E2"/>${flow("f3", "X", "E2")}` : ""}${flow("f1", "S", "X")}
  <bpmn:sequenceFlow id="f2" sourceRef="X" targetRef="E">${conditionOf(profile)}</bpmn:sequenceFlow>`;

/** `S -> X -> E`; `last` replaces the End `E`. */
const through = (last = `<bpmn:endEvent id="E"/>`, attributes = ""): string =>
  `<bpmn:startEvent id="S"/><bpmn:userTask id="X"/>${last}${flow("f1", "S", "X")}${flow("f2", "X", "E", attributes)}`;

/** `S -> Y -> E`, `Y` a Sub-Process `YS -> YT`, which ends at `YE` when `ended`. */
const subProcess = (ended: boolean): string => `<bpmn:startEvent id="S"/><bpmn:endEvent id="E"/>
  <bpmn:subProcess id="Y"><bpmn:startEvent id="YS"/><bpmn:userTask id="YT"/>${flow("y1", "YS", "YT")}
    ${ended ? `<bpmn:endEvent id="YE"/>${flow("y2", "YT", "YE")}` : ""}</bpmn:subProcess>${flow("f1", "S", "Y")}${flow("f2", "Y", "E")}`;

/** `S -> X -> E` beside the catching Link `C` of `L` leading to `E2`; `entered` adds the flow `fc` from `X` into `C`. */
const linked = (entered: boolean): string => `${through()}<bpmn:intermediateCatchEvent id="C"><bpmn:linkEventDefinition name="L"/>
  </bpmn:intermediateCatchEvent><bpmn:endEvent id="E2"/>${flow("fe", "C", "E2")}${entered ? flow("fc", "X", "C") : ""}`;

/** `S -> X -> E`, `X` with the Timer boundary Event `B`, which leads to `E` when `leaving`. */
const timed = (leaving: boolean): string => `${through()}<bpmn:boundaryEvent id="B" attachedToRef="X">
  <bpmn:timerEventDefinition><bpmn:timeDuration xsi:type="bpmn:tFormalExpression">PT1S</bpmn:timeDuration></bpmn:timerEventDefinition>
  </bpmn:boundaryEvent>${leaving ? flow("fb", "B", "E") : ""}`;

/** `S -> X -> E` beside the None throw `T` that `X` also leads to, which leads to `E` when `leaving`. */
const thrown = (leaving: boolean): string => `${through()}<bpmn:intermediateThrowEvent id="T"/>${flow("ft", "X", "T")}
  ${leaving ? flow("te", "T", "E") : ""}`;

/** The Message start `O -> E` beside the start `S`, which also leads to `E` when `leaving`. */
const unled = (leaving: boolean): string => `<bpmn:startEvent id="S"/><bpmn:startEvent id="O"><bpmn:messageEventDefinition messageRef="M"/></bpmn:startEvent>
  <bpmn:endEvent id="E"/>${flow("f1", "O", "E")}${leaving ? flow("f2", "S", "E") : ""}`;

/** `S -> X -> E` beside `also`. */
const beside = (also: string): string => `${through()}${also}`;
/** The None throw `T -> E`, which nothing here enters. */
const unentered = `<bpmn:intermediateThrowEvent id="T"/>${flow("te", "T", "E")}`;

/** `S -> G`, the Parallel Gateway `G` of `direction` leading to `E` and, when `split`, also to `E2`. */
const gated = (split: boolean, direction = ""): string => `<bpmn:startEvent id="S"/>
  <bpmn:parallelGateway id="G" ${direction}/><bpmn:endEvent id="E"/>${flow("f1", "S", "G")}${flow("f2", "G", "E")}
  ${split ? `<bpmn:endEvent id="E2"/>${flow("f3", "G", "E2")}` : ""}`;

/** A form BPMN 2.0.2 forbids, its control, its refusal code, and the relation under which a profile admits it, if any. */
type Case = readonly [description: string, forbidden: Form, control: Form, code: string, admittedBy: string | null];

const cases: ReadonlyArray<Case> = [
  ["a conditioned flow that is its Activity's only outgoing flow", conditionedFrom(false), conditionedFrom(true),
    "flow.soleConditionalOutflow", "CIB-EXT-0053"],
  ["a start Event no flow leaves", unled(false), unled(true), "start.withoutOutflow", "CIB-EXT-0054"],
  ["a boundary Event no flow leaves", timed(false), timed(true), "event.withoutOutflow", "CIB-EXT-0054"],
  ["an intermediate Event no flow leaves", thrown(false), thrown(true), "event.withoutOutflow", "CIB-EXT-0054"],
  ["a process level with a start Event and no End Event", through(`<bpmn:userTask id="E"/>`), through(), "start.withoutEnd", "CIB-EXT-0055"],
  ["a Sub-Process with a start Event and no End Event", subProcess(false), subProcess(true), "start.withoutEnd", "CIB-EXT-0055"],
  ["a catching Link a flow enters", linked(true), linked(false), "link.catchWithIncoming", "CIB-EXT-0056"],
  ["a Gateway that neither merges nor splits", gated(false), gated(true), "gateway.neitherMergeNorSplit", "CIB-EXT-0057"],
  ["an End Event no flow enters", beside(`<bpmn:endEvent id="E2"/>`), beside(`<bpmn:endEvent id="E2"/>${flow("f3", "X", "E2")}`),
    "event.withoutInflow", null],
  ["an intermediate Event no flow enters", beside(unentered), beside(`${unentered}${flow("f3", "X", "T")}`), "event.withoutInflow", null],
  ["a Sequence Flow that is not immediate", through(undefined, `isImmediate="false"`), through(undefined, `isImmediate="true"`),
    "flow.notImmediate", null],
  ["a Mixed Gateway with one incoming flow", gated(true, `gatewayDirection="Mixed"`), gated(true, `gatewayDirection="Diverging"`),
    "source.gatewayDirection", null],
];

async function admission(form: Form, profile: string) {
  const bytes = definitions(typeof form === "string" ? form : form(profile));
  const sha256 = createHash("sha256").update(bytes).digest("hex");
  return kernelAdmission(await readCaseSource({ relativePath: "inline.bpmn", bytes, sha256, overlay: null }, profile));
}

test("the profile catalog is read", () => assert.ok(profiles.length >= 3, profiles.join(", ")));

for (const [description, forbidden, control, code, admittedBy] of cases) {
  const where = admittedBy === null ? "under every profile" : `unless the profile selects ${admittedBy}`;
  test(`${description} is read and refused as ${code} ${where}, and its control is admitted under every profile`, async () => {
    const answers = new Set<string>();
    for (const profile of profiles) {
      const admitted = admittedBy !== null && selects(profile, admittedBy);
      answers.add(String(admitted));
      assert.deepEqual(await admission(forbidden, profile), admitted ? { status: "accepted" } : { status: "rejected", refusal: code }, profile);
      assert.deepEqual(await admission(control, profile), { status: "accepted" }, `${profile} control`);
    }
    // The catalog holds a profile on each side of a relation that admits the form, or the case shows only one reading.
    assert.deepEqual([...answers].sort(), admittedBy === null ? ["false"] : ["false", "true"]);
  });
}
