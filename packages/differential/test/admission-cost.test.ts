/**
 * What admission costs as a model grows: the calls of kernel functions one `admitAll` makes, counted by V8's precise
 * coverage, for a shape of n and of 2n elements. The count is the same in every run and on every machine, so no clock
 * decides. The server admits a program inside the Workflow that registers its deployment, where a slow admission fails the
 * Workflow Task; Lean states no cost, so this test is its only enforcer.
 *
 * Each shape is an ordinary one: exclusive choices in a row, Parallel blocks in a row, and an office process of choices
 * and Parallel blocks whose Tasks read one Property. The bound allows for work that is quadratic in the model (4 per
 * doubling) and refuses cubic work (8), which a search made anew for every pair of elements costs. The office process
 * needs 20 Tasks for the bound to notice either kept answer missing (`sourceBlock` 19 and `arrivesTwice` 6.8 against 5.4,
 * 2026-12-28).
 */
import assert from "node:assert/strict";
import { Session } from "node:inspector/promises";
import { test } from "node:test";

import { kernelProfileOptions, readKernelProgram } from "@bpmn-lean/bpmn-source";
// guard-exception(16): harness: counts the calls inside the built kernel and asserts no kernel answer.
import { decodeProgram, type Program } from "@bpmn-lean/kernel";
// guard-exception(16): harness: counts the calls inside the built kernel and asserts no kernel answer.
import { admitAll } from "@bpmn-lean/kernel/admission";

import { catalogProfiles, catalogProfile, cibCumulativeProfile } from "./kernel-program.ts";

/** The most a doubling of a shape may grow the calls of its admission. */
const bound = 6;

/** The directory of the built kernel, whose functions are the ones counted. */
const kernelDirectory = new URL(".", import.meta.resolve("@bpmn-lean/kernel")).href;

const range = (count: number): number[] => Array.from({ length: count }, (_entry, index) => index + 1);
const flow = (id: string, from: string, to: string, attributes = "", body = ""): string =>
  `<bpmn:sequenceFlow id="${id}" sourceRef="${from}" targetRef="${to}"${attributes}>${body}</bpmn:sequenceFlow>`;
const userTask = (id: string, body = ""): string => `<bpmn:userTask id="${id}">${body}</bpmn:userTask>`;
const gateway = (kind: "exclusive" | "parallel", id: string, attributes = ""): string => `<bpmn:${kind}Gateway id="${id}"${attributes}/>`;
const framed = (first: string, last: string, body: readonly string[]): string =>
  ["<bpmn:startEvent id=\"Start\"/><bpmn:endEvent id=\"End\"/>", flow("Begin", "Start", first), flow("Finish", last, "End"), ...body].join("");

/** `choices` Exclusive Gateways in a row, each passing its token to the next directly or through a User Task. */
function choicesInRow(choices: number): string {
  return framed("Choice_1", `Choice_${String(choices + 1)}`, [
    ...range(choices).flatMap((index) => {
      const [at, next, task] = [`Choice_${String(index)}`, `Choice_${String(index + 1)}`, `Task_${String(index)}`];
      return [
        gateway("exclusive", at, ` default="Default_${String(index)}"`), userTask(task), flow(`Default_${String(index)}`, at, next),
        flow(`Chosen_${String(index)}`, at, task, "",
          `<bpmn:conditionExpression xsi:type="bpmn:tFormalExpression">\${x &gt; ${String(index)}}</bpmn:conditionExpression>`),
        flow(`Done_${String(index)}`, task, next),
      ];
    }),
    gateway("exclusive", `Choice_${String(choices + 1)}`),
  ]);
}

/** `tasks` User Tasks, two in each of a row of Parallel blocks. */
function blocksInRow(tasks: number): string {
  const blocks = tasks / 2;
  return framed("Fork_1", `Join_${String(blocks)}`, range(blocks).flatMap((index) => {
    const [fork, join, left, right] = ["Fork", "Join", "Left", "Right"].map((name) => `${name}_${String(index)}`) as [string, string, string, string];
    return [
      gateway("parallel", fork), gateway("parallel", join), userTask(left), userTask(right),
      flow(`ToLeft_${String(index)}`, fork, left), flow(`ToRight_${String(index)}`, fork, right),
      flow(`FromLeft_${String(index)}`, left, join), flow(`FromRight_${String(index)}`, right, join),
      ...(index < blocks ? [flow(`Next_${String(index)}`, join, `Fork_${String(index + 1)}`)] : []),
    ];
  }));
}

/** `tasks` User Tasks, five in each of a row of steps: one, a choice of two and a Parallel block of two; two of the five read a Property. */
function officeSteps(tasks: number): string {
  const steps = tasks / 5;
  const reading = (id: string): string => userTask(id, `<bpmn:ioSpecification id="${id}_Io"><bpmn:dataInput id="${id}_In" name="Context"/>` +
    `<bpmn:inputSet id="${id}_Set"><bpmn:dataInputRefs>${id}_In</bpmn:dataInputRefs></bpmn:inputSet><bpmn:outputSet id="${id}_Out"/></bpmn:ioSpecification>` +
    `<bpmn:dataInputAssociation id="${id}_Read"><bpmn:sourceRef>Property_Context</bpmn:sourceRef><bpmn:targetRef>${id}_In</bpmn:targetRef></bpmn:dataInputAssociation>`);
  return `<bpmn:property id="Property_Context"/>${framed("Task_1_1", `Join_${String(steps)}`, range(steps).flatMap((index) => {
    const named = (name: string): string => `${name}_${String(index)}`;
    const task = (place: number): string => `Task_${String(index)}_${String(place)}`;
    return [
      userTask(task(1)), reading(task(2)), userTask(task(3)), reading(task(4)), userTask(task(5)),
      gateway("exclusive", named("Choice"), ` default="${named("Default")}"`), gateway("exclusive", named("Merge")),
      gateway("parallel", named("Fork")), gateway("parallel", named("Join")),
      flow(named("Decide"), task(1), named("Choice")),
      flow(named("Chosen"), named("Choice"), task(2), "", "<bpmn:conditionExpression xsi:type=\"bpmn:tFormalExpression\" " +
        "language=\"urn:bpmn-lean:expression:simple-boolean:v1\">isPresent(x)</bpmn:conditionExpression>"),
      flow(named("Default"), named("Choice"), task(3)),
      flow(named("Merge2"), task(2), named("Merge")), flow(named("Merge3"), task(3), named("Merge")), flow(named("Split"), named("Merge"), named("Fork")),
      flow(named("Fork4"), named("Fork"), task(4)), flow(named("Fork5"), named("Fork"), task(5)),
      flow(named("Join4"), task(4), named("Join")), flow(named("Join5"), task(5), named("Join")),
      ...(index < steps ? [flow(named("Next"), named("Join"), `Task_${String(index + 1)}_1`)] : []),
    ];
  }))}`;
}

async function programOf(body: string, profile: string): Promise<Program> {
  const relationships = catalogProfiles().find(({ id }) => id === profile)?.relationships ?? [];
  const bytes = new TextEncoder().encode("<?xml version=\"1.0\" encoding=\"UTF-8\"?><bpmn:definitions xmlns:bpmn=\"http://www.omg.org/spec/BPMN/20100524/MODEL\" " +
    "xmlns:xsi=\"http://www.w3.org/2001/XMLSchema-instance\" id=\"Definitions_Cost\" targetNamespace=\"urn:bpmn-lean:admission-cost\">" +
    `<bpmn:process id="Process_Cost" isExecutable="true">${body}</bpmn:process></bpmn:definitions>`);
  const read = await readKernelProgram({ bytes, overlay: null, profile, limits: { maxBytes: 1024 * 1024, parserDeadlineMs: 1_000 } },
    kernelProfileOptions(relationships));
  assert.ok(read.kind !== "refused", `the reader refused the shape: ${JSON.stringify(read)}`);
  const decoded = decodeProgram(read.program);
  assert.ok(decoded.ok, `the kernel decoded no program: ${JSON.stringify(decoded)}`);
  return decoded.value;
}

/** The calls of kernel functions the admission of `program` makes. */
async function admissionCalls(session: Session, program: Program): Promise<number> {
  await session.post("Profiler.startPreciseCoverage", { callCount: true, detailed: false });
  admitAll(program);
  const { result } = await session.post("Profiler.takePreciseCoverage");
  await session.post("Profiler.stopPreciseCoverage");
  return result.filter(({ url }) => url.startsWith(kernelDirectory)).flatMap(({ functions }) => functions)
    .reduce((sum, { ranges }) => sum + (ranges[0]?.count ?? 0), 0);
}

const shapes = [
  { name: "choices in a row", shape: choicesInRow, size: 20, profile: cibCumulativeProfile() },
  { name: "Parallel blocks in a row", shape: blocksInRow, size: 20, profile: catalogProfile([], ["CIB-OP-0016"]) },
  { name: "office steps that read data", shape: officeSteps, size: 20, profile: catalogProfile([], ["CIB-OP-0016"]) },
];

for (const { name, shape, size, profile } of shapes) {
  test(`doubling ${name} grows the admission's calls by at most ${String(bound)}`, async (t) => {
    const programs = [await programOf(shape(size), profile), await programOf(shape(2 * size), profile)] as const;
    const session = new Session();
    session.connect();
    try {
      await session.post("Profiler.enable");
      const once = await admissionCalls(session, programs[0]);
      const twice = await admissionCalls(session, programs[1]);
      t.diagnostic(`${String(once)} calls at ${String(size)}, ${String(twice)} at ${String(2 * size)}: ${(twice / once).toFixed(2)}`);
      assert.ok(once > 1_000, `only ${String(once)} calls were counted, so the count sees no admission`);
      assert.ok(twice <= bound * once, `${String(once)} calls at ${String(size)} became ${String(twice)} at ${String(2 * size)}, ` +
        `${(twice / once).toFixed(2)} times as many, over the bound of ${String(bound)}`);
    } finally {
      session.disconnect();
    }
  });
}
