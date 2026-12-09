/**
 * The realistic sixteen-body parallel Multi-Instance journey that the capacity table must host (PC-QUALIFY-10), and the
 * values that size the table's witnesses. The model is PC-MI-04/05's mixed-body vehicle
 * (`scenarios/open-rows/multi-instance-sub-process/parallel.bpmn`): per body a Commercial and a Compliance User Task,
 * then the asynchronous Service Task *Validate*. The data are business-sized: sixteen invoice headers in one collection,
 * a twelve-line review record per Commercial completion and an eight-finding validation record per effect result; its
 * state peaks at 250,487 bytes once every Compliance completed (measured 2026-11-13).
 */
import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";

import { kernelProfileOptions, readKernelProgram } from "@bpmn-lean/bpmn-source";

import type { JsonValue } from "../../src/port.ts";
import type { DeploymentAnswer } from "../../src/population-contract.ts";
import type { PopulationHost, ProcessHost } from "../../src/process-port.ts";
import type { HostConfig } from "../../src/protocol.ts";

const { canonicalBytes, chainCapacity } = await import(new URL("../../dist/capacity.js", import.meta.url).href) as
  typeof import("../../src/capacity.ts");

const projectRoot = new URL("../../../../", import.meta.url);

export const str = (value: string): JsonValue => ({ kind: "string", value });
export const int = (value: number): JsonValue => ({ kind: "integer", value });
/** The value domain requires Map keys in strictly increasing order. */
export const map = (entries: readonly (readonly [string, JsonValue])[]): JsonValue =>
  ({ kind: "map", value: [...entries].sort(([a], [b]) => (a < b ? -1 : a > b ? 1 : 0)).map(([name, value]) => ({ name, value })) });
export const list = (values: readonly JsonValue[]): JsonValue => ({ kind: "list", value: values });

/**
 * A List of Strings of `lengths` ASCII characters. Every String is distinct from every other String of every pad with
 * another `salt` (use the variable's name), because the state codec writes a repeated String of 8 or more code units once
 * (`wire-codec.ts`, `internStrings`): equal pads would collapse to one table entry and neither carry their volume nor move
 * a measure by one byte per character. With the salt fixed and every length at least 8, one character more is one canonical
 * byte more in the encoded state, however many copies of the pad the state holds.
 */
export const pad = (lengths: readonly number[], salt: string): JsonValue =>
  list(lengths.map((length, index) => str(`${salt}~${String(index)}~`.padEnd(length, "x").slice(0, length))));

/** `count` variables named `${prefix}1`.., sharing `total` pad characters evenly: each within the value domain's byte bound. */
/** Binding order by name; the fixtures' names are ASCII, which orders alike by code unit and by scalar. */
const byName = (left: JsonValue, right: JsonValue): number => {
  const a = (left as Readonly<{ name: string }>).name;
  const b = (right as Readonly<{ name: string }>).name;
  return a < b ? -1 : a > b ? 1 : 0;
};

export const padVariables = (prefix: string, total: number, count: number): JsonValue[] =>
  Array.from({ length: count }, (_, index) => {
    const name = `${prefix}${String(index + 1)}`;
    return { name, value: pad(padLengths(Math.floor(total / count) + (index < total % count ? 1 : 0)), name) };
  });

/**
 * `total` characters spread over `strings` Strings, each within the value domain's 1,024-byte String bound: with the
 * count fixed, one character more is one byte more.
 */
export function padLengths(total: number, strings = 16): number[] {
  const each = Math.floor(total / strings);
  const lengths = Array.from({ length: strings }, (_, index) => each + (index < total - each * strings ? 1 : 0));
  if ((lengths[0] ?? 0) > 1_024) throw new RangeError(`${String(total)} characters exceed ${String(strings)} Strings`);
  return lengths;
}

/**
 * The knob whose measure is `target`, corrected from `start` by the measure's distance at most four times; the measure
 * rises by one per unit of the knob once every pad String is long enough to be written once (`pad`). A measure must
 * assert that every input it drives committed: a refused input leaves the state it measures one input short, and the
 * correction then converges on that shorter journey's knob.
 */
export async function exactly(target: number, measure: (knob: number) => Promise<number>, start: number): Promise<number> {
  let knob = start;
  for (let attempt = 0; attempt < 4; attempt += 1) {
    const measured = await measure(knob);
    if (measured === target) return knob;
    knob += target - measured;
  }
  throw new Error(`no knob measures ${String(target)}`);
}

export function invoiceHeader(index: number): JsonValue {
  return map([
    ["invoiceNo", str(`INV-2026-${String(100_000 + index)}`)],
    ["supplier", str(`Supplier ${String(index)} GmbH`)],
    ["currency", str("EUR")],
    ["amountCents", int(1_234_500 + index * 731)],
    ["dueDate", str("2026-12-31")],
    ["costCenter", str(`CC-${String(4_000 + index)}`)],
  ]);
}

export function reviewRecord(index: number): JsonValue {
  return map([
    ["reviewer", str(`user${String(index)}@example.test`)],
    ["verdict", str("approved-with-remarks")],
    ["remarks", str(`Checked against contract ${String(index)}; price deviation within tolerance; delivery partially confirmed by goods receipt. `.repeat(3))],
    ["address", map([["street", str(`Main Street ${String(index)}`)], ["city", str("Berlin")], ["zip", str("10115")], ["country", str("DE")]])],
    ["lines", list(Array.from({ length: 12 }, (_, line) => map([
      ["sku", str(`SKU-${String(index)}-${String(line)}-ABCDEFG`)],
      ["description", str(`Line item ${String(line)} for invoice ${String(index)}, standard delivery`)],
      ["qty", int(1 + line)], ["priceCents", int(9_990 + line * 13)], ["taxCode", str("VAT19")],
    ])))],
  ]);
}

export function validationRecord(index: number): JsonValue {
  return map([
    ["validator", str("invoice-validation-service/4.2")],
    ["checkedAt", str("2026-11-13T10:00:00Z")],
    ["score", int(87 + (index % 10))],
    ["findings", list(Array.from({ length: 8 }, (_, finding) => map([
      ["code", str(`VAL-${String(100 + finding)}`)], ["severity", str(finding % 3 === 0 ? "warning" : "info")],
      ["message", str(`Rule ${String(finding)} evaluated on invoice ${String(index)}: amounts, tax identifiers and bank details consistent with master data.`)],
    ])))],
  ]);
}

export const instanceId = "Instance_1";
const occurrence = (elementId: string, activation: number) => ({ processInstanceId: instanceId, elementId, activation });

export const completeTask = (commandId: string, elementId: string, activation: number, values: readonly JsonValue[] = []): JsonValue =>
  ({ kind: "command", commandId, occurrence: occurrence(elementId, activation), action: { kind: "completeUserTask", values } });

/** The effect result of body `activation`'s *Validate* in the Activity's result form, as a stimulus. */
export const validated = (commandId: string, activation: number, outputs: readonly JsonValue[]): JsonValue =>
  ({ kind: "effectResult", commandId, occurrence: occurrence("ServiceTask_Validate", activation), outcome: { kind: "success", outputs } });

/**
 * The phases of the parallel journey over `bodies` bodies; `extra` start variables travel with the collection, and
 * `status` is what each Commercial completion writes.
 */
export function parallelJourney(bodies: number, invoices: readonly JsonValue[], extra: readonly JsonValue[] = [],
  status: (body: number) => JsonValue = reviewRecord): Readonly<{
  start: JsonValue; commercial: JsonValue[]; compliance: JsonValue[]; results: JsonValue[]; publish: JsonValue;
}> {
  return {
    start: {
      kind: "start", commandId: "s-start", instanceId,
      // The wire contract orders a binding list's names (#152), and `extra` may sort among the fixed ones.
      variables: [{ name: "invoices", value: list(invoices) }, { name: "note", value: str("Quarter-end batch; four-eyes review required.") },
        { name: "quorum", value: int(99) }, ...extra].sort(byName),
    },
    commercial: Array.from({ length: bodies }, (_, body) =>
      completeTask(`c-com-${String(body + 1)}`, "UserTask_Commercial", body + 1, [{ name: "status", value: status(body + 1) }])),
    compliance: Array.from({ length: bodies }, (_, body) => completeTask(`c-cmp-${String(body + 1)}`, "UserTask_Compliance", body + 1)),
    results: Array.from({ length: bodies }, (_, body) =>
      validated(`e-${String(body + 1)}`, body + 1, [{ name: "result", value: validationRecord(body + 1) }])),
    publish: completeTask("c-publish", "UserTask_Publish", 1),
  };
}

/** The realistic journey: sixteen bodies over sixteen invoice headers. */
export const realisticJourney = (extra: readonly JsonValue[] = []) =>
  parallelJourney(16, Array.from({ length: 16 }, (_, body) => invoiceHeader(body + 1)), extra);

async function profileOptions(profile: string) {
  const document = JSON.parse(await readFile(new URL(`profiles/${profile}/profile.json`, projectRoot), "utf8")) as
    Readonly<{ bpmn?: Readonly<{ relationships?: readonly string[] }> }>;
  return kernelProfileOptions(document.bpmn?.relationships ?? []);
}

/** The kernel program of `bytes` under the CIB Seven profile the multi-instance and cycle scenarios use, in wire form. */
export async function cibProgram(bytes: Uint8Array): Promise<JsonValue> {
  const read = await readKernelProgram({
    bytes, overlay: null, profile: "cibseven-2.2.0", limits: { maxBytes: 4 * 1_048_576, parserDeadlineMs: 5_000 },
  }, await profileOptions("cibseven-2.2.0"));
  if (read.kind !== "read") throw new Error(`reader refused ${read.code}`);
  return JSON.parse(JSON.stringify(read.program)) as JsonValue;
}

export async function scenarioProgram(relativePath: string): Promise<JsonValue> {
  return cibProgram(await readFile(new URL(relativePath, projectRoot)));
}

export const parallelModel = "scenarios/open-rows/multi-instance-sub-process/parallel.bpmn";
export const innerBoundaryModel = "scenarios/open-rows/multi-instance-sub-process/parallel-inner-boundary.bpmn";
export const automaticLoopModel = "scenarios/open-rows/cycle-compositions/automatic-loop.bpmn";

const service = (id: string, inputs: readonly string[]) => `<bpmn:serviceTask id="${id}" implementation="urn:bpmn-lean:effect:probe-v1"
      camunda:delegateExpression="\${bpmnLeanEffectHandler}" camunda:asyncBefore="true"><bpmn:extensionElements><camunda:inputOutput>
      ${inputs.map((name) => `<camunda:inputParameter name="${name}">\${${name}}</camunda:inputParameter>`).join("")}
      <camunda:outputParameter name="answer">\${result}</camunda:outputParameter></camunda:inputOutput></bpmn:extensionElements></bpmn:serviceTask>`;

/**
 * A model sized for the byte witnesses: User Tasks *Fill1*..*Fill`fills`* in sequence, whose completions write process
 * variables; then the Service Task *Send*, whose effect request carries the variables `inputs`; then the User Task
 * *Final* and, after it, a Script Task whose comment of `scriptPad` characters sizes the program (it never runs before
 * the witnesses end).
 */
export function sizingModel(fills: number, inputs: readonly string[], scriptPad: number): Uint8Array {
  const tasks = Array.from({ length: fills }, (_, index) => `Fill${String(index + 1)}`);
  const chain = ["Start", ...tasks, "Send", "Final", "Script", "End"];
  const flows = chain.slice(1).map((target, index) => `<bpmn:sequenceFlow id="f${String(index)}" sourceRef="${chain[index]!}" targetRef="${target}"/>`);
  return new TextEncoder().encode(`<?xml version="1.0" encoding="UTF-8"?>
<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:camunda="http://camunda.org/schema/1.0/bpmn"
  id="D" targetNamespace="urn:bpmn-lean:test:capacity">
  <bpmn:process id="Capacity" isExecutable="true">
    <bpmn:startEvent id="Start"/>
    ${tasks.map((id) => `<bpmn:userTask id="${id}"/>`).join("\n    ")}
    ${service("Send", inputs)}
    <bpmn:userTask id="Final"/>
    <bpmn:scriptTask id="Script" scriptFormat="javascript"><bpmn:script>// ${"p".repeat(scriptPad)}
</bpmn:script></bpmn:scriptTask>
    <bpmn:endEvent id="End"/>
    ${flows.join("\n    ")}
  </bpmn:process>
</bpmn:definitions>`);
}

/**
 * A model that leaves one more open wait with every completion of the User Task *Arm*: a parallel split sends one token
 * to a one-hour Timer catch (`timer`) or to the asynchronous Service Task *Effect* (`effect`), and one back to *Arm*.
 * A collection holds at most 32 members, so a Multi-Instance body cannot count past the pending-Activity bound.
 */
export function armingModel(wait: "timer" | "effect"): Uint8Array {
  const waiting = wait === "timer"
    ? `<bpmn:intermediateCatchEvent id="Wait"><bpmn:timerEventDefinition><bpmn:timeDuration xsi:type="bpmn:tFormalExpression">PT1H</bpmn:timeDuration></bpmn:timerEventDefinition></bpmn:intermediateCatchEvent>`
    : service("Wait", []);
  return new TextEncoder().encode(`<?xml version="1.0" encoding="UTF-8"?>
<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:xsi="http://www.w3.org/2001/XMLSchema-instance"
  xmlns:camunda="http://camunda.org/schema/1.0/bpmn" id="D" targetNamespace="urn:bpmn-lean:test:capacity-arming">
  <bpmn:process id="Arming" isExecutable="true">
    <bpmn:startEvent id="Start"/>
    <bpmn:exclusiveGateway id="Merge"/>
    <bpmn:userTask id="Arm"/>
    <bpmn:parallelGateway id="Split"/>
    ${waiting}
    <bpmn:endEvent id="Waited"/>
    <bpmn:sequenceFlow id="f1" sourceRef="Start" targetRef="Merge"/>
    <bpmn:sequenceFlow id="f2" sourceRef="Merge" targetRef="Arm"/>
    <bpmn:sequenceFlow id="f3" sourceRef="Arm" targetRef="Split"/>
    <bpmn:sequenceFlow id="f4" sourceRef="Split" targetRef="Wait"/>
    <bpmn:sequenceFlow id="f5" sourceRef="Wait" targetRef="Waited"/>
    <bpmn:sequenceFlow id="f6" sourceRef="Split" targetRef="Merge"/>
  </bpmn:process>
</bpmn:definitions>`);
}

/** Process variables `names`, each a pad of `characters` characters. */
/**
 * A success outcome of exactly the effect-result bound plus `extra` canonical bytes: five pads move it by five bytes a
 * character, and the `result` String tops the nearest size below the bound up to it.
 */
export function effectOutcomeAtBound(extra: number): JsonValue {
  const outcome = (characters: number, top = 0): JsonValue => ({
    kind: "success",
    outputs: [...["r1", "r2", "r3", "r4", "r5"].map((name) => ({ name, value: pad(padLengths(characters), name) })),
      { name: "result", value: str(`ok${"k".repeat(top)}`) }],
  });
  const below = Math.floor((chainCapacity.effectResultBytes - canonicalBytes(outcome(0))) / 5);
  const sized = outcome(below, chainCapacity.effectResultBytes - canonicalBytes(outcome(below)) + extra);
  assert.equal(canonicalBytes(sized), chainCapacity.effectResultBytes + extra);
  return sized;
}

export const sizingVariables = (names: readonly string[], characters: number): JsonValue[] =>
  names.map((name) => ({ name, value: pad(padLengths(characters), name) }));

/**
 * The continuation witness's model and inputs: a program exactly at its own bound, a state grown by four completions,
 * and a fifth completion that adds a fixed variable and the variable `last` of `knob` characters, which decides the
 * carried argument while the state stays below its own bound.
 */
export async function continuationCase(): Promise<Readonly<{
  program: JsonValue; inputs: readonly JsonValue[]; last: (knob: number) => JsonValue;
}>> {
  const programOf = async (scriptPad: number) => cibProgram(sizingModel(5, [], scriptPad));
  const program = await programOf(chainCapacity.programBytes - canonicalBytes(await programOf(0)));
  assert.equal(canonicalBytes(program), chainCapacity.programBytes);
  const fill = (index: number) => completeTask(`fill-${String(index)}`, `Fill${String(index)}`, 1,
    sizingVariables([`v${String(index)}a`, `v${String(index)}b`, `v${String(index)}c`], 15_000));
  return {
    program,
    inputs: [{ kind: "start", commandId: "s", instanceId, variables: sizingVariables(["a", "b", "c"], 15_000) },
      fill(1), fill(2), fill(3), fill(4)],
    last: (knob) => completeTask("fill-5", "Fill5", 1, [...sizingVariables(["fixed"], 15_000), { name: "last", value: pad(padLengths(knob), "last") }]),
  };
}

/**
 * The largest knob whose last input `commits`: one character more is one carried byte more, so its successor carries
 * exactly the continuation bound.
 */
export async function continuationKnob(commits: (knob: number) => Promise<boolean>, above = 15_500): Promise<number> {
  let low = 0;
  let high = above;
  assert.ok(await commits(low) && !await commits(high));
  while (high - low > 1) {
    const middle = Math.floor((low + high) / 2);
    if (await commits(middle)) low = middle;
    else high = middle;
  }
  return low;
}

const handoffDocument = (body: string, messages = "") => new TextEncoder().encode(`<?xml version="1.0" encoding="UTF-8"?>
<definitions xmlns="http://www.omg.org/spec/BPMN/20100524/MODEL" id="Definitions" targetNamespace="urn:capacity:handoff">
  <signal id="Signal_Go" name="go" />${messages}${body}
</definitions>`);

/** The hand-off witness's programs; `watcher`, `ticker` and `thrower` are emitter variants, `collector` a receiver variant. */
export interface HandoffPrograms {
  readonly emitter: JsonValue;
  readonly watcher: JsonValue;
  readonly ticker: JsonValue;
  readonly thrower: JsonValue;
  readonly receiver: JsonValue;
  readonly collector: JsonValue;
}

/**
 * The hand-off witness's programs (#138): *Emitter* throws the Signal *go* each time its User Task *Task* completes and
 * loops back to it; *Watcher* throws *go* once *Task* completes while a parallel branch waits for the Message *watch* at
 * *Watch*; *Ticker* throws *go* each time its Timer *Tick* fires and loops back to it; *Thrower* throws *go* as it starts
 * and then holds its User Task *Held*; *Receiver* waits for *go*; *Collector* waits for *go* again each time it catches it,
 * so its *Catch* activation counts the Signals it received.
 */
export function handoffPrograms(): Promise<HandoffPrograms> {
  handoffRead ??= readHandoffPrograms();
  return handoffRead;
}

let handoffRead: ReturnType<typeof readHandoffPrograms> | null = null;

async function readHandoffPrograms(): Promise<HandoffPrograms> {
  return {
    emitter: await cibProgram(handoffDocument(`<process id="Emitter" isExecutable="true">
    <startEvent id="Start" /><exclusiveGateway id="Merge" /><userTask id="Task" />
    <intermediateThrowEvent id="Throw"><signalEventDefinition signalRef="Signal_Go" /></intermediateThrowEvent>
    <sequenceFlow id="f1" sourceRef="Start" targetRef="Merge" /><sequenceFlow id="f2" sourceRef="Merge" targetRef="Task" />
    <sequenceFlow id="f3" sourceRef="Task" targetRef="Throw" /><sequenceFlow id="f4" sourceRef="Throw" targetRef="Merge" />
  </process>`)),
    watcher: await cibProgram(handoffDocument(`<process id="Watcher" isExecutable="true">
    <startEvent id="Start" /><parallelGateway id="Fork" /><userTask id="Task" />
    <intermediateThrowEvent id="Throw"><signalEventDefinition signalRef="Signal_Go" /></intermediateThrowEvent><endEvent id="Thrown" />
    <intermediateCatchEvent id="Watch"><messageEventDefinition messageRef="Message_Watch"><operationRef>Operation_Watch</operationRef></messageEventDefinition></intermediateCatchEvent>
    <userTask id="Watched" />
    <sequenceFlow id="f1" sourceRef="Start" targetRef="Fork" /><sequenceFlow id="f2" sourceRef="Fork" targetRef="Task" />
    <sequenceFlow id="f3" sourceRef="Task" targetRef="Throw" /><sequenceFlow id="f4" sourceRef="Throw" targetRef="Thrown" />
    <sequenceFlow id="f5" sourceRef="Fork" targetRef="Watch" /><sequenceFlow id="f6" sourceRef="Watch" targetRef="Watched" />
  </process>`, `
  <message id="Message_Watch" name="watch" />
  <interface id="Interface_Watch" name="Watch"><operation id="Operation_Watch" name="Watch"><inMessageRef>Message_Watch</inMessageRef></operation></interface>`)),
    ticker: await cibProgram(handoffDocument(`<process id="Ticker" isExecutable="true">
    <startEvent id="Start" /><exclusiveGateway id="Merge" />
    <intermediateCatchEvent id="Tick"><timerEventDefinition><timeDuration>PT1S</timeDuration></timerEventDefinition></intermediateCatchEvent>
    <intermediateThrowEvent id="Throw"><signalEventDefinition signalRef="Signal_Go" /></intermediateThrowEvent>
    <sequenceFlow id="f1" sourceRef="Start" targetRef="Merge" /><sequenceFlow id="f2" sourceRef="Merge" targetRef="Tick" />
    <sequenceFlow id="f3" sourceRef="Tick" targetRef="Throw" /><sequenceFlow id="f4" sourceRef="Throw" targetRef="Merge" />
  </process>`)),
    thrower: await cibProgram(handoffDocument(`<process id="Thrower" isExecutable="true">
    <startEvent id="Start" /><intermediateThrowEvent id="Throw"><signalEventDefinition signalRef="Signal_Go" /></intermediateThrowEvent>
    <userTask id="Held" />
    <sequenceFlow id="f1" sourceRef="Start" targetRef="Throw" /><sequenceFlow id="f2" sourceRef="Throw" targetRef="Held" />
  </process>`)),
    receiver: await cibProgram(handoffDocument(`<process id="Receiver" isExecutable="true">
    <startEvent id="Start" /><intermediateCatchEvent id="Catch"><signalEventDefinition signalRef="Signal_Go" /></intermediateCatchEvent>
    <userTask id="Hold" />
    <sequenceFlow id="f1" sourceRef="Start" targetRef="Catch" /><sequenceFlow id="f2" sourceRef="Catch" targetRef="Hold" />
  </process>`)),
    collector: await cibProgram(handoffDocument(`<process id="Collector" isExecutable="true">
    <startEvent id="Start" /><exclusiveGateway id="Merge" /><intermediateCatchEvent id="Catch"><signalEventDefinition signalRef="Signal_Go" /></intermediateCatchEvent>
    <sequenceFlow id="f1" sourceRef="Start" targetRef="Merge" /><sequenceFlow id="f2" sourceRef="Merge" targetRef="Catch" />
    <sequenceFlow id="f3" sourceRef="Catch" targetRef="Merge" />
  </process>`)),
  };
}

/** The Workflow IDs of the hand-off witness's chains. */
export interface HandoffChains {
  readonly emitter: string;
  readonly receiver: string;
}

/**
 * The ingress keeps no deployment's keys or names, so its Timer start ledger, whose entries name their start events, is
 * what a deployment's fired start fills and a new version of the deployment frees (`withoutDeployments`). A filling
 * program's instance identity bound (`Bounds.instanceIdentityBytes`) is raised from its 1,024-byte default to
 * `fillIdentity`, so its start identifier can hold `fillIdentifier` characters and a line search deploys tens of
 * filling programs, not hundreds; the stop reserve of every fan-out grows with it (`stopRoom`), within the answer reserve.
 */
const fillIdentity = 8_192;
const fillIdentifier = 8_000;
/** The room the freeable filling deployments hold: one 20 KB hand-off fits 15,000 bytes below the line with it freed, two do not. */
const freedBytes = 10_000;

/** Each filling program read, by key and identifier: a line search deploys the same ones again in every setup. */
const fillPrograms = new Map<string, Promise<JsonValue>>();

/** The process `key` whose one root Timer start `startEvent`, due at once, leads to its end. */
function fillProgram(key: string, startEvent: string): Promise<JsonValue> {
  const read = fillPrograms.get(`${key}/${startEvent}`) ?? cibProgram(handoffDocument(`<process id="${key}" isExecutable="true">
    <startEvent id="${startEvent}"><timerEventDefinition><timeDuration>PT0S</timeDuration></timerEventDefinition></startEvent>
    <sequenceFlow id="f1" sourceRef="${startEvent}" targetRef="End" /><endEvent id="End" />
  </process>`)).then((program) => {
    const { options } = program as { options: { bounds: object } };
    return { ...program as object, options: { ...options, bounds: { ...options.bounds, instanceIdentityBytes: fillIdentity } } };
  });
  fillPrograms.set(`${key}/${startEvent}`, read);
  return read;
}

/**
 * Deploys a filling process for each `fillIdentifier` characters of `characters`, keys `prefix` and an index, and fires
 * each one's Timer start once, so the ingress's Timer start ledger holds its identifier; answers the last deployment's
 * answer or the first refusal.
 */
async function fillWith(population: PopulationHost, prefix: string, characters: number): Promise<DeploymentAnswer> {
  let answer: DeploymentAnswer = { refused: "nothing-filled" };
  for (let index = 0; index === 0 || index * fillIdentifier < characters; index += 1) {
    const key = `${prefix}_${String(index)}`;
    const startEvent = `S_${"t".repeat(Math.max(1, Math.min(fillIdentifier, characters - index * fillIdentifier) - 2))}`;
    answer = await population.registerDeployment({ deploymentRequestId: `${key}/${startEvent.length}`, digest: `${key}/${startEvent.length}`,
      program: await fillProgram(key, startEvent) });
    if (!("deploymentId" in answer)) return answer;
    const fired = await population.command("timerStart", {
      commandId: `fire-${String(answer.deploymentId)}`, deploymentId: answer.deploymentId, startEvent, dueMs: answer.deployedAtMs,
    });
    if ("refused" in fired) return fired;
    const resolution = fired.resolution as { readonly kind: string; readonly code?: string };
    if (resolution.kind !== "fanOut") return { refused: resolution.code ?? resolution.kind };
  }
  return answer;
}

/**
 * Deploys the hand-off witness's programs to `population`, starts the receiver (from program `receiver`) and the emitter
 * (`instanceId`, from program `emitter`) there, and has filling deployments hold `fill` characters of consumed Timer
 * start identifiers at the ingress, the first `freedBytes` of them in the freeable ones (`freeHandoffRoom`). Answers the
 * last filling deployment's answer, or the first refusal.
 */
export async function handoffPopulation(host: ProcessHost, population: PopulationHost, config: HostConfig, chains: HandoffChains,
  fill: number, emitter: keyof Omit<HandoffPrograms, "receiver" | "collector"> = "emitter",
  receiver: "receiver" | "collector" = "receiver"): Promise<DeploymentAnswer> {
  const programs = await handoffPrograms();
  const deployments: number[] = [];
  for (const [request, program] of [["emitter", programs[emitter]], ["receiver", programs[receiver]]] as const) {
    const answer = await population.registerDeployment({ deploymentRequestId: request, digest: request, program });
    assert.ok("deploymentId" in answer, `${request}: ${JSON.stringify(answer)}`);
    deployments.push(answer.deploymentId);
  }
  const start = async (workflowId: string, program: JsonValue, deployment: number, chainInstance: string) => {
    const started = await host.start({ workflowId, program, config, population: { population: population.population, deploymentId: deployment },
      start: { kind: "start", commandId: "start", instanceId: chainInstance, variables: [] } });
    assert.equal(started.outcome, "committed", `${workflowId}: ${JSON.stringify(started)}`);
    assert.equal((await host.hostView(workflowId)).halt, null, `${workflowId} registered`);
  };
  await start(chains.receiver, programs[receiver], deployments[1]!, "Receiver_1");
  await start(chains.emitter, programs[emitter], deployments[0]!, instanceId);
  const freeable = await fillWith(population, "Free", Math.min(freedBytes, fill));
  if (!("deploymentId" in freeable) || fill <= freedBytes) return freeable;
  return fillWith(population, "Fill", fill - freedBytes);
}

/** Frees the room the freeable filling deployments hold: a new version of each, whose Timer start nothing fired. */
export async function freeHandoffRoom(population: PopulationHost): Promise<void> {
  for (let index = 0; index * fillIdentifier < freedBytes; index += 1) {
    const key = `Free_${String(index)}`;
    const answer = await population.registerDeployment({ deploymentRequestId: `${key}/next`, digest: `${key}/next`, program: await fillProgram(key, "S_next") });
    assert.ok("deploymentId" in answer, `the new version of ${key}: ${JSON.stringify(answer)}`);
  }
}

/** The longest fill the ingress still admits after `setup`: one character more is one carried byte more. */
export async function handoffLine(setup: (fill: number) => Promise<DeploymentAnswer>): Promise<number> {
  let low = 0;
  let high = 300_000;
  assert.ok("deploymentId" in await setup(low) && !("deploymentId" in await setup(high)));
  while (high - low > 1) {
    const middle = Math.floor((low + high) / 2);
    if ("deploymentId" in await setup(middle)) low = middle;
    else high = middle;
  }
  return low;
}

/** The Message delivery that closes the watcher's *Watch*, which changes its registered addresses without a Signal throw. */
export const watchDelivery: JsonValue = {
  kind: "deliver", commandId: "watch", occurrence: { processInstanceId: instanceId, elementId: "Watch", activation: 1 },
  trigger: { kind: "message", channel: { kind: "operationMessage", interfaceId: "Interface_Watch", interfaceOperationId: "Operation_Watch",
    messageId: "Message_Watch" } },
};

/** The ticker's `activation`th firing of *Tick* at its due time, whose command identifier holds `characters` padding characters. */
export const tickerFiring = (activation: number, characters: number): JsonValue => ({
  kind: "timerFire", commandId: `tick-${String(activation)}-${"x".repeat(characters)}`,
  occurrence: { processInstanceId: instanceId, elementId: "Tick", activation }, logicalTimeMs: activation * 1_000,
});

/** The emitter's `activation`th completion of *Task*, whose command identifier holds `characters` padding characters. */
export const emitterCompletion = (activation: number, characters: number): JsonValue =>
  completeTask(`complete-${String(activation)}-${"x".repeat(characters)}`, "Task", activation);
