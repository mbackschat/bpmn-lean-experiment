/**
 * The admission service: an admission of any cost holds up neither its caller's thread nor another program's
 * admission for long, and one that does not finish, for whatever reason, is no verdict and never a refusal.
 *
 * The witness is 24 Parallel Gateways with a Sequence Flow to every later one: about 55 KiB whose admission takes more
 * than 10 s of processor time. The limits here are shorter, so each test ends it before that. Every claim about waiting is one
 * about order. An ordinary program keeps its place before an extreme one if a new thread answers it within 2 s, which takes
 * 0.2 s (2026-12-28), so only a machine that stands still for longer than that could reverse an order.
 */
import assert from "node:assert/strict";
import { execFile } from "node:child_process";
import { readFile } from "node:fs/promises";
import { test } from "node:test";
import { fileURLToPath } from "node:url";
import { promisify } from "node:util";

import { kernelProfileOptions, readKernelProgram } from "@bpmn-lean/bpmn-source";

import type { JsonValue } from "../src/port.ts";

const { AdmissionNotReached, AdmissionOutOfMemory, AdmissionService, AdmissionThreadFailed, AdmissionTookTooLong, admissionLimits } =
  await import(new URL("../dist/admission-service.js", import.meta.url).href) as typeof import("../src/admission-service.ts");

/** Longer than any wait here lasts, so a test that reaches it fails by its assertion. */
const patientMs = 30_000;

async function programOf(bytes: Uint8Array): Promise<JsonValue> {
  const read = await readKernelProgram({ bytes, overlay: null, profile: "test-standard", limits: { maxBytes: 1_048_576, parserDeadlineMs: 5_000 } },
    kernelProfileOptions([]));
  if (read.kind === "refused") throw new Error(`${read.code}: ${read.evidence}`);
  return JSON.parse(JSON.stringify(read.program)) as JsonValue;
}

/** `count` Parallel Gateways, each with a Sequence Flow to every later one; `id` keeps two of them different programs. */
function meshed(count: number, id: string): Promise<JsonValue> {
  const gateways = Array.from({ length: count }, (_entry, index) => index + 1);
  const flow = (from: string, to: string): string => `<sequenceFlow id="${from}_${to}" sourceRef="${from}" targetRef="${to}"/>`;
  return programOf(new TextEncoder().encode('<?xml version="1.0" encoding="UTF-8"?>' +
    `<definitions xmlns="http://www.omg.org/spec/BPMN/20100524/MODEL" id="D" targetNamespace="urn:test"><process id="${id}" isExecutable="true">` +
    `<startEvent id="Start"/><userTask id="Task"/><endEvent id="End"/>${flow("Start", "G1")}${flow(`G${String(count)}`, "Task")}${flow("Task", "End")}` +
    gateways.map((gateway) => `<parallelGateway id="G${String(gateway)}"/>`).join("") +
    gateways.flatMap((from) => gateways.filter((to) => to > from).map((to) => flow(`G${String(from)}`, `G${String(to)}`))).join("") +
    "</process></definitions>"));
}

const ordinary = await programOf(await readFile(new URL("../../../scenarios/user-task-preserved-notation/process.bpmn", import.meta.url)));
/** What `spinning-thread.ts` never finishes. */
const endless = (spin: number): JsonValue => ({ spin });
const spinning = new URL("./fixtures/admission-threads/spinning-thread.ts", import.meta.url);

const errors = (): { reported: Error[]; report: (error: Error) => void } => {
  const reported: Error[] = [];
  return { reported, report: (error) => { reported.push(error); } };
};

function unfinishedOf(verdict: Awaited<ReturnType<InstanceType<typeof AdmissionService>["admit"]>>): Error & { readonly evidence: string } {
  assert.ok(typeof verdict === "object" && "unfinished" in verdict, JSON.stringify(verdict));
  return verdict.unfinished;
}

test("an admission says what the kernel says of a program", async () => {
  const service = new AdmissionService();
  assert.deepEqual(await service.admit(ordinary, patientMs, assert.fail), { refusals: [], skipped: [] });
  const calling = await programOf(new TextEncoder().encode('<?xml version="1.0" encoding="UTF-8"?>' +
    '<definitions xmlns="http://www.omg.org/spec/BPMN/20100524/MODEL" id="D" targetNamespace="urn:test"><process id="Caller" isExecutable="true">' +
    '<startEvent id="Start"/><callActivity id="Call" calledElement="Nowhere"/><endEvent id="End"/>' +
    '<sequenceFlow id="f1" sourceRef="Start" targetRef="Call"/><sequenceFlow id="f2" sourceRef="Call" targetRef="End"/></process></definitions>'));
  const verdict = await service.admit(calling, patientMs, assert.fail);
  assert.ok(typeof verdict === "object" && "refusals" in verdict);
  assert.deepEqual(verdict.refusals.map(({ code, element }) => [code, element]), [["work.call.calledProcessMissing", "Call"]]);
  assert.equal(await service.admit({}, patientMs, assert.fail), "undecodable");
});

test("while an extreme program is checked, ordinary ones are answered, and it ends without a verdict", async () => {
  const service = new AdmissionService({ ...admissionLimits, quickMs: 2_000, runMs: 6_000 });
  const { reported, report } = errors();
  const order: string[] = [];
  const checking = service.admit(await meshed(24, "Extreme"), patientMs, report).then((verdict) => { order.push("extreme"); return verdict; });
  // Asked behind it, as a direct start is that arrives during an upload.
  await service.admit(ordinary, patientMs, assert.fail);
  order.push("ordinary");
  const second = await meshed(4, "Second");
  await service.admit(second, patientMs, assert.fail);
  order.push("second");
  const { evidence } = unfinishedOf(await checking);
  assert.deepEqual(order, ["ordinary", "second", "extreme"]);
  assert.match(evidence, /did not finish checking the model within 6 seconds, so it did not accept it\. That is no judgement of the model\./u);
  assert.deepEqual(reported.map((error) => error.constructor), [AdmissionTookTooLong]);
});

test("two extreme programs at once: an ordinary one waits for neither, and both get their run", async () => {
  const service = new AdmissionService({ ...admissionLimits, quickMs: 2_000, runMs: 6_000 }, spinning);
  const { reported, report } = errors();
  const order: string[] = [];
  const checking = [endless(1), endless(2)].map(async (program, index) => {
    const verdict = await service.admit(program, patientMs, report);
    order.push(`extreme ${String(index)}`);
    return unfinishedOf(verdict).constructor;
  });
  await service.admit(ordinary, patientMs, assert.fail);
  order.push("ordinary");
  assert.deepEqual(await Promise.all(checking), [AdmissionTookTooLong, AdmissionTookTooLong]);
  assert.deepEqual(order, ["ordinary", "extreme 0", "extreme 1"]);
  assert.equal(reported.length, 2);
});

test("a program without a verdict gets the same answer again at once and unreported, until its time is over", async () => {
  const service = new AdmissionService({ ...admissionLimits, quickMs: 50, runMs: 100, repeatMs: 400 }, spinning);
  const { reported, report } = errors();
  const callers = await Promise.all([service.admit(endless(1), patientMs, report), service.admit(endless(1), patientMs, assert.fail)]);
  const [first] = callers.map(unfinishedOf);
  assert.equal(unfinishedOf(callers[1]), first, "callers of one program share its admission");
  assert.equal(unfinishedOf(await service.admit(endless(1), 0, assert.fail)), first);
  await new Promise((resolve) => { setTimeout(resolve, 450); });
  assert.notEqual(unfinishedOf(await service.admit(endless(1), patientMs, report)), first);
  assert.equal(reported.length, 2);
});

test("a caller that cannot wait gets no verdict, and the admission goes on for the next one", async () => {
  const service = new AdmissionService();
  const { reported, report } = errors();
  assert.ok(unfinishedOf(await service.admit(ordinary, 0, report)) instanceof AdmissionNotReached);
  assert.deepEqual(reported.map((error) => error.constructor), [AdmissionNotReached]);
  assert.deepEqual(await service.admit(ordinary, patientMs, assert.fail), { refusals: [], skipped: [] });
});

for (const [what, file, expected] of [
  ["cannot start", "unstartable-thread", AdmissionThreadFailed],
  ["dies", "exiting-thread", AdmissionThreadFailed],
  ["has no file", "missing-thread", AdmissionThreadFailed],
  ["needs more memory than its heap may take", "greedy-thread", AdmissionOutOfMemory],
] as const) {
  test(`a thread that ${what} is no verdict, told once with its cause`, async () => {
    const service = new AdmissionService({ ...admissionLimits, heapMb: 32 }, new URL(`./fixtures/admission-threads/${file}.ts`, import.meta.url));
    const { reported, report } = errors();
    const unfinished = unfinishedOf(await service.admit(ordinary, patientMs, report));
    assert.equal(unfinished.constructor, expected);
    assert.match(unfinished.evidence, /That is no judgement of the model\./u);
    assert.deepEqual(reported, [unfinished]);
    assert.ok(unfinished.cause !== undefined, "the log can tell what ended the thread");
  });
}

test("Node ends a thread that really fills its heap, and the process lives on", async () => {
  // The heap limit the project's test wrapper sets for this process would replace the thread's in the child as well.
  const { NODE_OPTIONS: options = "", ...env } = process.env;
  const { stdout } = await promisify(execFile)(process.execPath, [fileURLToPath(new URL("./fixtures/filled-heap.ts", import.meta.url))],
    { timeout: 60_000, env: { ...env, NODE_OPTIONS: options.replaceAll(/--max[-_]old[-_]space[-_]size=\S+/gu, "") } });
  const { limit, unfinished } = JSON.parse(stdout) as { readonly limit: number; readonly unfinished: unknown };
  assert.ok(limit < 256 * 1_048_576, `the thread's own limit of 32 MB held, with ${String(limit)} bytes for its whole heap`);
  assert.equal(unfinished, "AdmissionOutOfMemory");
});

test("after a thread failed, the next request gets a new thread", async () => {
  const { mkdtemp, rm, writeFile } = await import("node:fs/promises");
  const { tmpdir } = await import("node:os");
  const directory = await mkdtemp(`${tmpdir()}/admission-thread-`);
  try {
    const file = new URL(`file://${directory}/thread.mjs`);
    await writeFile(file, await readFile(new URL("./fixtures/admission-threads/unstartable-thread.ts", import.meta.url)));
    const service = new AdmissionService(admissionLimits, file);
    assert.ok(unfinishedOf(await service.admit(ordinary, patientMs, () => undefined)) instanceof AdmissionThreadFailed);
    await writeFile(file, `import ${JSON.stringify(new URL("../dist/admission-thread.js", import.meta.url).href)};\n`);
    assert.deepEqual(await service.admit(ordinary, patientMs, assert.fail), { refusals: [], skipped: [] });
  } finally {
    await rm(directory, { recursive: true, force: true });
  }
});
