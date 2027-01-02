/**
 * The admission service: an admission of any cost ends neither its caller nor holds it or another program's
 * admission up for long, and one that does not finish, for whatever reason, is no verdict and never a refusal.
 *
 * The witness is 28 Parallel Gateways with a Sequence Flow to every later one: 69 KiB whose admission took 40 s of
 * processor time, against the 6 s it may run here. With 24 Gateways a fast hosted machine finished within the 6 s (both
 * 2026-12-28), so the witness needs that distance. Every claim about waiting is one
 * about order. An ordinary program keeps its place before an extreme one if a new process answers it within 2 s, which takes
 * 0.2 s (2026-12-28), so only a machine that stands still for longer than that could reverse an order.
 */
import assert from "node:assert/strict";
import childProcess, { spawn } from "node:child_process";
import { EventEmitter, once } from "node:events";
import { mkdtemp, readFile, rm, writeFile } from "node:fs/promises";
import { syncBuiltinESMExports } from "node:module";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { after, test } from "node:test";
import { fileURLToPath } from "node:url";

import type { JsonValue } from "../src/port.ts";
import type { Checking } from "./fixtures/admission-processes/checking.ts";
import { childrenOf, ends, lives } from "./fixtures/living-processes.ts";
import { joined, meshed, programOf } from "./fixtures/programs.ts";

const { AdmissionNotReached, AdmissionOutOfMemory, AdmissionProcessFailed, AdmissionRepeated, AdmissionService, AdmissionTookTooLong, admissionLimits } =
  await import(new URL("../dist/admission-service.js", import.meta.url).href) as typeof import("../src/admission-service.ts");

/** Longer than any wait here lasts, so a test that reaches it fails by its assertion. */
const patientMs = 30_000;

const ordinary = await programOf(await readFile(new URL("../../../scenarios/user-task-preserved-notation/process.bpmn", import.meta.url)));
/** What `spinning.ts` never finishes. */
const endless = (spin: number): JsonValue => ({ spin });
const standIn = (file: string): URL => new URL(`./fixtures/admission-processes/${file}.ts`, import.meta.url);
const spinning = standIn("spinning");

const errors = (): { reported: Error[]; report: (error: Error) => void } => {
  const reported: Error[] = [];
  return { reported, report: (error) => { reported.push(error); } };
};

function unfinishedOf(verdict: Awaited<ReturnType<InstanceType<typeof AdmissionService>["admit"]>>): Error & { readonly evidence: string } {
  assert.ok(typeof verdict === "object" && "unfinished" in verdict, JSON.stringify(verdict));
  return verdict.unfinished;
}

type Kind = typeof AdmissionNotReached | typeof AdmissionOutOfMemory | typeof AdmissionProcessFailed | typeof AdmissionTookTooLong;

/** Every one in order is of its kind. Otherwise the test says the causes, so that the log of a hosted run is enough to find why. */
function assertKinds(found: readonly Error[], kinds: readonly Kind[]): void {
  assert.deepEqual(found.map((error) => error.constructor), kinds, found.map((error) => `${error.constructor.name}: ${String(error.cause)}`).join("; ") || "none");
}

function unfinishedAs(verdict: Parameters<typeof unfinishedOf>[0], kind: Kind): ReturnType<typeof unfinishedOf> {
  const unfinished = unfinishedOf(verdict);
  assertKinds([unfinished], [kind]);
  return unfinished;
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
  const checking = service.admit(await meshed(28, "Extreme"), patientMs, report).then((verdict) => { order.push("extreme"); return verdict; });
  // Asked behind it, as a direct start is that arrives during an upload.
  await service.admit(ordinary, patientMs, assert.fail);
  order.push("ordinary");
  const second = await meshed(4, "Second");
  await service.admit(second, patientMs, assert.fail);
  order.push("second");
  const { evidence } = unfinishedAs(await checking, AdmissionTookTooLong);
  assert.deepEqual(order, ["ordinary", "second", "extreme"]);
  assert.match(evidence, /did not finish checking the model within 6 seconds, so it did not accept it\. That is no judgement of the model\./u);
  assertKinds(reported, [AdmissionTookTooLong]);
});

test("two extreme programs at once: an ordinary one waits for neither, and both get their run", async () => {
  const service = new AdmissionService({ ...admissionLimits, quickMs: 2_000, runMs: 6_000 }, spinning);
  const { reported, report } = errors();
  const order: string[] = [];
  const checking = [endless(1), endless(2)].map(async (program, index) => {
    const verdict = await service.admit(program, patientMs, report);
    order.push(`extreme ${String(index)}`);
    return unfinishedOf(verdict);
  });
  await service.admit(ordinary, patientMs, assert.fail);
  order.push("ordinary");
  assertKinds(await Promise.all(checking), [AdmissionTookTooLong, AdmissionTookTooLong]);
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
  unfinishedAs(await service.admit(ordinary, 0, report), AdmissionNotReached);
  assertKinds(reported, [AdmissionNotReached]);
  assert.deepEqual(await service.admit(ordinary, patientMs, assert.fail), { refusals: [], skipped: [] });
});

/** `facts` are what the server's log may say of the cause, beside its class: it leaves out every message. */
for (const [what, file, cause, facts] of [
  ["cannot start", "unstartable", /ended with code 1$/u, { type: "HelperEnded", exitCode: 1, signal: undefined }],
  ["dies", "exiting", /ended with code 3$/u, { type: "HelperEnded", exitCode: 3, signal: undefined }],
  ["is killed from outside", "killed", /ended by SIGKILL$/u, { type: "HelperEnded", exitCode: undefined, signal: "SIGKILL" }],
  ["has no file", "missing", /ended with code 1$/u, { type: "HelperEnded", exitCode: 1, signal: undefined }],
  ["finds a mistake of its own", "faulty", /^Maximum call stack size exceeded$/u, { type: "RangeError", exitCode: undefined, signal: undefined }],
] as const) {
  test(`a process that ${what} is no verdict, told once with its cause`, async () => {
    const service = new AdmissionService(admissionLimits, standIn(file));
    const { reported, report } = errors();
    const unfinished = unfinishedAs(await service.admit(ordinary, patientMs, report), AdmissionProcessFailed);
    assert.match(unfinished.evidence, /That is no judgement of the model\./u);
    assert.deepEqual(reported, [unfinished]);
    assert.ok(unfinished.cause instanceof Error);
    assert.match(unfinished.cause.message, cause);
    const { exitCode, signal } = unfinished.cause as { exitCode?: unknown; signal?: unknown };
    assert.deepEqual({ type: unfinished.cause.constructor.name, exitCode, signal }, facts);
  });
}

test("a process that the system has no file handle for is told by the system's code", async () => {
  const { fork } = childProcess;
  const missing = Object.assign(new Error("spawn EMFILE"), { code: "EMFILE" });
  // Node returns such a child without a `pid` and without `send`, and tells the failure in the next tick.
  childProcess.fork = () => {
    const child = Object.assign(new EventEmitter(), { pid: undefined, ref: () => undefined, unref: () => undefined, kill: () => false });
    process.nextTick(() => { child.emit("error", missing); });
    return child as unknown as ReturnType<typeof fork>;
  };
  syncBuiltinESMExports();
  try {
    const { reported, report } = errors();
    const unfinished = unfinishedAs(await new AdmissionService().admit(ordinary, patientMs, report), AdmissionProcessFailed);
    assert.equal(unfinished.cause, missing);
    assert.deepEqual(reported, [unfinished]);
  } finally {
    childProcess.fork = fork;
    syncBuiltinESMExports();
  }
});

for (const [how, program] of [["bit by bit", {}], ["with one array far past the limit", { atOnce: true }]] as const) {
  test(`an admission that fills its heap ${how} ends alone, and the program gets that answer again at once`, async () => {
    const service = new AdmissionService({ ...admissionLimits, heapMb: 32 }, standIn("filling"));
    const { reported, report } = errors();
    const unfinished = unfinishedAs(await service.admit(program, patientMs, report), AdmissionOutOfMemory);
    assert.equal(unfinishedOf(await service.admit(program, 0, assert.fail)), unfinished);
    assert.deepEqual(reported, [unfinished]);
  });
}

/** Programs that `checking.ts` notes each time a process is given one, and what it has noted. */
async function checked(): Promise<{ directory: string; checking: (program: Omit<Checking, "log">) => JsonValue; given: () => Promise<string[]> }> {
  const directory = await mkdtemp(join(tmpdir(), "admission-checks-"));
  after(() => rm(directory, { recursive: true, force: true }));
  const log = join(directory, "given");
  return { directory, checking: (program) => ({ ...program, log }), given: async () => (await readFile(log, "utf8")).trimEnd().split("\n") };
}

/** The process ends by its own signal, or by ours where Linux takes long over its memory. */
const endOfAFailedCheck = /^Error: a helper process ended by SIG(TRAP|KILL, sent here after V8's last words)$/u;

for (const [place, quickMs] of [["quick", 20_000], ["slow", 20]] as const) {
  test(`an admission whose process V8 ends by a failed check of its own is run once more, in the ${place} place as well, and told once`, async () => {
    const service = new AdmissionService({ ...admissionLimits, quickMs }, standIn("checking"));
    const { checking, given } = await checked();
    const { reported, report } = errors();
    assert.deepEqual(await service.admit(checking({ name: "A", times: 1, then: "answer" }), patientMs, report), { refusals: [], skipped: [] });
    assert.deepEqual(await given(), ["A", "A"]);
    assert.deepEqual(reported.map((error) => error.constructor), [AdmissionRepeated]);
    assert.match(String(reported[0]!.cause), endOfAFailedCheck);
  });
}

test("an admission repeated in the slow place goes behind the one that waits for it", async () => {
  const service = new AdmissionService({ ...admissionLimits, quickMs: 300, runMs: 3_000 }, standIn("checking"));
  const { directory, checking, given } = await checked();
  const gate = join(directory, "gate");
  const order: string[] = [];
  const asked = (program: Omit<Checking, "log">) => service.admit(checking(program), patientMs, () => undefined).then((verdict) => { order.push(program.name); return verdict; });
  const both = [asked({ name: "A", times: 1, gate, then: "answer" }), asked({ name: "B", times: 0, then: "nothing" })];
  // After 300 ms A holds the slow place, after 600 ms B waits for it. Repeated anywhere else, A would answer long before B's 3 s are over.
  await new Promise((resolve) => { setTimeout(resolve, 1_500); });
  await writeFile(gate, "");
  const [a, b] = await Promise.all(both);
  assert.deepEqual(a, { refusals: [], skipped: [] });
  unfinishedAs(b!, AdmissionTookTooLong);
  assert.deepEqual(order, ["B", "A"]);
  assert.equal((await given()).filter((name) => name === "A").length, 2);
});

test("a repeated admission that runs out of memory says so, once and for the time of that answer", async () => {
  const service = new AdmissionService(admissionLimits, standIn("checking"));
  const { checking, given } = await checked();
  const { reported, report } = errors();
  const program = checking({ name: "A", times: 1, then: "memory" });
  const unfinished = unfinishedAs(await service.admit(program, patientMs, report), AdmissionOutOfMemory);
  assert.equal(unfinishedOf(await service.admit(program, 0, assert.fail)), unfinished);
  assert.deepEqual(reported, [unfinished]);
  assert.deepEqual(await given(), ["A", "A"]);
});

test("a process that is not gone after V8's last words is ended for them: no admission is told as too long for it", async () => {
  const service = new AdmissionService({ ...admissionLimits, runMs: 5_000 }, standIn("checking"));
  const { checking, given } = await checked();
  for (const then of ["memory", "both"] as const) {
    unfinishedAs(await service.admit(checking({ name: then, times: 0, stays: "silent", then }), patientMs, () => undefined), AdmissionOutOfMemory);
  }
  const { reported, report } = errors();
  assert.deepEqual(await service.admit(checking({ name: "A", times: 1, stays: "silent", then: "answer" }), patientMs, report), { refusals: [], skipped: [] });
  assert.deepEqual(reported.map((error) => error.constructor), [AdmissionRepeated]);
  assert.match(String(reported[0]!.cause), /sent here after V8's last words$/u);
  assert.deepEqual(await given(), ["memory", "both", "A", "A"]);
});

test("V8's last words that came before a limit decide, in either place: the admission is repeated and not told as too long", async () => {
  const service = new AdmissionService({ ...admissionLimits, quickMs: 1_000, runMs: 4_000 }, standIn("checking"));
  const { directory, checking, given } = await checked();
  const gate = join(directory, "gate");
  const { reported, report } = errors();
  const order: string[] = [];
  const asked = async (program: Omit<Checking, "log">): Promise<void> => {
    assert.deepEqual(await service.admit(checking(program), patientMs, report), { refusals: [], skipped: [] });
    order.push(program.name);
  };
  // Both processes write on after the words, so only the limit of their place ends them: that of B after 2 s, while A has the slow one, and that of A after 4 s.
  const both = [asked({ name: "A", times: 1, gate, stays: "tracing", then: "answer" }), asked({ name: "B", times: 1, stays: "tracing", then: "answer" })];
  await new Promise((resolve) => { setTimeout(resolve, 1_500); });
  await writeFile(gate, "");
  await Promise.all(both);
  assert.deepEqual(order, ["B", "A"]);
  assert.deepEqual(reported.map((error) => error.constructor), [AdmissionRepeated, AdmissionRepeated]);
  assert.deepEqual(await given(), ["A", "B", "B", "A"]);
});

test("a second failed check of V8's in a row is told once, and the next request begins anew", async () => {
  const service = new AdmissionService(admissionLimits, standIn("checking"));
  const { checking, given } = await checked();
  const { reported, report } = errors();
  const program = checking({ name: "A", times: 2, then: "answer" });
  const unfinished = unfinishedAs(await service.admit(program, patientMs, report), AdmissionProcessFailed);
  assert.match(String(unfinished.cause), endOfAFailedCheck);
  assert.deepEqual(reported, [unfinished]);
  assert.deepEqual(await given(), ["A", "A"]);
  assert.deepEqual(await service.admit(program, patientMs, assert.fail), { refusals: [], skipped: [] });
});

test("only a failed check of V8's own is repeated: no lack of memory that V8 tells beside it, no exit code and no fault", async () => {
  const service = new AdmissionService(admissionLimits, standIn("checking"));
  const { checking, given } = await checked();
  for (const [then, kind] of [["both", AdmissionOutOfMemory], ["exit", AdmissionProcessFailed], ["fault", AdmissionProcessFailed]] as const) {
    unfinishedAs(await service.admit(checking({ name: then, times: 0, then }), patientMs, () => undefined), kind);
  }
  unfinishedAs(await service.admit(checking({ name: "A", times: 1, then: "exit" }), patientMs, () => undefined), AdmissionProcessFailed);
  assert.deepEqual(await given(), ["both", "exit", "fault", "A", "A"]);
});

test("a repeated admission goes behind the programs that waited meanwhile, and one that nobody waits for is not repeated", async () => {
  const service = new AdmissionService({ ...admissionLimits, quickMs: 20_000 }, standIn("checking"));
  const { directory, checking, given } = await checked();
  const { reported, report } = errors();
  await Promise.all([
    service.admit(checking({ name: "A", times: 1, then: "answer" }), patientMs, () => undefined),
    service.admit(checking({ name: "B", times: 0, then: "answer" }), patientMs, assert.fail),
  ]);
  const gate = join(directory, "gate");
  await service.admit(checking({ name: "C", times: 1, gate, then: "answer" }), 0, report);
  // Its caller is gone, and only now V8 ends its process.
  await writeFile(gate, "");
  await service.admit(checking({ name: "D", times: 0, then: "answer" }), patientMs, assert.fail);
  assert.deepEqual(await given(), ["A", "B", "A", "C", "D"]);
  assertKinds(reported, [AdmissionNotReached, AdmissionProcessFailed]);
});

test("the kernel's own admission of a program that needs more than its heap ends alone, in the process that has just admitted a small one", async () => {
  // At 8 MB the process dies while it loads the kernel. This admission holds 75 MB, and reached 32 MB after about 1 s (macOS, 2027-01-01).
  const service = new AdmissionService({ ...admissionLimits, heapMb: 32 });
  assert.deepEqual(await service.admit(ordinary, patientMs, assert.fail), { refusals: [], skipped: [] });
  unfinishedAs(await service.admit(await joined(200), patientMs, () => undefined), AdmissionOutOfMemory);
});

/** The number of the process that admits now. */
async function admittingProcess(service: InstanceType<typeof AdmissionService>, tell: number): Promise<number> {
  const verdict = await service.admit({ tell }, patientMs, assert.fail);
  assert.ok(typeof verdict === "object" && "refusals" in verdict);
  return Number(verdict.refusals[0]!.code);
}

test("one process admits what comes within its time, and is ended when nothing does", async () => {
  const service = new AdmissionService({ ...admissionLimits, idleMs: 500 }, spinning);
  const pid = await admittingProcess(service, 1);
  after(() => { if (lives(pid)) process.kill(pid, "SIGKILL"); });
  assert.equal(await admittingProcess(service, 2), pid);
  assert.ok(await ends(pid, 10_000));
  assert.notEqual(await admittingProcess(service, 3), pid);
});

test("an admission outlives a server that is killed by no more than its limit", async () => {
  const owner = spawn(process.execPath, [fileURLToPath(standIn("owner"))], { stdio: ["ignore", "pipe", "inherit"] });
  after(() => { owner.kill("SIGKILL"); });
  await once(owner.stdout, "data");
  const [pid] = await childrenOf(owner.pid!);
  assert.ok(pid !== undefined);
  after(() => { if (lives(pid)) process.kill(pid, "SIGKILL"); });
  owner.kill("SIGKILL");
  await once(owner, "exit");
  assert.ok(!await ends(pid, 500), "it is at its admission");
  assert.ok(await ends(pid, 15_000), "it ended at the limit of 5 s");
});

test("after a process failed, the next request gets a new one", async () => {
  const directory = await mkdtemp(`${tmpdir()}/admission-process-`);
  try {
    const file = new URL(`file://${directory}/process.mjs`);
    await writeFile(file, await readFile(standIn("unstartable")));
    const service = new AdmissionService(admissionLimits, file);
    unfinishedAs(await service.admit(ordinary, patientMs, () => undefined), AdmissionProcessFailed);
    await writeFile(file, `import ${JSON.stringify(new URL("../dist/admission-process.js", import.meta.url).href)};\n`);
    assert.deepEqual(await service.admit(ordinary, patientMs, assert.fail), { refusals: [], skipped: [] });
  } finally {
    await rm(directory, { recursive: true, force: true });
  }
});

/** The scripts that `source` makes, `null` where one is made of anything but a plain string without interpolation, or in another way. */
function constantScripts(source: string): string[] | null {
  const constructed = source.match(/\bnew Script\("[^"\\]*"\)/gu) ?? [];
  const named = source.match(/\bScript\b/gu)?.length;
  return /^import \{ Script \} from "node:vm";$/mu.test(source) && named === constructed.length + 1 ? constructed : null;
}

test("the admission process runs a constant text of its own as a script and nothing else, as its exception from guard 13 promises", async () => {
  const source = await readFile(new URL("../src/admission-process.ts", import.meta.url), "utf8");
  assert.deepEqual(constantScripts(source), ['new Script("answerOrdered()")']);
  for (const other of ["new Script(`answer(${ordered})`)", "new Script(ordered)", 'new Script("answer(" + ordered + ")")', "Reflect.construct(Script, [ordered])"]) {
    assert.equal(constantScripts(source.replace('new Script("answerOrdered()")', other)), null, other);
  }
});
