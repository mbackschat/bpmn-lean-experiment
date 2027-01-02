/**
 * Scripts in processes of their own: whatever one does, the Worker's process lives on and the next Script is answered.
 * What a Script computes is `script-handler.test.ts`'s; here it is that nothing changes on the way, how many run at once,
 * and what each end of a process means. A witness that fills its heap does so in a process whose limit is on its command line.
 */
import assert from "node:assert/strict";
import { execFile, spawn } from "node:child_process";
import { once } from "node:events";
import { mkdtemp, readFile, rm, writeFile } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { after, test } from "node:test";
import { fileURLToPath, pathToFileURL } from "node:url";
import { inspect, promisify } from "node:util";

import { ApplicationFailure, CancelledFailure } from "@temporalio/activity";
import { MockActivityEnvironment } from "@temporalio/testing";

import type { ScriptRequest } from "../src/host-machine.ts";
import type { Binding, EffectResult } from "../src/port.ts";
import type { ScriptProcessLimits, ScriptTimes } from "../src/script-processes.ts";
import { childrenOf, ends, lives } from "./fixtures/living-processes.ts";

const { ScriptBroken, ScriptNotBegun, ScriptProcessLost, ScriptProcesses, scriptProcessLimits } =
  await import(new URL("../dist/script-processes.js", import.meta.url).href) as typeof import("../src/script-processes.ts");
const { createScriptActivity, lostProcessBudget } = await import(new URL("../dist/script-activity.js", import.meta.url).href) as typeof import("../src/script-activity.ts");
const { evaluateScript } = await import(new URL("../dist/script-handler.js", import.meta.url).href) as typeof import("../src/script-handler.ts");

const standIn = new URL("./fixtures/script-processes/stand-in.ts", import.meta.url);
const never = new AbortController().signal;
/** Longer than any wait here lasts, so a test that reaches it fails by its assertion. */
const patient: ScriptTimes = { timeoutMs: 1_000, beginWithinMs: 30_000, overrunMs: 30_000, signal: never, waitSignal: never };

const scripted = (source: string, context: readonly Binding[] = []): ScriptRequest => ({
  key: "effect-key", occurrence: { processInstanceId: "I", elementId: "Script", activation: 1 }, context,
  script: { format: "javascript", source, resultVariable: "result", resultBounds: { textBytes: 8_192, canonicalBytes: 16_384 } },
} as ScriptRequest);
const written = (value: number) => ({ kind: "success", outputs: [{ name: "result", value: { kind: "integer", value } }] });
const technicalFailure = (scriptFailure: string) => ({ kind: "technicalFailure", scriptFailure });

/** Processes of this test alone, which end by themselves soon after it. */
const own = (limits: Partial<ScriptProcessLimits> = {}, entry?: URL) => new ScriptProcesses({ ...scriptProcessLimits, idleMs: 2_000, ...limits }, entry);
const shared = own();
const failing = (work: Promise<unknown>): Promise<Error> => work.then((answer) => assert.fail(`it answered ${JSON.stringify(answer)}`), (error: Error) => error);

const failedV8Check = "V8 ended the process of a Script by a failed check of its own";

/**
 * How a Script fails that fills a real heap. There V8 may fail a check of its own instead (`HelperEnd.V8Check`), and the Script is
 * evaluated anew as often as the Activity would have it. Every other end is its answer.
 */
async function failingAtItsHeap(evaluate: () => Promise<unknown>): Promise<Error> {
  for (let evaluations = 1; ; evaluations += 1) {
    const error = await failing(evaluate());
    if (!(error instanceof ScriptProcessLost && error.message === failedV8Check) || evaluations === lostProcessBudget) return error;
  }
}

interface Told { readonly pid: number; readonly heapLimit: number; readonly flags: readonly string[]; readonly given: readonly string[]; readonly env: Readonly<Record<string, string>> }
const told = (result: EffectResult): Told => JSON.parse(String((result as unknown as { outputs: { value: { value: string } }[] }).outputs[0]!.value.value)) as Told;

const pidIn = (result: EffectResult): number => (result as unknown as { outputs: { value: { value: number } }[] }).outputs[0]!.value.value;

// Each of the first two ended the whole Worker, by Node's own answer to a rejection that nobody handles.
for (const [what, source, expected] of [
  ["rejects a promise that nobody handles", "Promise.reject(new Error('x')); 7", written(7)],
  ["reads a missing name in an async function", "(async function () { return missing; })(); 7", written(7)],
  ["never ends its microtasks", "const next = () => { Promise.resolve().then(next); }; next(); 7", technicalFailure("script-time-exceeded")],
  ["never returns", "for (;;);", technicalFailure("script-time-exceeded")],
] as const) {
  test(`a Script that ${what} has its own end, and the next one its answer`, async () => {
    assert.deepEqual(await shared.evaluate(scripted(source), { ...patient, timeoutMs: 300 }), expected);
    assert.deepEqual(await shared.evaluate(scripted("1 + 1"), patient), written(2));
  });
}

test("a Script that fills its memory ends its process alone and is told so, and the next one gets its answer from a new one", async () => {
  const processes = own({ places: 1 });
  const error = await failingAtItsHeap(() => processes.evaluate(scripted("const kept = []; for (;;) kept.push(kept.length + 0.5);"), { ...patient, timeoutMs: 20_000 }));
  assert.ok(error instanceof ScriptBroken, String(error));
  assert.deepEqual([error.failure, error.message], ["script-memory-exceeded", "the Script needed more than the 64 MB of memory it may use"]);
  assert.deepEqual(await processes.evaluate(scripted("1 + 1"), patient), written(2));
});

test("a result comes back as the evaluation gives it, and so does the reason of one that was not possible", async () => {
  const context = [
    { name: "text", value: { kind: "string", value: "a\ud800b\u{1f600}" } }, { name: "rate", value: { kind: "decimal", coefficient: "125", scale: 2 } },
    { name: "amount", value: { kind: "double", bits: "4591870180066957722" } }, { name: "below", value: { kind: "double", bits: "18442240474082181120" } },
  ] as unknown as readonly Binding[];
  for (const source of ["amount", "amount * 3", "-0", "below === -Infinity", "text.length", "text.charCodeAt(1)", "text", "'\\u{1f600}'", "Number.MIN_VALUE", "null", "rate", "({})", "throw 1", "1e300"]) {
    const request = scripted(source, context);
    assert.deepEqual(await shared.evaluate(request, patient), evaluateScript(request, { timeoutMs: 1_000 }), source);
  }
  const groovy = scripted("1");
  const error = await failing(shared.evaluate({ ...groovy, script: { ...groovy.script, format: "groovy" } }, patient));
  assert.deepEqual([error.name, error.message], ["UnsupportedScriptFormat", "script-format-unsupported: groovy"]);
});

test("a process gets its own flags, the time zone and the language, and nothing else of the Worker's", async () => {
  const before = { ...process.env };
  try {
    Object.assign(process.env, { NODE_OPTIONS: "--max-old-space-size=4096", BPMN_OF_THE_WORKER: "kept", TZ: "Asia/Tokyo", LANG: "de_DE.UTF-8" });
    delete process.env["LC_ALL"];
    const { heapLimit, flags, given, env } = told(await own({}, standIn).evaluate(scripted("tell"), patient));
    // What Node's own channel and the system add is no variable of the Worker.
    const passed = Object.keys(env).filter((name) => name in process.env && !name.startsWith("__")).sort();
    assert.deepEqual([passed, env["TZ"], env["LANG"]], [["LANG", "LC_MESSAGES", "TZ"].filter((name) => name in process.env), "Asia/Tokyo", "de_DE.UTF-8"]);
    assert.deepEqual([flags, given], [["--max-old-space-size=64"], []]);
    assert.ok(heapLimit < 256 * 1_048_576, `its heap may take ${String(heapLimit)} bytes`);
    assert.deepEqual(await own().evaluate(scripted("new Date(0).getHours()"), patient), written(9));
  } finally {
    for (const name of Object.keys(process.env)) if (!(name in before)) delete process.env[name];
    Object.assign(process.env, before);
  }
});

test("Scripts share one process as long as one is free, and at most as many run at once as there are places", async () => {
  const processes = own({ places: 2 }, standIn);
  const pidOf = async (): Promise<number> => told(await processes.evaluate(scripted("tell"), patient)).pid;
  const first = await pidOf();
  assert.equal(await pidOf(), first);
  const held = new AbortController();
  const silent = failing(processes.evaluate(scripted("silent"), { ...patient, signal: held.signal }));
  const pids = await Promise.all([pidOf(), pidOf(), pidOf()]);
  assert.equal(new Set(pids).size, 1, "the three share the second place");
  assert.ok(!pids.includes(first), "the first place is taken");
  held.abort(new Error("enough"));
  assert.equal((await silent).message, "enough");
  assert.ok(await ends(first, 10_000), "the process of a Script that was ended is gone");
  assert.equal(typeof await pidOf(), "number");
});

test("a Script that gets no process in time, or is given up while it waits, never begins", async () => {
  const processes = own({ places: 1 }, standIn);
  const held = new AbortController();
  const silent = failing(processes.evaluate(scripted("silent"), { ...patient, signal: held.signal }));
  const late = await failing(processes.evaluate(scripted("killed"), { ...patient, beginWithinMs: 100 }));
  assert.ok(late instanceof ScriptNotBegun, String(late));
  const stop = new AbortController();
  const waiting = failing(processes.evaluate(scripted("killed"), { ...patient, waitSignal: stop.signal }));
  stop.abort(new Error("the Worker stops"));
  assert.equal((await waiting).message, "the Worker stops");
  held.abort(new Error("enough"));
  await silent;
});

test("a Script whose process cannot begin says nothing about the Script, and each one that waits is told", async () => {
  const processes = own({ places: 1, startAgainMs: 50, giveUpMs: 100 }, new URL("./fixtures/script-processes/missing.ts", import.meta.url));
  for (const error of await Promise.all([failing(processes.evaluate(scripted("1"), patient)), failing(processes.evaluate(scripted("2"), patient))])) {
    assert.ok(error instanceof ScriptNotBegun, String(error));
  }
});

test("a Worker makes sure of one process before it has a Script, and the first Script gets that one", async () => {
  const processes = own({}, standIn);
  processes.assertStarts();
  await processes.begin();
  const { pid } = told(await processes.evaluate(scripted("tell"), patient));
  await processes.begin();
  assert.equal(told(await processes.evaluate(scripted("tell"), patient)).pid, pid);
  processes.assertStarts();
});

test("where no process can be started, the Worker is told why and says so until one starts, though no Script asks", async (t) => {
  const folder = await mkdtemp(join(tmpdir(), "script-processes-"));
  t.after(() => rm(folder, { recursive: true }));
  const entry = join(folder, "entry.mjs");
  const processes = own({ places: 1, startAgainMs: 50, giveUpMs: 100 }, pathToFileURL(entry));
  const { message } = await failing(processes.begin());
  assert.equal(message, "no process for Scripts can be started here: it ended with code 1 before it was ready");
  assert.throws(() => { processes.assertStarts(); }, { message });
  await writeFile(entry, "process.on('message', () => undefined); process.send({ ready: true });");
  const says = (): boolean => {
    try {
      processes.assertStarts();
      return false;
    } catch {
      return true;
    }
  };
  for (const until = performance.now() + 20_000; says();) {
    assert.ok(performance.now() < until, "it never recovered");
    await new Promise((resolve) => setTimeout(resolve, 50));
  }
});

test("a further process that cannot be started is told while another one goes on, and is tried again without a Script that waits", async () => {
  const processes = own({ places: 2, startAgainMs: 50 }, standIn);
  await processes.begin();
  const held = new AbortController();
  const busy = processes.evaluate(scripted("silent"), { ...patient, signal: held.signal });
  let over = false;
  const ended = failing(busy).finally(() => { over = true; });
  await withoutStarts(async () => {
    assert.ok(await failing(processes.evaluate(scripted("tell"), { ...patient, beginWithinMs: 100 })) instanceof ScriptNotBegun);
    assert.throws(() => { processes.assertStarts(); }, /ENOENT/u);
  });
  for (;; await new Promise((resolve) => setTimeout(resolve, 20))) {
    try {
      processes.assertStarts();
      break;
    } catch (error) {
      assert.ok(!over, `only the end of the busy one brought a new process: ${String(error)}`);
    }
  }
  assert.ok(!over, "the other one goes on all the while");
  held.abort(new Error("enough"));
  assert.equal((await ended).message, "enough");
});

const { execPath } = process;
/** Has every process that is started while `work` goes on fail to begin. */
async function withoutStarts<T>(work: () => Promise<T>): Promise<T> {
  process.execPath = "/nowhere/node";
  try {
    return await work();
  } finally {
    process.execPath = execPath;
  }
}

test("Scripts wait on for the one process there is while no further one can be started, and none is refused", async () => {
  const processes = own({ startAgainMs: 50 });
  await processes.begin();
  await withoutStarts(async () => {
    const busy = processes.evaluate(scripted("Atomics.wait(new Int32Array(new SharedArrayBuffer(4)), 0, 0, 300); 0"), patient);
    const waiting = [1, 2, 3].map((value) => processes.evaluate(scripted(String(value)), patient));
    assert.deepEqual(await Promise.all([busy, ...waiting]), [0, 1, 2, 3].map(written));
  });
});

test("a Script that waits gets the first process that can be started again", async () => {
  const processes = own({ startAgainMs: 50 }, standIn);
  let waiting: Promise<EffectResult> | undefined;
  await withoutStarts(async () => {
    waiting = processes.evaluate(scripted("tell"), patient) as Promise<EffectResult>;
    waiting.catch(() => undefined);
    await new Promise((resolve) => setTimeout(resolve, 200));
    assert.throws(() => { processes.assertStarts(); }, /ENOENT/u);
  });
  assert.ok(told(await waiting!).pid > 0);
  processes.assertStarts();
});

test("a Script is refused once no process could be started for as long as it waits for one, or earlier where its attempt ends", async () => {
  await withoutStarts(async () => {
    const processes = own({ startAgainMs: 50, giveUpMs: 400 }, standIn);
    const waited = async (beginWithinMs: number): Promise<number> => {
      const begun = performance.now();
      const error = await failing(processes.evaluate(scripted("tell"), { ...patient, beginWithinMs }));
      assert.ok(error instanceof ScriptNotBegun && error.message.endsWith("ENOENT"), String(error));
      return performance.now() - begun;
    };
    const [long, short] = await Promise.all([waited(30_000), waited(150)]);
    // Node counts a timer from the time its loop last read, so one ends earlier than asked by what ran in that turn before it.
    assert.ok(long >= 350 && long < 5_000, String(long));
    assert.ok(short >= 100 && short < 350, String(short));
  });
  assert.deepEqual([scriptProcessLimits.startAgainMs, scriptProcessLimits.giveUpMs], [1_000, 10_000]);
});

test("a machine that starts no process at all is told by the system's code, without a path", async () => {
  await withoutStarts(async () => {
    assert.equal((await failing(own({ startAgainMs: 50, giveUpMs: 100 }, standIn).begin())).message, "no process for Scripts can be started here: ENOENT");
  });
});

test("a process that ends itself or gives no answer is the Script's own fault, one that is ended from outside is not", async () => {
  const processes = own({ places: 1 }, standIn);
  const exits = await failing(processes.evaluate(scripted("exits"), patient));
  assert.ok(exits instanceof ScriptBroken && exits.message === "the Script ended its process (code 3)", String(exits));
  const silent = await failing(processes.evaluate(scripted("silent"), { ...patient, timeoutMs: 50, overrunMs: 50 }));
  assert.ok(silent instanceof ScriptBroken && /did not end at its limit of 50 ms/u.test(silent.message), String(silent));
  const killed = await failing(processes.evaluate(scripted("killed"), patient));
  assert.ok(killed instanceof ScriptProcessLost, String(killed));
});

test("V8's end over what a Script asks of it is the Script's own, and so is an end with an exit code beside V8's words", async () => {
  // V8 says "# Fatal error with no security impact" of an array this long, as it does each time.
  const tooLong = await failingAtItsHeap(() => shared.evaluate(scripted("'x'.repeat(2 ** 28).split('')"), { ...patient, timeoutMs: 20_000 }));
  assert.ok(tooLong instanceof ScriptBroken && tooLong.failure === "script-process-ended" && /\(SIG[A-Z]+(, sent here after V8's last words)?\)$/u.test(tooLong.message), String(tooLong));
  // Node writes an error that nobody catches, which may quote anything, and ends the process with code 1.
  const quoting = await failing(own({ places: 1 }, standIn).evaluate(scripted("throws V8's words"), patient));
  assert.ok(quoting instanceof ScriptBroken && quoting.message === "the Script ended its process (code 1)", String(quoting));
});

test("a process that is not gone after V8's last words is ended for them, and its Script has not taken too long", async () => {
  const processes = own({ places: 1 }, standIn);
  const within = { ...patient, timeoutMs: 1_000, overrunMs: 4_000 };
  const full = await failing(processes.evaluate(scripted("fills its heap and stays"), within));
  assert.ok(full instanceof ScriptBroken && full.failure === "script-memory-exceeded", String(full));
  const failed = await failing(processes.evaluate(scripted("fails a V8 check and stays"), within));
  assert.ok(failed instanceof ScriptProcessLost && failed.message === failedV8Check, String(failed));
});

test("V8's last words that came before a Script's limit decide, and a process without any has taken too long", async () => {
  const processes = own({ places: 1 }, standIn);
  const ending = (source: string) => failing(processes.evaluate(scripted(source), { ...patient, timeoutMs: 50, overrunMs: 200 }));
  const failed = await ending("fails a V8 check and stays");
  assert.ok(failed instanceof ScriptProcessLost && failed.message === failedV8Check, String(failed));
  const otherwise = await ending("fails otherwise and stays");
  assert.ok(otherwise instanceof ScriptBroken && otherwise.message === "the Script ended its process (SIGKILL, sent here after V8's last words)", String(otherwise));
  const silent = await ending("silent");
  assert.ok(silent instanceof ScriptBroken && silent.failure === "script-time-exceeded", String(silent));
});

test("a process without a Script ends after a while, and the next Script gets a new one", async () => {
  const processes = own({ idleMs: 50 }, standIn);
  const { pid } = told(await processes.evaluate(scripted("tell"), patient));
  assert.ok(await ends(pid, 10_000));
  assert.notEqual(told(await processes.evaluate(scripted("tell"), patient)).pid, pid);
});

for (const [what, callback] of [["never ends", "for (;;);"], ["throws", "throw new Error('late')"], ["fills its memory", "const kept = []; for (;;) kept.push(kept.length + 0.5);"]] as const) {
  test(`a Script whose FinalizationRegistry has a callback that ${what} gets its answer, and the next one too`, async () => {
    const processes = own({ places: 1 });
    const source = `const registry = new FinalizationRegistry(() => { ${callback} }); for (let i = 0; i < 300; i += 1) registry.register({ i }, i);
      let garbage = []; for (let i = 0; i < 300000; i += 1) garbage = [i, String(i)]; 7`;
    assert.deepEqual(await processes.evaluate(scripted(source), patient), written(7));
    assert.deepEqual(await processes.evaluate(scripted("1 + 1"), { ...patient, overrunMs: 1_000 }), written(2));
  });
}

test("an idle process is ended and its place is free again, also where it hears nothing any more", async () => {
  const processes = own({ places: 1, idleMs: 50 }, standIn);
  const pid = pidIn(await processes.evaluate(scripted("lingers"), patient));
  after(() => { if (lives(pid)) process.kill(pid, "SIGKILL"); });
  assert.ok(await ends(pid, 10_000));
  assert.notEqual(told(await processes.evaluate(scripted("tell"), patient)).pid, pid);
});

test("a Worker that ends takes its idle processes with it, also one that hears nothing any more", async () => {
  const { stdout } = await promisify(execFile)(process.execPath, [fileURLToPath(new URL("./fixtures/script-processes/owner.ts", import.meta.url))]);
  const pid = pidIn(JSON.parse(stdout) as EffectResult);
  after(() => { if (lives(pid)) process.kill(pid, "SIGKILL"); });
  assert.ok(await ends(pid, 10_000));
});

test("a Script process outlives its Worker by no more than its Script's limit, and a signal to the whole group does not end the Script", async () => {
  const owner = spawn(process.execPath, [fileURLToPath(new URL("./fixtures/script-processes/owner.ts", import.meta.url)), "3000"], { stdio: ["ignore", "pipe", "inherit"] });
  after(() => { owner.kill("SIGKILL"); });
  await once(owner.stdout, "data");
  const [pid] = await childrenOf(owner.pid!);
  process.kill(pid!, "SIGTERM");
  process.kill(pid!, "SIGINT");
  owner.kill("SIGKILL");
  await once(owner, "exit");
  assert.ok(!await ends(pid!, 500), "it is in its endless loop");
  assert.ok(await ends(pid!, 15_000), "it ended at the limit of 3 s");
});

test("Linux ends a Script process before the Worker when the machine runs short of memory", { skip: process.platform !== "linux" }, async () => {
  const entry = spawn(process.execPath, [fileURLToPath(new URL("../dist/script-process.js", import.meta.url))], { stdio: ["ignore", "ignore", "inherit", "ipc"] });
  after(() => { entry.kill("SIGKILL"); });
  await once(entry, "message");
  assert.equal((await readFile(`/proc/${String(entry.pid)}/oom_score_adj`, "utf8")).trim(), "1000");
  entry.disconnect();
  await once(entry, "exit");
});

/** One attempt of the Activity over `processes`, the heartbeat details it left and what the Worker's log says of it. */
function attempt(processes: InstanceType<typeof ScriptProcesses>, source: string, { heartbeatDetails, stoppingMs }: { heartbeatDetails?: unknown; stoppingMs?: number } = {}) {
  const logged: { readonly message: string; readonly meta: Readonly<Record<string, unknown>> }[] = [];
  const quiet = (): void => undefined;
  const logger = { log: quiet, trace: quiet, debug: quiet, info: quiet, error: quiet, warn: (message: string, meta = {}): void => { logged.push({ message, meta }); } };
  const environment = new MockActivityEnvironment({ heartbeatDetails }, { logger });
  const left: unknown[] = [];
  environment.on("heartbeat", (details: unknown) => { left.push(details); });
  const { evaluateScript: activity } = createScriptActivity(300, processes, stoppingMs);
  return { environment, left, logged, outcome: environment.run(activity, scripted(source)).then((answer: unknown) => answer, (error: unknown) => error) };
}

for (const [how, source, last] of [
  ["from outside", "killed", "the process of a Script was ended from outside by SIGKILL"],
  ["by a failed check of V8's own", "fails a V8 check", failedV8Check],
] as const) {
  test(`a process ended ${how} is repeated twice, and the third time is the Script's technical failure`, async () => {
    const processes = own({ places: 1 }, standIn);
    let heartbeatDetails: unknown;
    for (const lost of [1, 2]) {
      const { outcome, left } = attempt(processes, source, { heartbeatDetails });
      const error = await outcome;
      assert.ok(error instanceof ScriptProcessLost, inspect(error));
      assert.equal(error.message, last);
      heartbeatDetails = left.at(-1);
      assert.deepEqual(heartbeatDetails, { lostProcesses: lost });
    }
    // An attempt that ended for another reason leaves the count as it is, so Temporal's own number of attempts is no measure.
    const { outcome, logged } = attempt(processes, source, { heartbeatDetails });
    assert.deepEqual(await outcome, technicalFailure("script-process-lost"));
    assert.deepEqual(logged.map(({ message }) => message), [`a Script failed: it lost its process 3 times, at last so: ${last}`]);
  });
}

for (const [what, then, isEnd] of [
  ["gets its answer", "tell", (end: unknown) => told(end as EffectResult).pid > 0],
  ["is told that its memory was full, also where V8 fails a check beside that", "fails a V8 check, its heap full", (end: unknown) => { assert.deepEqual(end, technicalFailure("script-memory-exceeded")); return true; }],
] as const) {
  test(`a Script whose process V8 ended once by a failed check of its own ${what} at the next attempt`, async () => {
    const directory = await mkdtemp(join(tmpdir(), "script-checks-"));
    after(() => rm(directory, { recursive: true, force: true }));
    const processes = own({ places: 1 }, standIn);
    const source = `after 1 processes noted in ${join(directory, "given")} failed: ${then}`;
    const first = attempt(processes, source);
    const error = await first.outcome;
    assert.ok(error instanceof ScriptProcessLost, inspect(error));
    assert.ok(isEnd(await attempt(processes, source, { heartbeatDetails: first.left.at(-1) }).outcome));
  });
}

test("a Script that ends its process is a technical failure at once, and a process that cannot begin fails an attempt that is repeated", async () => {
  assert.deepEqual(await attempt(own({ places: 1 }, standIn), "exits").outcome, technicalFailure("script-process-ended"));
  const error = await attempt(own({}, new URL("./fixtures/script-processes/missing.ts", import.meta.url)), "1").outcome;
  assert.ok(error instanceof ScriptNotBegun && !(error instanceof ApplicationFailure), String(error));
});

test("each way a Script fails is one line in the Worker's log, with its code and without a word of the Script's", async () => {
  const processes = own({ places: 1 });
  const broken = own({ places: 1 }, standIn);
  for (const [by, source, code, message] of [
    [processes, "throw new Error('the secret of ' + 'the Script')", "script-error-thrown", "a Script failed: it threw an error"],
    [processes, "for (;;); 'secret'", "script-time-exceeded", "a Script failed: it did not end at its limit of 300 ms"],
    [broken, "exits", "script-process-ended", "a Script failed: the Script ended its process (code 3)"],
  ] as const) {
    const { logged, outcome } = attempt(by, source);
    assert.deepEqual(await outcome, technicalFailure(code), source);
    assert.deepEqual(logged.map(({ message: line, meta }) => [line, meta["elementId"], meta["code"]]), [[message, "Script", code]]);
    assert.doesNotMatch(JSON.stringify(logged), /secret/u);
  }
  const good = attempt(processes, "1");
  assert.deepEqual([await good.outcome, good.logged], [written(1), []]);
});

test("a Script under way while its Worker stops may end within the time for it, and is then ended and repeated", async () => {
  const processes = own({ places: 1 });
  assert.deepEqual(await attempt(processes, "1").outcome, written(1));
  const ending = attempt(processes, "const end = Date.now() + 100; while (Date.now() < end); 7", { stoppingMs: 30_000 });
  ending.environment.cancel("WORKER_SHUTDOWN");
  assert.deepEqual(await ending.outcome, written(7));
  const standing = own({ places: 1 }, standIn);
  const { pid } = told(await standing.evaluate(scripted("tell"), patient));
  const cut = attempt(standing, "silent", { stoppingMs: 50 });
  await new Promise((resolve) => setImmediate(resolve));
  const waiting = attempt(standing, "tell", { stoppingMs: 30_000 });
  waiting.environment.cancel("WORKER_SHUTDOWN");
  cut.environment.cancel("WORKER_SHUTDOWN");
  for (const error of [await waiting.outcome, await cut.outcome]) {
    assert.ok(error instanceof ApplicationFailure && error.type === "WorkerStopped" && error.nonRetryable !== true, String(error));
  }
  assert.ok(await ends(pid, 10_000));
});

test("a Script whose attempt nobody waits for any more is ended", async () => {
  const processes = own({ places: 1 }, standIn);
  const { pid } = told(await processes.evaluate(scripted("tell"), patient));
  const { environment, outcome } = attempt(processes, "silent");
  await new Promise((resolve) => setImmediate(resolve));
  environment.cancel("CANCELLED");
  assert.ok(await outcome instanceof CancelledFailure);
  assert.ok(await ends(pid, 10_000));
});
