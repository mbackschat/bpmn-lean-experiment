/**
 * That the SDK still builds a Workflow through the method the engine's Worker overrides (`engine-worker.ts`). The method is
 * protected and no part of the SDK's published interface, so the type checker is no guard of who calls it and when: here a
 * replay Worker of the installed SDK reads a history, which needs no server, and the admission's own process answers.
 */
import assert from "node:assert/strict";
import { fileURLToPath } from "node:url";
import { test, type TestContext } from "node:test";

import { DefaultLogger, Runtime, Worker, bundleWorkflowCode } from "@temporalio/worker";
import { EvictionReason } from "@temporalio/worker/lib/replay";
import { VMWorkflowThreadProxy } from "@temporalio/worker/lib/workflow/threaded-vm";

import type { JsonValue } from "../src/port.ts";
import { programOf } from "./fixtures/programs.ts";
import type { Validating } from "./fixtures/verdict-workflows.ts";

const load = (name: string): Promise<unknown> => import(new URL(`../dist/${name}.js`, import.meta.url).href);
const { EngineWorker, StepFaults, leaving, passesGate } = await load("engine-worker") as typeof import("../src/engine-worker.ts");
const { GivenBack } = await load("rebuild-gate") as typeof import("../src/rebuild-gate.ts");
const { UnfitRelease } = await load("run-verdict") as typeof import("../src/run-verdict.ts");
const { rejectionType } = await load("host-contract") as typeof import("../src/host-contract.ts");

Runtime.install({ logger: new DefaultLogger("WARN") });

const inline = (body: string): Promise<JsonValue> => programOf(new TextEncoder().encode(`<?xml version="1.0" encoding="UTF-8"?><definitions
  xmlns="http://www.omg.org/spec/BPMN/20100524/MODEL" id="D" targetNamespace="urn:t"><process id="P" isExecutable="true"><startEvent id="S"/>${body}<endEvent id="E"/>
  <sequenceFlow id="f" sourceRef="S" targetRef="A"/><sequenceFlow id="g" sourceRef="A" targetRef="E"/></process></definitions>`));
const admitted = await inline('<userTask id="A"/>');
/** Admission refuses a Call nothing carries. */
const refused = await inline('<callActivity id="A" calledElement="Nowhere"/>');

const written = (value: unknown) => ({ metadata: { encoding: Buffer.from("json/plain").toString("base64") }, data: Buffer.from(JSON.stringify(value)).toString("base64") });
/** The history of a Run of `type` that took `args` and ended in its first Workflow Task. */
const closedRun = (type: string, args: readonly unknown[], last: object = { eventType: "EVENT_TYPE_WORKFLOW_EXECUTION_COMPLETED", workflowExecutionCompletedEventAttributes: { workflowTaskCompletedEventId: "4" } }) => ({ events: [
  { eventId: "1", eventType: "EVENT_TYPE_WORKFLOW_EXECUTION_STARTED", workflowExecutionStartedEventAttributes: { workflowType: { name: type },
    taskQueue: { name: "q" }, input: { payloads: args.map(written) }, workflowTaskTimeout: "30s", originalExecutionRunId: "r", firstExecutionRunId: "r", attempt: 1 } },
  { eventId: "2", eventType: "EVENT_TYPE_WORKFLOW_TASK_SCHEDULED", workflowTaskScheduledEventAttributes: { taskQueue: { name: "q" }, startToCloseTimeout: "30s", attempt: 1 } },
  { eventId: "3", eventType: "EVENT_TYPE_WORKFLOW_TASK_STARTED", workflowTaskStartedEventAttributes: { scheduledEventId: "2" } },
  { eventId: "4", eventType: "EVENT_TYPE_WORKFLOW_TASK_COMPLETED", workflowTaskCompletedEventAttributes: { scheduledEventId: "2", startedEventId: "3" } },
  { eventId: "5", ...last },
].map((event) => ({ ...event, eventTime: "2026-12-28T12:00:00Z" })) });

const workflowBundle = await bundleWorkflowCode({ workflowsPath: fileURLToPath(new URL("fixtures/verdict-workflows.ts", import.meta.url)), logger: new DefaultLogger("ERROR") });

/** Replays a Run of `type` that was sent `sent`; its Workflow checks that it is given `beside` after the first argument, and fails the replay otherwise. */
const replayed = (type: string, sent: readonly [object, ...unknown[]], beside: readonly unknown[]): Promise<void> => {
  const [first, ...more] = sent;
  return EngineWorker.runReplayHistory({ workflowBundle }, closedRun(type, [{ ...first, expected: beside }, ...more]), "W");
};

test("the installed SDK gives a process Workflow the Run's argument and the verdict, and nothing else that was sent", async () => {
  assert.equal(typeof (Worker.prototype as unknown as Record<string, unknown>)["createWorkflow"], "function");
  const started = { kind: "start", program: admitted };
  await replayed("runProcess", [started], [{ refused: null }]);
  await replayed("runProcess", [started, { refused: "sent by a caller" }, 3], [{ refused: null }]);
  await replayed("runProcess", [{ kind: "start", program: refused }], [{ refused: "work.call.calledProcessMissing" }]);
  await assert.rejects(replayed("runProcess", [started], []), "the Workflow's own look decides");
});

test("the installed SDK's Workflow has the three methods that the gate of the rebuilds wraps, and one thread runs them all", async (context) => {
  assert.deepEqual(Object.getOwnPropertyNames(VMWorkflowThreadProxy.prototype).sort(), ["activate", "constructor", "dispose", "getAndResetSinkCalls"]);
  const seen: unknown[] = [];
  const sdk = Worker.prototype as unknown as { createWorkflow: (...given: unknown[]) => Promise<{ workflow: object }> };
  const { createWorkflow } = sdk;
  context.mock.method(sdk, "createWorkflow", async function (this: Worker, ...given: unknown[]) {
    seen.push(this.options.workflowThreadPoolSize);
    return createWorkflow.apply(this, given);
  });
  await replayed("other", [{}, 2], [2]);
  assert.deepEqual(seen, [1]);
});

test("a Run is rebuilt once it answers what its history does not hold, and its turn is in vain where it fails or is dropped", async () => {
  const activation = { isReplaying: true, jobs: [{ initializeWorkflow: {} }] };
  const query = { isReplaying: true, jobs: [{ queryWorkflow: {} }] };
  for (const [what, given, outcome, told] of [
    ["a step of its history", activation, { successful: {} }, []],
    ["a new step", { ...activation, isReplaying: false }, { successful: {} }, [true]],
    ["a Query alone, which the core marks as a replay", query, { successful: {} }, [true]],
    ["a history that it cannot replay", activation, { failed: {} }, [false]],
    ["a new step that fails", { ...activation, isReplaying: false }, { failed: {} }, [false]],
    ["a thread that ended", activation, null, [false]],
  ] as const) {
    const leaves: boolean[] = [];
    const workflow = leaving({
      activate: async () => outcome ?? Promise.reject(new Error("the thread ended")), getAndResetSinkCalls: async () => [], dispose: async () => undefined,
    } as Parameters<typeof leaving>[0], (answered) => { leaves.push(answered); });
    await workflow.activate(given).catch(() => undefined);
    assert.deepEqual(leaves, told, what);
    await workflow.dispose();
    assert.deepEqual(leaves, [...told, false], `${what}, then dropped`);
  }
});

test("any other Workflow keeps what it was sent", async () => {
  await replayed("other", [{ program: refused }, 2], [2]);
});

test("the log names the Workflow and the kind of cause of every step that cannot be carried out, however the installed SDK learns of it, but none that only lost its turn", async (context) => {
  // As the SDK's logger prints it: what stands beside the message goes over several lines, so whoever searches for one finds both only in the message.
  const printed: string[] = [];
  context.mock.method(process.stderr, "write", (text: string) => { printed.push(text); return true; });
  const faults = () => printed.filter((text) => text.includes("The engine cannot"));
  const told = async (run: Promise<void>): Promise<readonly unknown[]> => {
    printed.length = 0;
    await assert.rejects(run);
    return faults().map((text) => /^.* \[WARN\] (The engine cannot .*) \{$/mu.exec(text)?.[1] ?? text);
  };
  const [otherRelease, failed] = ['The engine cannot carry out a step of the Workflow "W": this release cannot continue it', 'The engine cannot carry out a step of the Workflow "W": the step failed'];
  assert.deepEqual(await told(replayed("other", [{ secret: "4711" }, 2], [3])), [failed], "a throw in the Workflow");
  assert.doesNotMatch(faults().join(), /4711|was given/u, "no value, and no message, which can hold one");
  const timer = { eventType: "EVENT_TYPE_TIMER_STARTED", timerStartedEventAttributes: { timerId: "1", startToFireTimeout: "1s", workflowTaskCompletedEventId: "4" } };
  assert.deepEqual(await told(EngineWorker.runReplayHistory({ workflowBundle }, closedRun("other", [{ expected: [] }], timer), "W")), [otherRelease], "a step that the history does not hold");

  assert.deepEqual(await told(EngineWorker.runReplayHistory({ workflowBundle }, closedRun("other", [{ expected: [] }], timer), 'a "b"\n[WARN]\u001b\u0085\u2028c')),
    [String.raw`The engine cannot carry out a step of the Workflow "a \"b\"\n[WARN]\u001b\u0085\u2028c": this release cannot continue it`], "one line, whatever a caller named it");

  const sdk = Worker.prototype as unknown as { createWorkflow: () => Promise<unknown> };
  for (const [error, lines] of [[new GivenBack("its time ran out"), []], [new UnfitRelease("no program for it"), [otherRelease]], [new Error("it cannot be built"), [failed]]] as const) {
    const fails = context.mock.method(sdk, "createWorkflow", () => Promise.reject(error));
    assert.deepEqual(await told(replayed("other", [{}, 2], [2])), lines, error.message);
    fails.mock.restore();
  }
});

/** What the installed SDK answers the Updates `asked`, one Workflow Task each, of a waiting process Workflow `workflowId` that the engine's Worker built. */
async function answersTo(context: TestContext, workflowId: string, asked: readonly (Validating | "an Update nobody handles")[]): Promise<readonly unknown[]> {
  type Built = { readonly workflow: { activate(activation: object): Promise<{ failed?: unknown; successful?: { commands?: readonly { updateResponse?: Record<string, unknown> }[] } }>; dispose(): Promise<void> } };
  type Building = (this: Worker, activation: object, init: object, codec: unknown) => Promise<Built>;
  const sdk = Worker.prototype as unknown as { createWorkflow: Building };
  const { createWorkflow } = sdk;
  const payload = (value: unknown) => ({ metadata: { encoding: Buffer.from("json/plain") }, data: Buffer.from(JSON.stringify(value)) });
  /** `message`, a decoded one whose unset fields stand in its prototype, with `changes`. */
  const but = (message: object, changes: object): object => Object.assign(Object.create(Object.getPrototypeOf(message) as object) as object, message, changes);
  const answers: unknown[] = [];
  let own = false;
  const mocked = context.mock.method(sdk, "createWorkflow", async function (this: Worker, activation: object, init: object, codec: unknown) {
    if (own) return createWorkflow.call(this, activation, init, codec);
    own = true;
    const given = but(init, { workflowId, arguments: [payload({ kind: "start", program: admitted, expected: [{ refused: null }], waits: true })] });
    const began = but(activation, { runId: "own", jobs: [{ initializeWorkflow: given }] });
    const { workflow } = await (EngineWorker.prototype as unknown as { createWorkflow: Building }).createWorkflow
      .call(this, began, given, codec);
    assert.equal((await workflow.activate(began)).failed ?? null, null);
    // The commands are copied out of the Workflow's own realm, whose arrays no strict comparison takes for this one's.
    for (const [index, input] of asked.entries()) {
      const { failed, successful } = await workflow.activate(but(began, { isReplaying: false, jobs: [{ doUpdate: { id: String(index),
        protocolInstanceId: String(index), name: input === "an Update nobody handles" ? input : "step", input: [payload(input)], headers: {}, runValidator: true } }] }));
      answers.push(failed != null ? "the Workflow Task failed" : [...successful?.commands ?? []].flatMap(({ updateResponse }) =>
        updateResponse == null ? [] : Object.keys(updateResponse).filter((key) => key !== "protocolInstanceId" && updateResponse[key] != null)));
    }
    await workflow.dispose();
    return createWorkflow.call(this, activation, init, codec);
  });
  await replayed("runProcess", [{ kind: "start", program: admitted }], [{ refused: null }]);
  mocked.mock.restore();
  return answers;
}

test("the log names the Workflow whose step breaks as an Update is judged, in the same words though no Workflow Task fails, and none that refuses one", async (context) => {
  const printed: string[] = [];
  context.mock.method(process.stderr, "write", (text: string) => { printed.push(text); return true; });
  const lines = () => printed.splice(0).filter((text) => text.includes("The engine cannot"));
  assert.deepEqual(await answersTo(context, "healthy", ["takes", { refuses: rejectionType }, "an Update nobody handles"]), [["accepted", "completed"], ["rejected"], ["rejected"]]);
  assert.deepEqual(lines(), [], "what a healthy instance answers");
  for (const breaks of ["breaks", "fills the stack"] as const) {
    assert.deepEqual(await answersTo(context, breaks, [breaks, breaks]), [["rejected"], ["rejected"]], "the Run goes on, so nothing but its answer tells of it");
    const told = lines();
    assert.deepEqual(told.map((text) => /^.* \[WARN\] (The engine cannot .*) \{$/mu.exec(text)?.[1] ?? text), [`The engine cannot carry out a step of the Workflow "${breaks}": the step failed`], "once");
    assert.doesNotMatch(told.join(), /4711|variant|stack size/u, "no value, and no message, which can hold one");
  }
});

test("a Workflow that a Worker gave back is named once it fails by itself, and then once in ten minutes for each cause", () => {
  const [lines, minute] = [[] as unknown[][], 60_000];
  let now = 0;
  const steps = new StepFaults((about) => { lines.push([now / minute, about.workflowId, about.cause]); }, () => now);
  const attempt = (workflowId: string, reason: EvictionReason, error?: Error): void => {
    steps.builds(workflowId, `run of ${workflowId}`);
    if (error !== undefined) steps.threw(`run of ${workflowId}`, error);
    steps.dropped(`run of ${workflowId}`, reason);
  };
  attempt("A", EvictionReason.LANG_FAIL, new GivenBack("its time ran out"));
  attempt("A", EvictionReason.CACHE_FULL);
  assert.deepEqual(lines, []);
  for (now = minute; now <= 12 * minute; now += minute / 2) attempt("A", EvictionReason.NONDETERMINISM);
  now = 12 * minute;
  attempt("A", EvictionReason.LANG_FAIL);
  attempt("B", EvictionReason.LANG_FAIL);
  steps.dropped("a Run that was never built", EvictionReason.LANG_FAIL);
  assert.deepEqual(lines, [[1, "A", "this release cannot continue it"], [11, "A", "this release cannot continue it"], [12, "A", "the step failed"], [12, "B", "the step failed"]]);
});

test("every Workflow passes the gate of the rebuilds, one that nobody thought of too, but for those that are named with their reason", () => {
  const types = ["runProcess", "runIntakePart", "runIntakeKey", "runIntakeCommand", "runIntakeRoom", "a kind of tomorrow", "toString", undefined];
  assert.deepEqual(types.filter((type) => !passesGate(type)), []);
  const exceptions = ["runPopulationIngress", "runRegistryShard", "runKeyShard", "runDeployment", "runTimerDriver", "runTimerStartFiring"];
  assert.deepEqual(exceptions.filter(passesGate), []);
});
