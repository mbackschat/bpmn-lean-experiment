/** Every read that ends as `unavailable`, and every receipt without a status, tells the host's reporter why, once. */
import assert from "node:assert/strict";
import { test } from "node:test";

import {
  EngineDefinitionStartStatus,
  EngineOpenWorkStatus,
  EnginePublicationStatus,
  EngineStartDescriptionStatus,
  EngineStop,
  completeWork,
  describeBpmnDefinitionVersionStart,
  engineProcessLocatorForCanonicalProcess,
  observeEngineProcessExecution,
  observeEngineProcessFlowNodeOccurrences,
  observeOpenWork,
  prepareBpmnDefinitionVersionStart,
  startBpmnDefinitionVersion,
  type EngineHost,
} from "@bpmn-lean/engine-api";
import { EndedUnreadableError, PageKind, type ProcessHost } from "@bpmn-lean/temporal-host/host";

import { deployed, limits, scenarioBytes, sha256, standardProfile, testHost, testPopulation } from "./support.ts";

const locator = engineProcessLocatorForCanonicalProcess(testPopulation, "read");
const lost = new Error("connection refused");
const failing = () => Promise.reject(lost);

async function started() {
  const host = testHost();
  const { processes } = host;
  const answering: ProcessHost = {
    start: (request) => processes.start(request), command: (...given) => processes.command(...given), deliver: (...given) => processes.deliver(...given),
    release: (...given) => processes.release(...given),
    observation: (id) => processes.observation(id), taskObservation: (...given) => processes.taskObservation(...given), hostView: (id) => processes.hostView(id), describe: (id) => processes.describe(id),
    publication: (...given) => processes.publication(...given),
    failing: (taskQueue) => processes.failing(taskQueue),
    instancesSince: (...given) => processes.instancesSince(...given), endedSince: (...given) => processes.endedSince(...given),
    startVerdict: (workflowId) => processes.startVerdict(workflowId),
    retentionMs: () => processes.retentionMs(),
  };
  const bytes = await scenarioBytes("user-task-preserved-notation/process.bpmn");
  const request = await deployed({
    host, bytes, sourceId: "approval", expectedSha256: await sha256(bytes), profile: standardProfile,
    expectedProcessId: "Process_SequentialUserTask", version: 1, processInstanceId: "read", initialVariables: [], limits,
  });
  const prepared = await prepareBpmnDefinitionVersionStart(request);
  const start = await startBpmnDefinitionVersion(request);
  if (prepared.status !== EngineDefinitionStartStatus.Admitted || start.status !== EngineDefinitionStartStatus.Started) throw new Error("not started");
  const open = await observeOpenWork({ host, locator, hostingProcessInstanceId: "read" });
  if (!("openUserTasks" in open)) throw new Error(open.status);
  const [task] = open.openUserTasks;
  const complete = (at: EngineHost, commandId: string) =>
    completeWork({ host: at, locator, hostingProcessInstanceId: "read", completion: { commandId, taskId: task!.id, values: [] } }, Infinity);
  const publication = { locator, definition: start.definition, processInstanceId: "read", afterRevision: 0 };

  /** What `read` answers at a host whose processes are `differing`, and what that host's reporter was told. */
  const at = async <Answer>(differing: Partial<ProcessHost>, read: (host: EngineHost) => Promise<Answer>, reports = true) => {
    const told: unknown[] = [];
    const answer = await read({
      ...host,
      processes: { ...answering, ...differing },
      reportFailure: (error) => {
        told.push(error);
        if (!reports) throw new Error("no answer may depend on its report");
      },
    });
    return { answer, told };
  };
  return { host, at, complete, publication, intent: prepared.intent };
}

test("each read the host fails is unavailable as before and tells the failure once, also to a reporter that fails", async () => {
  const { at, publication, intent } = await started();
  const described = (host: EngineHost) => describeBpmnDefinitionVersionStart({ host, processInstanceId: "read", expectedIntent: intent });
  for (const reports of [true, false]) {
    for (const [place, { answer, told }, expected] of [
      ["an open instance", await at({ describe: failing }, (host) => observeOpenWork({ host, locator, hostingProcessInstanceId: "read" }), reports),
        { status: EngineOpenWorkStatus.Unavailable }],
      ["an execution page", await at({ publication: failing }, (host) => observeEngineProcessExecution({ ...publication, host }), reports),
        { status: EnginePublicationStatus.Unavailable }],
      ["the state at the head", await at({ observation: failing }, (host) => observeEngineProcessExecution({ ...publication, host }), reports),
        { status: EnginePublicationStatus.Unavailable }],
      ["an occurrence page", await at({ publication: failing }, (host) => observeEngineProcessFlowNodeOccurrences({ ...publication, host }), reports),
        { status: EnginePublicationStatus.Unavailable }],
      ["a start's chain", await at({ describe: failing }, described, reports), EngineStartDescriptionStatus.Unavailable],
      ["a start's verdict", await at({ hostView: failing }, described, reports), EngineStartDescriptionStatus.Unavailable],
    ] as const) {
      assert.deepEqual(answer, expected, place);
      assert.equal(told.length, 1, place);
      assert.equal(told[0], lost, place);
    }
  }
});

test("a command that finds its instance ended tells why the final status is missing", async () => {
  const { host, at, complete } = await started();
  await complete(host, "first");
  const { answer, told } = await at({ observation: failing }, (failed) => complete(failed, "second"));
  assert.deepEqual(answer, { kind: "processClosed", commandId: "second", receipt: { processInstanceId: "read", status: null } });
  assert.equal(told.length, 1);
  assert.equal(told[0], lost);
});

test("a publication whose earlier part is being read, or is tried again only after a pause, is unavailable and nobody is told", async () => {
  const { at, publication } = await started();
  for (const observe of [observeEngineProcessExecution, observeEngineProcessFlowNodeOccurrences]) {
    for (const [paused, expected] of [[false, {}], [true, { paused: true }]] as const) {
      assert.deepEqual(await at({ publication: async () => ({ kind: "pending", paused }) }, async (host) => await observe({ ...publication, host })),
        { answer: { status: EnginePublicationStatus.Unavailable, ...expected }, told: [] });
    }
    assert.deepEqual((await at({ publication: async () => ({ kind: PageKind.Gap, retainedAfterRevision: 3, headRevision: 9, early: true }) }, async (host) => await observe({ ...publication, host }))).answer,
      { status: EnginePublicationStatus.Gap, retainedAfterRevision: 3, headRevision: 9, early: true });
  }
});

test("a read that succeeds is told to nobody", async () => {
  const { at, publication } = await started();
  const read = await at({}, (host) => observeEngineProcessExecution({ ...publication, host }));
  assert.deepEqual([read.answer.status, read.told], [EnginePublicationStatus.Available, []]);
});

// The answer says what a reader can go on with; only the report holds why the chain answers no Query, as a replay that fails.
test("a terminated chain that answers no more is unavailable as ended, and tells why once", async () => {
  const { at, publication } = await started();
  const ended = new EndedUnreadableError("chain", new Error("[TMPRL1100] Nondeterminism error"));
  for (const reports of [true, false]) {
    for (const observe of [observeEngineProcessExecution, observeEngineProcessFlowNodeOccurrences]) {
      const { answer, told } = await at({ publication: () => Promise.reject(ended) }, async (host) => await observe({ ...publication, host }), reports);
      assert.deepEqual(answer, { status: EnginePublicationStatus.Unavailable, stopped: EngineStop.EndedOutsideEngine });
      assert.equal(told.length, 1);
      assert.equal(told[0], ended);
    }
  }
});
