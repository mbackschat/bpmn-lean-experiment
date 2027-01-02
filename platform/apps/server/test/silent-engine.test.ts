/** What a person is told whose page or press asks an engine that answers nothing, as one whose Worker is gone or whose Runs all fail. */
import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import { test } from "node:test";
import { setTimeout as pause } from "node:timers/promises";

import {
  claimedTasksPath, decodeWorkTaskSnapshot, definitionNoticesPath, definitionScheduleOccurrencesPath, definitionSchedulePath, definitionSchedulesPath, definitionTimerStartPath, definitionVersionStartPath, definitionVersionsPath, enginePopulationPath, executionPublicationExportPath,
  executionPublicationPath, failingInstancesPath, flowNodeMetricsPath, freedClaimPath, incidentActionPath, incidentDetailPath, incidentsPath, instanceSearchPath, instanceWaitingStepsPath, operatorAuditExportPath,
  messageStartPublicationPath, processInstancesPath, stoppedInstancesPath, timerStartsPath, unknownInstancesPath, workTaskClaimPath, workTaskCompletionPath, workTaskPath, workTaskReleasePath, workTasksPath,
} from "@bpmn-lean/platform-contracts";

import { deploying, repositoryFile, withSilenceableServer } from "./support/silenceable-server.ts";
import type { Answer, SilenceableServer } from "./support/silenceable-server.ts";

/** Of which four fifths are longer than the second in which the notices of a version wait for the engine. */
const answerLimitMs = 1_500;
const inTime = (report: string): boolean => !report.includes("got no answer in time");
const unread = { code: "workSnapshotUnavailable", message: "This task cannot be read at the moment. Nothing was changed, and a claim on it stays as it is. Try again in a moment." };
const errorOf = ({ status, body }: Answer) => [status, (body as Readonly<{ error?: unknown }>).error];

/** A claimed task of a running instance, on a server whose requests have `answerLimitMs`. */
async function claimedTask({ send, deploy, restart }: SilenceableServer) {
  const review = await deploy("review.bpmn", "cibseven-2.2.0", await readFile(repositoryFile("scenarios/user-task-assignment-form-metadata/process.bpmn")));
  const started = await send("PUT", definitionVersionStartPath(review.processId, review.version, "first"), JSON.stringify({ initialVariables: [] }));
  assert.equal(started.status, 201, JSON.stringify(started.body));
  const taskId = decodeWorkTaskSnapshot((await send("GET", workTasksPath())).body).tasks[0]!.task.id;
  assert.equal((await send("PUT", workTaskClaimPath(taskId), JSON.stringify({ actionId: "claim", expectedGeneration: 0 }))).status, 201);
  await restart(answerLimitMs);
  const complete = (actionId: string) => send("PUT", workTaskCompletionPath(actionId),
    JSON.stringify({ taskId, expectedClaimGeneration: 1, submittedValues: [{ key: "approved", value: { kind: "boolean", value: true } }] }));
  return { review, taskId, complete };
}

test("whoever opens, claims, gives back, frees or completes a task is told that it cannot be read now, and the same press works afterwards", { timeout: 30_000 }, async () => {
  await withSilenceableServer(async (server) => {
    const { engine, failures, send } = server;
    const { taskId, complete } = await claimedTask(server);
    engine.fallSilent();
    assert.deepEqual(errorOf(await send("GET", workTaskPath(taskId))), [503, unread]);
    assert.deepEqual(errorOf(await send("PUT", workTaskClaimPath(taskId), JSON.stringify({ actionId: "again", expectedGeneration: 1 }))), [503, unread]);
    assert.deepEqual(errorOf(await send("DELETE", workTaskReleasePath(taskId, { actionId: "back", generation: 1 }))), [503, unread]);
    assert.deepEqual(errorOf(await send("PUT", freedClaimPath("free"), JSON.stringify({ taskId, heldBy: "demo-user", generation: 1 }))), [503, unread]);
    assert.deepEqual(errorOf(await complete("complete")), [503, unread]);
    assert.deepEqual(failures.reports, [], "no request failed by a fault of the server");
    engine.answerAgain();
    const { status, body } = await complete("complete");
    assert.deepEqual([status, (body as Readonly<{ state: string }>).state], [200, "committed"]);
  });
});

test("what was stored and sent while the engine fell silent is told as open, and the same request tells its end", { timeout: 30_000 }, async () => {
  await withSilenceableServer(async (server) => {
    const { engine, failures, send } = server;
    const { taskId, complete } = await claimedTask(server);
    const cancel = (actionId: string) => send("PUT", incidentActionPath(actionId), JSON.stringify({ kind: "cancelInstance", processInstanceId: taskId.processInstanceId }));
    const told = async (answer: Promise<Answer>) => {
      const { status, body } = await answer;
      return [status, (body as Readonly<{ state: string }>).state];
    };
    engine.fallSilent((name) => name === "command" || name === "deliver");
    assert.deepEqual(await told(complete("complete")), [202, "indeterminate"]);
    assert.deepEqual(await told(complete("complete")), [202, "indeterminate"], "a repeat meets the sending that is under way");
    assert.deepEqual(await told(cancel("cancel")), [202, "indeterminate"]);
    assert.deepEqual(failures.reports, []);
    engine.answerAgain();
    assert.deepEqual(await told(complete("complete")), [200, "committed"]);
    assert.equal((await told(cancel("cancel")))[0], 200);
  });
});

/** A timer that nobody reads by itself within a test. */
const daily = (name: string, timer = "<timeCycle>R/P1D</timeCycle>"): string => `<?xml version="1.0" encoding="UTF-8"?>
<definitions xmlns="http://www.omg.org/spec/BPMN/20100524/MODEL" id="D" targetNamespace="urn:t"><process id="Daily" name="${name}" isExecutable="true">
<startEvent id="S"><timerEventDefinition id="T">${timer}</timerEventDefinition></startEvent>
<sequenceFlow id="F" sourceRef="S" targetRef="E"/><endEvent id="E"/></process></definitions>`;

test("a timer is told as stored and not confirmed while the engine answers nothing, also to whoever deploys its version, and is confirmed afterwards", { timeout: 30_000 }, async () => {
  await withSilenceableServer(async ({ engine, failures, send, deploy, restart }) => {
    const { processId, version } = await deploy("daily.bpmn", "cibseven-2.2.0", daily("one"));
    await restart(answerLimitMs);
    type Told = Readonly<{ state: string; pending: boolean; revision: number }>;
    const change = async (state: string, revision: number, of = version) => {
      const { status, body } = await send("PUT", definitionTimerStartPath(processId, of), JSON.stringify({ state, revision }));
      const timer = (body as Readonly<{ timerStart?: Told }>).timerStart;
      return [status, timer?.state, timer?.pending];
    };
    engine.fallSilent();
    assert.deepEqual(await change("held", 1), [200, "held", true]);
    assert.deepEqual(await change("held", 1), [200, "held", true], "the same press again is the same change");
    engine.answerAgain();
    assert.deepEqual(await change("held", 2), [200, "held", false]);
    engine.fallSilent((name) => name === "order" || name === "read");
    const { status, body } = await send(...deploying("daily.bpmn", "cibseven-2.2.0", daily("two")));
    const { timerStart } = body as Readonly<{ timerStart?: Told }>;
    assert.deepEqual([status, timerStart?.pending], [201, true], JSON.stringify(body));
    assert.deepEqual(failures.reports, []);
  });
});

test("whoever plans a start or cancels one while the engine answers nothing is told what is stored, and the same press again ends it without doing anything twice", { timeout: 40_000 }, async () => {
  await withSilenceableServer(async ({ engine, failures, send, deploy, restart }) => {
    const { processId, version } = await deploy("daily.bpmn", "cibseven-2.2.0", daily("one", "<timeDuration>PT1H</timeDuration>"));
    const dates = definitionScheduleOccurrencesPath(processId, version);
    const { dueAt } = ((await send("GET", dates)).body as Readonly<{ occurrences: readonly Readonly<{ dueAt: string }>[] }>).occurrences[0]!;
    await restart(answerLimitMs);
    const path = definitionSchedulePath(processId, version, "first");
    const plan = () => send("PUT", path, JSON.stringify({ dueAt }));
    const told = async (answer: Promise<Answer>) => {
      const { status, body } = await answer;
      const { status: state, error } = body as Readonly<{ status?: string; error?: Readonly<{ code: string; message: string }> }>;
      return [status, state ?? error?.code, error?.message];
    };
    const planned = async () => ((await send("GET", definitionSchedulesPath(processId, version))).body as Readonly<{ schedules: readonly Readonly<{ status: string }>[] }>).schedules.map(({ status }) => status);

    engine.fallSilent();
    assert.deepEqual(await told(plan()), [503, "engineUnanswered",
      "The engine does not answer at the moment, so nobody can say whether it has this date. Nothing was planned by this request. Try again in a moment, with the same ID."]);
    assert.deepEqual(await told(send("GET", dates)), [503, "engineUnanswered", "The engine does not answer at the moment, so the dates cannot be told. Nothing was changed. Try again in a moment."]);
    engine.answerAgain();
    assert.deepEqual(await planned(), [], "a question that was given up plans nothing later");

    engine.fallSilent((name) => name === "create" || name === "describe");
    const open = [503, "startUndecided",
      'The planned start "first" is stored, but the engine has not answered yet, so nobody can say whether the engine has it. Do not count on its date until it is told as scheduled. Send the same request again in a moment, with the same ID and date: it tells how it stands, and plans nothing twice.'];
    assert.deepEqual(await told(plan()), open);
    assert.deepEqual(await told(plan()), open);
    const unread = [503, "engineUnanswered", "The engine does not answer at the moment, so nobody can say how what is planned stands. Try again in a moment."];
    assert.deepEqual(await told(send("GET", path)), unread);
    assert.deepEqual(await told(send("GET", definitionSchedulesPath(processId, version))), unread);
    engine.answerAgain();
    assert.deepEqual(await told(plan()), [200, "scheduled", undefined]);
    assert.deepEqual(await planned(), ["scheduled"]);

    engine.fallSilent();
    assert.deepEqual(await told(send("DELETE", path)), [503, "startUndecided",
      'The cancellation of the planned start "first" is stored, but the engine has not answered yet, so the start may still begin its instance at its date. Cancel it again in a moment: that tells how it stands, and does nothing twice.']);
    engine.answerAgain();
    assert.deepEqual(await told(send("DELETE", path)), [200, "cancelled", undefined]);
    assert.deepEqual(failures.reports, []);
  });
});

/** The presses that start something or change a timer or a planned start, each with its answer while the engine answers as usual. */
async function presses({ send, deploy }: SilenceableServer) {
  const hand = await deploy("review.bpmn", "cibseven-2.2.0", await readFile(repositoryFile("scenarios/user-task-assignment-form-metadata/process.bpmn")));
  const message = await deploy("message.bpmn", "cibseven-2.2.0", await readFile(repositoryFile("scenarios/message-start-event/process.bpmn")));
  const timer = await deploy("daily.bpmn", "cibseven-2.2.0", daily("one"));
  const planned = await deploy("later.bpmn", "cibseven-2.2.0", daily("one", "<timeDuration>PT1H</timeDuration>").replace('process id="Daily"', 'process id="Later"'));
  const dates = definitionScheduleOccurrencesPath(planned.processId, planned.version);
  const { dueAt } = ((await send("GET", dates)).body as Readonly<{ occurrences: readonly Readonly<{ dueAt: string }>[] }>).occurrences[0]!;
  const plan = definitionSchedulePath(planned.processId, planned.version, "plan");
  const byHand = () => send("PUT", definitionVersionStartPath(hand.processId, hand.version, "hand"), JSON.stringify({ initialVariables: [] }));
  const byMessage = () => send("PUT", messageStartPublicationPath("message"),
    JSON.stringify({ definition: { processId: message.processId, version: message.version }, messageStart: message.startCapabilities.messageStarts[0] }));
  return {
    byHand, byMessage, cancel: () => send("DELETE", plan),
    all: () => Promise.all([
      byHand(), byMessage(), send("PUT", definitionTimerStartPath(timer.processId, timer.version), JSON.stringify({ state: "held", revision: 1 })),
      send("PUT", plan, JSON.stringify({ dueAt })), send("GET", dates), send("GET", failingInstancesPath()),
    ]),
    /** Each instance of the two starts has one open task. */
    instances: async () => decodeWorkTaskSnapshot((await send("GET", workTasksPath())).body).tasks.map(({ task }) => task.id.processInstanceId).sort(),
  };
}
const startedBy = ({ body }: Answer) => (body as Readonly<{ instance: Readonly<{ processInstanceId: string }> }>).instance.processInstanceId;
const isPending = ({ body }: Answer) => (body as Readonly<{ timerStart: Readonly<{ pending: boolean }> }>).timerStart.pending;
const stateOf = ({ body }: Answer) => (body as Readonly<{ status: string }>).status;

// A limit of 3 s stands for the 30 s of a server that nobody told, so a tenth of each time of an engine is waited here. The failing instances are
// the exception of an engine that stops: Temporal's lists have a limit of ten seconds of their own (`failing-chains.ts`), which this engine lacks,
// so a server with a real one tells them as 503 `engineUnanswered` then.
for (const [when, disturb, exception] of [
  ["whose every answer is a second late", async ({ engine }: SilenceableServer) => { engine.answerLate(100); }, null],
  ["that stops for 15 seconds while they wait", async ({ engine }: SilenceableServer) => {
    engine.fallSilent();
    void pause(1_500).then(engine.answerAgain);
  }, "the failing instances"],
] as const) {
  test(`every press${exception === null ? "" : ` but that for ${exception}`} has its usual answer from an engine ${when}, and begins one instance`, { timeout: 40_000 }, async () => {
    await withSilenceableServer(async (server) => {
      const { all, cancel, instances } = await presses(server);
      await server.restart(3_000);
      await disturb(server);
      const answers = await all();
      assert.deepEqual(answers.map(({ status }) => status).slice(0, exception === null ? 6 : 5), [201, 201, 200, 201, 200, ...exception === null ? [200] : []], JSON.stringify(answers.map(({ body }) => body)));
      assert.deepEqual([isPending(answers[2]), stateOf(answers[3])], [false, "scheduled"]);
      assert.equal(stateOf(await cancel()), "cancelled");
      assert.deepEqual(await instances(), [startedBy(answers[0]), startedBy(answers[1])].sort());
      assert.deepEqual(server.failures.reports, []);
    });
  });
}

test("a start that the engine took and whose answer got lost is told as undecided, and the same press again names the one instance there is", { timeout: 40_000 }, async () => {
  await withSilenceableServer(async (server) => {
    const { byHand, byMessage, instances } = await presses(server);
    await server.restart(answerLimitMs);
    server.engine.fallSilent((name) => name === "start" || name === "describe", true);
    for (const answer of await Promise.all([byHand(), byMessage(), byHand(), byMessage()])) {
      assert.deepEqual([answer.status, (answer.body as Readonly<{ error?: Readonly<{ code: string }> }>).error?.code], [503, "startUndecided"]);
    }
    server.engine.answerAgain();
    const again = async (press: () => Promise<Answer>): Promise<Answer> => {
      let answer = await press();
      for (const deadline = Date.now() + 5_000; answer.status === 503 && Date.now() < deadline;) answer = await press();
      return answer;
    };
    const ended = [await again(byHand), await again(byMessage)];
    assert.deepEqual(await instances(), ended.map(startedBy).sort());
  });
});

test("every page that only reads is answered with what is known, or with 503, before its whole limit while the engine answers nothing", { timeout: 60_000 }, async () => {
  await withSilenceableServer(async (server) => {
    const { engine, failures, send } = server;
    const { review: { processId, version }, taskId } = await claimedTask(server);
    const { processInstanceId } = taskId;
    const reads = {
      definitions: "/api/v1/definitions", versions: definitionVersionsPath(processId), notices: definitionNoticesPath(processId, version), timerStarts: timerStartsPath(),
      instances: processInstancesPath(), execution: executionPublicationPath({ processInstanceId, afterRevision: 0 }), executionExport: executionPublicationExportPath(processInstanceId),
      waiting: instanceWaitingStepsPath(processInstanceId), metrics: flowNodeMetricsPath(processId, version), audit: operatorAuditExportPath(processInstanceId),
      incidents: incidentsPath(), incident: incidentDetailPath({ effectId: taskId, generation: 1 }),
      failing: failingInstancesPath(), stopped: stoppedInstancesPath(), unknown: unknownInstancesPath(), search: instanceSearchPath(), population: enginePopulationPath(),
      tasks: workTasksPath(), claimed: claimedTasksPath(), task: workTaskPath(taskId),
    };
    engine.fallSilent();
    const failed: unknown[] = [];
    for (const [name, path] of Object.entries(reads)) {
      const answer = await send("GET", path);
      if ((answer.status !== 200 && answer.status !== 503) || !inTime(JSON.stringify(answer.body))) failed.push([name, answer.status, answer.body]);
    }
    assert.deepEqual(failed, []);
    assert.deepEqual(failures.reports.filter(({ error }) => !inTime(String(error))), []);
  });
});
