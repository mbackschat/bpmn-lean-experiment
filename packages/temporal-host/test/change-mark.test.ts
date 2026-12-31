/**
 * The mark each step of a process chain leaves in the chain's memo: which activations are a step, and that the installed SDK runs
 * the interceptor that writes it. A replay Worker reads a history, which needs no server, and refuses an Event that no command made.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import type { JsonValue } from "../src/port.ts";
import { bundleOfRelease } from "./fixtures/other-release.ts";
import { programOf } from "./fixtures/programs.ts";
import { flows, model, service, timer as timerEvent } from "./fixtures/service-tasks.ts";

const { changeMark } = await import(new URL("../dist/process-port.js", import.meta.url).href) as typeof import("../src/process-port.ts");
const { stepsOfRun } = await import(new URL("../dist/change-mark.js", import.meta.url).href) as typeof import("../src/change-mark.ts");
const { EngineWorker } = await import(new URL("../dist/engine-worker.js", import.meta.url).href) as typeof import("../src/engine-worker.ts");
const { loadWorkflowBundle, replayHistory } = await import(new URL("../dist/worker.js", import.meta.url).href) as typeof import("../src/worker.ts");

// Product 2 compares the numbers of two marks of one Run in its database (`lacksSql` in `postgresql-instance-readings.ts`).
test("a mark is the Run and a whole number from 0 on, without any other sign, and what is no such number makes none", () => {
  const run = "0190f5c2-7c1f-7c3e-9d62-5d1f0c1e8a11";
  const marks = ([null, {}, { changeMark: 4 }, { changeMark: Number.MAX_SAFE_INTEGER }, { changeMark: -1 }, { changeMark: 1.5 }, { changeMark: 1e21 }, { changeMark: "4" }] as const)
    .map((memo) => changeMark(run, memo));
  assert.deepEqual(marks, [null, `${run}:0`, `${run}:4`, `${run}:9007199254740991`, null, null, null, null]);
});

const [query, update, timer, resolved, begin] = [{ queryWorkflow: {} }, { doUpdate: {} }, { fireTimer: {} }, { resolveActivity: {} }, { initializeWorkflow: {} }];
const [told, refused, accepted, completed] = [{ respondToQuery: {} }, { updateResponse: { rejected: {} } }, { updateResponse: { accepted: {} } }, { updateResponse: { completed: {} } }];
const activity = { scheduleActivity: {} };

const steps: readonly (readonly [string, Parameters<ReturnType<typeof stepsOfRun>>[0], Parameters<ReturnType<typeof stepsOfRun>>[1], boolean])[] = [
  ["a question", [query], [told], false],
  ["a refused Update", [update], [refused], false],
  ["several refused Updates", [update, update], [refused, refused], false],
  ["an accepted Update that waits", [update], [accepted], true],
  ["an accepted Update that is answered", [update], [accepted, completed], true],
  ["an accepted Update beside a refused one", [update, update], [refused, accepted], true],
  ["a Timer that brings no command", [timer], [], true],
  ["a Timer beside a refused Update", [timer, update], [refused], true],
  ["an Activity's result", [resolved], [], true],
  ["the start", [begin], [activity], true],
  ["the start beside a refused Update", [begin, update], [refused], true],
  ["the end of the Run", [resolved], [{ completeWorkflowExecution: {} }], false],
  ["the failure of the Run", [resolved], [{ failWorkflowExecution: {} }], false],
  ["the cancellation of the Run", [resolved], [{ cancelWorkflowExecution: {} }], false],
  ["the change to a new Run", [resolved], [{ continueAsNewWorkflowExecution: {} }], false],
];
for (const [name, jobs, commands, expected] of steps) {
  test(`${expected ? "a mark" : "no mark"}: ${name}`, () => { assert.equal(stepsOfRun()(jobs, commands), expected); });
}

test("no mark: whatever follows the end of the Run in the same Workflow Task", () => {
  const isStep = stepsOfRun();
  assert.equal(isStep([timer], [{ requestCancelActivity: {} }]), true);
  assert.equal(isStep([resolved, timer], [{ requestCancelActivity: {} }, { continueAsNewWorkflowExecution: {} }]), false);
  assert.equal(isStep([resolved], []), false, "the withdrawn Activity's answer");
});

const inline = (body: string): Promise<JsonValue> => programOf(new TextEncoder().encode(`<?xml version="1.0" encoding="UTF-8"?><definitions
  xmlns="http://www.omg.org/spec/BPMN/20100524/MODEL" id="D" targetNamespace="urn:t"><process id="P" isExecutable="true"><startEvent id="S"/>${body}<endEvent id="E"/>
  <sequenceFlow id="f" sourceRef="S" targetRef="A"/><sequenceFlow id="g" sourceRef="A" targetRef="E"/></process></definitions>`));

const payload = (value: unknown) => ({ metadata: { encoding: Buffer.from("json/plain").toString("base64") }, data: Buffer.from(JSON.stringify(value)).toString("base64") });
const user = await inline('<userTask id="A"/>');
type Event = Readonly<{ eventType: string } & Record<string, unknown>>;

/** The history of a chain that runs `program`: what each of its Workflow Tasks was scheduled for, and the commands it brought. */
function historyOf(program: JsonValue, ...tasks: readonly (readonly [cause: readonly Event[], commands: readonly Event[]])[]) {
  const start = { kind: "start", program, config: { scheduling: "durable" }, population: null, start: { kind: "start", commandId: "s", instanceId: "I", variables: [] } };
  const events: Event[] = [{ eventType: "EVENT_TYPE_WORKFLOW_EXECUTION_STARTED", workflowExecutionStartedEventAttributes: { workflowType: { name: "runProcess" },
    taskQueue: { name: "q" }, input: { payloads: [payload(start)] }, workflowTaskTimeout: "30s", originalExecutionRunId: "r", firstExecutionRunId: "r", attempt: 1 } }];
  for (const [cause, commands] of tasks) {
    events.push(...cause);
    const scheduledEventId = String(events.length + 1);
    const startedEventId = String(events.length + 2);
    events.push(
      { eventType: "EVENT_TYPE_WORKFLOW_TASK_SCHEDULED", workflowTaskScheduledEventAttributes: { taskQueue: { name: "q" }, startToCloseTimeout: "30s", attempt: 1 } },
      { eventType: "EVENT_TYPE_WORKFLOW_TASK_STARTED", workflowTaskStartedEventAttributes: { scheduledEventId } },
      { eventType: "EVENT_TYPE_WORKFLOW_TASK_COMPLETED", workflowTaskCompletedEventAttributes: { scheduledEventId, startedEventId } },
      ...commands);
  }
  // A second for each Event, so that a Timer of one second is due once it fires.
  return { events: events.map((event, index) => ({ ...event, eventId: String(index + 1), eventTime: new Date(Date.UTC(2026, 11, 31, 12, 0, index)).toISOString() })) };
}
const marked: Event = { eventType: "EVENT_TYPE_WORKFLOW_PROPERTIES_MODIFIED",
  workflowPropertiesModifiedEventAttributes: { workflowTaskCompletedEventId: "4", upsertedMemo: { fields: { changeMark: payload(3) } } } };
const ofNobody: Event = { eventType: "EVENT_TYPE_WORKFLOW_EXECUTION_SIGNALED", workflowExecutionSignaledEventAttributes: { signalName: "of nobody" } };
/** A chain that waits for a person, whose first Workflow Task left `commands`, and to which a Signal of nobody came then. */
const waiting = (commands: readonly Event[]) => historyOf(user, [[], commands], [[ofNobody], []]);

test("the installed SDK has the first step of a process chain leave one mark", async () => {
  // Without a command for it the SDK refuses the Event as one the Workflow never made.
  await replayHistory(waiting([marked]), "W");
  await assert.rejects(replayHistory(waiting([marked, marked]), "W"), /No command scheduled for event HistoryEvent\(id: 6, WorkflowPropertiesModified\)/u);
});

test("the release that the fixtures ship fails at the instances it names, and at no other for its marks", async () => {
  const workflowBundle = await bundleOfRelease("unreplayable-workflows");
  const history = waiting([marked]);
  await EngineWorker.runReplayHistory({ workflowBundle }, history, "an-instance-beside");
  await assert.rejects(EngineWorker.runReplayHistory({ workflowBundle }, history, "a-silent-instance"), /Nondeterminism/u);
});

/** A step whose handler is at work, and the Timer that withdraws it after a second. */
const overdue = (after: string, ...more: readonly [string, string][]): Promise<JsonValue> => model(service("A"),
  `<bpmn:boundaryEvent id="Late" attachedToRef="A">${timerEvent("PT1S")}</bpmn:boundaryEvent>`, after, flows(["Start", "A"], ["A", "End"], ...more));
const atWork: readonly Event[] = [
  { eventType: "EVENT_TYPE_TIMER_STARTED", timerStartedEventAttributes: { timerId: "1", startToFireTimeout: "1s" } },
  { eventType: "EVENT_TYPE_ACTIVITY_TASK_SCHEDULED", activityTaskScheduledEventAttributes: { activityId: "1", activityType: { name: "executeEffect" } } }, marked];
const due: Event = { eventType: "EVENT_TYPE_TIMER_FIRED", timerFiredEventAttributes: { timerId: "1", startedEventId: "5" } };
const withdrawn: Event = { eventType: "EVENT_TYPE_ACTIVITY_TASK_CANCEL_REQUESTED", activityTaskCancelRequestedEventAttributes: { scheduledEventId: "6" } };
const ended: Event = { eventType: "EVENT_TYPE_WORKFLOW_EXECUTION_COMPLETED", workflowExecutionCompletedEventAttributes: {} };

/** Replays `history` and tells which commands the Workflow gave SDK Core for each activation. */
async function commandsOf(history: ReturnType<typeof historyOf>): Promise<readonly (readonly string[])[]> {
  const given: string[][] = [];
  class Recording extends EngineWorker {
    protected override async createWorkflow(...asked: Parameters<(typeof EngineWorker)["prototype"]["createWorkflow"]>) {
      const created = await super.createWorkflow(...asked);
      const activate = created.workflow.activate.bind(created.workflow);
      created.workflow.activate = async (activation) => {
        const completion = await activate(activation);
        given.push(Array.from(completion.successful?.commands ?? [], (command) => Object.keys(command)[0]!));
        return completion;
      };
      return created;
    }
  }
  await Recording.runReplayHistory({ workflowBundle: await loadWorkflowBundle() }, history, "W");
  return given;
}

test("a Run that withdraws an Activity as it ends leaves no mark behind its end, for which the server would refuse the whole task", async () => {
  // The last activation is of the same task, for the withdrawn Activity. A replay alone accepts a mark there: SDK Core compares nothing
  // behind the end.
  const history = historyOf(await overdue(""), [[], atWork], [[due], [withdrawn, ended]]);
  assert.deepEqual(await commandsOf(history), [
    ["startTimer", "scheduleActivity", "modifyWorkflowProperties"], ["requestCancelActivity", "completeWorkflowExecution"], []]);
});

test("a Run that withdraws an Activity and goes on answers it in the same task, and each of the two steps leaves the same mark", async () => {
  const program = await overdue('<bpmn:userTask id="Then"/>', ["Late", "Then"], ["Then", "End"]);
  const later = (...marks: readonly Event[]) => historyOf(program, [[], atWork], [[due], [withdrawn, ...marks]], [[ofNobody], [marked]]);
  await replayHistory(later(marked, marked), "W");
  await assert.rejects(replayHistory(later(marked, marked, marked), "W"), /WorkflowPropertiesModified/u);
});
