/** PROBE, never merged: the new Workflows take their first steps in the SDK's own sandbox, whose rules the stand-in for Temporal does not know. */
import assert from "node:assert/strict";
import { test } from "node:test";

import { payload, type Event } from "../fixtures/written-history.ts";

const { loadIntakeBundle, replayHistory } = await import(new URL("../../dist/worker.js", import.meta.url).href) as typeof import("../../src/worker.ts");

const signaled = (signalName: string, ...args: readonly unknown[]): Event =>
  ({ eventType: "EVENT_TYPE_WORKFLOW_EXECUTION_SIGNALED", workflowExecutionSignaledEventAttributes: { signalName, input: { payloads: args.map(payload) } } });
const signals = (workflowId: string, signalName: string, ...args: readonly unknown[]): Event => ({ eventType: "EVENT_TYPE_SIGNAL_EXTERNAL_WORKFLOW_EXECUTION_INITIATED",
  signalExternalWorkflowExecutionInitiatedEventAttributes: { workflowExecution: { workflowId }, signalName, input: { payloads: args.map(payload) } } });
const schedules = (activityId: string, name: string): Event => ({ eventType: "EVENT_TYPE_ACTIVITY_TASK_SCHEDULED",
  activityTaskScheduledEventAttributes: { activityId, activityType: { name }, taskQueue: { name: "q" }, input: { payloads: [] } } });

function history(type: string, args: unknown, ...tasks: readonly (readonly [cause: readonly Event[], commands: readonly Event[], refusedBy?: Event])[]) {
  const events: Event[] = [{ eventType: "EVENT_TYPE_WORKFLOW_EXECUTION_STARTED", workflowExecutionStartedEventAttributes: { workflowType: { name: type }, taskQueue: { name: "q" },
    input: { payloads: [payload(args)] }, workflowTaskTimeout: "10s", originalExecutionRunId: "r", firstExecutionRunId: "r", attempt: 1 } }];
  for (const [cause, commands, refusedBy] of tasks) {
    events.push(...cause);
    const [scheduledEventId, startedEventId] = [String(events.length + 1), String(events.length + 2)];
    events.push({ eventType: "EVENT_TYPE_WORKFLOW_TASK_SCHEDULED", workflowTaskScheduledEventAttributes: { taskQueue: { name: "q" }, startToCloseTimeout: "10s", attempt: 1 } },
      { eventType: "EVENT_TYPE_WORKFLOW_TASK_STARTED", workflowTaskStartedEventAttributes: { scheduledEventId } },
      ...refusedBy === undefined ? [] : [{ eventType: "EVENT_TYPE_WORKFLOW_TASK_FAILED", workflowTaskFailedEventAttributes: { scheduledEventId, startedEventId, cause: "WORKFLOW_TASK_FAILED_CAUSE_UNHANDLED_COMMAND" } }, refusedBy],
      ...refusedBy !== undefined ? [] : [{ eventType: "EVENT_TYPE_WORKFLOW_TASK_COMPLETED", workflowTaskCompletedEventAttributes: { scheduledEventId, startedEventId } }], ...commands);
  }
  return { events: events.map((event, index) => ({ ...event, eventId: String(index + 1), eventTime: new Date(Date.UTC(2027, 0, 1, 12, 0, index)).toISOString() })) };
}
const limits = { most: 700, rest: 500, perSecond: 10 };
const entry = { instance: "I", life: 1, revision: 1, wait: "W 1 ", name: "n", key: null, vars: [] };

test("the part, the key and the command begin as written, and another step is noticed", async () => {
  const part = (...commands: readonly Event[]) => history("runIntakePart", { limits, bit: -1, entries: [], children: null, nextId: 0, cleared: 0 },
    [[signaled("intakeEntries", { from: "I", puts: [{ id: 1, entry }], removals: [] })], commands]);
  await replayHistory(part(signals("I", "intakeStored", [1])), "intake-part:P:1");
  await assert.rejects(replayHistory(part(schedules("1", "another step")), "intake-part:P:1"), /Nondeterminism/u);
  const carries = { ...limits, runEvents: 1, carries: true };
  const begun = { limits: carries, bit: -1, entries: [], children: null, nextId: 0, cleared: 0 };
  const comes = signaled("intakeEntries", { from: "I", puts: [{ id: 1, entry }], removals: [] });
  const ends: Event = { eventType: "EVENT_TYPE_WORKFLOW_EXECUTION_CONTINUED_AS_NEW", workflowExecutionContinuedAsNewEventAttributes: { newExecutionRunId: "r2", workflowType: { name: "runIntakePart" }, taskQueue: { name: "q" }, input: { payloads: [] } } };
  // An end that Temporal refused since an entry came meanwhile: a Worker reads the Run again from its beginning, and it ends with both entries.
  await replayHistory(history("runIntakePart", begun, [[comes], [], signaled("intakeEntries", { from: "I", puts: [{ id: 2, entry: { ...entry, wait: "W 2 " } }], removals: [] })], [[], [ends]]), "intake-part:P:1");
  // At its line it says nothing more and ends; the next Run first says what this one owed.
  await replayHistory(history("runIntakePart", begun, [[comes], [ends]]), "intake-part:P:1");
  await assert.rejects(replayHistory(history("runIntakePart", begun, [[comes], [signals("I", "intakeStored", [1])]]), "intake-part:P:1"), /Nondeterminism/u);
  await replayHistory(history("runIntakePart", { ...begun, owed: { words: [["I", [1]], ["J", [2, 3]]], passes: [] } }, [[], [signals("I", "intakeStored", [1]), signals("J", "intakeStored", [2, 3])]]), "intake-part:P:1");
  await replayHistory(history("runIntakeKey", { waiting: [] }, [[signaled("intakeWant", "C")], [signals("C", "intakeTurn")]]), "intake-key:P:k");
  await replayHistory(history("runIntakeCommand", { population: "P", command: {}, look: { name: "n", vars: [] }, turn: null }, [[], [schedules("1", "findReceivers")]]), "intake-command:P:d");
  await replayHistory(history("runIntakeRoom", { instance: "I", waiting: [], silentMs: 0, waitsMs: 0, askedMs: null, pauseMs: 1_000 }, [[signaled("intakeEnter", { command: "C", waitedMs: 0 })], [schedules("1", "askSilent")]]), "intake-room:P:I");
  await replayHistory(history("runTrialSender", { to: "T", count: 2, awaits: false }, [[], [signals("T", "trialNumber", 0), signals("T", "trialNumber", 1)]]), "s");
  await replayHistory(history("runTrialReceiver", null, [[signaled("trialNumber", 1)], []]), "t");
  await assert.rejects(replayHistory(history("runTrialThrows", null, [[signaled("trialNumber", 1)], []]), "b"), /the step of this trial throws/u);
  await replayHistory(history("runTrialUntrue", { rounds: 10 }, [[], []]), "u");
  const starts = (timerId: string): Event => ({ eventType: "EVENT_TYPE_TIMER_STARTED", timerStartedEventAttributes: { timerId, startToFireTimeout: "1s" } });
  const fires = (timerId: string, startedEventId: string): Event => ({ eventType: "EVENT_TYPE_TIMER_FIRED", timerFiredEventAttributes: { timerId, startedEventId } });
  // Its sender put it in the line of its key, so it asks by a step of its own only after a while.
  const keyed = { population: "P", command: {}, look: { name: "n", key: "k", vars: [] }, turn: "k" };
  await replayHistory(history("runIntakeCommand", keyed, [[], [starts("1")]], [[fires("1", "5")], [schedules("1", "askForTurn")]]), "intake-command:P:c");
  await replayHistory(history("runTrialFeeds", { part: "P", name: "n", listener: "L", first: 0, of: 2, perSecond: 1, beginsMs: 0, keeps: 1 }, [[], [starts("1")]], [[fires("1", "5")], [starts("2"), signals("P", "intakeEntries", {})]]), "f");
  await replayHistory(history("runTrialFills", { rounds: 10 }, [[signaled("trialNumber", 1), signaled("trialNumber", 1)], []], [[signaled("trialNumber", 1)], []]), "g");
});

test("the intake's own bundle holds these modules of the host and none of the kernel, since the SDK loads a bundle's modules anew for each open Workflow", async () => {
  const { code } = await loadIntakeBundle();
  const map = JSON.parse(Buffer.from(code.slice(code.lastIndexOf("base64,") + "base64,".length), "base64").toString("utf8")) as { readonly sources: readonly string[] };
  const own = map.sources.flatMap((source) => /packages\/([^/]+\/src\/.*)$/u.exec(source)?.[1] ?? []).sort();
  // Whoever adds one here measures first what an open Message takes then: 57 KiB with these, 630 KiB with the kernel (2 January 2027).
  assert.deepEqual(own, ["activity-retry", "canonical-json", "capacity", "change-mark", "handler-contract", "intake", "intake-bundle", "intake-trial-workflows", "intake-workflows", "port", "retry-pauses", "shard-spread"]
    .map((name) => `temporal-host/src/${name}.ts`).sort());
});
