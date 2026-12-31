/**
 * What the Activities of one Workflow Task bring is applied one at a time, each in an entry of its own into the Workflow's code
 * (`workflow-host.ts`), so that many arrivals together never pass the time the SDK gives one.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { flows, model, service, user } from "./fixtures/service-tasks.ts";
import { activationsOf } from "./fixtures/workflow-entries.ts";
import { historyOf, payload, type Event } from "./fixtures/written-history.ts";

const steps = ["S1", "S2", "S3", "S4"] as const;
const program = await model('<bpmn:parallelGateway id="Split"/><bpmn:parallelGateway id="Join"/>', user("U"), ...steps.map(service),
  flows(["Start", "Split"], ["Split", "U"], ["U", "Join"], ...steps.flatMap((id) => [["Split", id], [id, "Join"]] as const), ["Join", "End"]));
const marked: Event = { eventType: "EVENT_TYPE_WORKFLOW_PROPERTIES_MODIFIED",
  workflowPropertiesModifiedEventAttributes: { workflowTaskCompletedEventId: "4", upsertedMemo: { fields: { changeMark: payload(3) } } } };
const scheduled = steps.map((_, index): Event =>
  ({ eventType: "EVENT_TYPE_ACTIVITY_TASK_SCHEDULED", activityTaskScheduledEventAttributes: { activityId: String(index + 1), activityType: { name: "executeEffect" } } }));
/** The first task schedules the Activities as the Events 5 to 8. */
const answer = (step: typeof steps[number], value: unknown): readonly Event[] => {
  const scheduledEventId = String(5 + steps.indexOf(step));
  return [{ eventType: "EVENT_TYPE_ACTIVITY_TASK_STARTED", activityTaskStartedEventAttributes: { scheduledEventId, attempt: 1 } },
    { eventType: "EVENT_TYPE_ACTIVITY_TASK_COMPLETED", activityTaskCompletedEventAttributes: { scheduledEventId, result: { payloads: [payload(value)] } } }];
};

test("the answers of one Workflow Task are applied in the order they came, each in an entry of its own, and the replay finds the same history", async () => {
  // An answer that nobody can read holds its step, which the log tells of, so the entry it was applied in is seen.
  const unreadable = { kind: "success", outputs: "no list" };
  const history = historyOf(program, [[], [...scheduled, marked]],
    [[...answer("S3", unreadable), ...answer("S1", unreadable), ...answer("S4", { kind: "success", outputs: [] }), ...answer("S2", unreadable)], [marked]]);
  const [, answered] = await activationsOf(history, "W");
  // The first entry wakes the loop, before any of them.
  assert.deepEqual(answered, { resolved: 4, woken: [[], ["S3"], ["S1"], [], ["S2"]] });
});
