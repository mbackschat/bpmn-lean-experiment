/** Histories of a chain written by hand, which a replay Worker reads without a server. */
import type { JsonValue } from "../../src/port.ts";

export const payload = (value: unknown) => ({ metadata: { encoding: Buffer.from("json/plain").toString("base64") }, data: Buffer.from(JSON.stringify(value)).toString("base64") });
export type Event = Readonly<{ eventType: string } & Record<string, unknown>>;

/** The history of a chain that runs `program`: what each of its Workflow Tasks was scheduled for, and the commands it brought. */
export function historyOf(program: JsonValue, ...tasks: readonly (readonly [cause: readonly Event[], commands: readonly Event[]])[]) {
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
