/** PROBE, never merged: what the processor does while a Run of a part is read again from its first Event, by its length. The real SDK, no server. */
const { payload } = await import("../fixtures/written-history.ts");
const { replayHistory } = await import(new URL("../../dist/worker.js", import.meta.url).href);
const signaled = (signalName: string, ...args: unknown[]) => ({ eventType: "EVENT_TYPE_WORKFLOW_EXECUTION_SIGNALED", workflowExecutionSignaledEventAttributes: { signalName, input: { payloads: args.map(payload) } } });
function build(entries: number, carries: boolean) {
  const events: any[] = [{ eventType: "EVENT_TYPE_WORKFLOW_EXECUTION_STARTED", workflowExecutionStartedEventAttributes: { workflowType: { name: "runIntakePart" }, taskQueue: { name: "q" },
    input: { payloads: [payload({ limits: { most: 700, rest: 500, perSecond: 100, runEvents: 1_000_000, carries }, bit: -1, entries: [], children: null, nextId: 0, cleared: 0 })] }, workflowTaskTimeout: "10s", originalExecutionRunId: "r", firstExecutionRunId: "r", attempt: 1 } }];
  const task = () => { const scheduledEventId = String(events.length + 1), startedEventId = String(events.length + 2);
    events.push({ eventType: "EVENT_TYPE_WORKFLOW_TASK_SCHEDULED", workflowTaskScheduledEventAttributes: { taskQueue: { name: "q" }, startToCloseTimeout: "10s", attempt: 1 } },
      { eventType: "EVENT_TYPE_WORKFLOW_TASK_STARTED", workflowTaskStartedEventAttributes: { scheduledEventId } }, { eventType: "EVENT_TYPE_WORKFLOW_TASK_COMPLETED", workflowTaskCompletedEventAttributes: { scheduledEventId, startedEventId } }); };
  const entry = (at: number) => ({ instance: `I${at % 10}`, life: 1, revision: at + 1, wait: `W ${at % 100} `, name: "n", key: `order-${at % 100}`, vars: [] });
  task();
  for (let at = 0; at < entries; at += 1) {
    events.push(signaled("intakeEntries", { from: `I${at % 10}`, puts: [{ id: at, entry: entry(at) }], removals: at < 100 ? [] : [{ ...entry(at - 100), vars: undefined, revision: at }] }));
    task();
    events.push({ eventType: "EVENT_TYPE_SIGNAL_EXTERNAL_WORKFLOW_EXECUTION_INITIATED", signalExternalWorkflowExecutionInitiatedEventAttributes: { workflowExecution: { workflowId: `I${at % 10}` }, signalName: "intakeStored", input: { payloads: [payload([at])] } } });
    events.push({ eventType: "EVENT_TYPE_EXTERNAL_WORKFLOW_EXECUTION_SIGNALED", externalWorkflowExecutionSignaledEventAttributes: { initiatedEventId: String(events.length), workflowExecution: { workflowId: `I${at % 10}` } } });
    task();
  }
  return { events: events.map((event, i) => ({ ...event, eventId: String(i + 1), eventTime: new Date(Date.UTC(2027, 0, 1, 12, 0, 0) + i * 30).toISOString() })) };
}
for (const entries of [0, 0, 27, 27, 55, 55, 110, 110, 220]) {
  const history = build(entries, true);
  const [cpu, wall] = [process.cpuUsage(), performance.now()];
  await replayHistory(history, "intake-part:P:1");
  const used = process.cpuUsage(cpu);
  console.log(JSON.stringify({ events: history.events.length, cpuMs: Math.round((used.user + used.system) / 1_000), wallMs: Math.round(performance.now() - wall) }));
}
process.exit(0);
