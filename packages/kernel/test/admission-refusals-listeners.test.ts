/**
 * Refusal tests of `admission/listeners.ts`: the kernel runs no execution listener, so admission refuses every one, and a
 * site CIB treats apart names its own code: a script listener, a process's, a flow's behind its source's `asyncAfter` job,
 * an element's or a boundary Event's, a flow's from a Multi-Instance element, the end listener of a Sub-Process holding an Error Event Sub-Process, the end listener of an element with a
 * compensation handler, the end listener of an element whose outputs an Error path maps, and the end listener of an element an
 * End Event interrupting its flow scope can cancel. A handler's attribute is refused first, as a Service Task's declared implementation is.
 * A User Task's task listeners are refused with its work: a timeout listener first, then a script listener, then every other.
 */
import {
  activity, append, base, boundary, callWork, definitionRef, end, endAfter, errorTrigger, eventEnvelope, eventSubProcess, flow, gateway, loop, mapping, refusalTests,
  replace, terminateThrow, text, userWork, withFlows,
  scope, start, task, variable, withEventEnvelope, withEventSubProcessStart, withOptions,
} from "./admission-refusal-support.ts";
import type { Json, Row } from "./admission-refusal-support.ts";

const handler = (event: string | null): Json =>
  ({ event, implementation: { handler: { payload: { family: "delegateExpression", text: "${audit}", delegateRoot: "audit", fields: [] } } } });
/** An end listener whose handler attribute differs from `handler`'s by `changes`. */
const handlerWith = (changes: Json): Json =>
  ({ event: "end", implementation: { handler: { payload: {
    family: "delegateExpression", text: "${audit}", delegateRoot: "audit", fields: [], ...changes } } } });
const script: Json = { event: "end", implementation: { script: { payload: { format: "javascript", source: "x", resource: null } } } };
/** A User Task's task listener of `event`, running `implementation`, with no identifier or Timer. */
const taskListener = (event: string | null, implementation: Json | null): Json => ({ event, id: null, implementation, timer: null });

/** The program whose flow `f2` from the Task carries `listeners`. */
const onFlow = (listeners: Json[]) => (program: Json): Json =>
  ({ ...program, flows: (program.flows as Json[]).map((entry) => (entry.id === "f2" ? { ...entry, listeners } : entry)) });

/** The Task gains an Error boundary `B`, `asyncAfter` as `after` says, whose flow `f3` to the End carries `listeners`. */
const onBoundaryFlow = (after: boolean, listeners: Json[]) => (program: Json): Json => {
  const bounded = taskWith({ boundaries: [boundary("B", errorTrigger(), { outgoing: ["f3"], envelope: eventEnvelope({ asyncAfter: after }) })] })(program);
  const elements = (bounded.elements as Json[]).map((entry) => {
    const ended = entry.event as Json | undefined;
    if (ended === undefined || (ended.header as Json).id !== "E") return entry;
    return { event: { ...ended, payload: { ...(ended.payload as Json), incoming: ["f2", "f3"] } } };
  });
  return { ...bounded, elements, flows: [...(bounded.flows as Json[]), { ...flow("f3", "B", "E"), listeners }] };
};

/** The Task becomes a User Task that loops, one instance per item (`loop`). */
const loopingTask = task(activity("T", userWork(), { multiInstance: loop() }));

/** The Task with `env` merged into its envelope. */
const taskWith = (env: Json) => task(activity("T", "manual", env));

/**
 * `T` becomes a Sub-Process with `env` whose body runs `TS -> TE`, holding an Event Sub-Process `X` started by `trigger`,
 * under CIB's reading of an interrupted scope's end, which an interrupting Event Sub-Process needs.
 */
const scopeWithHandler = (trigger: Json, env: Json) => (program: Json): Json =>
  withEventSubProcessStart(endAfter(append(task(scope("T", "embedded", {}, env))(withOptions(program, {
    abnormalScopeEnd: "completesNormally", interruptedScopeEnd: "completed",
  })), start("TS", null, [], "T"), scope("X", eventSubProcess(trigger, true), {}, {}, "T")), "TS"), "X");

/** `T` gains the compensation handler `H`, outside the normal flow. */
const compensatedTask = (env: Json) => (program: Json): Json =>
  append(taskWith({ compensationHandlers: ["H"], ...env })(program),
    activity("H", "manual", { incoming: [], outgoing: [], forCompensation: true }));

/** The base program whose End `E` throws `record`, a Terminate interrupting the process level, and whose `T` has `env`. */
const terminating = (record: Json | string, env: Json) => (program: Json): Json =>
  taskWith(env)(replace(program, "E", end("E", record)));

/** `T` an embedded Sub-Process `TS -> TSEnd` whose End `TSEnd` has `env`, beside a Terminate End `E` at the process level. */
const terminatingAround = (env: Json) => (program: Json): Json => {
  const nested = endAfter(append(task(scope("T", "embedded"))(replace(program, "E", end("E", terminateThrow))),
    start("TS", null, [], "T")), "TS");
  return { ...nested, elements: (nested.elements as Json[]).map((entry) => elementIdOf(entry) === "TSEnd" ? withEventEnvelope(entry, env) : entry) };
};
/** `T` a Call of `Q`, whose process runs `QS -> QT -> QE` with `QT` a User Task with `env`, beside an End `E` throwing `record`. */
const callingBeside = (record: Json | string, env: Json) => (program: Json): Json => ({
  ...withFlows(append(task(activity("T", callWork({ calledElement: text("Q") })))(replace(program, "E", end("E", record))),
    start("QS"), activity("QT", userWork(), env), end("QE")), flow("q1", "QS", "QT"), flow("q2", "QT", "QE")),
  processes: [{ definition: definitionRef("Q"), children: ["QS", "QT", "QE"], variables: [], executable: true, declarations: [],
    priorities: { job: null, task: null }, listeners: [] }],
});
const elementIdOf = (entry: Json): string => ((Object.values(entry)[0] as Json).header as Json).id as string;

/** `T` a User Task with the output `y = x` and `env`, under `errorPathOutputs` `path`. */
const mappedTask = (path: string, env: Json) => (program: Json): Json =>
  task(activity("T", userWork(), { outputs: [mapping("y", variable("x"))], ...env }))(withOptions(program, { errorPathOutputs: path }));

const rows: Row[] = [
  {
    code: "listener.execution.profile",
    description: "an Activity's end listener",
    mutate: taskWith({ listeners: [handler("end")] }),
    control: taskWith({}),
  },
  {
    code: "listener.execution.profile",
    description: "an Activity's start listener without an implementation, which CIB refuses deploying",
    mutate: taskWith({ listeners: [{ event: "start", implementation: null }] }),
  },
  {
    code: "listener.execution.profile",
    description: "a Sequence Flow's take listener",
    mutate: onFlow([handler(null)]),
  },
  {
    code: "listener.execution.profile",
    description: "a boundary Event's start listener",
    mutate: taskWith({ boundaries: [boundary("B", errorTrigger(), { envelope: eventEnvelope({ listeners: [handler("start")] }) })] }),
  },
  {
    code: "listener.execution.profile",
    description: "a Gateway's start listener",
    mutate: task(gateway("T", "parallel", { envelope: eventEnvelope({ listeners: [handler("start")] }) })),
  },
  {
    // A Message throw's listeners are its Event's, refused before the throw's own refusals.
    code: "listener.execution.profile",
    description: "an End Event's end listener",
    mutate: (program) => replace(program, "E", withEventEnvelope(end("E"), { listeners: [handler("end")] })),
  },
  {
    code: "listener.execution.script",
    description: "a script listener, wherever it stands",
    mutate: (program) => ({ ...program, listeners: [script] }),
  },
  {
    code: "listener.execution.process",
    description: "a process's start listener",
    mutate: (program) => ({ ...program, listeners: [handler("start")] }),
  },
  {
    // The job's anchor keeps its source (R-18's A1), so no site code of its own refuses it.
    code: "listener.execution.profile",
    description: "a take listener behind its source's asyncAfter job",
    mutate: (program) => onFlow([handler(null)])(taskWith({ asyncAfter: true })(program)),
    control: taskWith({ asyncAfter: true }),
  },
  {
    code: "listener.execution.profile",
    description: "a take listener behind its boundary Event source's asyncAfter job",
    mutate: (program) => onBoundaryFlow(true, [handler(null)])(program),
    control: onBoundaryFlow(true, []),
  },
  {
    // Its token names the body that left by it (R-18), so no site code of its own refuses it.
    code: "listener.execution.profile",
    description: "a take listener on a flow a Multi-Instance element leaves by",
    mutate: (program) => onFlow([handler(null)])(loopingTask(program)),
  },
  {
    code: "listener.execution.eventSubProcess.error",
    description: "the end listener of a Sub-Process holding an Error Event Sub-Process",
    mutate: scopeWithHandler(errorTrigger({ code: "C" }), { listeners: [handler("end")] }),
    control: scopeWithHandler(errorTrigger({ code: "C" }), {}),
  },
  {
    code: "listener.execution.profile",
    description: "the start listener of a Sub-Process holding an Error Event Sub-Process, whose search starts there",
    mutate: scopeWithHandler(errorTrigger({ code: "C" }), { listeners: [handler("start")] }),
  },
  {
    code: "listener.execution.compensated",
    description: "the end listener of an Activity with a compensation handler",
    mutate: compensatedTask({ listeners: [handler("end")] }),
  },
  {
    code: "listener.execution.profile",
    description: "the start listener of an Activity with a compensation handler",
    mutate: compensatedTask({ listeners: [handler("start")] }),
  },
  {
    code: "listener.execution.interruptedOutputs",
    description: "the end listener of an Activity whose outputs an Error path maps, written before the kernel runs it",
    mutate: mappedTask("mapped", { listeners: [handler("end")] }),
    control: mappedTask("mapped", {}),
  },
  {
    code: "listener.execution.profile",
    description: "the end listener of an Activity with outputs no Error path maps",
    mutate: mappedTask("none", { listeners: [handler("end")] }),
  },
  {
    code: "listener.execution.profile",
    description: "the start listener of an Activity whose outputs an Error path maps",
    mutate: mappedTask("mapped", { listeners: [handler("start")] }),
  },
  {
    code: "listener.execution.flowScopeInterrupted",
    description: "the end listener of an Activity beside a Terminate End, which CIB runs cancelled before the End's own listeners",
    mutate: terminating(terminateThrow, { listeners: [handler("end")] }),
    control: terminating(terminateThrow, {}),
  },
  {
    code: "listener.execution.flowScopeInterrupted",
    description: "the end listener of an Event inside a Sub-Process a Terminate End beside it can cancel",
    mutate: terminatingAround({ listeners: [handler("end")] }),
    control: terminatingAround({}),
  },
  {
    code: "listener.execution.flowScopeInterrupted",
    description: "the end listener of an Activity in a called process whose Call a Terminate End beside it can cancel",
    mutate: callingBeside(terminateThrow, { listeners: [handler("end")] }),
    control: callingBeside(terminateThrow, {}),
  },
  {
    code: "listener.execution.profile",
    description: "the end listener of an Activity in a called process whose Call no interrupting End can cancel",
    mutate: callingBeside("none", { listeners: [handler("end")] }),
  },
  {
    code: "listener.execution.profile",
    description: "the start listener of an Activity beside a Terminate End",
    mutate: terminating(terminateThrow, { listeners: [handler("start")] }),
  },
  {
    code: "listener.execution.profile",
    description: "the end listener of the Terminate End itself, which runs after it interrupts",
    mutate: (program) => replace(program, "E", withEventEnvelope(end("E", terminateThrow), { listeners: [handler("end")] })),
  },
  {
    code: "listener.execution.profile",
    description: "the end listener of an Activity beside a None End",
    mutate: terminating("none", { listeners: [handler("end")] }),
  },
  {
    code: "listener.execution.blankHandler",
    description: "a handler listener whose attribute is blank",
    mutate: taskWith({ listeners: [handlerWith({ family: "javaClass", text: " ", delegateRoot: null })] }),
  },
  {
    code: "listener.execution.handlerTooLong",
    description: "a handler listener whose attribute exceeds Bounds.textBytes",
    mutate: taskWith({ listeners: [handlerWith({ family: "javaClass", text: "a".repeat(1025), delegateRoot: null })] }),
  },
  {
    code: "listener.execution.externalTask",
    description: "a handler listener of the externalTask family, which no listener declares",
    mutate: taskWith({ listeners: [handlerWith({ family: "externalTask", text: "topic", delegateRoot: null })] }),
  },
  {
    code: "listener.execution.field",
    description: "a handler listener with a camunda:field injection",
    mutate: taskWith({ listeners: [handlerWith({ fields: [{ name: "to", stringValue: "ops", expression: null }] })] }),
  },
  {
    code: "work.handlerKeyName",
    description: "a handler listener whose delegate token a parameter target shadows",
    mutate: (program) => taskWith({ listeners: [handler("end")] })(
      append(program, activity("P", "manual", { incoming: [], outgoing: [], inputs: [mapping("audit", variable("y"))] }))),
  },
  {
    code: "listener.task.profile",
    description: "a User Task's create listener",
    mutate: task(activity("T", userWork({ taskListeners: [taskListener("create", handler(null).implementation as Json)] }))),
    control: task(activity("T", userWork())),
  },
  {
    code: "listener.task.profile",
    description: "a User Task's task listener of an event CIB refuses deploying, without an implementation",
    mutate: task(activity("T", userWork({ taskListeners: [taskListener("closed", null)] }))),
  },
  {
    code: "listener.task.script",
    description: "a User Task's script task listener, before any other task listener",
    mutate: task(activity("T", userWork({ taskListeners: [
      taskListener("create", handler(null).implementation as Json), taskListener("assignment", script.implementation as Json),
    ] }))),
  },
  {
    // A timeout listener keeps the code that refused its Timer before the listener shape was carried.
    code: "work.user.timeoutListener",
    description: "a User Task's timeout listener, before a script task listener",
    mutate: task(activity("T", userWork({ taskListeners: [
      taskListener("assignment", script.implementation as Json),
      { event: "timeout", id: "L", implementation: null, timer: { schedule: { duration: { value: text("PT1H") } }, exclusive: null } },
    ] }))),
  },
];

refusalTests("listeners", rows);
