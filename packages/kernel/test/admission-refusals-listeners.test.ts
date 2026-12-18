/**
 * Refusal tests of `admission/listeners.ts`: the kernel runs no execution listener, so admission refuses every one, and a
 * site CIB treats apart names its own code: a script listener, a process's, a flow's behind its source's `asyncAfter` job,
 * the end listener of a Sub-Process holding an Error Event Sub-Process, and the end listener of an element with a
 * compensation handler.
 */
import {
  activity, append, base, boundary, end, endAfter, errorTrigger, eventEnvelope, eventSubProcess, gateway, refusalTests, replace, scope,
  start, task, withEventEnvelope, withEventSubProcessStart, withOptions,
} from "./admission-refusal-support.ts";
import type { Json, Row } from "./admission-refusal-support.ts";

const handler = (event: string | null): Json =>
  ({ event, implementation: { handler: { payload: { family: "delegateExpression", text: "${audit}", delegateRoot: "audit", fields: [] } } } });
const script: Json = { event: "end", implementation: { script: { payload: { format: "javascript", source: "x", resource: null } } } };

/** The program whose flow `f2` from the Task carries `listeners`. */
const onFlow = (listeners: Json[]) => (program: Json): Json =>
  ({ ...program, flows: (program.flows as Json[]).map((entry) => (entry.id === "f2" ? { ...entry, listeners } : entry)) });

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
    code: "listener.execution.take.asyncAfter",
    description: "a take listener behind its source's asyncAfter job",
    mutate: (program) => onFlow([handler(null)])(taskWith({ asyncAfter: true })(program)),
    control: taskWith({ asyncAfter: true }),
  },
  {
    code: "listener.execution.eventSubProcess.error",
    description: "the end listener of a Sub-Process holding an Error Event Sub-Process",
    mutate: scopeWithHandler(errorTrigger({ code: "C" }), { listeners: [handler("end")] }),
    control: scopeWithHandler(errorTrigger({ code: "C" }), {}),
  },
  {
    code: "listener.execution.profile",
    description: "the start listener of a Sub-Process holding an Error Event Sub-Process",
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
];

refusalTests("listeners", rows);
