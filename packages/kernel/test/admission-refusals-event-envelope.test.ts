/**
 * Refusal tests of an Event's or Gateway's `EventEnvelope` (`admission/work.ts` `eventEnvelope`): CIB's asynchronous
 * continuations, job settings and `camunda:inputOutput` parameters on a start, an intermediate catch or throw, an End, a
 * boundary or a Gateway, none of which the kernel reads, so each is refused where it sits; and an asynchronous
 * continuation after an Event-Based Gateway, which CIB refuses at deployment. A parameter is refused as the Event's
 * whatever its source, so a structured one gets the Event's code before the mapping rule's `mapping.structuredParameter`.
 */
import {
  activity, append, boundary, catchEvent, duration, end, endAfter, eventBased, eventEnvelope, flow, gateway, literalValue, mapping,
  refusalTests, replace, start, structuredMapping, task, throwing, variable, withEventEnvelope, withFlows, withOptions,
} from "./admission-refusal-support.ts";
import type { Json, Row } from "./admission-refusal-support.ts";

/** The process start `S` with `over` in its envelope. */
const startWith = (over: Json) => (program: Json): Json => replace(program, "S", withEventEnvelope(start("S"), over));

/** `T` becomes a catch Timer with `over` in its envelope. */
const catchWith = (over: Json) => task(withEventEnvelope(catchEvent("T", duration("PT1S")), over));

/** `T` becomes a None intermediate throw with `over` in its envelope. */
const throwWith = (over: Json) => task(withEventEnvelope(throwing("T", "none"), over));

/** The None End `E` with `over` in its envelope. */
const endWith = (over: Json) => (program: Json): Json => replace(program, "E", withEventEnvelope(end("E"), over));

/** `T` becomes a Task with a Timer boundary `B` whose envelope holds `over`. */
const boundaryWith = (over: Json) =>
  task(activity("T", "manual", { boundaries: [boundary("B", duration("PT1S"), { envelope: eventEnvelope(over) })] }));

/** `T` becomes a pass-through Parallel Gateway, admitted under CIB's reading, with `over` in its envelope. */
const gatewayWith = (over: Json) => (program: Json): Json =>
  task(withEventEnvelope(gateway("T", "parallel"), over))(withOptions(program, { gatewayFlows: "passThrough" }));

/** `T` becomes an Event-Based Gateway, with `over` in its envelope, armed by the Timer catches `E` and `X`. */
const eventGatewayWith = (over: Json) => (program: Json): Json =>
  withFlows(append(endAfter(replace(replace(program, "T", withEventEnvelope(gateway("T", eventBased()), over)), "E",
    catchEvent("E", duration("PT1S"))), "E"), catchEvent("X", duration("PT2S")), end("XE")), flow("f3", "T", "X"), flow("fx", "X", "XE"));

const input = [mapping("a", literalValue({ kind: "string", value: "1" }))];
const output = [mapping("b", variable("a"))];
const structured = (dialect?: string): Json[] =>
  [structuredMapping("totals", [{ value: { body: variable("a") } }, { list: { items: [0] } }], dialect)];

const rows: Row[] = [
  { code: "job.asynchronous.start", description: "a start Event marked asyncBefore", mutate: startWith({ asyncBefore: true }), control: startWith({}) },
  { code: "job.asynchronous.start", description: "a start Event marked asyncAfter", mutate: startWith({ asyncAfter: true }), control: startWith({}) },
  { code: "job.asynchronous.event", description: "a catch Event marked asyncBefore", mutate: catchWith({ asyncBefore: true }), control: catchWith({}) },
  { code: "job.asynchronous.event", description: "an intermediate throw marked asyncAfter", mutate: throwWith({ asyncAfter: true }), control: throwWith({}) },
  { code: "job.asynchronous.event", description: "an End Event marked asyncBefore", mutate: endWith({ asyncBefore: true }), control: endWith({}) },
  { code: "job.asynchronous.boundary", description: "a boundary Event marked asyncAfter", mutate: boundaryWith({ asyncAfter: true }), control: boundaryWith({}) },
  { code: "job.asynchronous.gateway", description: "a Gateway marked asyncBefore", mutate: gatewayWith({ asyncBefore: true }), control: gatewayWith({}) },
  {
    code: "gateway.eventBased.asyncAfter",
    description: "an Event-Based Gateway marked asyncAfter, which CIB refuses at deployment",
    mutate: eventGatewayWith({ asyncAfter: true }),
    control: eventGatewayWith({}),
  },
  {
    code: "job.asynchronous.gateway",
    description: "an Event-Based Gateway marked asyncBefore",
    mutate: eventGatewayWith({ asyncBefore: true }),
    control: eventGatewayWith({}),
  },
  { code: "job.exclusive", description: "a start Event declaring camunda:exclusive", mutate: startWith({ exclusive: false }), control: startWith({}) },
  {
    code: "job.priority", description: "a Gateway with a camunda:jobPriority, which the kernel does not evaluate",
    mutate: gatewayWith({ priorities: { job: { literal: { value: "1" } }, task: null } }), control: gatewayWith({}),
  },
  {
    code: "job.retryCycle", description: "an End Event whose camunda:failedJobRetryTimeCycle repeats a calendar period",
    mutate: endWith({ retryCycles: ["R3/P1M"] }), control: endWith({ retryCycles: ["R3/PT1M"] }),
  },
  // A process-level start's job is no job the kernel fails, so no cycle of it is read.
  { code: "job.retryCycle", description: "a process-level start Event with a camunda:failedJobRetryTimeCycle", mutate: startWith({ retryCycles: ["R3/PT1M"] }), control: startWith({ retryCycles: [""] }) },
  {
    code: "job.retryCycleRepeated",
    description: "a Gateway with two camunda:failedJobRetryTimeCycle elements",
    mutate: gatewayWith({ retryCycles: ["R3/PT1M", "R1/PT1S"] }),
    control: gatewayWith({}),
  },
  { code: "event.inputOutput", description: "a catch Event with an input parameter", mutate: catchWith({ inputs: input }), control: catchWith({}) },
  { code: "event.inputOutput", description: "an intermediate throw with an output parameter", mutate: throwWith({ outputs: output }), control: throwWith({}) },
  { code: "event.inputOutput", description: "an End Event with an input parameter", mutate: endWith({ inputs: input }), control: endWith({}) },
  {
    code: "event.inputOutput",
    description: "a start Event carrying a parameter, which the reader never fills",
    mutate: startWith({ inputs: input }),
    control: startWith({}),
  },
  {
    code: "event.inputOutput.endOutput",
    description: "an End Event with an output parameter, which CIB refuses at deployment",
    mutate: endWith({ outputs: output }),
    control: endWith({}),
  },
  {
    code: "event.inputOutput",
    description: "a catch Event whose only input parameter is structured",
    mutate: catchWith({ inputs: structured() }),
    control: catchWith({}),
  },
  {
    code: "event.inputOutput",
    description: "an intermediate throw whose only output has a structured source outside ioParameter",
    mutate: throwWith({ outputs: structured("dataAssociation") }),
    control: throwWith({}),
  },
  {
    code: "event.inputOutput.endOutput",
    description: "an End Event whose only output parameter is structured",
    mutate: endWith({ outputs: structured() }),
    control: endWith({}),
  },
];

refusalTests("event envelope", rows);
