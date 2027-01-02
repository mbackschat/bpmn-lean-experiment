/**
 * Refusal tests of `admission/subscriptions.ts`: what a catch Event, a boundary, a triggered start and an Event
 * Sub-Process may wait for. Timers carry a literal `Kernel.Timer.classify` admits (a cycle at every subscription site,
 * not at a root start), Messages carry a literal name and one correlation key bound to a variable, and only a Message
 * writes its payload. A Signal catch names its Signal, and by a non-blank name where names address Signals; a Signal
 * boundary has no kernel meaning yet; a Conditional one is admitted except at a process start, with CIB's write filters only under the each-write reading; Error, Escalation, Compensation and
 * Cancel are caught by boundaries and Event Sub-Process starts only, and a start in an embedded Sub-Process or a Transaction waits for nothing.
 * Every catching position carries a definition BPMN lists for it and a Timer a time, and an Event Sub-Process a triggered start.
 */
import {
  activity, append, beginning, boundary, cancelTrigger, endAfter, catchEvent, channel, compensationTrigger, condition, continued, criterion, cycle, date, duration, end,
  errorTrigger, escalationTrigger, eventBased, eventSubProcess, withEventSubProcessStart, flow, foreign, gateway, itemDecl, itemRef, juel, literalValue, loop, bool,
  mapping, message,
  qName, receiveWork, refusalTests, replace, scope, signal, simpleBoolean, start, task, unlisted, userWork, variable, computed, text,
  eventEnvelope, withEventEnvelope, withFlows, withOptions,
} from "./admission-refusal-support.ts";
import { UnlistedTrigger } from "./lean-paired.ts";
import type { Json, Row } from "./admission-refusal-support.ts";

type Placement = (trigger: Json | string, outputs?: Json[]) => (program: Json) => Json;

const output = [mapping("x", variable("y"))];

/** `T` becomes a catch Event waiting for `trigger`. */
const catching: Placement = (trigger, outputs = []) => task(catchEvent("T", trigger, outputs));

/** `T` becomes a Task with an interrupting boundary `B` on `trigger`; `over` overrides the boundary's own fields. */
const bounded = (trigger: Json | string, over: Json = {}, outputs: Json[] = []) =>
  task(activity("T", "manual", { boundaries: [boundary("B", trigger, over, outputs)] }));

/** The process start `S` waits for `trigger`. */
const starting: Placement = (trigger, outputs = []) => (program) => replace(program, "S", start("S", trigger, outputs));

/**
 * `T` becomes an interrupting Event Sub-Process whose own start Event `SS` waits for `trigger` and flows to its End
 * `SSEnd`, under the profile whose abnormal scope end completes normally (see `eventSubProcessOn`).
 */
const nested: Placement = (trigger, outputs = []) => (program) =>
  endAfter(append(task(scope("T", eventSubProcess(trigger, true), { children: ["SS"] }))(withOptions(program, { abnormalScopeEnd: "completesNormally", interruptedScopeEnd: "completed" })),
    start("SS", trigger, outputs, "T")), "SS");

/**
 * `T` becomes an interrupting Event Sub-Process whose kind carries `kind` as its start while its start Event `SS` waits
 * for `trigger`: the IL's two copies of one start, which `bpmn-source` writes alike.
 */
const copies = (kind: Json | string, trigger: Json | string) => (program: Json): Json =>
  endAfter(append(task(scope("T", eventSubProcess(kind, true), { children: ["SS"] }))(withOptions(program, { abnormalScopeEnd: "completesNormally", interruptedScopeEnd: "completed" })),
    start("SS", trigger, [], "T")), "SS");

/**
 * `T` becomes an embedded Sub-Process whose own start Event `SS` waits for `trigger`, which BPMN gives no meaning, and
 * flows to its End `SSEnd`.
 */
const embeddedStart: Placement = (trigger, outputs = []) => (program) =>
  endAfter(append(task(scope("T", "embedded", { children: ["SS"] }))(program), start("SS", trigger, outputs, "T")), "SS");

/**
 * `T` becomes an Event Sub-Process started by `trigger`. An interrupting one is an abnormal scope end, which the base
 * profile's `withoutOutflow` refuses before any subscription is read, so it is given the profile that completes normally.
 */
const eventSubProcessOn = (trigger: Json | string, interrupting: boolean) => (program: Json): Json =>
  withEventSubProcessStart(task(scope("T", eventSubProcess(trigger, interrupting)))(
    interrupting ? withOptions(program, { abnormalScopeEnd: "completesNormally", interruptedScopeEnd: "completed" }) : program), "T");

const named = message({ messageRef: "M", name: text("M") });

/** `program` with `over` merged into the `EventEnvelope` of its element `id`. */
const enveloped = (program: Json, id: string, over: Json): Json =>
  ({ ...program, elements: (program.elements as Json[]).map((element) =>
    (((Object.values(element)[0] as Json).header as Json).id === id ? withEventEnvelope(element, over) : element)) });

/** `program` with `over` merged into every subscription its elements and boundaries carry. */
const subscribed = (program: Json, over: Json): Json => {
  const merge = (value: unknown): unknown => {
    if (Array.isArray(value)) return value.map(merge);
    if (value === null || typeof value !== "object") return value;
    const object = Object.fromEntries(Object.entries(value).map(([name, item]) => [name, merge(item)]));
    return "trigger" in object && "parallelMultiple" in object ? { ...object, ...over } : object;
  };
  return merge(program) as Json;
};

/** A Signal trigger with `over` replacing its `signalRef` or name. */
const signalWith = (over: Json): Json => {
  const base = signal() as { signal: { payload: Json } };
  return { signal: { payload: { ...base.signal.payload, ...over } } };
};

/** The profile selection under which a Signal's name addresses it, read at the Events level (CIB-INT-0028, CIB-EXT-0041). */
const signalAddresses = (placed: (program: Json) => Json) => (program: Json): Json =>
  placed(withOptions(program, { signalNames: "addresses", branchSchedule: "declarationDepthFirst", evaluator: "juel" }));

/** The profile selection under which a Message's name addresses its subscriptions (CIB-LIM-0022). */
const addresses = (placed: (program: Json) => Json) => (program: Json): Json =>
  placed(withOptions(program, { messageNames: "addresses", branchSchedule: "declarationDepthFirst", evaluator: "juel" }));

/** A Conditional trigger with `over` replacing its predicate or filters. */
const conditionWith = (over: Json): Json => {
  const base = condition() as { condition: { payload: Json } };
  return { condition: { payload: { ...base.condition.payload, ...over } } };
};

/** `addresses` with the options a Multi-Instance loop reads under JUEL. */
const addressesLooping = (placed: (program: Json) => Json) => (program: Json): Json =>
  placed(withOptions(program, {
    messageNames: "addresses", branchSchedule: "declarationDepthFirst", evaluator: "juel", multiInstanceBinding: "loopReferences", multiInstanceCounters: "cibLocals",
    multiInstanceInputFailure: "rollback", multiInstanceCount: "javaInt",
  }));

/** A Message `M2` distinct from `named`'s `M` but of its name. */
const sameName = message({ messageRef: "M2", name: text("M") });

/** A non-interrupting Event Sub-Process `id` started by `trigger`, in `parent` or at the process level. */
const handler = (id: string, trigger: Json, parent: string | null = null): Json => scope(id, eventSubProcess(trigger, false), {}, {}, parent);

const twoHandlers = (program: Json): Json =>
  withEventSubProcessStart(append(program, handler("H1", named), handler("H2", sameName)), "H1", "H2");

/**
 * `T` becomes a Sub-Process with a boundary `B` on `attached`, a Task `C` its implicit start begins and an Event
 * Sub-Process `H` started by `started`, by default Messages of one name; `env` adds to its envelope.
 */
const hostAndHandler = (env: Json = {}, attached: Json = named, started: Json = sameName) => (program: Json): Json =>
  withEventSubProcessStart(append(task(scope("T", "embedded", {}, { boundaries: [boundary("B", attached)], ...env }))(program),
    activity("C", "manual", { incoming: [], outgoing: [] }, "T"), handler("H", started, "T")), "H");

/**
 * `T` becomes an Event-Based Gateway whose arm `E` catches `first` and, unless `second` is null, whose arm `E2` catches
 * it; each arm flows to an End of its own.
 */
const arms = (first: Json, second: Json | null) => (program: Json): Json => {
  const gated = endAfter(replace(replace(program, "T", gateway("T", eventBased())), "E", catchEvent("E", first)), "E");
  return second === null ? gated : endAfter(withFlows(append(gated, catchEvent("E2", second)), flow("f3", "T", "E2")), "E2");
};

/**
 * `T` becomes a Task with boundaries `B` and `B2` on the Messages `firstRef` and `secondRef` named `first` and `second`;
 * two references to one Message carry its one name.
 */
const namedBy = (first: Json, second: Json, secondRef = "M2") => task(activity("T", "manual", {
  boundaries: [boundary("B", message({ messageRef: "M", name: first })), boundary("B2", message({ messageRef: secondRef, name: second }))],
}));

/** The name expression `${order.<property>}`. */
const orderField = (property: string): Json => computed(juel({ identifier: { name: "order" } }, { dot: { base: 0, property } }));

/** `T` and `E` become two catch Events in sequence of one name, before the End `EEnd`. */
const twoCatches = (program: Json): Json => endAfter(replace(replace(program, "T", catchEvent("T", named)), "E", catchEvent("E", sameName)), "E");

/** `T` becomes a Receive Task of `named` with a boundary `B` of its name; `env` adds to its envelope. */
const receiving = (env: Json = {}) =>
  task(activity("T", receiveWork({ messageRef: "M", name: text("M") }), { boundaries: [boundary("B", sameName)], ...env }));

/** The process starts `S` and `X` wait for Messages of one name. */
const twoStarts = (program: Json): Json =>
  withFlows(append(replace(program, "S", start("S", named)), start("X", sameName)), flow("fX", "X", "E"));

/** A Signal trigger on the Signal `ref` named `name`. */
const signalOn = (ref: string, name: Json): Json => ({ signal: { payload: { signalRef: qName(ref), name } } });

/** The process starts `S` and `X` wait for `first` and `second`. */
const twoSignalStarts = (first: Json, second: Json) => (program: Json): Json =>
  withFlows(append(replace(program, "S", start("S", first)), start("X", second)), flow("fX", "X", "E"));

/** `T` and `E` become two catch Events in sequence, each its own event scope, on `first` and `second`, before the End `EEnd`. */
const signalCatches = (first: Json, second: Json) => (program: Json): Json =>
  endAfter(replace(replace(program, "T", catchEvent("T", first)), "E", catchEvent("E", second)), "E");

/** `T` becomes a catch Event on `caught` and `E` an End Event throwing the Signal `ref` named `name`. */
const catchAndThrow = (caught: Json, ref: string, name: Json) => (program: Json): Json =>
  replace(replace(program, "T", catchEvent("T", caught)), "E", end("E", { signal: { payload: {
    signalRef: qName(ref), name, payload: [], businessKey: null, asynchronous: false,
  } } }));

/**
 * Two interrupting Error Event Sub-Processes `H1` and `H2` catching `first` and `second` (`null` catches every Error),
 * declared at the process level or in a Sub-Process `parent` (`T`). An interrupting one is an abnormal scope end, so the
 * profile that completes normally is selected.
 */
const errorHandlers = (first: string | null, second: string | null, parent: string | null = null) => (program: Json): Json => {
  const profiled = withOptions(program, { abnormalScopeEnd: "completesNormally", interruptedScopeEnd: "completed" });
  const [h1, h2] = [first, second].map((code, index) =>
    scope(`H${index + 1}`, eventSubProcess(errorTrigger({ code }), true), {}, {}, parent));
  return withEventSubProcessStart(parent === null ? append(profiled, h1!, h2!)
    : append(task(scope("T", "embedded"))(profiled), activity("C", "manual", { incoming: [], outgoing: [] }, "T"), h1!, h2!),
  "H1", "H2");
};

/** The profile selection under which a Conditional fires on each matching write, filtered (CIB-EXT-0035). */
const eachWrite = (program: Json): Json => withOptions(program, { conditionalRetrigger: "eachWrite" });

/** The profile selection under which an Error catcher may name its code and message variables (CIB-EXT-0028). */
const eventScopeVariables = { errorCatchVariables: "eventScope" };

/** `T` becomes a Transaction with a Cancel boundary `B`; `over` overrides the boundary's own fields. */
const onTransaction = (over: Json = {}) =>
  beginning(task(scope("T", { transaction: { payload: { method: "compensate" } } }, {}, { boundaries: [boundary("B", cancelTrigger, over)] })));
const correlated = (...criteria: Json[]) => message(channel({ correlation: criteria }));

/** `value` with every subscription it carries given `alternatives` and `parallelMultiple`. */
function marked(value: unknown, alternatives: Array<Json | string>, parallelMultiple: boolean): unknown {
  if (Array.isArray(value)) return value.map((item) => marked(item, alternatives, parallelMultiple));
  if (value === null || typeof value !== "object") return value;
  const object = Object.fromEntries(Object.entries(value).map(([name, item]) => [name, marked(item, alternatives, parallelMultiple)]));
  return "trigger" in object && "alternatives" in object ? { ...object, alternatives, parallelMultiple } : object;
}

/**
 * `placed`, its subscription a Multiple Event when it has `alternatives`, a Parallel Multiple one when `parallelMultiple`
 * (BPMN 2.0.2 §10.5.1); pinned CIB keeps one definition and never reads `parallelMultiple` (CIB-LIM-0008).
 */
const multiple = (placed: (program: Json) => Json, alternatives: Array<Json | string>, parallelMultiple = false) =>
  (program: Json): Json => marked(placed(program), alternatives, parallelMultiple) as Json;
const key = criterion("k", variable("x"));

/**
 * `T` becomes an interrupting Event Sub-Process whose kind carries no trigger (`unlisted absent`), holding `children`;
 * the reader writes that for a None start or no start at all.
 */
const untriggered = (...children: Json[]) => (program: Json): Json =>
  append(task(scope("T", eventSubProcess(unlisted(UnlistedTrigger.Absent), true), { children: children.map((child) =>
    ((Object.values(child)[0] as Json).header as Json).id as string) }))(withOptions(program, { abnormalScopeEnd: "completesNormally", interruptedScopeEnd: "completed" })),
  ...children);

export const rows: readonly Row[] = [
  // Multiple and Parallel Multiple Events.
  {
    code: "event.multipleDefinitions",
    description: "a catch Event with a Message and a Timer definition",
    mutate: multiple(catching(named), [duration("PT1S")]),
    control: catching(named),
  },
  {
    code: "event.multipleDefinitions",
    description: "a boundary with a Message and a Timer definition",
    mutate: multiple(bounded(named), [duration("PT1S")]),
    control: bounded(named),
  },
  {
    code: "event.multipleDefinitions",
    description: "a process start with a Message and a Timer definition",
    mutate: multiple(starting(named), [duration("PT1S")]),
    control: starting(named),
  },
  {
    code: "event.multipleDefinitions",
    description: "an Event Sub-Process start with an Error and an Escalation definition",
    mutate: multiple(nested(errorTrigger()), [escalationTrigger()]),
    control: nested(errorTrigger()),
  },
  {
    code: "event.multipleDefinitions",
    description: "an Event Sub-Process kind started by a Message and a Timer definition",
    mutate: multiple(eventSubProcessOn(named, false), [duration("PT1S")]),
    control: eventSubProcessOn(named, false),
  },
  {
    code: "event.parallelMultiple",
    description: "a Parallel Multiple catch Event with one definition",
    mutate: multiple(catching(named), [], true),
    control: catching(named),
  },
  {
    code: "event.parallelMultiple",
    description: "a Parallel Multiple boundary with two definitions",
    mutate: multiple(bounded(named), [duration("PT1S")], true),
    control: bounded(named),
  },
  // Timers: outside the subset (CIB commits it) or malformed for CIB's parser, under `malformedTimer = refused`.
  {
    code: "timer.duration",
    description: "a catch Timer whose duration does not parse",
    mutate: catching(duration("later")),
    control: catching(duration("PT1S")),
  },
  {
    code: "timer.duration",
    description: "a catch Timer whose duration is finer than a millisecond",
    mutate: catching(duration("PT0.0001S")),
    control: catching(duration("PT0.001S")),
  },
  {
    code: "timer.date",
    description: "a catch Timer firing at a date without a zone designator",
    mutate: catching(date("2030-01-01T00:00:00")),
    control: catching(date("2030-01-01T00:00:00Z")),
  },
  {
    code: "timer.cycle",
    description: "a repeating boundary Timer whose cycle does not parse",
    mutate: bounded(cycle("R/PT"), { interrupting: false }),
    control: bounded(cycle("R/PT1M"), { interrupting: false }),
  },
  {
    code: "timer.cycle",
    description: "a repeating boundary Timer with a dated interval",
    mutate: bounded(cycle("R2/2030-01-01T00:00:00Z/PT1M"), { interrupting: false }),
    control: bounded(cycle("R2/PT1M"), { interrupting: false }),
  },
  {
    code: "timer.cron",
    description: "a repeating boundary Timer given as a cron expression outside the subset",
    mutate: bounded(cycle("0 0 12 L * ?", "cron"), { interrupting: false }),
    control: bounded(cycle("0 0 12 * * ?", "cron"), { interrupting: false }),
  },
  // Messages.
  {
    code: "message.correlation",
    description: "a boundary Message with a correlation key",
    mutate: bounded(message({ messageRef: "M", name: text("M"), correlation: [key] })),
    control: bounded(named),
  },
  {
    code: "message.nameExpression",
    description: "a boundary Message whose name is an expression",
    mutate: bounded(message({ messageRef: "M", name: computed(variable("n")) })),
    control: bounded(named),
  },
  {
    code: "message.nameExpression",
    description: "a catch Message whose name is an expression",
    mutate: catching(message({ messageRef: "M", name: computed(variable("n")) })),
    control: catching(named),
  },
  {
    code: "message.correlation.keys",
    description: "a catch Message with two correlation keys",
    mutate: catching(correlated(key, criterion("j", variable("z")))),
    control: catching(correlated(key)),
  },
  {
    code: "message.correlation.compositeKey",
    description: "a catch Message whose one key has two Correlation Properties",
    mutate: catching(correlated(criterion("k", variable("x"), { keyProperties: ["P", "Q"] }))),
    control: catching(correlated(key)),
  },
  {
    code: "message.correlation.compositeKey",
    description: "a catch Message bound to both partial keys of a composite key",
    mutate: catching(correlated(criterion("k", variable("x"), { keyProperties: ["P", "Q"] }),
      criterion("k", variable("y"), { keyProperties: ["P", "Q"], property: "Q" }))),
    control: catching(correlated(key)),
  },
  {
    code: "message.correlation.bindingOutsideKey",
    description: "a catch Message whose binding binds a property its key does not name",
    mutate: catching(correlated(criterion("k", variable("x"), { property: "Q" }))),
    control: catching(correlated(key)),
  },
  {
    code: "message.correlation.bindingOutsideKey",
    description: "a catch Message whose key names no property",
    mutate: catching(correlated(criterion("k", variable("x"), { keyProperties: [] }))),
    control: catching(correlated(key)),
  },
  {
    code: "message.correlation.output",
    description: "a correlated catch Message that writes its payload",
    mutate: catching(correlated(key), output),
    control: catching(correlated(key)),
  },
  {
    code: "message.correlation.channel",
    description: "a correlated catch Message with no Operation channel",
    mutate: catching(message({ messageRef: "M", name: text("M"), correlation: [key] })),
    control: catching(correlated(key)),
  },
  {
    code: "message.correlation.channel",
    description: "a correlated catch Message with no Message",
    mutate: catching(message(channel({ messageRef: null, correlation: [key] }))),
    control: catching(correlated(key)),
  },
  {
    code: "message.correlation.value",
    description: "a correlation key bound to a literal",
    mutate: catching(correlated(criterion("k", literalValue(bool(true))))),
    control: catching(correlated(key)),
  },
  {
    code: "expression.juel.site",
    description: "under JUEL, a correlation key bound to a JUEL expression",
    mutate: (program) => withOptions(catching(correlated(criterion("k", juel({ identifier: { name: "x" } }))))(program), { evaluator: "juel" }),
    control: (program) => withOptions(catching(correlated(key))(program), { evaluator: "juel" }),
  },
  {
    code: "message.correlation.value",
    description: "a correlation key bound to a Simple Boolean expression",
    mutate: catching(correlated(criterion("k", simpleBoolean()))),
    control: catching(correlated(key)),
  },
  {
    code: "expression.outsideSimpleBoolean",
    description: "a correlation key bound to a foreign expression",
    mutate: catching(correlated(criterion("k", foreign()))),
    control: catching(correlated(key)),
  },
  // Outputs and trigger payloads.
  {
    code: "event.outputs",
    description: "a catch Timer with an output mapping",
    mutate: catching(duration("PT1S"), output),
    control: catching(named, output),
  },
  {
    // CIB-LIM-0192: CIB sets a boundary's payload on its host's execution, where `x` is the host's input-mapped local.
    code: "boundary.payloadHostLocal",
    description: "a Message boundary whose payload output writes a name its host maps an input to",
    mutate: task(activity("T", userWork(), { inputs: [mapping("x", variable("y"))], boundaries: [boundary("B", named, {}, output)] })),
    control: task(activity("T", userWork(), { inputs: [mapping("z", variable("y"))], boundaries: [boundary("B", named, {}, output)] })),
  },
  {
    code: "event.error.codeVariable",
    description: "a boundary Error naming a code variable",
    mutate: bounded(errorTrigger({ codeVariable: "code" })),
    control: (program) => bounded(errorTrigger({ codeVariable: "code" }))(withOptions(program, eventScopeVariables)),
  },
  {
    code: "event.error.messageVariable",
    description: "a boundary Error naming a message variable",
    mutate: bounded(errorTrigger({ messageVariable: "reason" })),
    control: (program) => bounded(errorTrigger({ messageVariable: "reason" }))(withOptions(program, eventScopeVariables)),
  },
  {
    code: "event.error.codeVariable",
    description: "an Event Sub-Process start Error naming a code variable",
    mutate: nested(errorTrigger({ codeVariable: "code" })),
    control: (program) => nested(errorTrigger({ codeVariable: "code" }))(withOptions(program, eventScopeVariables)),
  },
  {
    code: "boundary.error.duplicateCode",
    description: "a host with two interrupting Error boundaries of the same code",
    mutate: task(activity("T", "manual", {
      boundaries: [boundary("B", errorTrigger({ code: "Failure" })), boundary("B2", errorTrigger({ code: "Failure" }))],
    })),
    control: task(activity("T", "manual", {
      boundaries: [boundary("B", errorTrigger({ code: "Failure" })), boundary("B2", errorTrigger({ code: "Other" }))],
    })),
  },
  {
    code: "scope.eventSubProcess.errorDuplicateCode",
    description: "two Error Event Sub-Processes of the process level with the same code",
    mutate: errorHandlers("Failure", "Failure"),
    control: errorHandlers("Failure", "Other"),
  },
  {
    code: "scope.eventSubProcess.errorDuplicateCode",
    description: "two Error Event Sub-Processes of one Sub-Process with the same code",
    mutate: errorHandlers("Failure", "Failure", "T"),
    control: errorHandlers("Failure", "Other", "T"),
  },
  {
    code: "scope.eventSubProcess.errorDuplicateCode",
    description: "two Error Event Sub-Processes of the same code beside two catch-all ones, which catch in document order",
    mutate: errorHandlers("Failure", "Failure"),
    control: errorHandlers(null, null),
  },
  {
    code: "scope.eventSubProcess.errorDuplicateCode",
    description: "two Error Event Sub-Processes of the same code beside a coded one and a catch-all",
    mutate: errorHandlers("Failure", "Failure", "T"),
    control: errorHandlers("Failure", null, "T"),
  },
  {
    code: "event.escalation.codeVariable",
    description: "a boundary Escalation naming a code variable",
    mutate: task(activity("T", userWork(), { boundaries: [boundary("B", escalationTrigger({ codeVariable: "code" }))] })),
    control: task(activity("T", userWork(), { boundaries: [boundary("B", escalationTrigger({ code: "Warning" }))] })),
  },
  // Catch Events.
  {
    code: "signal.unspecified",
    description: "a catch Signal without a signalRef",
    mutate: catching(signalWith({ signalRef: null })),
    control: catching(signal()),
  },
  {
    code: "signal.nameExpression",
    description: "a catch Signal whose descriptive name is an expression under the identifier reading",
    mutate: catching(signalWith({ name: computed(variable("x")) })),
    control: signalAddresses(catching(signalWith({ name: computed(variable("x")) }))),
  },
  {
    code: "signal.unnamed",
    description: "a catch Signal without a name, where names address Signals",
    mutate: signalAddresses(catching(signalWith({ name: null }))),
    control: catching(signalWith({ name: null })),
  },
  {
    code: "signal.unnamed",
    description: "a catch Signal with a blank name, where names address Signals",
    mutate: signalAddresses(catching(signalWith({ name: text(" ") }))),
    control: signalAddresses(catching(signal())),
  },
  {
    code: "signal.nameExpression",
    description: "a catch Signal name expression outside the Events level, where names address Signals",
    mutate: (program) => catching(signalWith({ name: computed(variable("x")) }))(withOptions(program, { signalNames: "addresses", branchSchedule: "declarationDepthFirst" })),
    control: signalAddresses(catching(signalWith({ name: computed(variable("x")) }))),
  },
  // One Signal name per document and per CIB event scope (CIB-LIM-0026): each refused pair's control drops `addresses`,
  // moves one subscription to another event scope or renames one Signal.
  {
    code: "signal.duplicateName",
    description: "two Event-Based Gateway arms on one Signal, where names address Signals",
    mutate: signalAddresses(arms(signal(), signal())),
    control: arms(signal(), signal()),
  },
  {
    code: "signal.duplicateName",
    description: "two root Signal starts on one Signal beside two catches of it in sequence, where names address Signals",
    mutate: signalAddresses(twoSignalStarts(signal(), signal())),
    control: signalAddresses(signalCatches(signal(), signal())),
  },
  {
    code: "signal.duplicateName",
    description: "two Event-Based Gateway arms on one Signal named by an expression, where names address Signals",
    mutate: signalAddresses(arms(signalOn("Sig", orderField("id")), signalOn("Sig", orderField("id")))),
    control: signalAddresses(arms(signalOn("Sig", orderField("id")), signalOn("Sig2", orderField("number")))),
  },
  {
    code: "signal.duplicateDefinitionName",
    description: "two catches in sequence on two Signals of one name, where names address Signals",
    mutate: signalAddresses(signalCatches(signal(), signalOn("Sig2", text("S")))),
    control: signalAddresses(signalCatches(signal(), signalOn("Sig2", text("S2")))),
  },
  {
    code: "signal.duplicateDefinitionName",
    description: "two catches in sequence on two Signals named by one expression, where names address Signals",
    mutate: signalAddresses(signalCatches(signalOn("Sig", orderField("id")), signalOn("Sig2", orderField("id")))),
    control: signalAddresses(signalCatches(signalOn("Sig", orderField("id")), signalOn("Sig2", orderField("number")))),
  },
  {
    code: "signal.duplicateDefinitionName",
    description: "a catch and a throw on two Signals of one name, where names address Signals",
    mutate: signalAddresses(catchAndThrow(signal(), "Sig2", text("S"))),
    control: catchAndThrow(signal(), "Sig2", text("S")),
  },
  {
    code: "signal.duplicateName",
    description: "two Signal boundaries of one host on one Signal, where names address Signals",
    mutate: signalAddresses(task(activity("T", "manual", { boundaries: [boundary("B", signal()), boundary("B2", signal())] }))),
    control: task(activity("T", "manual", { boundaries: [boundary("B", signal()), boundary("B2", signal())] })),
  },
  {
    code: "signal.duplicateName",
    description: "a Signal boundary of a Sub-Process and a Signal Event Sub-Process inside it, beside a Multi-Instance Sub-Process's, where names address Signals",
    mutate: signalAddresses(hostAndHandler({}, signal(), signal())),
    control: (program) => addressesLooping(signalAddresses(
      hostAndHandler({ multiInstance: loop({ outputDataItem: null, inputDataItemName: "item", associations: [] }) }, signal(), signal())))(program),
  },
  {
    code: "message.correlation.modeled",
    description: "a correlated catch where API criteria replace the modeled key",
    mutate: (program) => catching(correlated(key))(withOptions(program, { messageCorrelation: "apiCriteria" })),
    control: catching(correlated(key)),
  },
  { code: "event.catch.error", description: "a catch Error", mutate: catching(errorTrigger()) },
  { code: "event.catch.escalation", description: "a catch Escalation", mutate: catching(escalationTrigger()) },
  { code: "event.catch.compensation", description: "a catch Compensation", mutate: catching(compensationTrigger) },
  { code: "event.catch.cancel", description: "a catch Cancel", mutate: catching(cancelTrigger) },
  // Boundaries.
  {
    code: "signal.unspecified",
    description: "a Signal boundary without a signalRef",
    mutate: bounded(signalWith({ signalRef: null })),
    control: bounded(signal(), { interrupting: false }),
  },
  // Conditional Events: catches, boundaries and Event Sub-Process starts are admitted with their predicate.
  {
    code: "event.condition.filter",
    description: "a Conditional catch naming a variable under the edge-triggered reading",
    mutate: catching(conditionWith({ variableName: "x" })),
    control: catching(condition()),
  },
  {
    code: "event.condition.filter",
    description: "a Conditional boundary naming write events under the edge-triggered reading",
    mutate: bounded(conditionWith({ variableEvents: ["update"] }), { interrupting: false }),
    control: bounded(condition(), { interrupting: false }),
  },
  {
    code: "event.condition.variableEvents",
    description: "a Conditional Event Sub-Process start naming a write event CIB does not dispatch",
    mutate: (program) => nested(conditionWith({ variableEvents: ["change"] }))(eachWrite(program)),
    control: (program) => nested(conditionWith({ variableEvents: ["create", "delete"] }))(eachWrite(program)),
  },
  {
    code: "event.condition.foreign",
    description: "a Conditional catch whose predicate is in a foreign language",
    mutate: catching(conditionWith({ condition: foreign() })),
    control: catching(condition()),
  },
  {
    code: "event.condition.foreign",
    description: "a Conditional catch whose predicate is an inline script",
    mutate: catching(conditionWith({ condition: { script: { format: "javascript", source: { inline: { text: "a > 1" } } } } })),
    control: catching(condition()),
  },
  {
    code: "expression.resource",
    description: "a Conditional catch whose predicate is a resource script",
    mutate: catching(conditionWith({ condition: { script: { format: "javascript", source: { resource: { name: "c.js" } } } } })),
    control: catching(condition()),
  },
  // Triggered starts; a root start's own refusals are `admission-refusals-starts.test.ts`'.
  {
    code: "signal.unspecified",
    description: "an Event Sub-Process Signal start without a signalRef",
    mutate: nested(signalWith({ signalRef: null })),
    control: nested(signal()),
  },
  {
    code: "start.error",
    description: "a process Error start",
    mutate: starting(errorTrigger()),
    control: nested(errorTrigger()),
  },
  {
    code: "start.escalation",
    description: "a process Escalation start",
    mutate: starting(escalationTrigger()),
    control: nested(escalationTrigger()),
  },
  {
    code: "start.compensation",
    description: "a process Compensation start",
    mutate: starting(compensationTrigger),
    // A Compensation Event Sub-Process sits in a Sub-Process (`compensation.processEventSubProcess`).
    control: (program) => endAfter(withFlows(append(task(scope("T", "embedded"))(withOptions(program, { abnormalScopeEnd: "completesNormally", interruptedScopeEnd: "completed" })),
      start("XS", null, [], "T"), end("XE", "none", "T"), scope("K", eventSubProcess(compensationTrigger, true), {}, {}, "T"),
      start("KS", compensationTrigger, [], "K")), flow("xx", "XS", "XE")), "KS"),
  },
  { code: "start.cancel", description: "a Cancel start", mutate: nested(cancelTrigger) },
  {
    code: "scope.eventSubProcess.startDiffers",
    description: "an Event Sub-Process whose own start copy is Cancel while its start Event waits for a Message",
    mutate: copies(cancelTrigger, named),
    control: copies(named, named),
  },
  {
    code: "scope.eventSubProcess.startDiffers",
    description: "an Event Sub-Process whose own start copy waits for a Message while its start Event waits for a Signal",
    mutate: copies(named, signal()),
    control: copies(signal(), signal()),
  },
  {
    code: "start.subProcessTrigger",
    description: "a Message start in an embedded Sub-Process",
    mutate: embeddedStart(named),
    control: nested(named),
  },
  {
    code: "start.subProcessTrigger",
    description: "a Timer start in a Transaction",
    mutate: (program) => append(task(scope("T", { transaction: { payload: { method: "compensate" } } }, { children: ["SS"] }))(program),
      start("SS", duration("PT1S"), [], "T")),
    control: nested(duration("PT1S")),
  },
  // BPMN structure, unspecified and nameless Messages.
  {
    code: "message.unspecified",
    description: "a catch Message without a Message",
    mutate: catching(message()),
    control: catching(named),
  },
  {
    code: "message.unspecified",
    description: "a boundary Message without a Message",
    mutate: bounded(message()),
    control: bounded(named),
  },
  {
    code: "message.unspecified",
    description: "a process Message start without a Message",
    mutate: starting(message()),
    control: starting(named),
  },
  {
    code: "message.unnamed",
    description: "a catch Message whose Message has no name, where names address",
    mutate: addresses(catching(message({ messageRef: "M" }))),
    control: catching(message({ messageRef: "M" })),
  },
  {
    code: "message.unnamed",
    description: "a boundary Message whose Message's name is blank, where names address",
    mutate: addresses(bounded(message({ messageRef: "M", name: text("  ") }))),
    control: addresses(bounded(named)),
  },
  {
    code: "message.duplicateName",
    description: "two boundaries of one host on distinct Messages of one name, where names address",
    mutate: addresses(task(activity("T", "manual", {
      boundaries: [boundary("B", named), boundary("B2", message({ messageRef: "M2", name: text("M") }))],
    }))),
    control: addresses(task(activity("T", "manual", {
      boundaries: [boundary("B", named), boundary("B2", message({ messageRef: "M2", name: text("N") }))],
    }))),
  },
  // One name in one CIB event scope (CIB-LIM-0022): each refused pair's control drops `addresses` or moves one
  // subscription to another event scope.
  {
    code: "message.duplicateName",
    description: "two boundaries of one host on one Message named by an expression, where names address",
    mutate: addresses(namedBy(orderField("id"), orderField("id"), "M")),
    control: addresses(namedBy({ literal: { value: "order" } }, orderField("id"))),
  },
  {
    // Expression names compare by parsed form, so the control's different texts deploy, as in CIB.
    code: "message.duplicateName",
    description: "two boundaries of one host on two Messages named by one expression text, where names address",
    mutate: addresses(namedBy(orderField("id"), orderField("id"))),
    control: addresses(namedBy(orderField("id"), orderField("number"))),
  },
  {
    code: "message.duplicateName",
    description: "two boundaries of one host on two Messages of one literal name beside a literal and an expression name, where names address",
    mutate: addresses(namedBy(text("M"), text("M"))),
    control: addresses(namedBy(text("M"), orderField("id"))),
  },
  {
    code: "message.duplicateName",
    description: "two Message Event Sub-Processes of one scope and one name, where names address",
    mutate: addresses(twoHandlers),
    control: twoHandlers,
  },
  {
    code: "message.duplicateName",
    description: "a Message boundary of a Sub-Process and a Message Event Sub-Process inside it of one name, where names address",
    mutate: addresses(hostAndHandler()),
    control: hostAndHandler(),
  },
  {
    code: "message.duplicateName",
    description: "two Event-Based Gateway arms of one name, where names address",
    mutate: addresses(arms(named, sameName)),
    control: arms(named, sameName),
  },
  {
    code: "message.duplicateName",
    description: "a Receive Task and its own Message boundary of one name, where names address",
    mutate: addresses(receiving()),
    control: receiving(),
  },
  {
    code: "message.duplicateName",
    description: "two Message boundaries of a Multi-Instance host of one name, where names address",
    mutate: addressesLooping(task(activity("T", userWork(), { multiInstance: loop(), boundaries: [boundary("B", named), boundary("B2", sameName)] }))),
    control: task(activity("T", userWork(), { multiInstance: loop(), boundaries: [boundary("B", named), boundary("B2", sameName)] })),
  },
  {
    code: "message.duplicateName",
    description: "two root Message starts of one name, where names address",
    mutate: addresses(twoStarts),
    control: twoStarts,
  },
  {
    code: "message.duplicateName",
    description: "two Event-Based Gateway arms of one name beside two plain catches of it, where names address",
    mutate: addresses(arms(named, sameName)),
    control: addresses(twoCatches),
  },
  {
    code: "message.duplicateName",
    description: "two Message Event Sub-Processes beside a Message Event Sub-Process and a gateway arm of one name, where names address",
    mutate: addresses(twoHandlers),
    control: addresses((program) => withEventSubProcessStart(append(arms(named, duration("PT1S"))(program), handler("H2", sameName)), "H2")),
  },
  {
    code: "message.duplicateName",
    description: "a Sub-Process boundary and its Message Event Sub-Process beside a Multi-Instance Sub-Process's, where names address",
    mutate: addresses(hostAndHandler()),
    control: addressesLooping(hostAndHandler({ multiInstance: loop({ outputDataItem: null, inputDataItemName: "item", associations: [] }) })),
  },
  {
    code: "message.duplicateName",
    description: "a Receive Task and its own boundary beside a Multi-Instance Receive Task's, where names address",
    mutate: addresses(receiving()),
    control: addressesLooping(receiving({ multiInstance: loop({ outputDataItem: null }) })),
  },
  {
    code: "message.duplicateName",
    description: "two root Message starts beside a root Message start and a Message Event Sub-Process, where names address",
    mutate: addresses(twoStarts),
    control: addresses((program) => withEventSubProcessStart(append(replace(program, "S", start("S", named)), handler("H", sameName)), "H")),
  },
  {
    code: "start.messageNameExpression",
    description: "a process Message start whose name is an expression, where names address",
    mutate: addresses(starting(message({ messageRef: "M", name: computed(variable("n")) }))),
    control: addresses(nested(message({ messageRef: "M", name: computed(variable("n")) }))),
  },
  {
    code: "boundary.error.nonInterrupting",
    description: "a non-interrupting Error boundary",
    mutate: bounded(errorTrigger(), { interrupting: false }),
    control: bounded(errorTrigger()),
  },
  {
    code: "start.error.nonInterrupting",
    description: "a non-interrupting Error Event Sub-Process",
    mutate: eventSubProcessOn(errorTrigger(), false),
    control: eventSubProcessOn(errorTrigger(), true),
  },
  {
    code: "boundary.cancel.host",
    description: "a Cancel boundary on a Task",
    mutate: bounded(cancelTrigger),
    control: onTransaction(),
  },
  {
    code: "boundary.cancel.nonInterrupting",
    description: "a non-interrupting Cancel boundary on a Transaction",
    mutate: onTransaction({ interrupting: false }),
    control: onTransaction(),
  },
  {
    // PC-TX-02: one Transaction has at most one Cancel boundary; CIB refuses a second (`BpmnParse.java:1776-1779`).
    code: "boundary.cancel.duplicate",
    description: "a second Cancel boundary on one Transaction",
    mutate: beginning(task(scope("T", { transaction: { payload: { method: "compensate" } } }, {},
      { boundaries: [boundary("B", cancelTrigger), boundary("B2", cancelTrigger)] }))),
    control: beginning(task(scope("T", { transaction: { payload: { method: "compensate" } } }, {},
      { boundaries: [boundary("B", cancelTrigger), boundary("B2", duration("PT1S"))] }))),
  },
  // Carried and refused (AD3, E12, #114).
  {
    code: "job.exclusive",
    description: "a catch Timer whose definition declares camunda:exclusive",
    mutate: catching({ timer: { payload: { schedule: { duration: { value: text("PT1S") } }, exclusive: true } } }),
    control: catching(duration("PT1S")),
  },
  {
    code: "job.retryCycleExpression",
    description: "a catch Timer whose camunda:failedJobRetryTimeCycle is an expression",
    mutate: task(withEventEnvelope(catchEvent("T", duration("PT1S")), { retryCycles: [computed(variable("cycle"))] })),
    control: task(withEventEnvelope(catchEvent("T", duration("PT1S")), { retryCycles: [literalValue("R5/PT1M")] })),
  },
  {
    code: "job.retryCycle",
    description: "a boundary Timer whose camunda:failedJobRetryTimeCycle has an empty interval",
    mutate: bounded(duration("PT1S"), { envelope: eventEnvelope({ retryCycles: [literalValue("PT1M,,PT5M")] }) }),
    control: bounded(duration("PT1S"), { envelope: eventEnvelope({ retryCycles: [literalValue("PT1M, PT5M")] }) }),
  },
  {
    code: "job.retryCycle",
    description: "an Event Sub-Process Timer start whose camunda:failedJobRetryTimeCycle is a date",
    mutate: (program) => enveloped(nested(duration("PT1S"))(program), "SS", { retryCycles: [literalValue("2026-01-01T00:00:00Z")] }),
    control: (program) => enveloped(nested(duration("PT1S"))(program), "SS", { retryCycles: [literalValue("R5/PT1M")] }),
  },
  {
    code: "event.dataOutputItem",
    description: "a catch Message whose Data Output's ItemDefinition differs from the Message's",
    mutate: (program) => subscribed(catching(message({ messageRef: "M", name: text("M"), itemRef: itemRef("Order") }), output)(program),
      { dataOutputs: [itemDecl("y", itemRef("Invoice"))] }),
    control: (program) => subscribed(catching(message({ messageRef: "M", name: text("M"), itemRef: itemRef("Order") }), output)(program),
      { dataOutputs: [itemDecl("y", itemRef("Order"))] }),
  },
  // Definitions the BPMN 2.0.2 tables do not list for a catch (`UnlistedTrigger`), refused under every profile.
  {
    code: "event.catch.withoutDefinition",
    description: "an intermediate catch Event without a definition (Table 10.89 defines a None intermediate Event as a throw)",
    mutate: catching(unlisted(UnlistedTrigger.Absent)),
    control: catching(duration("PT1S")),
  },
  { code: "event.catch.terminate", description: "a catch Terminate", mutate: catching(unlisted(UnlistedTrigger.Terminate)), control: catching(duration("PT1S")) },
  { code: "event.catch.link", description: "a catch Link outside a lone Link catch", mutate: catching(unlisted(UnlistedTrigger.Link)), control: catching(duration("PT1S")) },
  {
    code: "event.multipleDefinitions",
    description: "a Multiple catch with a Link (§10.5.1 lists no Multiple Link)",
    mutate: multiple(catching(named), [unlisted(UnlistedTrigger.Link)]),
    control: catching(named),
  },
  { code: "timer.withoutTime", description: "a catch Timer without a time", mutate: catching(unlisted(UnlistedTrigger.TimerWithoutTime)), control: catching(duration("PT1S")) },
  { code: "boundary.withoutDefinition", description: "a boundary without a definition", mutate: bounded(unlisted(UnlistedTrigger.Absent)), control: bounded(duration("PT1S")) },
  { code: "boundary.terminate", description: "a boundary Terminate", mutate: bounded(unlisted(UnlistedTrigger.Terminate)), control: bounded(duration("PT1S")) },
  { code: "boundary.link", description: "a boundary Link (Table 10.89: not on a boundary)", mutate: bounded(unlisted(UnlistedTrigger.Link)), control: bounded(duration("PT1S")) },
  { code: "timer.withoutTime", description: "a boundary Timer without a time", mutate: bounded(unlisted(UnlistedTrigger.TimerWithoutTime)), control: bounded(duration("PT1S")) },
  {
    code: "start.withoutDefinition",
    description: "a start subscription without its trigger, which a None start, carrying none, never is",
    mutate: starting(unlisted(UnlistedTrigger.Absent)),
    control: (program) => program,
  },
  { code: "start.terminate", description: "a process start with a Terminate", mutate: starting(unlisted(UnlistedTrigger.Terminate)), control: starting(named) },
  { code: "start.link", description: "a process start with a Link", mutate: starting(unlisted(UnlistedTrigger.Link)), control: starting(named) },
  {
    code: "timer.withoutTime",
    description: "a process Timer start without a time",
    mutate: starting(unlisted(UnlistedTrigger.TimerWithoutTime)),
    control: starting(duration("PT1S")),
  },
  {
    code: "scope.eventSubProcess.withoutTrigger",
    description: "an Event Sub-Process whose one start Event has no definition",
    mutate: untriggered(start("SS", null, [], "T")),
    control: nested(duration("PT1S")),
  },
  {
    code: "scope.eventSubProcess.withoutTrigger",
    description: "an Event Sub-Process without a start Event, whose Task would otherwise begin implicitly",
    mutate: untriggered(activity("U", "manual", { incoming: [], outgoing: [] }, "T")),
    control: nested(duration("PT1S")),
  },
  { code: "start.terminate", description: "an Event Sub-Process started by a Terminate", mutate: nested(unlisted(UnlistedTrigger.Terminate)), control: nested(duration("PT1S")) },
  { code: "start.link", description: "an Event Sub-Process started by a Link", mutate: nested(unlisted(UnlistedTrigger.Link)), control: nested(duration("PT1S")) },
  {
    code: "timer.withoutTime",
    description: "an Event Sub-Process Timer start without a time",
    mutate: nested(unlisted(UnlistedTrigger.TimerWithoutTime)),
    control: nested(duration("PT1S")),
  },
  // Carried as written and refused under every profile (A1.3).
  {
    code: "job.retryCycleRepeated",
    description: "a catch Timer with two camunda:failedJobRetryTimeCycle elements",
    mutate: task(withEventEnvelope(catchEvent("T", duration("PT1S")), { retryCycles: [literalValue("R5/PT1M"), literalValue("R1/PT1S")] })),
    control: catching(duration("PT1S")),
  },
  {
    code: "event.parallelMultiple.withoutDefinition",
    description: "a catch Event without a definition marked Parallel Multiple",
    mutate: (program) => subscribed(catching(unlisted(UnlistedTrigger.Absent))(program), { parallelMultiple: true }),
    control: catching(named),
  },
  {
    code: "event.parallelMultiple.withoutDefinition",
    description: "a None start marked Parallel Multiple",
    mutate: (program) => subscribed(starting(unlisted(UnlistedTrigger.Absent))(program), { parallelMultiple: true }),
    control: (program) => program,
  },
  {
    code: "event.definitionRef",
    description: "a catch Event naming a reusable definition, which pinned CIB fails to parse (CIB-LIM-0008)",
    mutate: (program) => subscribed(catching(named)(program), { definitionRefs: ["Md"] }),
    control: catching(named),
  },
  {
    code: "event.definitionRef",
    description: "a start Event naming a reusable definition",
    mutate: (program) => subscribed(starting(named)(program), { definitionRefs: ["Md"] }),
    control: starting(named),
  },
  {
    code: "event.definitionRef",
    description: "a boundary naming a reusable definition",
    mutate: (program) => subscribed(bounded(duration("PT1S"))(program), { definitionRefs: ["Td"] }),
    control: bounded(duration("PT1S")),
  },
];

refusalTests("subscriptions", rows.map(continued));
