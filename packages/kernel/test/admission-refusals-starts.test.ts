/**
 * Refusal tests of `admission/subscriptions/starts.ts` for root start Events: a Message start writes its payload, a
 * Signal start is addressed by its Signal, a Timer start takes exactly the schedules its host resolves (PC-TIMER-04),
 * and a Conditional start is admitted only where the profile evaluates it over submitted variables (CIB-EXT-0044),
 * never with `camunda:variableEvents` and never twice with one predicate in one process (CIB-LIM-0027). Predicates
 * compare structurally, so a different literal lexeme or JUEL node keeps two starts apart. A start's form is admitted
 * only on the start CIB takes as its process's initial one, its None or Timer start, else its only start (probes of
 * 2026-12-07 read CIB's `initialActivityId`), and only where the profile selects `StartForm.initialMetadata`. A
 * `camunda:initiator` is admitted only on a root process's start under `Initiator.installsActor`, one name per process.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import {
  activity, append, base, callWork, computed, condition, cycle, date, definitionRef, duration, end, endAfter, eventSubProcess, flow, form, juel,
  mapping, message, qName, refusalOf, refusalTests, replace, scope, signal, start, task, text, variable, withFlows, withOptions, wired,
} from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";
import { admitAll, decodeProgram } from "./lean-paired.ts";

/** A start element with `over` merged into its payload. */
const initiated = (element: Json, over: Json): Json => {
  const body = element.start as Json;
  return { start: { ...body, payload: { ...(body.payload as Json), ...over } } };
};

/** The process start `S` waits for `trigger`. */
const starting = (trigger: Json | string, outputs: Json[] = []) => (program: Json): Json =>
  replace(program, "S", start("S", trigger, outputs));

/** A second root start `S2` on `trigger`, leading to the Task. */
const secondStart = (trigger: Json | string) => (program: Json): Json =>
  withFlows(append(program, start("S2", trigger)), flow("f9", "S2", "T"));

/** A literal start form key. */
const keyedForm = form({ key: text("embedded:app:forms/request.html") });

/** A start element carrying the form `metadata`. */
const withForm = (element: Json, metadata: Json): Json => initiated(element, { form: metadata });

/** The profile selection admitting an initial start's form (`StartForm.initialMetadata`). */
const startForms = (placed: (program: Json) => Json) => (program: Json): Json =>
  placed(withOptions(program, { startForm: "initialMetadata" }));

/** The root start `S`, waiting for `trigger`, carries the form `metadata`. */
const formed = (metadata: Json, trigger: Json | null = null) => (program: Json): Json =>
  replace(program, "S", withForm(start("S", trigger), metadata));

/** A named Message trigger. */
const requested = (): Json => message({ messageRef: "M", name: text("M") });

/** `T` becomes a Scope of `kind` whose start `XS`, waiting for `trigger` and carrying a form, ends at once. */
const scopedStart = (kind: Json | string, trigger: Json | null) => (program: Json): Json =>
  endAfter(append(task(scope("T", kind))(program), withForm(start("XS", trigger, [], "T"), keyedForm)), "XS");

/** `T` becomes a Scope of `kind` whose start `XS`, waiting for `trigger` and naming the `camunda:initiator` `name`, ends at once. */
const initiatedScopeStart = (kind: Json | string, trigger: Json | null, name = "starter") => (program: Json): Json =>
  endAfter(append(task(scope("T", kind))(program), initiated(start("XS", trigger, [], "T"), { initiator: name })), "XS");

/** The profile selection installing the issuing user into a process's `camunda:initiator` variable (Q10). */
const installing = (placed: (program: Json) => Json) => (program: Json): Json =>
  placed(withOptions(program, { initiator: "installsActor" }));

/** The root start `S` names the `camunda:initiator` variable `name`. */
const namedStarter = (name = "starter") => (program: Json): Json => replace(program, "S", initiated(start("S"), { initiator: name }));

/** The root start `S` names `first`, and a second root Message start `S2` names `second`. */
const twoNamed = (first: string, second: string) => (program: Json): Json =>
  withFlows(append(namedStarter(first)(program), initiated(start("S2", requested()), { initiator: second })), flow("f9", "S2", "T"));

/**
 * `T` calls the carried process `Called`, whose start `CS`, carrying `over`, leads to its End `CE`: a process-level
 * start of a called instance, which only a Call starts.
 */
const calledStarter = (over: Json) => (program: Json): Json => ({
  ...withFlows(append(task(activity("T", callWork()))(program), initiated(start("CS"), over), end("CE")), flow("CS_out", "CS", "CE")),
  processes: [{ definition: definitionRef("Called"), children: ["CS", "CE"], variables: [], executable: true, declarations: [], priorities: { job: null, task: null }, listeners: [] }],
});

/** The profile selection that evaluates a Conditional root start over submitted variables (CIB-EXT-0044). */
const submitted = (placed: (program: Json) => Json) => (program: Json): Json =>
  placed(withOptions(program, { conditionalStart: "submittedContext" }));

/** The profile selection under which a Signal's name addresses its subscriptions (CIB-INT-0028). */
const addressed = (placed: (program: Json) => Json) => (program: Json): Json =>
  placed(withOptions(program, { signalNames: "addresses", branchSchedule: "declarationDepthFirst", evaluator: "juel" }));

/** A Timer whose `kind` value is the expression `${when}`, with `over` completing its schedule. */
const timerExpression = (kind: string, over: Json = {}): Json =>
  ({ timer: { payload: { schedule: { [kind]: { value: computed(variable("when")), ...over } }, exclusive: null } } });

/** The profile selection under which arming a malformed Timer rolls back (CIB-EXT-0036). */
const rollingBack = (placed: (program: Json) => Json) => (program: Json): Json =>
  placed(withOptions(program, { malformedTimer: "rollsBackArming" }));

/** A Conditional trigger with `over` replacing its predicate or filters. */
const conditionWith = (over: Json): Json => {
  const plain = condition() as { condition: { payload: Json } };
  return { condition: { payload: { ...plain.condition.payload, ...over } } };
};

/** `${amount >= <digits>}` as a JUEL node table. */
const atLeast = (digits: string, op = "ge"): Json => conditionWith({
  condition: juel({ identifier: { name: "amount" } }, { integer: { digits } },
    { binary: { payload: { op, left: 0, right: 1 } } }),
});

/** Two Conditional root starts on `first` and `second` under JUEL. */
const twoConditions = (first: Json, second: Json) => (program: Json): Json =>
  secondStart(second)(starting(first)(withOptions(program, { conditionalStart: "submittedContext", evaluator: "juel" })));

refusalTests("starts", [
  // Timers: a root start is armed from `Timer.resolve` at deployment, where no input can roll back.
  {
    code: "timer.duration",
    description: "a root start Timer whose duration counts calendar months",
    mutate: starting(duration("P1M")),
    control: starting(duration("P30D")),
  },
  {
    code: "timer.duration",
    description: "a root start Timer whose duration does not parse, even where arming may roll back",
    mutate: rollingBack(starting(duration("PT"))),
    control: rollingBack(starting(duration("PT1M"))),
  },
  {
    code: "timer.duration",
    description: "a root start Timer whose duration is an expression",
    mutate: starting(timerExpression("duration")),
    control: starting(duration("PT1M")),
  },
  {
    code: "timer.date",
    description: "a root start Timer whose date is an expression",
    mutate: starting(timerExpression("date")),
    control: starting(date("2030-01-01T00:00:00Z")),
  },
  {
    code: "timer.cycle",
    description: "a root start Timer repeating from a stated start date",
    mutate: starting(cycle("R2/2030-01-01T00:00:00Z/PT1M")),
    control: starting(cycle("R2/PT1M")),
  },
  {
    code: "timer.cycle",
    description: "a root start Timer whose cycle is an expression",
    mutate: starting(timerExpression("cycle", { dialect: "iso8601" })),
    control: starting(cycle("R/PT1M")),
  },
  {
    code: "timer.cron",
    description: "a root start Timer given as a cron expression outside the subset",
    mutate: starting(cycle("0 0 12 L * ?", "cron")),
    control: starting(cycle("0 0 12 * * ?", "cron")),
  },
  {
    code: "start.condition",
    description: "a Conditional root start under the standards reading",
    mutate: starting(condition()),
    control: submitted(starting(condition())),
  },
  {
    code: "start.condition.variableEvents",
    description: "a Conditional root start naming write events",
    mutate: submitted(starting(conditionWith({ variableEvents: ["create"] }))),
    control: submitted(starting(condition())),
  },
  {
    code: "start.condition.duplicate",
    description: "two Conditional root starts with one predicate",
    mutate: twoConditions(atLeast("1000"), atLeast("1000")),
    control: twoConditions(atLeast("1000"), atLeast("1000", "gt")),
  },
  {
    code: "start.signalNameExpression",
    description: "a root Signal start whose name is an expression under name addressing",
    mutate: addressed(starting({ signal: { payload: { signalRef: qName("Sig"), name: computed(variable("n")) } } })),
    control: addressed(starting(signal())),
  },
  {
    code: "start.condition.duplicate",
    description: "two Conditional root starts with one Simple Boolean predicate",
    mutate: (program) => secondStart(condition())(submitted(starting(condition()))(program)),
  },
  // An empty variable name is refused first, under every profile: CIB reads the attribute untrimmed and would install
  // a variable named "" (`BpmnParse.java:1009-1012`), which no witness shows.
  {
    code: "start.initiator.blank",
    description: "a root start naming an empty camunda:initiator variable under a profile that refuses initiators",
    mutate: namedStarter(""),
    control: installing(namedStarter()),
  },
  {
    code: "start.initiator.blank",
    description: "a root start naming an empty camunda:initiator variable under installsActor",
    mutate: installing(namedStarter("")),
    control: installing(namedStarter()),
  },
  {
    code: "start.initiator.blank",
    description: "a Sub-Process's start naming an empty camunda:initiator variable",
    mutate: initiatedScopeStart("embedded", null, ""),
  },
  // Q10: refused unless the profile installs the issuing user (`Initiator.installsActor`).
  {
    code: "start.initiator",
    description: "a root start naming a camunda:initiator variable under a profile that refuses it",
    mutate: namedStarter(),
    control: installing(namedStarter()),
  },
  {
    code: "start.initiator.called",
    description: "a called process's start naming a camunda:initiator variable",
    mutate: installing(calledStarter({ initiator: "starter" })),
    control: installing((program) => namedStarter()(calledStarter({})(program))),
  },
  {
    code: "start.initiator.conflicting",
    description: "two root starts naming different camunda:initiator variables",
    mutate: installing(twoNamed("starter", "requester")),
    control: installing(twoNamed("starter", "starter")),
  },
  // CIB reads an initiator only on a process-level start and ignores it on a scope's (`BpmnParse.java:1006-1012`).
  {
    code: "start.initiatorScope",
    description: "a Sub-Process's start naming a camunda:initiator variable",
    mutate: initiatedScopeStart("embedded", null),
  },
  {
    code: "start.initiatorScope",
    description: "an Event Sub-Process's start naming a camunda:initiator variable",
    mutate: initiatedScopeStart(eventSubProcess(duration("PT1S"), false), duration("PT1S")),
  },
  {
    code: "start.formRef",
    description: "a root start whose form is a camunda:formRef",
    mutate: startForms(formed(form({ ref: { key: "request", binding: "deployment", version: null } }))),
  },
  // A start form (Q9): passive metadata on the initial start only, under one rule with a User Task's form.
  {
    code: "start.form",
    description: "an initial start's form under a profile that refuses start forms",
    mutate: formed(keyedForm),
    control: startForms(formed(keyedForm)),
  },
  {
    code: "start.formKey",
    description: "an initial start whose form key is an expression",
    mutate: startForms(formed(form({ key: computed(variable("form")) }))),
    control: startForms(formed(keyedForm)),
  },
  {
    code: "start.formField",
    description: "an initial start's form field of an enumeration type, whose values the kernel does not carry",
    mutate: startForms(formed(form({ fields: [["route", "enum"]] }))),
    control: startForms(formed(form({ fields: [["route", "string"], ["urgent", "boolean"], ["count", "long"], ["due", "date"]] }))),
  },
  {
    code: "start.form.notInitial",
    description: "a form on a Message start beside the process's None start, which CIB takes as initial",
    mutate: startForms((program) => withFlows(append(program, withForm(start("S2", requested()), keyedForm)), flow("f9", "S2", "T"))),
    control: startForms((program) => withFlows(append(formed(keyedForm)(program), start("S2", requested())), flow("f9", "S2", "T"))),
  },
  {
    code: "start.form.notInitial",
    description: "a form on a Message start beside a Timer start, which CIB takes as initial",
    mutate: startForms((program) => withFlows(append(formed(form(), duration("PT1S"))(program), withForm(start("S2", requested()), keyedForm)),
      flow("f9", "S2", "T"))),
    control: startForms((program) => withFlows(append(formed(keyedForm, duration("PT1S"))(program), start("S2", requested())),
      flow("f9", "S2", "T"))),
  },
  {
    code: "start.form.notInitial",
    description: "a form on a Sub-Process's start",
    mutate: startForms(scopedStart("embedded", null)),
  },
  {
    code: "start.form.notInitial",
    description: "a form on an Event Sub-Process's start",
    mutate: startForms(scopedStart(eventSubProcess(duration("PT1S"), false), duration("PT1S"))),
  },
]);

test("starts: a process's only start is its initial one, a Message start included, so its form is admitted", () => {
  assert.equal(refusalOf(startForms(formed(keyedForm, requested()))(base())), null);
});

test("starts: under installsActor one named root start beside an unnamed one is admitted, a scope's start still refused", () => {
  const beside = (program: Json): Json => withFlows(append(namedStarter()(program), start("S2", requested())), flow("f9", "S2", "T"));
  assert.equal(refusalOf(installing(beside)(base())), null);
  assert.equal(refusalOf(installing(initiatedScopeStart("embedded", null))(base())), "start.initiatorScope");
});

test("starts: two Conditional root starts whose integer literals differ only in their digits are admitted", () => {
  assert.equal(refusalOf(twoConditions(atLeast("1000"), atLeast("01000"))(base())), null);
});

test("starts: a root Message start writing its payload and a root Signal start are admitted", () => {
  const named = message({ messageRef: "M", name: text("M") });
  assert.equal(refusalOf(starting(named, [mapping("x", variable("y"))])(base())), null);
  assert.equal(refusalOf(starting(signal())(base())), null);
});

test("starts: a duplicate Conditional start is refused once for its process level, named by its process", () => {
  const program = twoConditions(atLeast("1000"), atLeast("1000"))(base());
  const decoded = decodeProgram(wired(program));
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  assert.deepEqual(admitAll(decoded.value).refusals.map((refusal) => [refusal.code, refusal.element]),
    [["start.condition.duplicate", (base().identity as Json).processId as string]]);
});
