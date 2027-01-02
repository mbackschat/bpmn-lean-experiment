/**
 * The delivery and publication forms CIB's Message correlation builder offers beyond an outward write of exactly one
 * receiver (`EventHandlerImpl.java:56-70`, `MessageCorrelationBuilder#correlateAll`): where a delivery's local and
 * triggered-scope variables land at each receiver, and the stable codes of the forms the kernel refuses; a publication's,
 * with correlating every receiver, are refused until H2. The retained CIB answers of the receivers are the scenarios
 * under `scenarios/open-rows/delivery-targets`.
 *
 * `Start -> T -> End`, `T` a Message catch on `M` or a Signal catch named `S`; the population form deploys the Message
 * catch process and publishes to its waiting instance.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { admit, decodeProgram, rootScope, runPopulation, step, stimulusFromJson, variablesOf } from "./lean-paired.ts";
import type { Program, State } from "@bpmn-lean/kernel";

import {
  activity, base, boundary, catchEvent, end, flow, loop, mapping, message, receiveWork, scope, signal, start, subscription, task, text,
  userWork, variable, wired, withOptions,
} from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";

const installing = { deliveryVariables: "installs", undeclaredWrite: "atInstanceRoot" };

function admitted(json: Json): Program {
  const decoded = decodeProgram(wired(json));
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  assert.equal(admit(decoded.value), null);
  return decoded.value;
}

const messageCatch = (options: Json): Program =>
  admitted(withOptions(task(catchEvent("T", message({ messageRef: "M", name: text("M") })))(base()), options));
const signalCatch = admitted(withOptions(task(catchEvent("T", signal()))(base()), installing));

const stimulus = (raw: Json) => {
  const decoded = stimulusFromJson({ commandId: "c", ...raw });
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  return decoded.value[1];
};

function started(program: Program): State {
  const outcome = step(program, null, stimulus({ kind: "start", instanceId: "I", variables: [] }));
  assert.ok(outcome.ok, JSON.stringify(outcome));
  return outcome.value;
}

const note = [{ name: "note", value: { kind: "string", value: "n" } }];
const messageTrigger = { kind: "message", channel: { kind: "directMessage", messageId: "M" } };
const signalTrigger = { kind: "signal", name: "S" };

function deliver(program: Program, element: string, trigger: Json, over: Json) {
  return step(program, started(program), stimulus({
    kind: "deliver", occurrence: { processInstanceId: "I", elementId: element, activation: 1 }, trigger, ...over,
  }));
}

const refused = (tag: string, code: string) => ({ ok: false, failure: { tag, code } });

const framing = { ...installing, localValues: "activityLocals" };
const marked = [{ name: "t", value: { kind: "string", value: "T" } }];

const rootValues = (state: State): Record<string, unknown> =>
  Object.fromEntries(variablesOf(state.variables).filter(([scope]) => scope === rootScope).flatMap(([, entries]) => entries));

const committedState = (outcome: ReturnType<typeof step>): State => {
  assert.ok(outcome.ok, JSON.stringify(outcome));
  return outcome.value;
};

const messageOf = message({ messageRef: "M", name: text("M") });

/** `Start -> H -> End`, `H` a User Task with the Message boundary `B` to its own End. */
function bounded(interrupting: boolean, options: Json): Program {
  return admitted(withOptions({
    ...base(),
    elements: [start("S"), activity("H", userWork(), { boundaries: [boundary("B", messageOf, { interrupting })] }), end("E"), end("BE")],
    flows: [flow("f1", "S", "H"), flow("f2", "H", "E"), flow("fb", "B", "BE")],
  }, options));
}

/** `Start -> W -> End` beside the Message Event Sub-Process `K` (`KS -> KE`), `envelope` its own. */
function triggered(envelope: Json, options: Json): Program {
  return admitted(withOptions({
    ...base(), variables: ["x"],
    elements: [start("S"), activity("W", userWork()), end("E"),
      scope("K", { eventSubProcess: { start: subscription(messageOf, []), interrupting: false } }, {}, envelope),
      start("KS", messageOf, [], "K"), end("KE", "none", "K")],
    flows: [flow("s", "S", "W"), flow("w", "W", "E"), flow("k", "KS", "KE")],
  }, options));
}

test("a catch's delivered local and triggered-scope values land in its frame and end with it", () => {
  const program = messageCatch(framing);
  const after = committedState(deliver(program, "T", messageTrigger, { localVariables: note, triggeredScopeVariables: marked }));
  assert.deepEqual(rootValues(after), {});
  assert.deepEqual(deliver(program, "Missing", messageTrigger, { localVariables: note }),
    refused("rejected", "unknown-message-subscription"));
  assert.ok(deliver(program, "T", messageTrigger, { variables: note, localVariables: [], triggeredScopeVariables: [] }).ok);
});

test("a name a delivery sets both outward and as a local or triggered-scope value is refused", () => {
  const program = messageCatch(framing);
  assert.deepEqual(deliver(program, "T", messageTrigger, { variables: note, localVariables: note }),
    refused("unsupported", "delivery-variables-target-clash"));
  assert.deepEqual(deliver(program, "T", messageTrigger, { variables: note, triggeredScopeVariables: note }),
    refused("unsupported", "delivery-variables-target-clash"));
  assert.ok(deliver(program, "T", messageTrigger, { localVariables: note, triggeredScopeVariables: note }).ok);
});

test("under outputSet a receiver keeps no frame, so its delivered local values are refused, not moved outward", () => {
  const program = messageCatch(installing);
  assert.deepEqual(deliver(program, "T", messageTrigger, { localVariables: note }), refused("unsupported", "delivery-variables-without-frame"));
  assert.deepEqual(deliver(program, "T", messageTrigger, { triggeredScopeVariables: note }),
    refused("unsupported", "delivery-variables-without-frame"));
  const receive = admitted(withOptions(task(activity("T", receiveWork({ messageRef: "M", name: text("M") })))(base()), installing));
  assert.deepEqual(deliver(receive, "T", messageTrigger, { localVariables: note }), refused("unsupported", "delivery-variables-without-frame"));
});

test("a Receive Task keeps its delivered local values in its frame and refuses triggered-scope ones", () => {
  const receive = admitted(withOptions(task(activity("T", receiveWork({ messageRef: "M", name: text("M") })))(base()), framing));
  assert.deepEqual(rootValues(committedState(deliver(receive, "T", messageTrigger, { localVariables: note }))), {});
  assert.deepEqual(deliver(receive, "T", messageTrigger, { triggeredScopeVariables: note }),
    refused("unsupported", "delivery-variables-triggered-scope-receive-task"));
});

test("an interrupting boundary on the host's last path sets its triggered-scope values in the host's scope occurrence", () => {
  const program = bounded(true, framing);
  const after = committedState(deliver(program, "B", messageTrigger, { localVariables: note, triggeredScopeVariables: marked }));
  assert.deepEqual(rootValues(after), { t: { tag: "string", value: "T" } });
});

test("a non-interrupting boundary on a Multi-Instance host keeps its local values in the body's scope occurrence", () => {
  const program = admitted(withOptions({
    ...base(),
    elements: [start("S"), activity("H", userWork(), {
      multiInstance: loop(),
      boundaries: [boundary("B", messageOf, { interrupting: false })],
    }), end("E"), end("BE")],
    flows: [flow("f1", "S", "H"), flow("f2", "H", "E"), flow("fb", "B", "BE")],
  }, framing));
  const items = [{ name: "items", value: { kind: "stringList", value: ["a", "b"] } }];
  const begun = committedState(step(program, null, stimulus({ kind: "start", instanceId: "I", variables: items })));
  const after = committedState(step(program, begun, stimulus({
    kind: "deliver", occurrence: { processInstanceId: "I", elementId: "B", activation: 1 }, trigger: messageTrigger, localVariables: note,
  })));
  const holders = variablesOf(after.variables).filter(([, entries]) => entries.some(([name]) => name === "note"));
  assert.equal(holders.length, 1);
  assert.notEqual(holders[0]?.[0], rootScope);
});

// CIB-INT-0004: CIB resumes an addressless Receive Task by an execution signal whose variables the profile leaves out,
// so a delivery on the unspecified channel carries none, under every list; the empty delivery still resumes the task.
test("a delivery on the unspecified Message channel refuses every variable list", () => {
  const unspecified = { kind: "message", channel: { kind: "unspecifiedMessage" } };
  const addressless = admitted(withOptions(task(activity("T", receiveWork()))(base()), framing));
  const refusal = refused("unsupported", "delivery-variables-unspecified-message");
  assert.deepEqual(deliver(addressless, "T", unspecified, { localVariables: note }), refusal);
  assert.deepEqual(deliver(addressless, "T", unspecified, { variables: note }), refusal);
  assert.deepEqual(deliver(addressless, "T", unspecified, { triggeredScopeVariables: note }), refusal);
  assert.ok(deliver(addressless, "T", unspecified, {}).ok);
  const looping = admitted(withOptions(task(activity("T", receiveWork(), {
    multiInstance: loop({ mode: "parallel", outputDataItem: null }),
  }))(base()), framing));
  const items = [{ name: "items", value: { kind: "stringList", value: ["a", "b"] } }];
  const begun = committedState(step(looping, null, stimulus({ kind: "start", instanceId: "I", variables: items })));
  assert.deepEqual(step(looping, begun, stimulus({
    kind: "deliver", occurrence: { processInstanceId: "I", elementId: "T", activation: 2 }, trigger: unspecified, localVariables: note,
  })), refusal);
});

test("a non-interrupting boundary keeps its local values in the host's frame and refuses triggered-scope ones beside the host", () => {
  const program = bounded(false, framing);
  assert.deepEqual(rootValues(committedState(deliver(program, "B", messageTrigger, { localVariables: note }))), {});
  assert.deepEqual(deliver(program, "B", messageTrigger, { triggeredScopeVariables: marked }),
    refused("unsupported", "delivery-variables-triggered-scope-beside-path"));
});

test("an Event Sub-Process start sets local values in the scope it fires in and refuses triggered ones where it may hold", () => {
  const plain = triggered({}, installing);
  assert.deepEqual(rootValues(committedState(deliver(plain, "KS", messageTrigger, { localVariables: note }))), { note: { tag: "string", value: "n" } });
  const held = triggered({ inputs: [mapping("ix", variable("x"), "dataAssociation")] }, installing);
  assert.deepEqual(deliver(held, "KS", messageTrigger, { triggeredScopeVariables: marked }),
    refused("unsupported", "delivery-variables-triggered-scope-held"));
  assert.ok(deliver(held, "KS", messageTrigger, { localVariables: note }).ok);
  const standing = triggered({ asyncBefore: true }, installing);
  assert.deepEqual(deliver(standing, "KS", messageTrigger, { triggeredScopeVariables: marked }),
    refused("unsupported", "delivery-variables-triggered-scope-async-event-subprocess"));
});

test("local or triggered-scope variables are rejected where no delivered variables install and on every Signal", () => {
  const plain = messageCatch({});
  assert.deepEqual(deliver(plain, "T", messageTrigger, { localVariables: note }), refused("rejected", "delivery-variables-not-admitted"));
  assert.deepEqual(deliver(plain, "T", messageTrigger, { triggeredScopeVariables: note }),
    refused("rejected", "delivery-variables-not-admitted"));
  assert.deepEqual(deliver(signalCatch, "T", signalTrigger, { localVariables: note }),
    refused("rejected", "delivery-variables-not-admitted"));
});

type Population = Record<string, unknown>;

const waiting = (): Json => {
  const program = wired(withOptions(task(catchEvent("T", message({ messageRef: "M", name: text("M") })))(base()),
    { ...installing, messageCorrelation: "apiCriteria" }));
  return { ...program, identity: { ...(program.identity as Json), processId: "Waiting", sourceSha256: "waiting-sha" } };
};

function populate(steps: readonly Json[]): Population {
  const program = waiting();
  const definitions = [{
    definitionRef: "d1",
    bpmn: { id: "d1", relativePath: "scenarios/d1.bpmn", sha256: "waiting-sha", sourceOverlay: null },
  }];
  const all = [
    { kind: "deploy", definitionRef: "d1", at: 0 },
    { kind: "instance", instanceId: "I", definitionRef: "d1", stimulus: { kind: "start", commandId: "s", instanceId: "I", variables: [] } },
    ...steps,
  ];
  const scenario = { kind: "populationScenario", id: "delivery-forms", profile: "bpmn-2.0.2", definitions, steps: all };
  return runPopulation([program], scenario, all.map((entry) => JSON.stringify(entry))) as Population;
}

const publish = (commandId: string, over: Json = {}): Json =>
  ({ kind: "publish", commandId, address: { channel: { kind: "directMessage", messageId: "M" } }, criteria: [], variables: [], mode: "any", ...over });
const resolutions = (result: Population): unknown[] =>
  (result.steps as Json[]).filter((entry) => entry.commandId !== "s").map((entry) => entry.resolution);

/** Twice, a criterion is `rejected criteria-duplicate` (`criteriaRefusal`), which the form's refusal precedes. */
const criterion = { target: { kind: "processVariable", name: "note" }, expected: { kind: "string", value: "n" } };

test("a publication correlating every receiver, or setting local or triggered-scope variables, is refused before any receiver", () => {
  const result = populate([
    publish("p1", { cardinality: "all" }),
    publish("p2", { localVariables: note }),
    publish("p3", { triggeredScopeVariables: note }),
    publish("p4", { cardinality: "all", localVariables: note, criteria: [criterion, criterion] }),
    publish("p5", { criteria: [criterion, criterion] }),
    publish("p6", { cardinality: "exactlyOne", localVariables: [], triggeredScopeVariables: [] }),
  ]);
  assert.deepEqual(resolutions(result), [
    { kind: "unsupported", code: "publication-correlate-all" },
    { kind: "unsupported", code: "publication-variables-local" },
    { kind: "unsupported", code: "publication-variables-triggered-scope" },
    { kind: "unsupported", code: "publication-correlate-all" },
    { kind: "rejected", code: "criteria-duplicate" },
    { kind: "committed", target: { processInstanceId: "I", elementId: "T", activation: 1 } },
  ]);
});

test("a publication's cardinality is exactlyOne or all", () => {
  assert.throws(() => populate([publish("p1", { cardinality: "some" })]), /population-publication-cardinality/u);
});
