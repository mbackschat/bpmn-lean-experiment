/**
 * The delivery and publication forms CIB's Message correlation builder offers beyond an outward write of exactly one
 * receiver (`EventHandlerImpl.java:56-70`, `MessageCorrelationBuilder#correlateAll`): a delivery's local and
 * triggered-scope variables are refused until H3, and a publication's, with correlating every receiver, until H2. The
 * expectations are the stable refusal codes of the subscriptions and population specifications; no retained CIB answer
 * exists, because the runner realizes none of these forms.
 *
 * `Start -> T -> End`, `T` a Message catch on `M` or a Signal catch named `S`; the population form deploys the Message
 * catch process and publishes to its waiting instance.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { admit, decodeProgram, runPopulation, step, stimulusFromJson } from "./lean-paired.ts";
import type { Program, State } from "@bpmn-lean/kernel";

import { base, catchEvent, message, signal, task, text, wired, withOptions } from "./admission-refusal-support.ts";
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

test("a Message delivery's local and triggered-scope variables are refused until H3, after its subscription is found", () => {
  const program = messageCatch(installing);
  assert.deepEqual(deliver(program, "T", messageTrigger, { localVariables: note }), refused("unsupported", "delivery-variables-local"));
  assert.deepEqual(deliver(program, "T", messageTrigger, { triggeredScopeVariables: note }),
    refused("unsupported", "delivery-variables-triggered-scope"));
  assert.deepEqual(deliver(program, "T", messageTrigger, { localVariables: note, triggeredScopeVariables: note }),
    refused("unsupported", "delivery-variables-local"));
  assert.deepEqual(deliver(program, "Missing", messageTrigger, { localVariables: note }),
    refused("rejected", "unknown-message-subscription"));
  assert.ok(deliver(program, "T", messageTrigger, { variables: note, localVariables: [], triggeredScopeVariables: [] }).ok);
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
