/**
 * A root instance's `camunda:initiator` variable under `Initiator.installsActor` (Q10): CIB keeps the name on the process
 * definition from whichever start names it (`BpmnParse.java:1006-1012`) and sets it to the authenticated user, `null`
 * without one, as the instance initializes, before the start variables (`ExecutionEntity.java:400-406`,
 * `PvmExecutionImpl.java:278-295`), so every start of the process installs it and a start variable of that name wins.
 * Under `refused` (admission's `start.initiator`) the ungated step installs nothing.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { decodeProgram, rootScope, runPopulation, step, stimulusFromJson, variablesOf } from "./lean-paired.ts";
import type { Outcome, Program, State } from "@bpmn-lean/kernel";

import {
  activity, append, base, duration, flow, juel, message, replace, signal, start, text, userWork, wired, withFlows, withOptions,
} from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";

const installs = { initiator: "installsActor" };
const conditional = { conditionalStart: "submittedContext", evaluator: "juel", conditionalRetrigger: "eachWrite" };

/** A start element with `over` merged into its payload. */
const carrying = (element: Json, over: Json): Json => {
  const body = element.start as Json;
  return { start: { ...body, payload: { ...(body.payload as Json), ...over } } };
};

const orderMessage = (): Json => message({ messageRef: "M_Order", name: text("Order") });
const largeOrder = (): Json => ({
  condition: {
    payload: {
      condition: juel({ identifier: { name: "amount" } }, { integer: { digits: "1000" } }, { binary: { payload: { op: "ge", left: 0, right: 1 } } }),
      variableName: null, variableEvents: [],
    },
  },
});

/**
 * `key`'s process: the none start `S` naming `starter`, then a User Task `T`; beside it a Message start `SM`, a Signal start
 * `SS` and a Conditional start `SC`, none naming a variable, each leading to `T`.
 */
const model = (key: string, options: Json = installs): Json => {
  const named = replace(replace(base(), "S", carrying(start("S"), { initiator: "starter" })), "T", activity("T", userWork()));
  const shaped = wired(withFlows(
    append(withOptions(named, { ...conditional, ...options }), start("SM", orderMessage()), start("SS", signal()), start("SC", largeOrder())),
    flow("g1", "SM", "T"), flow("g2", "SS", "T"), flow("g3", "SC", "T")));
  return { ...shaped, identity: { ...(shaped.identity as Json), processId: key, sourceSha256: `${key}-sha` } };
};

function program(options: Json = installs): Program {
  const decoded = decodeProgram(model("Orders", options));
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  return decoded.value;
}

function run(target: Program, stimulus: Json): Outcome {
  const input = stimulusFromJson(stimulus);
  assert.ok(input.ok, input.ok ? "" : input.refusal);
  return step(target, null, input.value[1]);
}

/** The root variables of a committed start, by name. */
function rootVariables(outcome: Outcome): Record<string, unknown> {
  assert.ok(outcome.ok, JSON.stringify(outcome));
  const state: State = outcome.value;
  return Object.fromEntries(new Map(variablesOf(state.variables)).get(rootScope) ?? []);
}

const alice: Json = { userId: "alice", groupIds: ["clerks"] };
const string = (value: string): Json => ({ kind: "string", value });
const integer = (value: number): Json => ({ kind: "integer", value });
const startWith = (over: Json = {}, issuer: Json | null = alice): Json =>
  ({ kind: "start", commandId: "start", instanceId: "I", variables: [], ...over, ...(issuer === null ? {} : { issuer }) });
const user = (userId: string): unknown => ({ tag: "string", value: userId });

test("a none start installs the issuing user, null without one, and a start variable of that name wins", () => {
  assert.deepEqual(rootVariables(run(program(), startWith())), { starter: user("alice") });
  assert.deepEqual(rootVariables(run(program(), startWith({}, null))), { starter: { tag: "null", type: { tag: "untyped" } } });
  assert.deepEqual(rootVariables(run(program(), startWith({ variables: [{ name: "starter", value: string("bob") }] }))),
    { starter: user("bob") });
});

test("a Message, Signal or Conditional start installs the variable another start of the process names", () => {
  const message = { startEvent: "SM", trigger: { kind: "message", channel: { kind: "directMessage", messageId: "M_Order" } } };
  assert.deepEqual(rootVariables(run(program(), startWith(message, { userId: "carol" }))), { starter: user("carol") });
  const signalled = { trigger: { kind: "signal", signalRef: { id: "Sig" }, variables: [] } };
  assert.deepEqual(rootVariables(run(program(), startWith(signalled, { userId: "dave" }))), { starter: user("dave") });
  const evaluated = { trigger: { kind: "condition" }, variables: [{ name: "amount", value: integer(2500) }] };
  assert.deepEqual(rootVariables(run(program(), startWith(evaluated, { userId: "erin" }))),
    { amount: { tag: "int", value: 2500, carrier: "unknown" }, starter: user("erin") });
});

test("under the refused reading the ungated start installs no initiator variable", () => {
  assert.deepEqual(rootVariables(run(program({ initiator: "refused" }), startWith())), {});
});

const definition = (definitionRef: string, source: Json): Json => ({
  definitionRef,
  bpmn: { id: definitionRef, relativePath: `scenarios/${definitionRef}.bpmn`, sha256: (source.identity as Json).sourceSha256, sourceOverlay: null },
});

/** `Batch`: a Timer start `S` due at one second naming `starter`, then a User Task. */
const timed = (): Json => {
  const shaped = wired(withOptions(
    replace(replace(base(), "S", carrying(start("S", duration("PT1S")), { initiator: "starter" })), "T", activity("T", userWork())), installs));
  return { ...shaped, identity: { ...(shaped.identity as Json), processId: "Batch", sourceSha256: "Batch-sha" } };
};

test("the population's publication, broadcast and evaluation pass their issuer to the starts they cause, a Timer start none", () => {
  const programs = [model("Orders"), timed()];
  const scenario = {
    kind: "populationScenario", id: "start-initiator", profile: "bpmn-2.0.2", definitions: programs.map((source, index) => definition(`d${String(index + 1)}`, source)),
    steps: [
      { kind: "publish", commandId: "p1", address: { channel: { kind: "directMessage", messageId: "M_Order" } }, criteria: [], variables: [], mode: "startOnly",
        issuer: { userId: "carol" } },
      { kind: "broadcast", commandId: "b1", address: { signalRef: { id: "Sig" } }, variables: [], at: 100, issuer: { userId: "dave" } },
      { kind: "evaluateConditions", commandId: "c1", variables: [{ name: "amount", value: integer(2500) }], at: 200, issuer: { userId: "erin" } },
      { kind: "timerStart", commandId: "t1", deploymentId: 2, startEvent: "S", dueMs: 1_000, at: 1_000 },
    ],
  };
  const result = runPopulation(programs, scenario, scenario.steps.map((entry) => JSON.stringify(entry))) as Json;
  // `processStates` lists the instances by identifier.
  const starters = (result.processStates as Json[]).map((state) =>
    [state.instanceId, (state.variables as Json[]).find((entry) => entry.name === "starter")?.value]);
  assert.deepEqual(starters, [
    ["start:2:b1:1:1:2:SS", string("dave")],
    ["start:2:c1:1:1:2:SC", string("erin")],
    ["start:2:p1:1:1:2:SM", string("carol")],
    ["timer:1:2:1:S:1000", { kind: "null" }],
  ]);
});
