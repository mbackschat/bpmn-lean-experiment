/**
 * `Population.publish` (PC-MESSAGE-02, PC-MESSAGE-08 population side): a publication tries the open Message
 * subscriptions first unless it is start-only, then the root Message starts unless it is executions-only, each by
 * exact cardinality; a definition selector restricts both to one deployment, and without one a start reaches only the
 * current deployment of each key (CIB-INT-0031). A started instance takes the derived identity
 * `start:<len>:<commandId>:<len>:<deploymentId>:<len>:<startEvent>`; the command ledger replays a command of equal
 * content and rejects one of different content. The digests here stand for the harness's canonical wire digest.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { fixture, runPopulation } from "./lean-paired.ts";

import {
  activity, append, base, boundary, callWork, catchEvent, criterion, definitionRef, duration, end, eventBased, eventSubProcess, flow, gateway, itemDecl,
  literalValue, loop, mapping, message, receiveWork, replace, scope, start, text, userWork, variable, wired, withEventSubProcessStart, withFlows, withOptions,
} from "./admission-refusal-support.ts";

type Json = Record<string, unknown>;

const rooted = (program: Json, key: string): Json =>
  ({ ...program, identity: { ...(program.identity as Json), processId: key, sourceSha256: `${key}-sha` } });

const orderMessage = (correlation: Json[] = []): Json => message({ messageRef: "M_Order", name: text("Order"), correlation });

/** `key`'s process: a root Message start on `M_Order` named `Order`, then a User Task. */
const starting = (key: string, options: Json = {}): Json =>
  rooted(wired(withOptions(replace(replace(base(), "S", start("S", orderMessage())), "T", activity("T", userWork())), options)), key);

/** A none start to a catch of `M_Order` through Operation `O` correlated on `OrderKey = orderId`, and a root Message
 * start on the same channel. */
const operationMessage = (correlation: Json[] = []): Json =>
  message({ messageRef: "M_Order", name: text("Order"), interfaceRef: "I", operationRef: "O", correlation });
const waitingBy = (name: string): Json => rooted(wired({
  ...base(),
  variables: ["orderId", "first"],
  elements: [start("S"), start("SM", operationMessage()), catchEvent("C", operationMessage([criterion("OrderKey", variable(name))])), end("E")],
  flows: [flow("f1", "S", "C"), flow("f2", "C", "E"), flow("f3", "SM", "E")],
}), "Waiting");
const waiting = waitingBy("orderId");

const order = { kind: "directMessage", messageId: "M_Order" };
const ordered = { kind: "operationMessage", messageId: "M_Order", interfaceId: "I", interfaceOperationId: "O" };
const definition = (definitionRef: string, program: Json): Json => ({
  definitionRef,
  bpmn: {
    id: definitionRef, relativePath: `scenarios/${definitionRef}.bpmn`, sha256: (program.identity as Json).sourceSha256, sourceOverlay: null,
  },
});

/** Run `steps` over `definitions` (one per program, each deployed once at 0 unless a step deploys it), deploying
 * `sources` in deploy order; each step's digest is its JSON text. */
function populate(definitions: readonly Json[], sources: readonly Json[], steps: readonly Json[]): Json {
  const scenario = { kind: "populationScenario", id: "population-messages", profile: "bpmn-2.0.2", definitions, steps };
  return runPopulation(sources, scenario, steps.map((step) => JSON.stringify(step))) as Json;
}

const publish = (commandId: string, address: Json, mode: string, over: Json = {}): Json =>
  ({ kind: "publish", commandId, address, criteria: [], variables: [], mode, ...over });
const keyed = (value: string): Json[] => [{ target: { kind: "processVariable", name: "OrderKey" }, expected: { kind: "string", value } }];
const resolutions = (result: Json): unknown[] => (result.steps as Json[]).map((step) => step.resolution);
const started = (instanceId: string, deploymentId: number, version: number): Json =>
  ({ kind: "fanOut", entries: [{ kind: "started", instanceId, deploymentId, version, startEvent: "S" }] });

test("a start-only publication starts its key's current deployment, an exact deployment, or each key's current one", () => {
  const program = starting("Order");
  const result = populate([definition("d1", program)], [program, program], [
    { kind: "deploy", definitionRef: "d1", at: 0 },
    { kind: "deploy", definitionRef: "d1", at: 10 },
    publish("p1", { definition: { processKey: "Order" }, channel: order }, "startOnly"),
    publish("p2", { definition: { deploymentId: 1 }, channel: order }, "startOnly"),
    publish("p3", { channel: order }, "startOnly"),
    publish("p4", { definition: { deploymentId: 9 }, channel: order }, "startOnly"),
    publish("p5", { definition: { processKey: "Missing" }, channel: order }, "startOnly"),
  ]);
  assert.deepEqual(resolutions(result), [
    started("start:2:p1:1:2:1:S", 2, 2),
    started("start:2:p2:1:1:1:S", 1, 1),
    started("start:2:p3:1:2:1:S", 2, 2),
    { kind: "rejected", code: "definition-not-deployed" },
    { kind: "rejected", code: "definition-not-deployed" },
  ]);
  assert.equal((result.processStates as Json[]).length, 3);
});

test("a start the start step refuses is the fan-out's failed entry and starts nothing", () => {
  const program = starting("Order");
  const result = populate([definition("d1", program)], [program], [
    publish("p1", { channel: order }, "startOnly", { payload: { kind: "string", value: "unexpected" } }),
  ]);
  assert.deepEqual(resolutions(result), [{
    kind: "fanOut",
    entries: [{ kind: "failed", target: { kind: "start", deploymentId: 1, startEvent: "S" }, outcome: "rejected", code: "message-payload-not-accepted" }],
  }]);
  assert.deepEqual(result.processStates, []);
});

test("a Message name addresses a start only under Message name addressing", () => {
  const addressed = starting("Order", { messageNames: "addresses", branchSchedule: "declarationDepthFirst", evaluator: "juel" });
  const described = starting("Order");
  const byName = [publish("p1", { name: "Order" }, "any")];
  assert.deepEqual(resolutions(populate([definition("d1", addressed)], [addressed], byName)), [started("start:2:p1:1:1:1:S", 1, 1)]);
  assert.deepEqual(resolutions(populate([definition("d1", described)], [described], byName)), [{ kind: "noMatch" }]);
});

test("two reachable starts, in one deployment or in two keys' current deployments, are ambiguous and start nothing", () => {
  const twoStarts = rooted(wired({
    ...base(),
    elements: [start("S", orderMessage()), start("S2", orderMessage()), activity("T", userWork()), end("E")],
    flows: [flow("f1", "S", "T"), flow("f3", "S2", "T"), flow("f2", "T", "E")],
  }), "Twice");
  const first = starting("A");
  const second = starting("B");
  const within = populate([definition("d1", twoStarts)], [twoStarts], [publish("p1", { channel: order }, "startOnly")]);
  assert.deepEqual(resolutions(within), [{ kind: "ambiguous" }]);
  const across = populate([definition("d1", first), definition("d2", second)], [first, second], [
    publish("p1", { channel: order }, "startOnly"),
    publish("p2", { definition: { processKey: "B" }, channel: order }, "startOnly"),
  ]);
  assert.deepEqual(resolutions(across), [{ kind: "ambiguous" }, started("start:2:p2:1:2:1:S", 2, 1)]);
  assert.equal((across.processStates as Json[]).length, 1);
});

test("a publication delivers to its sole open subscription before any start, and falls back to a start unless executions-only", () => {
  const begin = (instanceId: string, businessKey: string): Json => ({
    kind: "instance", definitionRef: "d1", instanceId,
    stimulus: { kind: "start", commandId: `start-${instanceId}`, instanceId, businessKey, variables: [{ name: "orderId", value: { kind: "string", value: "o-7" } }] },
  });
  const result = populate([definition("d1", waiting)], [waiting], [
    begin("W1", "bk-1"),
    publish("q1", { channel: ordered }, "executionsOnly", { criteria: keyed("o-9") }),
    publish("q2", { channel: ordered }, "any", { criteria: keyed("o-8") }),
    publish("q3", { channel: ordered }, "executionsOnly", { criteria: keyed("o-7"), businessKey: "bk-2" }),
    publish("q4", { channel: ordered }, "any", { criteria: keyed("o-7"), businessKey: "bk-1" }),
  ]);
  assert.deepEqual(resolutions(result), [
    { kind: "noMatch" },
    { kind: "fanOut", entries: [{ kind: "started", instanceId: "start:2:q2:1:1:2:SM", deploymentId: 1, version: 1, startEvent: "SM" }] },
    { kind: "noMatch" },
    { kind: "committed", target: { processInstanceId: "W1", elementId: "C", activation: 1 } },
  ]);
});

/**
 * What `publication` answers over instances started with each of `keys` as `orderId`, `null` for none. No step leaves a
 * wait open without a usable key, so the instances wait by `first` and the publication reads them as waiting by `orderId`:
 * the population's backstop, asked of states no step of the read program made.
 */
const publishedOver = (keys: readonly (Json | null)[], publication: Json): unknown => fixture("publish", [waitingBy("first"), waiting], {
  instances: keys.map((orderId, index) => [{
    kind: "start", commandId: "start", instanceId: `W${String(index + 1)}`, businessKey: `bk-${String(index + 1)}`,
    variables: [{ name: "first", value: { kind: "string", value: "f" } }, ...(orderId === null ? [] : [{ name: "orderId", value: orderId }])],
  }]),
  publication,
});
const orderSeven: Json = { kind: "string", value: "o-7" };

test("a reached candidate whose modeled key is outside the key domain refuses the publication, beside a matching one too", () => {
  for (const [orderId, code] of [
    [null, "correlation-key-unbound"], [{ kind: "string", value: "" }, "correlation-key-empty"], [{ kind: "integer", value: 7 }, "correlation-key-type"],
  ] as const) {
    const refusal = { kind: "unsupported", code };
    const answer = (publication: Json): unknown => publishedOver([orderId, orderSeven], publication);
    assert.deepEqual(answer(publish("q1", { channel: ordered }, "executionsOnly", { criteria: keyed("o-7") })), refusal, "one instance holds the number, one has none");
    assert.deepEqual(answer(publish("q2", { channel: ordered }, "any", { criteria: keyed("o-9") })), refusal, "a number no instance holds, with a start that could take it");
    // A candidate the business key excludes is not reached, so its key is never evaluated.
    assert.deepEqual(answer(publish("q3", { channel: ordered }, "executionsOnly", { criteria: keyed("o-7"), businessKey: "bk-2" })),
      { kind: "committed", target: { processInstanceId: "W2", elementId: "C", activation: 1 } }, code);
  }
});

test("a reached wait's key outside the key domain refuses the publication whatever number of criteria it carries", () => {
  const other = { target: { kind: "processVariable", name: "Other" }, expected: { kind: "string", value: "x" } };
  const refusal = { kind: "unsupported", code: "correlation-key-unbound" };
  assert.deepEqual(publishedOver([null], publish("p0", { channel: ordered }, "executionsOnly")), refusal);
  assert.deepEqual(publishedOver([null], publish("p1", { channel: ordered }, "executionsOnly", { criteria: keyed("o-7") })), refusal);
  assert.deepEqual(publishedOver([null], publish("p2", { channel: ordered }, "executionsOnly", { criteria: [...keyed("o-7"), other] })), refusal);
  // It would otherwise fall through to the root Message start `SM` on the same channel.
  assert.deepEqual(publishedOver([null], publish("p3", { channel: ordered }, "any")), refusal);
});

test("two waits holding the same number leave a publication ambiguous, and one whose number changed answers to the new one alone", () => {
  const begin = (instanceId: string, orderId: string): Json => ({
    kind: "instance", definitionRef: "d1", instanceId,
    stimulus: { kind: "start", commandId: `start-${instanceId}`, instanceId, variables: [{ name: "orderId", value: { kind: "string", value: orderId } }] },
  });
  const rekey = (instanceId: string, orderId: Json): Json => ({
    kind: "instance", definitionRef: "d1", instanceId,
    stimulus: { kind: "command", commandId: `rekey-${instanceId}`, processInstanceId: instanceId, action: { kind: "setVariables", values: [{ name: "orderId", value: orderId }] } },
  });
  const answers = resolutions(populate([definition("d1", waiting)], [waiting], [
    begin("W1", "o-7"), begin("W2", "o-7"),
    publish("q1", { channel: ordered }, "any", { criteria: keyed("o-7") }),
    rekey("W2", { kind: "string", value: "o-8" }),
    publish("q2", { channel: ordered }, "executionsOnly", { criteria: keyed("o-8") }),
    publish("q3", { channel: ordered }, "executionsOnly", { criteria: keyed("o-7") }),
  ]));
  assert.deepEqual(answers, [
    { kind: "ambiguous" },
    { kind: "committed", target: { processInstanceId: "W2", elementId: "C", activation: 1 } },
    { kind: "committed", target: { processInstanceId: "W1", elementId: "C", activation: 1 } },
  ]);
});

test("a replayed command answers its recorded resolution and one of different content is rejected, changing nothing", () => {
  const program = starting("Order");
  const sent = publish("p1", { channel: order }, "startOnly");
  const result = populate([definition("d1", program)], [program], [
    sent, sent, publish("p1", { channel: order }, "any"),
  ]);
  assert.deepEqual((result.steps as Json[]).map((step) => [step.ordinal, step.resolution]), [
    [1, started("start:2:p1:1:1:1:S", 1, 1)],
    [2, started("start:2:p1:1:1:1:S", 1, 1)],
    [3, { kind: "rejected", code: "command-content-mismatch" }],
  ]);
  assert.equal((result.processStates as Json[]).length, 1);
});

test("criteria naming one target twice are rejected, for every target kind, and distinct targets are not", () => {
  const program = starting("Order", { messageCorrelation: "apiCriteria" });
  const criterion = (target: Json, value: string): Json => ({ target, expected: { kind: "string", value } });
  const targets: Json[] = [
    { kind: "processVariable", name: "a" }, { kind: "localVariable", name: "a" }, { kind: "businessKey" }, { kind: "processInstance" },
  ];
  const twice = targets.map((target, index) =>
    publish(`twice-${String(index)}`, { channel: order }, "executionsOnly", { criteria: [criterion(target, "x"), criterion(target, "y")] }));
  const distinct = [
    [{ kind: "processVariable", name: "a" }, { kind: "processVariable", name: "b" }],
    [{ kind: "processVariable", name: "a" }, { kind: "localVariable", name: "a" }],
    [{ kind: "localVariable", name: "a" }, { kind: "localVariable", name: "b" }],
    [{ kind: "businessKey" }, { kind: "processInstance" }],
  ].map((pair, index) => publish(`distinct-${String(index)}`, { channel: order }, "executionsOnly",
    { criteria: pair.map((target) => criterion(target, "x")) }));
  const result = populate([definition("d1", program)], [program], [...twice, ...distinct]);
  const duplicate = { kind: "rejected", code: "criteria-duplicate" };
  assert.deepEqual(resolutions(result), [...twice.map(() => duplicate), ...distinct.map(() => ({ kind: "noMatch" }))]);
});

test("an instance step reaches an instance a publication started, by its derived identity", () => {
  const program = starting("Order");
  const instanceId = "start:2:p1:1:1:1:S";
  const result = populate([definition("d1", program)], [program], [
    publish("p1", { channel: order }, "startOnly"),
    {
      kind: "instance", definitionRef: "d1", instanceId,
      stimulus: {
        kind: "command", commandId: "complete", occurrence: { processInstanceId: instanceId, elementId: "T", activation: 1 },
        action: { kind: "completeUserTask", values: [] },
      },
    },
  ]);
  assert.equal(result.inputFailures, undefined);
  assert.equal(((result.processStates as Json[])[0] as Json).status, "completed");
});

test("a delivery takes the publication's logical time, so a Timer its step arms counts from the command", () => {
  const timed = rooted(wired({
    ...base(),
    variables: ["orderId"],
    elements: [
      start("S"), catchEvent("C", operationMessage([criterion("OrderKey", variable("orderId"))])), catchEvent("W", duration("PT1M")), end("E"),
    ],
    flows: [flow("f1", "S", "C"), flow("f3", "C", "W"), flow("f2", "W", "E")],
  }), "Timed");
  const result = populate([definition("d1", timed)], [timed], [
    {
      kind: "instance", definitionRef: "d1", instanceId: "W1", at: 0,
      stimulus: { kind: "start", commandId: "start-W1", instanceId: "W1", variables: [{ name: "orderId", value: { kind: "string", value: "o-7" } }] },
    },
    publish("q1", { channel: ordered }, "executionsOnly", { criteria: keyed("o-7"), at: 1000 }),
  ]);
  assert.deepEqual(resolutions(result), [{ kind: "committed", target: { processInstanceId: "W1", elementId: "C", activation: 1 } }]);
  const state = (result.processStates as Json[])[0] as Json;
  assert.equal(state.logicalTimeMs, 1000);
  assert.deepEqual((state.openWaits as Json[]).map((wait) => wait.detail), [{ kind: "timer", deadlineMs: 61000, recurrence: null }]);
});

test("criteria the reading refuses refuse the publication before any receiver or start is sought", () => {
  const listed = [{ target: { kind: "processVariable", name: "orderId" }, expected: { kind: "list", value: [{ kind: "string", value: "o-7" }] } }];
  const program = starting("Order", { messageCorrelation: "apiCriteria" });
  const notPrimitive = { kind: "unsupported", code: "correlation-criterion-not-primitive" };
  const api = populate([definition("d1", program)], [program], [
    publish("p1", { channel: order }, "any", { criteria: listed }),
    publish("p2", { channel: order }, "startOnly", { criteria: listed }),
    publish("p3", { channel: order }, "executionsOnly", { criteria: listed }),
  ]);
  assert.deepEqual(resolutions(api), [notPrimitive, { kind: "rejected", code: "criteria-start-only" }, notPrimitive]);
  assert.deepEqual(api.processStates, []);
  const modeled = populate([definition("d1", waiting)], [waiting], [
    {
      kind: "instance", definitionRef: "d1", instanceId: "W1",
      stimulus: { kind: "start", commandId: "start-W1", instanceId: "W1", variables: [{ name: "orderId", value: { kind: "string", value: "o-7" } }] },
    },
    publish("q1", { channel: ordered }, "any", { criteria: [{ target: { kind: "businessKey" }, expected: { kind: "string", value: "o-7" } }] }),
  ]);
  assert.deepEqual(resolutions(modeled), [{ kind: "unsupported", code: "profile-message-correlation-api-criteria" }]);
  assert.equal((modeled.processStates as Json[]).length, 1);
});

test("a start-only publication is rejected for a variable criterion and refused for any other criterion, starting nothing", () => {
  const program = starting("Order", { messageCorrelation: "apiCriteria" });
  const text = (value: string): Json => ({ kind: "string", value });
  const targets: Json[] = [
    { kind: "processVariable", name: "orderId" }, { kind: "localVariable", name: "orderId" }, { kind: "businessKey" }, { kind: "processInstance" },
  ];
  const result = populate([definition("d1", program)], [program], [
    ...targets.map((target, index) =>
      publish(`criterion-${String(index)}`, { channel: order }, "startOnly", { criteria: [{ target, expected: text("o-7") }] })),
    publish("bare", { channel: order }, "startOnly"),
  ]);
  const rejected = { kind: "rejected", code: "criteria-start-only" };
  const refused = { kind: "unsupported", code: "start-criterion-not-variable" };
  assert.deepEqual(resolutions(result), [rejected, rejected, refused, refused, started("start:4:bare:1:1:1:S", 1, 1)]);
  assert.equal((result.processStates as Json[]).length, 1);
});

test("a publication that falls through to a start is refused for a business-key or instance criterion and starts for a variable one", () => {
  const program = starting("Order", { messageCorrelation: "apiCriteria" });
  const text = (value: string): Json => ({ kind: "string", value });
  const result = populate([definition("d1", program)], [program], [
    publish("by-key", { channel: order }, "any", { criteria: [{ target: { kind: "businessKey" }, expected: text("ORD-7") }] }),
    publish("by-instance", { channel: order }, "any", { criteria: [{ target: { kind: "processInstance" }, expected: text("I-1") }] }),
    publish("by-variable", { channel: order }, "any", { criteria: [{ target: { kind: "processVariable", name: "orderId" }, expected: text("o-7") }] }),
  ]);
  const refused = { kind: "unsupported", code: "start-criterion-not-variable" };
  assert.deepEqual(resolutions(result), [refused, refused, started("start:11:by-variable:1:1:1:S", 1, 1)]);
  const states = result.processStates as Json[];
  assert.equal(states.length, 1);
  assert.deepEqual((states[0] as Json).variables, []);
});

/** What the `cibseven` profiles select of the options a publication to a wait reads. */
const cibOptions = {
  messageCorrelation: "apiCriteria", messageNames: "addresses", evaluator: "juel", deliveryVariables: "installs", localValues: "activityLocals",
};
const awaited = receiveWork({ messageRef: "M_Order", name: text("Order") });
/** `key`'s process: a none start to `wait`, the element `T`, then a User Task `After`; and, with `startsToo`, a root Message start on `Order`. */
const waitingAt = (key: string, wait: Json, options: Json = cibOptions, startsToo = false): Json => rooted(wired(withOptions({
  ...base(),
  variables: ["note", "items"],
  elements: [start("S"), wait, activity("After", userWork()), end("E"), ...(startsToo ? [start("SM", orderMessage())] : [])],
  flows: [flow("f1", "S", "T"), flow("f2", "T", "After"), flow("f3", "After", "E"), ...(startsToo ? [flow("f4", "SM", "After")] : [])],
}, options)), key);
const string = (value: string): Json => ({ kind: "string", value });
const matching = (kind: string, value: string, name?: string): Json[] =>
  [{ target: { kind, ...(name === undefined ? {} : { name }) }, expected: string(value) }];
const begun = (instanceId: string, definitionRef = "d1", variables: Json[] = [], over: Json = {}): Json => ({
  kind: "instance", definitionRef, instanceId, stimulus: { kind: "start", commandId: `start-${instanceId}`, instanceId, variables, ...over },
});
const reached = (processInstanceId: string, elementId = "T", activation = 1): Json =>
  ({ kind: "committed", target: { processInstanceId, elementId, activation } });
const noMatch = { kind: "noMatch" };
const receiving = waitingAt("Receiving", activity("T", awaited));

test("a publication by name or by channel reaches a waiting Receive Task once, before a start, and installs its variables", () => {
  const program = waitingAt("Receiving", activity("T", awaited), cibOptions, true);
  for (const address of [{ name: "Order" }, { channel: order }]) {
    const result = populate([definition("d1", program)], [program], [
      begun("W1"),
      publish("other", { name: "Other" }, "any"),
      publish("p1", address, "any", { variables: [{ name: "note", value: string("paid") }] }),
      publish("p2", address, "executionsOnly"),
    ]);
    assert.deepEqual(resolutions(result), [noMatch, reached("W1"), noMatch], JSON.stringify(address));
    const [state, ...others] = result.processStates as Json[];
    assert.deepEqual(others, [], "the Message start of the same name starts nothing");
    assert.deepEqual((state?.openWaits as Json[]).map((wait) => (wait.id as Json).elementId), ["After"]);
    assert.deepEqual((state?.variables as Json[]).filter((entry) => entry.name === "note").map((entry) => entry.value), [string("paid")]);
  }
});

test("a publication reaches every kind of Message wait by its name and by its channel", () => {
  const program = (elements: Json[], flows: Json[]): Json => ({ ...base(), elements, flows });
  const passed = [start("S"), activity("T", userWork()), end("E")];
  const through = [flow("f1", "S", "T"), flow("f2", "T", "E")];
  const waits: Record<string, Json> = {
    R: program([start("S"), activity("R", awaited), end("E")], [flow("f1", "S", "R"), flow("f2", "R", "E")]),
    C: program([start("S"), catchEvent("C", orderMessage()), end("E")], [flow("f1", "S", "C"), flow("f2", "C", "E")]),
    A: program([start("S"), gateway("G", eventBased()), catchEvent("A", orderMessage()), catchEvent("D", duration("PT1H")), end("E"), end("F")],
      [flow("f1", "S", "G"), flow("g1", "G", "A"), flow("g2", "G", "D"), flow("h1", "A", "E"), flow("h2", "D", "F")]),
    B: program([start("S"), activity("T", userWork(), { boundaries: [boundary("B", orderMessage(), { outgoing: ["b1"] })] }), end("E"), end("F")],
      [...through, flow("b1", "B", "F")]),
    XS: withEventSubProcessStart(program([...passed, scope("X", eventSubProcess(orderMessage(), true))], through), "X"),
  };
  for (const [element, model] of Object.entries(waits)) {
    const deployed = rooted(wired(withOptions(model, { ...cibOptions, interruptedScopeEnd: "completed" })), `Waits${element}`);
    for (const address of [{ name: "Order" }, { channel: order }]) {
      const result = populate([definition("d1", deployed)], [deployed], [begun("W1"), publish("p1", address, "executionsOnly")]);
      assert.equal((resolutions(result)[0] as Json).kind, "committed", `${element} ${JSON.stringify(address)} ${JSON.stringify(result)}`);
      assert.equal(((resolutions(result)[0] as Json).target as Json).processInstanceId, "W1");
    }
  }
});

test("a waiting Receive Task is selected by API criteria: a variable of its instance, its business key or its instance", () => {
  const criteria: [Json[], Json[]][] = [
    [matching("processVariable", "b", "note"), matching("processVariable", "z", "note")],
    [matching("businessKey", "key-2"), matching("businessKey", "key-9")],
    [matching("processInstance", "W2"), matching("processInstance", "W9")],
  ];
  for (const [held, other] of criteria) {
    const result = populate([definition("d1", receiving)], [receiving], [
      begun("W1", "d1", [{ name: "note", value: string("a") }], { businessKey: "key-1" }),
      begun("W2", "d1", [{ name: "note", value: string("b") }], { businessKey: "key-2" }),
      publish("p0", { name: "Order" }, "executionsOnly", { criteria: other }),
      publish("p1", { name: "Order" }, "executionsOnly", { criteria: held }),
    ]);
    assert.deepEqual(resolutions(result), [noMatch, reached("W2")], JSON.stringify(held));
  }
});

test("a publication by name is refused by no deployment whose names do not address; one by channel still is", () => {
  const standards = waitingAt("Standards", activity("T", awaited), {});
  const registered = [definition("d1", receiving), definition("d2", standards)];
  const resolution = (address: Json, criteria: Json[], over: Json = {}): unknown => resolutions(populate(registered, [receiving, standards], [
    begun("W1", "d1", [{ name: "note", value: string("a") }], { businessKey: "key-1" }),
    publish("p1", address, "executionsOnly", { criteria, ...over }),
  ]))[0];
  const refused = { kind: "unsupported", code: "profile-message-correlation-api-criteria" };
  const criteria: [Json[], unknown][] = [
    [matching("processInstance", "W1"), reached("W1")], [matching("processInstance", "W9"), noMatch],
    [matching("businessKey", "key-1"), reached("W1")], [matching("localVariable", "a", "note"), noMatch],
  ];
  for (const [held, answer] of criteria) {
    assert.deepEqual(resolution({ name: "Order" }, held), answer, JSON.stringify(held));
    assert.deepEqual(resolution({ name: "Order", definition: { processKey: "Receiving" } }, held), answer, JSON.stringify(held));
    assert.deepEqual(resolution({ channel: order }, held), refused, JSON.stringify(held));
  }
  // What the name reaches refuses on: CIB rolls such a correlation back.
  const listed = [{ target: { kind: "processVariable", name: "note" }, expected: { kind: "list", value: [string("a")] } }];
  assert.deepEqual(resolution({ name: "Order" }, listed), { kind: "unsupported", code: "correlation-criterion-not-primitive" });
  // No deployment here takes a Message by name, so none refuses it either.
  const alone = populate([definition("d2", standards)], [standards], [
    begun("W1", "d2"), publish("p1", { name: "Order" }, "any", { criteria: matching("processInstance", "W1") }),
  ]);
  assert.deepEqual(resolutions(alone), [noMatch]);
});

test("where names address and keys are modeled, what a name reaches refuses a criterion that is no modeled key", () => {
  const addressed = { messageNames: "addresses", branchSchedule: "declarationDepthFirst", evaluator: "juel" };
  const starts = starting("Order", addressed);
  const waits = rooted({ ...waiting, options: { ...(waiting.options as Json), ...addressed } }, "Waiting");
  const refused = { kind: "unsupported", code: "profile-message-correlation-api-criteria" };
  for (const criteria of [matching("processInstance", "W1"), matching("businessKey", "k"), matching("localVariable", "a", "note")]) {
    for (const mode of ["any", "startOnly"]) {
      const started = populate([definition("d1", starts)], [starts], [publish("p1", { name: "Order" }, mode, { criteria })]);
      assert.deepEqual(resolutions(started), [refused], `${mode} ${JSON.stringify(criteria)}`);
      assert.deepEqual(started.processStates, [], "no start passes over the criterion");
    }
    const reaching = populate([definition("d1", waits)], [waits], [
      begun("W1", "d1", [{ name: "orderId", value: string("o-7") }]), publish("p1", { name: "Order" }, "executionsOnly", { criteria }),
    ]);
    assert.deepEqual(resolutions(reaching), [refused], JSON.stringify(criteria));
  }
  const keyedStart = populate([definition("d1", starts)], [starts], [publish("p1", { name: "Order" }, "any", { criteria: keyed("o-7") })]);
  assert.deepEqual(resolutions(keyedStart), [started("start:2:p1:1:1:1:S", 1, 1)]);
});

test("waits of one Message name are ambiguous together, whichever of them are Receive Tasks", () => {
  const catching = waitingAt("Catching", catchEvent("T", orderMessage()));
  const result = populate([definition("d1", receiving), definition("d2", catching)], [receiving, catching], [
    begun("W1"),
    begun("W2", "d2"),
    publish("p1", { name: "Order" }, "any"),
    publish("p2", { name: "Order", definition: { processKey: "Receiving" } }, "any"),
    publish("p3", { name: "Order" }, "any"),
  ]);
  assert.deepEqual(resolutions(result), [{ kind: "ambiguous" }, reached("W1"), reached("W2")]);
});

test("a publication that reaches a Receive Task carries a payload exactly when the task has a Data Output", () => {
  const output = receiveWork({ messageRef: "M_Order", name: text("Order") }, false, { dataOutputs: [itemDecl("Out")], outputSets: 1 });
  const mapped = waitingAt("Mapped", activity("T", output, { outputs: [mapping("note", variable("Out"), "dataAssociation")] }));
  const failed = (code: string): Json =>
    ({ kind: "failed", target: { processInstanceId: "W1", elementId: "T", activation: 1 }, outcome: "rejected", code });
  const answers = (program: Json, payloads: (Json | null)[]): Json => populate([definition("d1", program)], [program], [
    begun("W1"),
    ...payloads.map((payload, index) => publish(`p${String(index)}`, { name: "Order" }, "executionsOnly", payload === null ? {} : { payload })),
  ]);
  const written = answers(mapped, [null, string("paid")]);
  assert.deepEqual(resolutions(written), [failed("message-payload-required"), reached("W1")]);
  const variables = ((written.processStates as Json[])[0] as Json).variables as Json[];
  assert.deepEqual(variables.filter((entry) => entry.name === "note").map((entry) => entry.value), [string("paid")]);
  assert.deepEqual(resolutions(answers(receiving, [string("paid"), null])), [failed("message-payload-not-accepted"), reached("W1")]);
});

test("a variable criterion reads every scope of the instance, a local one only the wait's own (CIB-EXT-0025)", () => {
  // Every wait stands in the Sub-Process `P`, whose input `area` hides nothing; `own` is an input of the boundary's host.
  const own = { inputs: [mapping("own", literalValue(string("o")))] };
  const inside = (elements: Json[], flows: Json[], ...ids: string[]): Json => withEventSubProcessStart({
    ...base(), variables: ["note"],
    elements: [start("S"), scope("P", "embedded", {}, { inputs: [mapping("area", literalValue(string("n")))] }), end("E"), start("PS", null, [], "P"), ...elements],
    flows: [flow("f1", "S", "P"), flow("f2", "P", "E"), ...flows],
  }, ...ids);
  const worked = [activity("T", userWork(), {}, "P"), end("PE", "none", "P")];
  const through = [flow("p1", "PS", "T"), flow("p2", "T", "PE")];
  const waits: ReadonlyArray<readonly [element: string, model: Json, locals: readonly string[]]> = [
    ["C", inside([catchEvent("C", orderMessage(), [], "P"), end("PE", "none", "P")], [flow("p1", "PS", "C"), flow("p2", "C", "PE")]), []],
    ["A", inside([gateway("G", eventBased(), {}, "P"), catchEvent("A", orderMessage(), [], "P"), catchEvent("D", duration("PT1H"), [], "P"), end("PE", "none", "P"), end("PF", "none", "P")],
      [flow("p1", "PS", "G"), flow("g1", "G", "A"), flow("g2", "G", "D"), flow("h1", "A", "PE"), flow("h2", "D", "PF")]), []],
    ["B", inside([activity("T", userWork(), { ...own, boundaries: [boundary("B", orderMessage(), { outgoing: ["b1"] })] }, "P"), end("PE", "none", "P"), end("PF", "none", "P")],
      [...through, flow("b1", "B", "PF")]), ["own"]],
    ["R", inside([activity("R", awaited, {}, "P"), end("PE", "none", "P")], [flow("p1", "PS", "R"), flow("p2", "R", "PE")]), []],
    ["XS", inside([...worked, scope("X", eventSubProcess(orderMessage(), true), {}, {}, "P")], through, "X"), ["area"]],
  ];
  const values: Record<string, string> = { note: "a", area: "n", own: "o" };
  for (const [element, model, locals] of waits) {
    const deployed = rooted(wired(withOptions(model, { ...cibOptions, interruptedScopeEnd: "completed" })), `Scoped${element}`);
    const answer = (kind: string, name: string): unknown => resolutions(populate([definition("d1", deployed)], [deployed], [
      begun("W1", "d1", [{ name: "note", value: string("a") }]),
      publish("p1", { name: "Order" }, "executionsOnly", { criteria: matching(kind, values[name]!, name) }),
    ])).map((resolution) => (resolution as Json).kind);
    const holds = element === "B" ? ["note", "area", "own"] : ["note", "area"];
    for (const name of holds) {
      assert.deepEqual(answer("processVariable", name), ["committed"], `${element} reads ${name}`);
      assert.deepEqual(answer("localVariable", name), [locals.includes(name) ? "committed" : "noMatch"], `${element} reads its own ${name}`);
    }
  }
});

test("a looping Receive Task's instances see each other's element by a Process variable, and none its own by a local one (CIB-LIM-0039)", () => {
  const each = activity("T", awaited, { multiInstance: loop({ inputDataItem: null, outputDataItem: null, elementVariable: "item" }) });
  const items = { name: "items", value: { kind: "stringList", value: ["apple", "pear"] } };
  const bound = { ...cibOptions, multiInstanceBinding: "loopReferences", multiInstanceCounters: "cibLocals", multiInstanceInputFailure: "rollback", multiInstanceCount: "javaInt" };
  const answers = (options: Json): unknown[] => {
    const looping = waitingAt("Looping", each, options);
    return resolutions(populate([definition("d1", looping)], [looping], [
      begun("W1", "d1", [items]),
      publish("p1", { name: "Order" }, "executionsOnly"),
      publish("p2", { name: "Order" }, "executionsOnly", { criteria: matching("localVariable", "pear", "item") }),
      publish("p3", { name: "Order" }, "executionsOnly", { criteria: matching("processVariable", "pear", "item") }),
      publish("p4", { name: "Order" }, "executionsOnly", { criteria: matching("processVariable", "plum", "item") }),
    ]));
  };
  const each4 = [{ kind: "ambiguous" }, noMatch, { kind: "ambiguous" }, noMatch];
  assert.deepEqual(answers(bound), each4);
  const single = populate([definition("d1", receiving)], [receiving], [
    begun("W1", "d1", [{ name: "note", value: string("a") }]),
    publish("p1", { name: "Order" }, "executionsOnly", { criteria: matching("localVariable", "a", "note") }),
  ]);
  assert.deepEqual(resolutions(single), [noMatch], "the root's variable is no local one of the task");
  // A task without a frame of its own holds no variable, so a local criterion falls back to no scope around it.
  const { localValues: _, ...unframed } = bound;
  assert.deepEqual(answers(unframed), each4);
});

test("a publication reaches a Receive Task in a called process under the called instance's own identity", () => {
  const called = withFlows(
    append(replace(base(), "T", activity("T", callWork())), start("CS"), activity("CT", awaited, { incoming: [], outgoing: [] }), end("CE")),
    flow("CS_out", "CS", "CT"), flow("CE_in", "CT", "CE"));
  const caller = rooted(wired(withOptions({
    ...called,
    processes: [{ definition: definitionRef("Called"), children: ["CS", "CT", "CE"], variables: [], executable: true, declarations: [], priorities: { job: null, task: null }, listeners: [] }],
  }, cibOptions)), "Caller");
  const inner = "call:2:W1:1:T:1";
  const result = populate([definition("d1", caller)], [caller], [
    begun("W1"),
    publish("p1", { name: "Order" }, "executionsOnly", { criteria: matching("processInstance", "W1") }),
    publish("p2", { name: "Order" }, "executionsOnly", { criteria: matching("processInstance", inner) }),
  ]);
  assert.deepEqual(resolutions(result), [noMatch, reached(inner, "CT")]);
});

test("a Process variable criterion never crosses a Call: the caller's wait reads the caller, the called one its own", () => {
  const called = withFlows(
    append(replace(base(), "T", activity("T", callWork({ inputs: [mapping("inner", literalValue(string("i")))] }), { boundaries: [boundary("B", orderMessage(), { outgoing: ["b1"] })] })),
      end("F"), start("CS"), activity("CT", awaited, { incoming: [], outgoing: [] }), end("CE")),
    flow("b1", "B", "F"), flow("CS_out", "CS", "CT"), flow("CE_in", "CT", "CE"));
  const caller = rooted(wired(withOptions({
    ...called, variables: ["note"],
    processes: [{ definition: definitionRef("Called"), children: ["CS", "CT", "CE"], variables: ["inner"], executable: true, declarations: [], priorities: { job: null, task: null }, listeners: [] }],
  }, cibOptions)), "Caller");
  const answer = (value: string, name: string): unknown[] => resolutions(populate([definition("d1", caller)], [caller], [
    begun("W1", "d1", [{ name: "note", value: string("a") }]),
    publish("p1", { name: "Order" }, "executionsOnly", { criteria: matching("processVariable", value, name) }),
  ]));
  assert.deepEqual(answer("a", "note"), [reached("W1", "B")]);
  assert.deepEqual(answer("i", "inner"), [reached("call:2:W1:1:T:1", "CT")]);
});

test("a publication reaches a Receive Task that compensates, under its instance's criteria and once", () => {
  // `T`'s handler `H`, which no flow reaches, begins when the throwing End Event compensates it.
  const compensated = append(
    replace(replace(base(), "T", activity("T", userWork(), { compensationHandlers: ["H"] })), "E",
      end("E", { compensation: { payload: { activity: null, waitForCompletion: true } } })),
    activity("H", awaited, { incoming: [], outgoing: [], forCompensation: true }));
  const program = rooted(wired(withOptions({ ...compensated, variables: ["note"] }, cibOptions)), "Compensated");
  const criteria = [...matching("processVariable", "a", "note"), ...matching("businessKey", "key-1"), ...matching("processInstance", "W1")];
  const result = populate([definition("d1", program)], [program], [
    begun("W1", "d1", [{ name: "note", value: string("a") }], { businessKey: "key-1" }),
    publish("early", { name: "Order" }, "executionsOnly"),
    {
      kind: "instance", definitionRef: "d1", instanceId: "W1",
      stimulus: {
        kind: "command", commandId: "complete", occurrence: { processInstanceId: "W1", elementId: "T", activation: 1 },
        action: { kind: "completeUserTask", values: [] },
      },
    },
    publish("p1", { name: "Order" }, "executionsOnly", { criteria: matching("processVariable", "z", "note") }),
    publish("p2", { name: "Order" }, "executionsOnly", { criteria: matching("localVariable", "a", "note") }),
    publish("p3", { name: "Order" }, "executionsOnly", { criteria }),
    publish("p4", { name: "Order" }, "executionsOnly", { criteria }),
  ]);
  assert.equal(result.inputFailures, undefined);
  assert.deepEqual(resolutions(result).filter((resolution) => resolution !== undefined), [noMatch, noMatch, noMatch, reached("W1", "H"), noMatch]);
  assert.equal(((result.processStates as Json[])[0] as Json).status, "completed");
});

test("no publication reaches a Receive Task under modeled keys, by name under Message descriptions, or on no Message", () => {
  const modeled = waitingAt("Modeled", activity("T", awaited), {});
  const described = waitingAt("Described", activity("T", awaited), { ...cibOptions, messageNames: "description" });
  const addressless = waitingAt("Addressless", activity("T", receiveWork()));
  const unanswered = (program: Json, address: Json): void => {
    const result = populate([definition("d1", program)], [program], [begun("W1"), publish("p1", address, "executionsOnly")]);
    assert.deepEqual(resolutions(result), [noMatch], JSON.stringify(address));
    const [state] = result.processStates as Json[];
    assert.deepEqual((state?.openWaits as Json[]).map((wait) => (wait.id as Json).elementId), ["T"], "the task waits on");
  };
  unanswered(modeled, { channel: order });
  unanswered(modeled, { name: "Order" });
  unanswered(described, { name: "Order" });
  // CIB declares no event subscription for a Receive Task without a Message (CIB-INT-0004).
  unanswered(addressless, { channel: { kind: "unspecifiedMessage" } });
});
