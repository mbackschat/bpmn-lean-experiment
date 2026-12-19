/**
 * Transient variables (R-41): a variable an input sets for its transaction alone, as CIB's typed value marked transient
 * (`TypedValue#isTransient`). No profile selects the mark, so every input and population command that carries one is
 * rejected. The state's side is complete, and its tests hand the writer the names the marks will, through the `transientWrites` fixture: a transient variable is
 * read by every condition and expression of its closure, reaches neither the committed state nor the journal's writes, and
 * keeps its transience (`AbstractVariableScope.java:370-372,383-385`). The expectations are CIB's at those lines; no
 * retained CIB answer exists, because the runner sets no transient variable.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import type { Outcome, Program, State } from "@bpmn-lean/kernel";
import { admit, decodeProgram, fixture, runPopulation, step, stimulusFromJson } from "./lean-paired.ts";

import {
  activity, append, base, boundary, catchEvent, end, flow, juel, literalValue, mapping, message, scope, signal, start, task, text, userWork, wired, withFlows, withOptions,
} from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";

const options = {
  evaluator: "juel", abnormalScopeEnd: "completesNormally", interruptedScopeEnd: "completed", submission: "installsVariables", deliveryVariables: "installs",
  undeclaredWrite: "atInstanceRoot",
};

function admitted(json: Json): Program {
  const decoded = decodeProgram(wired(json));
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  assert.equal(admit(decoded.value), null);
  return decoded.value;
}

const stimulus = (raw: Json) => {
  const decoded = stimulusFromJson({ commandId: "c", ...raw });
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  return decoded.value[1];
};

function committed(outcome: Outcome): State {
  assert.ok(outcome.ok, JSON.stringify(outcome));
  return outcome.value;
}

const bindings = (...names: string[]): Json[] => names.map((name) => ({ name, value: { kind: "boolean", value: true } }));
const begin: Json = { kind: "start", instanceId: "I", variables: [] };
const at = (elementId: string): Json => ({ processInstanceId: "I", elementId, activation: 1 });
const received = messageCatch("C");
const trigger: Json = { kind: "message", channel: { kind: "directMessage", messageId: "M" } };
const marks: Json = { transients: [{ name: "go" }] };
const rejected = { ok: false, failure: { tag: "rejected", code: "transient-variables-not-admitted" } };

function messageCatch(id: string, parent: string | null = null): Json {
  return catchEvent(id, message({ messageRef: "M", name: text("M") }), [], parent);
}

/** A User Task `T`, then the Message catch `C`. */
const plain = admitted(withOptions({ ...base(), elements: [start("S"), activity("T", userWork()), received, end("E")],
  flows: [flow("f1", "S", "T"), flow("f2", "T", "C"), flow("f3", "C", "E")] }, options));

test("an input that marks a variable transient is rejected, on each kind that sets variables", () => {
  assert.deepEqual(step(plain, null, stimulus({ ...begin, variables: bindings("go"), ...marks })), rejected);
  const waiting = committed(step(plain, null, stimulus(begin)));
  const completion = { kind: "command", occurrence: at("T"), action: { kind: "completeUserTask", values: bindings("go") } };
  assert.deepEqual(step(plain, waiting, stimulus({ ...completion, ...marks })), rejected);
  const receiving = committed(step(plain, waiting, stimulus(completion)));
  for (const target of ["variables", "localVariables", "triggeredScopeVariables"]) {
    assert.deepEqual(step(plain, receiving, stimulus({ kind: "deliver", occurrence: at("C"), trigger, variables: bindings("go"),
      transients: [{ name: "go", target }] })), rejected);
  }
  assert.deepEqual(step(plain, receiving, stimulus({ kind: "effectResult", occurrence: at("C"), outcome: { kind: "success", outputs: bindings("go") },
    ...marks })), rejected);
  assert.ok(step(plain, receiving, stimulus({ kind: "deliver", occurrence: at("C"), trigger, variables: bindings("go"), transients: [] })).ok);
});

test("a mark has a name, a known target and no other member, and no Timer firing carries one", () => {
  const refusal = (raw: Json): boolean => stimulusFromJson({ commandId: "c", ...raw }).ok;
  assert.ok(refusal({ ...begin, transients: [{ name: "go", target: "localVariables", instruction: 1 }] }));
  assert.ok(!refusal({ ...begin, transients: [{ name: "go", target: "elsewhere" }] }));
  assert.ok(!refusal({ ...begin, transients: [{ target: "variables" }] }));
  assert.ok(!refusal({ ...begin, transients: [{ name: "go", value: 1 }] }));
  assert.ok(!refusal({ kind: "timerFire", occurrence: at("T"), logicalTimeMs: 1, ...marks }));
});

test("a population command that marks a variable transient is rejected before any receiver", () => {
  const program = wired(withOptions(task(catchEvent("T", signal()))(base()), options));
  const named = { ...program, identity: { ...(program.identity as Json), processId: "P", sourceSha256: "sha" } };
  const steps: Json[] = [
    { kind: "deploy", definitionRef: "d", at: 0 },
    { kind: "publish", commandId: "p", address: { channel: { kind: "directMessage", messageId: "M" } }, criteria: [], variables: bindings("go"),
      mode: "any", ...marks },
    { kind: "broadcast", commandId: "b", address: { name: "S" }, variables: bindings("go"), ...marks },
    { kind: "evaluateConditions", commandId: "e", variables: bindings("go"), ...marks },
  ];
  const scenario = { kind: "populationScenario", id: "transient-variables", profile: "bpmn-2.0.2",
    definitions: [{ definitionRef: "d", bpmn: { id: "d", relativePath: "scenarios/d.bpmn", sha256: "sha", sourceOverlay: null } }], steps };
  const result = runPopulation([named], scenario, steps.map((entry) => JSON.stringify(entry))) as { steps: Json[] };
  assert.deepEqual(result.steps.filter((entry) => "resolution" in entry && entry.commandId !== undefined).map((entry) => entry.resolution),
    Array(3).fill({ kind: "rejected", code: "transient-variables-not-admitted" }));
});

const go = (): Json => ({ condition: { payload: { condition: juel({ identifier: { name: "go" } }), variableName: null, variableEvents: [] } } });

/** A Sub-Process `O` that waits at the Message catch `C`, then at `U`; `go` true interrupts it into `B`. */
const guarded = wired(withOptions(withFlows(append(
  { ...base(), elements: [start("S"), scope("O", "embedded", {}, { boundaries: [boundary("X", go(), { outgoing: ["x1"] })] }), end("E")], flows: [flow("f1", "S", "O"), flow("f2", "O", "E")] },
  start("OS", null, [], "O"), messageCatch("C", "O"), activity("U", userWork(), {}, "O"), end("OE", "none", "O"),
  activity("B", userWork()), end("BE"),
), flow("o1", "OS", "C"), flow("o2", "C", "U"), flow("o3", "U", "OE"), flow("x1", "X", "B"), flow("x2", "B", "BE")), options));

/** The Message catch `C`, then a Sub-Process `O` that only writes `fresh = false` outward as it ends, then `U`. */
const overwritten = wired(withOptions({ ...base(),
  elements: [start("S"), messageCatch("C"), scope("O", "embedded", {}, { outputs: [mapping("fresh", literalValue({ kind: "boolean", value: false }))] }),
    start("OS", null, [], "O"), end("OE", "none", "O"), activity("U", userWork()), end("E")],
  flows: [flow("f1", "S", "C"), flow("f2", "C", "O"), flow("f3", "O", "U"), flow("f4", "U", "E"), flow("o1", "OS", "OE")] }, options));

const value = (name: string, held = true): Json => ({ name, value: { kind: "boolean", value: held } });
const delivery = (...variables: Json[]): Json => ({ kind: "deliver", commandId: "d", occurrence: at("C"), trigger, variables });

/** The delivery of `variables` to `C` with the writes that set a binding of `transients` held for the transaction alone. */
const held = (program: Json, started: Json[], variables: Json[], transients: Json[]): unknown => fixture("transientWrites", [program],
  { stimuli: [{ ...begin, commandId: "s", variables: started }], stimulus: delivery(...variables), transients });
const changed = { outcome: "semanticFailure", code: "variable-transience-changed" };

test("a transient variable decides a condition of its closure and is gone at the commit, with no write recorded", () => {
  assert.deepEqual(held(guarded, [], [value("go"), value("kept")], [value("go")]),
    { variables: [value("kept")], writes: ["kept"], open: ["B"] });
});

test("a write that makes a durable variable transient, or a transient one durable, fails its input", () => {
  assert.deepEqual(held(guarded, [value("kept")], [value("kept")], [value("kept")]), changed);
  assert.deepEqual(held(overwritten, [], [value("fresh")], [value("fresh")]), changed);
  assert.deepEqual(held(overwritten, [], [value("fresh")], [value("fresh", false)]), changed);
  assert.deepEqual(held(overwritten, [], [], [value("fresh", false)]), { variables: [], writes: [], open: ["U"] });
  assert.deepEqual(held(overwritten, [], [value("fresh")], []), { variables: [value("fresh", false)], writes: ["fresh", "fresh"], open: ["U"] });
});
