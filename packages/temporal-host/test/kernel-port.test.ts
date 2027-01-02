/**
 * The kernel binding's time contract: a stimulus's `at` and the host's time for its own inputs reach the kernel as
 * `atMs`, and a timer firing keeps its deadline apart from the time it is applied at. Also the state a Continue-As-New
 * carries: work a Terminate removed stays removed once the state crossed the binding's codec.
 */
import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import { test } from "node:test";

import { kernelProfileOptions, readKernelProgram } from "@bpmn-lean/bpmn-source";

const { hostRecorded, kernelPort } = await import(new URL("../dist/kernel-port.js", import.meta.url).href) as
  typeof import("../src/kernel-port.ts");
const { admittingPort } = await import(new URL("../dist/admitting-port.js", import.meta.url).href) as
  typeof import("../src/admitting-port.ts");

const { EffectResultKind } = await import(new URL("../dist/port.js", import.meta.url).href) as
  typeof import("../src/port.ts");

const occurrence = { processInstanceId: "I", elementId: "T", activation: 1 };

/**
 * `value` with every keyed family's tree (`OrderedMap`) written as its entries in key order: a decode builds a balanced
 * tree whose shape differs from the one inserts built, while the content is what the codec must keep.
 */
function entriesOf(value: unknown): unknown {
  if (Array.isArray(value)) return value.map(entriesOf);
  if (value === null || typeof value !== "object") return value;
  const node = value as Record<string, unknown>;
  if (["key", "value", "left", "right", "height", "size"].every((field) => field in node) && Object.keys(node).length === 6) {
    const entries: unknown[] = [];
    const walk = (at: unknown): void => {
      if (at === null) return;
      const tree = at as Record<string, unknown>;
      walk(tree.left);
      entries.push([entriesOf(tree.key), entriesOf(tree.value)]);
      walk(tree.right);
    };
    walk(node);
    return { entries };
  }
  return Object.fromEntries(Object.entries(node).map(([field, entry]) => [field, entriesOf(entry)]));
}

test("a stimulus's stated time reaches the kernel as its atMs", () => {
  const decoded = kernelPort.decodeStimulus({ kind: "start", commandId: "start", instanceId: "I", variables: [], at: 1_700_000_000_000 });
  assert.equal(decoded.input.input.payload.atMs, 1_700_000_000_000);
  assert.equal(decoded.input.firing, null, "a stimulus that states no firing carries none");
});

test("a stimulus that brings its own answers is refused, since only the host's loop authors them", () => {
  // SCRIPT-SEMANTICS-SPEC, host-evaluated values item 3: a caller-supplied answer would decide a script value or a
  // listener's effect no host evaluated. An empty list is refused too, so the rule never depends on what a caller sends.
  const script = { kind: "script", request: { format: "javascript", source: "1", bindings: [] }, answer: { kind: "value", value: 1 } };
  const listener = {
    kind: "listener", request: { key: "k", holder: "T", event: "end", position: 0, bindings: [] }, answer: { kind: "ran", operations: [] },
  };
  for (const answers of [[], [script], [listener]]) {
    assert.throws(
      () => kernelPort.decodeStimulus({ kind: "start", commandId: "start", instanceId: "I", variables: [], at: 0, answers } as never),
      /host-authored/u,
    );
  }
});

test("a timer firing carries its deadline and the host's time; an effect result carries the host's time", () => {
  const timer = kernelPort.timerInput(occurrence, 1000, 1004);
  assert.deepEqual(timer.input.payload,
    { occurrence: { processInstanceId: "I", element: "T", activation: 1 }, logicalTimeMs: 1000, atMs: 1004, conditionChoices: [], issuer: null,
      answers: [] });
  const effect = kernelPort.effectInput(occurrence, { kind: EffectResultKind.TechnicalFailure }, 1500);
  assert.equal(effect.input.payload.atMs, 1500);
});

test("only a Script's answer names how a Script failed, by the host's own code alone, which is the failure's message then", () => {
  const messageOf = (result: Parameters<typeof kernelPort.effectInput>[1]) =>
    (kernelPort.effectInput(occurrence, result, 1).input.payload as unknown as { outcome: { message: string | null } }).outcome.message;
  const failed = { kind: "technicalFailure" };
  const read = kernelPort.readEffectResult({ ...failed, scriptFailure: "script-time-exceeded" }, true);
  assert.ok("result" in read);
  assert.equal(messageOf(read.result), "script-time-exceeded");
  for (const ofScript of [true, false]) {
    const plain = kernelPort.readEffectResult({ ...failed, message: "a handler's text" }, ofScript);
    assert.ok("result" in plain);
    assert.equal(messageOf(plain.result), null);
  }
  const refusal = { refusal: "it names no known failure of a Script" };
  for (const [answer, ofScript] of [[{ ...failed, scriptFailure: "script-time-exceeded" }, false], [{ ...failed, scriptFailure: "any text" }, true], [{ ...failed, scriptFailure: "Script-Time-Exceeded" }, true],
    [{ ...failed, scriptFailure: "script-host-object" }, true], [{ ...failed, scriptFailure: null }, true], [{ kind: "success", outputs: [], scriptFailure: "script-time-exceeded" }, true]] as const) {
    assert.deepEqual(kernelPort.readEffectResult(answer, ofScript), refusal, JSON.stringify([answer, ofScript]));
  }
});

const projectRoot = new URL("../../../", import.meta.url);

// PC-TERMINATE-02 (TEND-REFUSE-01, docs/kernel/semantics/SCOPES-SEMANTICS-SPEC.md): a command or result addressed to
// work a Terminate removed is rejected unchanged after a host replacement too, because the removed occurrence is gone
// from the state the next Run decodes. The memory host never rolls over, so the replacement is the codec round trip
// itself; the witness is terminate-called-child `terminate-one-call-sibling-survives`, whose retained CIB answer
// rejects the same late inputs without a replacement.
/** The wire program read from the inline BPMN `xml` under `profile` and `options`; fails the test if it is not read. */
async function inlineProgramWire(
  xml: string, profile: string, options: Parameters<typeof readKernelProgram>[1],
): Promise<Parameters<typeof kernelPort.decodeProgram>[0]> {
  const read = await readKernelProgram({
    bytes: new TextEncoder().encode(xml), overlay: null, profile, limits: { maxBytes: 1024 * 1024 },
  }, options);
  assert.equal(read.kind, "read", JSON.stringify(read));
  if (read.kind !== "read") throw new Error("the inline program is not read");
  return JSON.parse(JSON.stringify(read.program));
}

/** The program of the corpus scenario at `scenarioPath` under its profile, and its stimuli's kernel inputs by command id. */
async function scenarioProgram(scenarioPath: string) {
  const scenario = JSON.parse(await readFile(new URL(scenarioPath, projectRoot), "utf8")) as {
    profile: string; bpmn: { relativePath: string; sha256: string }; stimuli: Array<{ commandId: string }>;
  };
  const profile = JSON.parse(await readFile(new URL(`profiles/${scenario.profile}/profile.json`, projectRoot), "utf8")) as
    { bpmn?: { relationships?: string[] } };
  const read = await readKernelProgram({
    bytes: await readFile(new URL(scenario.bpmn.relativePath, projectRoot)),
    expectedSha256: scenario.bpmn.sha256,
    overlay: null,
    profile: scenario.profile,
    limits: { maxBytes: 1024 * 1024 },
  }, kernelProfileOptions(profile.bpmn?.relationships ?? []));
  assert.equal(read.kind, "read");
  if (read.kind !== "read") throw new Error(`${scenarioPath} is not read`);
  const program = kernelPort.decodeProgram(JSON.parse(JSON.stringify(read.program)));
  const stimulus = (commandId: string) =>
    kernelPort.decodeStimulus(scenario.stimuli.find((entry) => entry.commandId === commandId)! as never).input;
  return { program, stimulus };
}

test("work a Terminate removed stays rejected, state unchanged, once the state crossed the continuation codec", async () => {
  const { program, stimulus } = await scenarioProgram(
    "scenarios/open-rows/terminate-called-child/terminate-one-call-sibling-survives.scenario.json");
  let state = null as Parameters<typeof kernelPort.encodeState>[0] | null;
  for (const commandId of ["s01-start", "s02-finish-north"]) {
    const result = kernelPort.step(program, state, stimulus(commandId));
    assert.ok(result.committed, `${commandId} commits`);
    state = result.state;
  }
  const encoded = kernelPort.encodeState(state!);
  const carried = kernelPort.decodeState(program, JSON.parse(JSON.stringify(encoded)));
  // The owner index travels as nothing and the decode rebuilds it (Lean `ownersOf_restores`); the surviving Call owns
  // its called root, so the index rebuilt here is not empty.
  assert.notEqual(state!.owners, null);
  assert.deepEqual(entriesOf(carried.owners), entriesOf(state!.owners));
  // So do the attachment and element indexes (Lean `itemsOf_restores`).
  assert.deepEqual(entriesOf(carried.attached), entriesOf(state!.attached));
  assert.deepEqual(entriesOf(carried.elements), entriesOf(state!.elements));
  for (const commandId of ["s03-late-count-north", "s04-late-notify-north"]) {
    const late = kernelPort.step(program, carried, stimulus(commandId));
    assert.equal(late.committed, false, `${commandId} is not committed`);
    if (!late.committed) assert.equal(late.rejected, true, `${commandId} is rejected`);
  }
  assert.deepEqual(kernelPort.encodeState(carried), encoded);
  // The commit checks the identity bound only for the names its closure started in (`boundIdentities`), so the decode
  // checks every name the state calls against the program's bound once: the surviving Call's instance outgrows one byte.
  const tight = { ...program, options: { ...program.options, bounds: { ...program.options.bounds, instanceIdentityBytes: 1 } } };
  assert.throws(() => kernelPort.decodeState(tight, JSON.parse(JSON.stringify(encoded))), /state-decode-instance-identity-bound/u);
  // A keyed family travels as its list view in key order, and the decode builds its tree without comparing keys, so a
  // list out of order would build a tree whose searches miss entries it holds: the decode refuses it instead.
  const body = (encoded as { body: Record<string, unknown> }).body;
  const reversed = (path: readonly string[]): unknown => {
    const copy = JSON.parse(JSON.stringify(encoded)) as { body: Record<string, unknown> };
    let at: Record<string, unknown> = copy.body;
    for (const key of path.slice(0, -1)) at = at[key] as Record<string, unknown>;
    at[path.at(-1)!] = [...(at[path.at(-1)!] as unknown[])].reverse();
    return copy;
  };
  let refused = 0;
  for (const path of [["scopes"], ["occurrences"], ["variables"], ["openItems"], ["itemOrdinals"], ["scopeOrdinals"], ["occurrenceOrdinals"], ["slots", "held"], ["slots", "multiInstances"],
    ["slots", "compensation", "runs"]]) {
    let list: unknown = body;
    for (const key of path) list = (list as Record<string, unknown>)[key];
    if (!Array.isArray(list) || list.length < 2) continue;
    assert.throws(() => kernelPort.decodeState(program, reversed(path) as never), new RegExp(`state-decode-unsorted: ${path.join(".")}`, "u"));
    refused += 1;
  }
  assert.ok(refused >= 1, `the witness state holds a keyed family with two entries (${String(refused)})`);
  // A variable set travels as its bindings in name order too, in the variables map and in a retained compensation
  // record's snapshot and its kept children's; the sets are spliced into the wire state, since the witness holds no
  // two-binding set and retains no record.
  const bindings = [["a", { tag: "string", value: "1" }], ["b", { tag: "string", value: "2" }]];
  const withSets = (set: unknown[], snapshot: unknown[]): unknown => {
    const copy = JSON.parse(JSON.stringify(encoded)) as { body: { variables: [unknown, unknown[]][]; slots: { compensation: { retained: unknown[] } } } };
    copy.body.variables[0]![1] = set;
    copy.body.slots.compensation.retained.push({
      subject: "A", handler: "H", scope: "", occurrence: null, completion: 0, closure: 0, rank: [0, 0], snapshot,
      children: [{ subject: "B", handler: null, occurrence: null, completion: 1, closure: 0, rank: [0, 0], snapshot, group: [] }],
    });
    return copy;
  };
  assert.ok((body.variables as unknown[]).length >= 1, "the witness state holds a variable set");
  assert.deepEqual(kernelPort.encodeState(kernelPort.decodeState(program, withSets(bindings, bindings) as never)), withSets(bindings, bindings));
  assert.throws(() => kernelPort.decodeState(program, withSets([...bindings].reverse(), bindings) as never), /state-decode-unsorted: variables/u);
  assert.throws(() => kernelPort.decodeState(program, withSets(bindings, [...bindings].reverse()) as never), /state-decode-unsorted: slots\.compensation\.snapshot/u);
});

// The clearing's key-range reads find an entry under its key's scope occurrence (`Laws.State.RangeKeyed`, DC21), so a
// scope occurrence an entry also carries that disagrees with its key would leave the entry where those reads miss it:
// the decode refuses it, as it refuses a list out of key order. Each tampering swaps one carried scope occurrence for
// another one the witness holds (wire strings are interned, `{ $: n }`).
test("a state whose entry carries a scope occurrence its key disagrees with is refused at decode", async () => {
  const { program, stimulus } = await scenarioProgram("scenarios/parallel-multi-instance/all.scenario.json");
  const started = kernelPort.step(program, null, stimulus("start-parallel-risk-review-all"));
  assert.ok(started.committed, "the start commits");
  if (!started.committed) return;
  const encoded = kernelPort.encodeState(started.state) as { body: WireBody };
  type Ref = unknown;
  type WireBody = {
    occurrences: { scope: Ref }[]; openItems: { scope: Ref }[];
    slots: { multiInstances: { scope: Ref; occurrence: Ref; instances: { tag?: string; scope?: Ref }[] }[]; held: { occurrence: Ref; scope: Ref }[] };
  };
  const tampered = (edit: (body: WireBody) => void): never => {
    const copy = JSON.parse(JSON.stringify(encoded)) as { body: WireBody };
    edit(copy.body);
    return copy as never;
  };
  const run = encoded.body.slots.multiInstances[0];
  assert.ok(run !== undefined && run.instances.length > 1 && encoded.body.occurrences.length > 0 && encoded.body.openItems.length > 0,
    "the witness state holds a run with two instances, an occurrence and an item");
  const instanceScope = run.instances[0]!.scope;
  assert.deepEqual(encoded.body.slots.held, [], "the witness state holds nothing held");
  kernelPort.decodeState(program, tampered(() => undefined));
  assert.throws(() => kernelPort.decodeState(program, tampered((body) => { body.occurrences[0]!.scope = instanceScope; })),
    /state-decode-range-keyed: occurrences/u);
  assert.throws(() => kernelPort.decodeState(program, tampered((body) => { body.openItems[0]!.scope = instanceScope; })),
    /state-decode-range-keyed: openItems/u);
  assert.throws(() => kernelPort.decodeState(program, tampered((body) => { body.slots.multiInstances[0]!.scope = ""; })),
    /state-decode-range-keyed: slots\.multiInstances/u);
  assert.throws(() => kernelPort.decodeState(program, tampered((body) => {
    body.slots.held = [{ occurrence: run.occurrence, scope: instanceScope }];
  })), /state-decode-range-keyed: slots\.held/u);
  // A run's indexes are rebuilt from its instances, so the decode holds the instances to `Laws.State.Coherent`'s `under`
  // and `waiting`, which `instanceRunning`'s key range and the next begin rely on.
  assert.throws(() => kernelPort.decodeState(program, tampered((body) => {
    body.slots.multiInstances[0]!.instances[0]!.scope = run.scope;
  })), /state-decode-range-keyed: slots\.multiInstances\.instances/u);
  assert.throws(() => kernelPort.decodeState(program, tampered((body) => {
    body.slots.multiInstances[0]!.instances[0] = { tag: "waiting" };
  })), /state-decode-range-keyed: slots\.multiInstances\.instances/u);
});

// CIB-LIM-0053: an input the host makes states no ranking of competing Conditional items, so a contest its closure
// raises stays `unsupported`; not `rejected`, it halts a durable chain as any unsupported arrival does
// (`workflow-host.ts`, the arrival loop). The timer's firing arms two interrupting boundaries that are both true.
// The Error an interrupting Event Sub-Process of the process handles ends the instance only once the handler completes
// (`State.handledError`, CIB-INT-0007), which may be after a Continue-As-New, so the codec carries it. No admitted program
// reaches it (`profile.interruptedScopeEnd.terminated`), so this one is stepped without admission.
test("a handled Error and the mark of the scope it interrupted cross the continuation codec, and the instance fails once its handler completes", async () => {
  const error = `<bpmn:errorEventDefinition errorRef="Boom"/>`;
  const xml = `<?xml version="1.0" encoding="UTF-8"?>
<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" id="D" targetNamespace="urn:t">
  <bpmn:error id="Boom" errorCode="BOOM"/>
  <bpmn:process id="P" isExecutable="true">
    <bpmn:startEvent id="S"/><bpmn:sequenceFlow id="f1" sourceRef="S" targetRef="T"/><bpmn:userTask id="T"/>
    <bpmn:sequenceFlow id="f2" sourceRef="T" targetRef="E"/><bpmn:endEvent id="E">${error}</bpmn:endEvent>
    <bpmn:subProcess id="H" triggeredByEvent="true">
      <bpmn:startEvent id="HS">${error}</bpmn:startEvent><bpmn:sequenceFlow id="h1" sourceRef="HS" targetRef="HU"/>
      <bpmn:userTask id="HU"/><bpmn:sequenceFlow id="h2" sourceRef="HU" targetRef="HE"/><bpmn:endEvent id="HE"/>
    </bpmn:subProcess>
  </bpmn:process>
</bpmn:definitions>`;
  const program = kernelPort.decodeProgram(await inlineProgramWire(xml, "test-profile", kernelProfileOptions([])));
  let state = null as Parameters<typeof kernelPort.encodeState>[0] | null;
  const commit = (raw: object): void => {
    const result = kernelPort.step(program, state, kernelPort.decodeStimulus(raw as never).input);
    assert.ok(result.committed, JSON.stringify(result));
    state = result.state;
  };
  const complete = (elementId: string) => ({
    kind: "command", commandId: elementId, occurrence: { ...occurrence, elementId }, action: { kind: "completeUserTask", values: [] },
  });
  commit({ kind: "start", commandId: "start", instanceId: "I", variables: [], at: 0 });
  commit(complete("T"));
  assert.equal(state!.handledError?.code, "BOOM");
  const carried = kernelPort.decodeState(program, JSON.parse(JSON.stringify(kernelPort.encodeState(state!))));
  assert.deepEqual(carried.handledError, state!.handledError);
  assert.notEqual(state!.interrupted, null);
  assert.deepEqual(carried.interrupted, state!.interrupted);
  state = carried;
  commit(complete("HU"));
  assert.equal(state.status, "failed");
  assert.deepEqual(state.failure, carried.handledError);
});

// The closure's marks are not on the wire (`encodeState`): a committed state holds none, and the encoder refuses one that
// does rather than drop it, so a mark the commit failed to clear cannot vanish across a host replacement.
test("a state still holding a closure's compensation or Multi-Instance mark is refused at encode", async () => {
  const { program, stimulus } = await scenarioProgram("scenarios/parallel-multi-instance/all.scenario.json");
  const started = kernelPort.step(program, null, stimulus("start-parallel-risk-review-all"));
  assert.ok(started.committed, "the start commits");
  if (!started.committed) return;
  const state = started.state;
  const marked = (compensation: object, slots: object = {}): never =>
    ({ ...state, slots: { ...state.slots, ...slots, compensation: { ...state.slots.compensation, ...compensation } } }) as never;
  assert.doesNotThrow(() => kernelPort.encodeState(state));
  assert.throws(() => kernelPort.encodeState(marked({ touchedRuns: {} })), /compensation mark/u);
  assert.throws(() => kernelPort.encodeState(marked({ touchedRetained: {} })), /compensation mark/u);
  assert.throws(() => kernelPort.encodeState(marked({}, { touchedBodies: {} })), /Multi-Instance mark/u);
});

test("a durable timer arrival that raises a Conditional contest is unsupported, not rejected", async () => {
  const condition = `<bpmn:conditionalEventDefinition><bpmn:condition xsi:type="bpmn:tFormalExpression">true</bpmn:condition></bpmn:conditionalEventDefinition>`;
  const xml = `<?xml version="1.0" encoding="UTF-8"?>
<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:xsi="http://www.w3.org/2001/XMLSchema-instance" id="D"
  targetNamespace="urn:t" expressionLanguage="urn:bpmn-lean:expression:simple-boolean:v1">
  <bpmn:process id="P" isExecutable="true">
    <bpmn:startEvent id="S"/><bpmn:sequenceFlow id="f1" sourceRef="S" targetRef="Wait"/>
    <bpmn:intermediateCatchEvent id="Wait"><bpmn:timerEventDefinition><bpmn:timeDuration>PT1S</bpmn:timeDuration></bpmn:timerEventDefinition></bpmn:intermediateCatchEvent>
    <bpmn:sequenceFlow id="f2" sourceRef="Wait" targetRef="T"/><bpmn:userTask id="T"/>
    <bpmn:sequenceFlow id="f3" sourceRef="T" targetRef="E"/><bpmn:endEvent id="E"/>
    <bpmn:boundaryEvent id="B1" attachedToRef="T">${condition}</bpmn:boundaryEvent>
    <bpmn:sequenceFlow id="f4" sourceRef="B1" targetRef="E1"/><bpmn:endEvent id="E1"/>
    <bpmn:boundaryEvent id="B2" attachedToRef="T">${condition}</bpmn:boundaryEvent>
    <bpmn:sequenceFlow id="f5" sourceRef="B2" targetRef="E2"/><bpmn:endEvent id="E2"/>
  </bpmn:process>
</bpmn:definitions>`;
  const program = kernelPort.decodeProgram(await inlineProgramWire(xml, "test-profile", kernelProfileOptions([])));
  assert.equal(admittingPort.admit(program), null);
  const started = kernelPort.step(program, null,
    kernelPort.decodeStimulus({ kind: "start", commandId: "start", instanceId: "I", variables: [], at: 0 }).input);
  assert.ok(started.committed);
  const fired = kernelPort.step(program, started.state, kernelPort.timerInput({ processInstanceId: "I", elementId: "Wait", activation: 1 }, 1000, 1000));
  assert.deepEqual(fired, { committed: false, rejected: false, outcome: "unsupported", code: "conditions-simultaneous", capacity: false });
});

// The reference marker `{"$": i}` must be unreachable from business data: a state names object members only from its
// fixed field set, and a business Map is `{tag, entries}` with its keys as Strings inside entry tuples.
test("a business Map keyed `$` round-trips through the interned continuation codec byte-identically", async () => {
  const xml = `<?xml version="1.0" encoding="UTF-8"?>
<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" id="D" targetNamespace="urn:t">
  <bpmn:process id="P" isExecutable="true">
    <bpmn:startEvent id="S"/><bpmn:sequenceFlow id="f1" sourceRef="S" targetRef="T"/><bpmn:userTask id="T"/>
    <bpmn:sequenceFlow id="f2" sourceRef="T" targetRef="E"/><bpmn:endEvent id="E"/>
  </bpmn:process>
</bpmn:definitions>`;
  const program = kernelPort.decodeProgram(await inlineProgramWire(xml, "test-profile", kernelProfileOptions([])));
  const text = (value: string) => ({ kind: "string", value });
  const entry = (name: string, value: unknown) => ({ name, value });
  const maps = [
    { kind: "map", value: [entry("$", text("repeated-business-text"))] },
    { kind: "map", value: [entry("$", text("repeated-business-text")), entry("repeated-business-text", text("$"))] },
    { kind: "map", value: [entry("$", { kind: "map", value: [entry("$", text("repeated-business-text"))] }), entry("a", text("$"))] },
  ];
  for (const [index, value] of maps.entries()) {
    const started = kernelPort.step(program, null, kernelPort.decodeStimulus({
      kind: "start", commandId: "start", instanceId: "I", variables: [entry("m", value), entry("n", text("repeated-business-text"))], at: 0,
    } as never).input);
    assert.ok(started.committed, `map ${String(index)} commits`);
    const encoded = kernelPort.encodeState(started.state);
    const carried = kernelPort.decodeState(program, JSON.parse(JSON.stringify(encoded)));
    assert.equal(JSON.stringify(kernelPort.encodeState(carried)), JSON.stringify(encoded), `map ${String(index)} re-encodes byte-identically`);
    assert.deepEqual(entriesOf(carried), entriesOf({ ...started.state, journal: [], intents: [] }));
    assert.doesNotMatch(JSON.stringify(encoded), /batchTokens|batchSignals|batchIntents/u, "a committed state's running batches, always empty, are not encoded");
    assert.throws(() => kernelPort.encodeState({ ...started.state, batchSignals: [{}] } as never), /running batch/u);
    assert.ok((encoded as { strings: string[] }).strings.includes("repeated-business-text"), "the text is interned");
  }
});

test("a listener request is a host failure, never a recorded outcome, so its opaque key never reaches the history", () => {
  // The key is valid only with its input (SCRIPT-SEMANTICS-SPEC, host-evaluated values item 4): a request that reached a
  // recorder would carry it into the history and on to the platform.
  const payload = { key: "on1:I1:Tc3;0;e0;", holder: "T", event: "end", position: 0, bindings: [] };
  assert.throws(() => hostRecorded({ tag: "request", request: { tag: "listener", payload } } as never), /host-request-unanswered/u);
});

// The host takes a view after every committed step, and again for each step of a replay. While each wait climbed to its
// instance's root twice and looked its occurrence up twice, views took a quarter of the steps' time beside 200 open waits
// (2026-12-31).
test("a view climbs to a scope's instance once, however many waits stand in it, and finds each occurrence once", async () => {
  const waits = Array.from({ length: 12 }, (_, index) => String(index));
  const xml = `<?xml version="1.0" encoding="UTF-8"?>
<bpmn:definitions xmlns:bpmn="http://www.omg.org/spec/BPMN/20100524/MODEL" xmlns:xsi="http://www.w3.org/2001/XMLSchema-instance" id="D"
  targetNamespace="urn:t" expressionLanguage="urn:bpmn-lean:expression:simple-boolean:v1">
  <bpmn:process id="P" isExecutable="true">
    <bpmn:startEvent id="S"/><bpmn:sequenceFlow id="f1" sourceRef="S" targetRef="Inner"/>
    <bpmn:subProcess id="Inner"><bpmn:startEvent id="S1"/><bpmn:parallelGateway id="Split"/><bpmn:sequenceFlow id="f2" sourceRef="S1" targetRef="Split"/>
      ${waits.map((n) => `<bpmn:intermediateCatchEvent id="W${n}"><bpmn:timerEventDefinition><bpmn:timeDuration>PT1S</bpmn:timeDuration></bpmn:timerEventDefinition></bpmn:intermediateCatchEvent>
      <bpmn:sequenceFlow id="g${n}" sourceRef="Split" targetRef="W${n}"/><bpmn:endEvent id="E${n}"/><bpmn:sequenceFlow id="h${n}" sourceRef="W${n}" targetRef="E${n}"/>`).join("\n")}
    </bpmn:subProcess>
    <bpmn:sequenceFlow id="f3" sourceRef="Inner" targetRef="E"/><bpmn:endEvent id="E"/>
  </bpmn:process>
</bpmn:definitions>`;
  const program = kernelPort.decodeProgram(await inlineProgramWire(xml, "test-profile", kernelProfileOptions([])));
  const started = kernelPort.step(program, null,
    kernelPort.decodeStimulus({ kind: "start", commandId: "start", instanceId: "I", variables: [], at: 0 }).input);
  assert.ok(started.committed);
  const state = started.state;
  const reads = { scopes: 0, occurrences: 0 };
  const watched = { ...state, get scopes() { reads.scopes += 1; return state.scopes; }, get occurrences() { reads.occurrences += 1; return state.occurrences; } };
  const view = kernelPort.hostView(program, watched);
  assert.deepEqual(view, kernelPort.hostView(program, state));
  assert.equal(view.openWaits.length, waits.length);
  assert.ok(reads.scopes < waits.length, `the scopes were read ${String(reads.scopes)} times`);
  assert.equal(reads.occurrences, waits.length);
});
