/**
 * A write whose Conditional firing interrupts the host its own writer is ending, under the CIB schedule
 * (`declarationDepthFirst`). An external task worker's report whose error definition holds raises with its variables
 * carried to the catcher's begin (CIB-EXT-0066, CIB-EXT-0028): the Error catch wins and the interrupting Conditional
 * boundary the catch removes never fires. A Multi-Instance instance's submission completes the instance and is offered
 * before the loop goes on (CIB-INT-0042): a firing that interrupts the body ends the body, which takes none of the loop
 * continuation (no counter write, no next instance, no finish). Queued ahead of the raise or of the instance's
 * completion, the write fired the boundary, which queued its host's cancel behind the raise or the body's finish that
 * removed the host (`queued-work-occurrence-gone`).
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { admit, decodeProgram, step, stimulusFromJson } from "./lean-paired.ts";
import type { Program, State } from "@bpmn-lean/kernel";

import {
  activity, base, boundary, callWork, definitionRef, end, errorTrigger, eventSubProcess, externalWork, flow, loop, mapping, receiveWork, ruleWork, scope, serviceWork, start,
  text, userWork, variable, wired, withOptions,
} from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";
import { decision, lit, output, resource, rule, table } from "./decision-support.ts";

const condition = (name: string): Json =>
  ({ condition: { payload: { condition: { juel: { nodes: [{ identifier: { name } }] } }, variableName: null, variableEvents: [] } } });

const cibWorker = { evaluator: "juel", errorPathOutputs: "mapped", undeclaredWrite: "atInstanceRoot", localValues: "activityLocals", technicalFailure: "incident", branchSchedule: "declarationDepthFirst" };
const cibLoop = {
  evaluator: "juel", submission: "installsVariables", undeclaredWrite: "atInstanceRoot", branchSchedule: "declarationDepthFirst", multiInstanceBinding: "loopReferences",
  multiInstanceCounters: "cibLocals", multiInstanceCount: "javaInt", multiInstanceInputFailure: "rollback",
};

const definition = (code: string, name: string): Json => ({ errorRef: "Err", code, expression: { variable: { name } }, codeVariable: null, messageVariable: null });

/** The decoded program, which admission admits unless `ungated` marks a future-surface probe that runs past it. */
function program(elements: Json[], flows: Json[], variables: string[], options: Json, extra: Json = {}, ungated = false): Program {
  const decoded = decodeProgram(wired(withOptions({ ...base(), variables, elements, flows, ...extra }, options)));
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  if (!ungated) assert.equal(admit(decoded.value), null);
  return decoded.value;
}

/** `S → W → ET`; `W`, an external task raising `E-42` when its report sets `flag`, has the Error boundary `B → EB` and the
 * interrupting Conditional boundary `BC` on `flag` (`BC → EC`). */
const taskCatch = (): Program => program(
  [start("S"), activity("W", externalWork([definition("E-42", "flag")]), { boundaries: [boundary("B", errorTrigger({ code: "E-42" })), boundary("BC", condition("flag"))] }),
    end("ET"), end("EB"), end("EC")],
  [flow("f0", "S", "W"), flow("f1", "W", "ET"), flow("f2", "B", "EB"), flow("f3", "BC", "EC")], ["flag"], cibWorker);

/** `S → Q → QE`; the Sub-Process `Q` holds `QS → W → WE`, `W` by default an external task raising `E1` when its report
 * sets `err`; `Q` has the interrupting Conditional boundary `QC` on `flag` (`QC → QCE`) and the Error boundary `QB`
 * (`QB → QBE`). */
const enclosingCatch = (work: Json = externalWork([definition("E1", "err")])): Program => program(
  [start("S"), scope("Q", "embedded", {}, { boundaries: [boundary("QC", condition("flag")), boundary("QB", errorTrigger({ code: "E1" }))] }),
    start("QS", null, [], "Q"), activity("W", work, {}, "Q"), end("WE", "none", "Q"), end("QE"), end("QCE"), end("QBE")],
  [flow("f0", "S", "Q"), flow("f1", "QS", "W"), flow("f2", "W", "WE"), flow("f3", "Q", "QE"), flow("f4", "QC", "QCE"), flow("f5", "QB", "QBE")],
  ["err", "flag"], cibWorker);

/** `S → H → HE`; `H` a Multi-Instance Task over `items`, by default a User Task, with the interrupting Conditional boundary `BC` on `flag`
 * (`BC → BCE`). */
const looping = (mode: string, work: Json = userWork(), options: Json = {}, resources: Json[] = [], ungated = false): Program => program(
  [start("S"), activity("H", work, { boundaries: [boundary("BC", condition("flag"))], multiInstance: loop({ mode, outputDataItem: null }) }), end("HE"), end("BCE")],
  [flow("f0", "S", "H"), flow("f1", "H", "HE"), flow("f2", "BC", "BCE")], ["flag", "items"], { ...cibLoop, ...options }, { decisionResources: resources }, ungated);

const boolean = (value: boolean): Json => ({ kind: "boolean", value });
const integers = (count: number): Json => ({ kind: "list", value: Array.from({ length: count }, (_, value) => ({ kind: "integer", value })) });
const at = (elementId: string, activation: number): Json => ({ processInstanceId: "I", elementId, activation });

function run(json: Program, stimuli: Json[]): State {
  let state: State | null = null;
  for (const [index, stimulus] of stimuli.entries()) {
    const decoded = stimulusFromJson({ commandId: `c${index}`, ...stimulus });
    assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
    const outcome = step(json, state, decoded.value[1]);
    assert.ok(outcome.ok, `step ${index}: ${JSON.stringify(outcome)}`);
    state = outcome.value;
  }
  return state!;
}

type Fact = { started?: Array<{ occurrence: Json }>; ended?: Array<[Json, string]>; writes?: Array<{ name: string; scope: Json }> };
const facts = (state: State): Fact[] => (state as unknown as { journal: Fact[] }).journal;
const startedIn = (state: State): string[] =>
  facts(state).flatMap((fact) => (fact.started ?? []).map(({ occurrence }) => `${occurrence["element"]}#${occurrence["activation"]}:${occurrence["role"]}`));
const endedIn = (state: State): string[] =>
  facts(state).flatMap((fact) => (fact.ended ?? []).map(([key, terminal]) => `${key["element"]}#${key["activation"]}:${key["role"]}=${terminal}`));
const writtenIn = (state: State): string[] => facts(state).flatMap((fact) => (fact.writes ?? []).map((write) => write.name));

const started = (variables: Json[]): Json => ({ kind: "start", instanceId: "I", variables });
const report = (outputs: Json[]): Json => ({ kind: "effectResult", occurrence: at("W", 1), outcome: { kind: "success", outputs } });

const submit = (activation: number, values: Json[]): Json =>
  ({ kind: "command", occurrence: at("H", activation), action: { kind: "completeUserTask", values } });

test("a worker report whose error definition holds is caught by the task's Error boundary, not its Conditional one", () => {
  const after = run(taskCatch(), [started([{ name: "flag", value: boolean(false) }]), report([{ name: "flag", value: boolean(true) }])]);
  assert.deepEqual(startedIn(after), ["B#1:element", "EB#1:element"]);
  assert.ok(endedIn(after).includes("W#1:element=cancelled"), endedIn(after).join());
  assert.equal((after as unknown as { status: string }).status, "completed");
});

test("a worker report whose error definition holds is caught by the enclosing Sub-Process's Error boundary, not its Conditional one", () => {
  const after = run(enclosingCatch(), [
    started([{ name: "err", value: boolean(false) }, { name: "flag", value: boolean(false) }]),
    report([{ name: "err", value: boolean(true) }, { name: "flag", value: boolean(true) }]),
  ]);
  assert.deepEqual(startedIn(after), ["QB#1:element", "QBE#1:element"]);
  assert.equal((after as unknown as { status: string }).status, "completed");
});

test("a business failure's values, locals of the enclosing Sub-Process beside an unframed task, are carried to its Error boundary", () => {
  const after = run(enclosingCatch(serviceWork()), [
    started([{ name: "err", value: boolean(false) }, { name: "flag", value: boolean(false) }]),
    { kind: "effectResult", occurrence: at("W", 1), outcome: { kind: "businessFailure", code: "E1", message: "e", outputs: [{ name: "flag", value: boolean(true) }] } },
  ]);
  assert.deepEqual(startedIn(after), ["QB#1:element", "QBE#1:element"]);
  assert.equal((after as unknown as { status: string }).status, "completed");
});

/** `enclosingCatch` with the Error caught by the interrupting Error Event Sub-Process `QX` of `Q` (`QXS → QXSEnd`) instead
 * of a boundary of `Q`, under CIB's ending of an interrupted Sub-Process (`interruptedScopeEnd=completed`, CIB-INT-0007),
 * without which admission refuses the interrupting Event Sub-Process (`profile.interruptedScopeEnd.terminated`). */
const subProcessCatch = (options: Json): Program => program(
  [start("S"), scope("Q", "embedded", {}, { boundaries: [boundary("QC", condition("flag"))] }), start("QS", null, [], "Q"),
    activity("W", externalWork([definition("E1", "err")]), {}, "Q"), end("WE", "none", "Q"), scope("QX", eventSubProcess(errorTrigger({ code: "E1" }), true), {}, {}, "Q"),
    start("QXS", errorTrigger({ code: "E1" }), [], "QX"), end("QXSEnd", "none", "QX"), end("QE"), end("QCE")],
  [flow("f0", "S", "Q"), flow("f1", "QS", "W"), flow("f2", "W", "WE"), flow("f3", "Q", "QE"), flow("f4", "QC", "QCE"), flow("x1", "QXS", "QXSEnd")],
  ["err", "flag"], { ...options, interruptedScopeEnd: "completed" });

// The Event Sub-Process interrupts `Q`'s scope, which withdraws `QC` before the carried writes are offered at `QXS`'s
// begin, as CIB's interrupt removes the scope execution's event subscriptions (`ExecutionEntity.java:575-587`).
for (const [profile, options] of [["CIB", cibWorker], ["the scope-chain CIB", { ...cibWorker, submission: "installsVariables", scopeChainSubmissionBytes: 16384 }]] as const) {
  test(`a worker report whose error definition holds is caught by an interrupting Error Event Sub-Process, not the Sub-Process's Conditional boundary, under ${profile}`, () => {
    const after = run(subProcessCatch(options), [
      started([{ name: "err", value: boolean(false) }, { name: "flag", value: boolean(false) }]),
      report([{ name: "err", value: boolean(true) }, { name: "flag", value: boolean(true) }]),
    ]);
    assert.deepEqual(startedIn(after), ["QX#1:element", "QXS#1:element", "QXSEnd#1:element", "QE#1:element"]);
    assert.ok(endedIn(after).includes("W#1:element=cancelled"), endedIn(after).join());
    assert.equal((after as unknown as { status: string }).status, "completed");
  });
}

/** The step's facts once an instance's submission sets `flag`: the instance completed, the body cancelled through `BC`. */
function interrupted(after: State, instance: number, cancelled: string[]): void {
  const ended = endedIn(after);
  assert.ok(ended.includes(`H#${instance}:element=completed`), ended.join());
  for (const id of cancelled) assert.ok(ended.includes(id), `${id} in ${ended.join()}`);
  assert.ok(ended.includes("H#1:multiInstanceBody=cancelled"), ended.join());
  assert.ok(!ended.some((entry) => entry.startsWith("H#1:multiInstanceBody=completed")), ended.join());
  assert.deepEqual(startedIn(after), ["BC#1:element", "BCE#1:element"]);
  assert.deepEqual(writtenIn(after), ["flag"]);
  assert.equal((after as unknown as { status: string }).status, "completed");
}

test("the only instance's submission that interrupts a sequential body completes the instance and cancels the body", () => {
  interrupted(run(looping("sequential"), [started([{ name: "flag", value: boolean(false) }, { name: "items", value: integers(1) }]), submit(1, [{ name: "flag", value: boolean(true) }])]), 1, []);
});

for (const mode of ["parallel", "sequential"]) {
  test(`the last ${mode} instance's submission that interrupts the body completes the instance and takes no finish`, () => {
    interrupted(run(looping(mode), [
      started([{ name: "flag", value: boolean(false) }, { name: "items", value: integers(2) }]), submit(1, []), submit(2, [{ name: "flag", value: boolean(true) }]),
    ]), 2, []);
  });
}

test("a first parallel instance's submission that interrupts the body cancels the other instance with it", () => {
  interrupted(run(looping("parallel"), [started([{ name: "flag", value: boolean(false) }, { name: "items", value: integers(2) }]), submit(1, [{ name: "flag", value: boolean(true) }])]),
    1, ["H#2:element=cancelled"]);
});

test("a first sequential instance's submission that interrupts the body begins no next instance", () => {
  const after = run(looping("sequential"), [started([{ name: "flag", value: boolean(false) }, { name: "items", value: integers(2) }]), submit(1, [{ name: "flag", value: boolean(true) }])]);
  interrupted(after, 1, []);
  assert.ok(!startedIn(after).some((entry) => entry.startsWith("H#2")), startedIn(after).join());
});

const script = { script: { payload: { format: "js", source: "1", resultVariable: "flag", resource: null } } };
const delegated = (): Json => {
  const { service } = serviceWork() as { service: { payload: Json } };
  return { service: { payload: { ...service.payload, resultVariable: "flag" } } };
};
// Admission refuses a Service Task's `resultVariable` today (`work.service.resultVariable`); the service row runs ungated,
// a future-surface probe holding its in-place write to the script's shape before admission widens.
for (const [kind, work, options, ungated] of [["script", script, { scriptTask: "javascript" }, false], ["service", delegated(), {}, true]] as const) {
  test(`a ${kind} instance's result that interrupts the body completes the instance and takes no finish`, () => {
    interrupted(run(looping("parallel", work, options, [], ungated), [
      started([{ name: "flag", value: boolean(false) }, { name: "items", value: integers(1) }]),
      { kind: "effectResult", occurrence: at("H", 1), outcome: { kind: "success", outputs: [{ name: "flag", value: boolean(true) }] } },
    ]), 1, []);
  });
}

// Admission refuses a Multi-Instance Business Rule Task today (`activity.multiInstanceBody`); the step runs ungated, so the
// decision's in-place write is held to the other producers' shape before admission widens.
for (const count of [1, 2]) {
  test(`a decision instance's result that interrupts a body of ${count} completes the instance and takes no finish`, () => {
    const program = looping("parallel", ruleWork({ decision: text("d"), resultVariable: "flag", resultMapping: "singleEntry" }), { businessRuleTask: "decisionTable" },
      [resource([decision("d", table("unique", [], [output("flag", "boolean")], [rule("r1", [], [lit.bool(true)])]))])], true);
    const after = run(program, [started([{ name: "flag", value: boolean(false) }, { name: "items", value: integers(count) }])]);
    const ended = endedIn(after);
    for (const id of ["H#1:element=completed", "H#1:multiInstanceBody=cancelled"]) assert.ok(ended.includes(id), `${id} in ${ended.join()}`);
    assert.ok(!ended.some((entry) => entry.startsWith("H#1:multiInstanceBody=completed")), ended.join());
    // The CIB schedule runs instance 1 to its end before instance 2 begins, so the cancelled body removes instance 2 unbegun.
    const begun = startedIn(after);
    assert.ok(begun.includes("BCE#1:element") && !begun.includes("HE#1:element") && !begun.includes("H#2:element"), begun.join());
    assert.equal((after as unknown as { status: string }).status, "completed");
  });
}

/** `S → H → HE`; `H` a Multi-Instance Call Activity over `items` whose `camunda:out` sets `flag` from the called `cv`,
 * with the interrupting Conditional boundary `BC` on `flag` (`BC → BCE`); the called process is `CS → CU → CE`, `CU` a
 * User Task. */
const calling = (mode: string): Program => program(
  [start("S"), activity("H", callWork({ outputs: [mapping("flag", variable("cv"), "callVariable")] }), { boundaries: [boundary("BC", condition("flag"))], multiInstance: loop({ mode, outputDataItem: null }) }),
    end("HE"), end("BCE"), start("CS"), activity("CU", userWork()), end("CE")],
  [flow("f0", "S", "H"), flow("f1", "H", "HE"), flow("f2", "BC", "BCE"), flow("f3", "CS", "CU"), flow("f4", "CU", "CE")], ["flag", "items"], cibLoop,
  { processes: [{ definition: definitionRef("Called"), children: ["CS", "CU", "CE"], variables: [], executable: true, declarations: [], priorities: { job: null, task: null }, listeners: [] }] });

const answer = (instance: number, cv: boolean): Json => ({
  kind: "command", occurrence: { processInstanceId: `call:1:I:1:H:${instance}`, elementId: "CU", activation: 1 },
  action: { kind: "completeUserTask", values: [{ name: "cv", value: boolean(cv) }] },
});

for (const mode of ["sequential", "parallel"]) {
  for (const final of [false, true]) {
    test(`a ${final ? "last" : "first"} ${mode} Call instance's output that interrupts the body completes the instance and takes none of the loop's continuation`, () => {
      const answers = final ? [answer(1, false), answer(2, true)] : [answer(1, true)];
      const after = run(calling(mode), [started([{ name: "flag", value: boolean(false) }, { name: "items", value: integers(2) }]), ...answers]);
      const instance = final ? 2 : 1;
      const ended = endedIn(after);
      for (const id of [`H#${instance}:element=completed`, "H#1:multiInstanceBody=cancelled"]) assert.ok(ended.includes(id), `${id} in ${ended.join()}`);
      if (!final && mode === "parallel") assert.ok(ended.includes("H#2:element=cancelled"), ended.join());
      assert.ok(!ended.some((entry) => entry.startsWith("H#1:multiInstanceBody=completed")), ended.join());
      const begun = startedIn(after);
      assert.ok(begun.includes("BCE#1:element") && !begun.includes("HE#1:element"), begun.join());
      if (!final && mode === "sequential") assert.ok(!begun.some((entry) => entry.startsWith("H#2")), begun.join());
      // The step's only writes are the called answer and the Call's output: no loop counter follows the output.
      assert.deepEqual(writtenIn(after), ["cv", "flag"]);
      assert.equal((after as unknown as { status: string }).status, "completed");
    });
  }
}

/** The state after each of `stimuli`, each committed. */
function steps(json: Program, stimuli: Json[]): State[] {
  return stimuli.map((_, index) => run(json, stimuli.slice(0, index + 1)));
}

/** The outcome of the last of `stimuli`, every earlier one committed. */
function last(json: Program, stimuli: Json[]): ReturnType<typeof step> {
  const before = run(json, stimuli.slice(0, -1));
  const decoded = stimulusFromJson({ commandId: "last", ...stimuli.at(-1) });
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  return step(json, before, decoded.value[1]);
}

const receiving = { ...cibLoop, localValues: "activityLocals", deliveryVariables: "installs" };

/** `S → H → HE`; `H` a Multi-Instance Receive Task on the Message `M` over `items`, by default with the interrupting
 * Conditional boundary `BC` on `flag` (`BC → BCE`), its closures within the `bounds` given over the defaults. */
const receiver = (mode: string, over: Json = {}, bounded = true, bounds: Json = {}): Program => program(
  [start("S"), activity("H", receiveWork({ messageRef: "M", name: text("M") }),
    { boundaries: bounded ? [boundary("BC", condition("flag"))] : [], multiInstance: loop({ mode, outputDataItem: null, ...over }) }), end("HE"), ...(bounded ? [end("BCE")] : [])],
  [flow("f0", "S", "H"), flow("f1", "H", "HE"), flow("f2", "BC", "BCE")], ["flag", "items"],
  { ...receiving, bounds: { ...(base().options as Json)["bounds"] as Json, ...bounds } });

const deliver = (activation: number, variables: Json[], localVariables: Json[]): Json => ({
  kind: "deliver", occurrence: at("H", activation), trigger: { kind: "message", channel: { kind: "directMessage", messageId: "M" } }, variables,
  localVariables,
});
const scratch = [{ name: "scratch", value: boolean(true) }];
const raised = [{ name: "flag", value: boolean(true) }];

// A Multi-Instance Receive Task's delivery writes its locals into the instance's frame in place, as a loop instance's
// completion locals do, so its completion is the only signal and is offered with them before the loop goes on; queued
// ahead of the completion they failed `queued-write-ahead-of-end`.
for (const mode of ["parallel", "sequential"]) {
  for (const bounded of [true, false]) {
    test(`a ${mode} Receive instance's delivery with a local completes the instance and goes on as one without${bounded ? "" : ", with no boundary"}`, () => {
      const begin = started([{ name: "flag", value: boolean(false) }, { name: "items", value: integers(2) }]);
      const without = steps(receiver(mode, {}, bounded), [begin, deliver(1, [], []), deliver(2, [], [])]);
      const framed = steps(receiver(mode, {}, bounded), [begin, deliver(1, [], scratch), deliver(2, [], scratch)]);
      for (const [index, after] of framed.entries()) {
        const control = without[index]!;
        assert.deepEqual(startedIn(after), startedIn(control));
        assert.deepEqual(endedIn(after), endedIn(control));
        // The same units run: the in-place write takes no unit of its own.
        assert.equal(facts(after).length, facts(control).length);
        assert.deepEqual(writtenIn(after), [...(index === 0 ? [] : ["scratch"]), ...writtenIn(control)]);
      }
      assert.ok(endedIn(framed[2]!).includes("H#1:multiInstanceBody=completed"), endedIn(framed[2]!).join());
      assert.equal((framed[2] as unknown as { status: string }).status, "completed");
    });
  }
  for (const locals of [[], scratch]) {
    test(`a ${mode} Receive instance's delivery whose outward value interrupts the body, with ${locals.length} local, completes the instance and takes no finish`, () => {
      const after = run(receiver(mode), [started([{ name: "flag", value: boolean(false) }, { name: "items", value: integers(1) }]), deliver(1, raised, locals)]);
      const ended = endedIn(after);
      for (const id of ["H#1:element=completed", "H#1:multiInstanceBody=cancelled"]) assert.ok(ended.includes(id), `${id} in ${ended.join()}`);
      assert.ok(!ended.some((entry) => entry.startsWith("H#1:multiInstanceBody=completed")), ended.join());
      assert.deepEqual(startedIn(after), ["BC#1:element", "BCE#1:element"]);
      // The local lands first, in the instance's frame, then the outward value; no counter write follows them.
      assert.deepEqual(writtenIn(after), [...locals.map(({ name }) => name), "flag"]);
      assert.equal((after as unknown as { status: string }).status, "completed");
    });
  }
  // The bounds each closure just fits without a local (scratch measurement, 2026-12-21): the in-place local charges
  // neither a unit nor a scanned entry, so one less of either refuses both alike.
  for (const [values, closureSteps, closureWork] of [[[], mode === "parallel" ? 1 : 2, mode === "parallel" ? 10 : 15], [raised, 5, mode === "parallel" ? 27 : 20]] as const) {
    test(`a ${mode} Receive instance's delivery ${values.length > 0 ? "that interrupts the body " : ""}runs within the closure bounds of one without its local`, () => {
      const begin = started([{ name: "flag", value: boolean(false) }, { name: "items", value: integers(2) }]);
      for (const [bounds, expected] of [[{ closureSteps, closureWork }, true], [{ closureSteps: closureSteps - 1 }, false], [{ closureWork: closureWork - 1 }, false]] as const) {
        for (const locals of [[], scratch]) {
          const before = run(receiver(mode), [begin]);
          const input = stimulusFromJson({ commandId: "c1", ...deliver(1, [...values], locals) });
          assert.ok(input.ok, input.ok ? "" : input.refusal);
          const outcome = step(receiver(mode, {}, true, bounds), before, input.value[1]);
          assert.deepEqual(outcome.ok ? "committed" : outcome.failure, expected ? "committed" : { tag: "unsupported", code: "closure-bound" }, `${JSON.stringify(bounds)} with ${locals.length} local`);
        }
      }
    });
  }
  test(`an asyncAfter ${mode} Receive instance's delivery with a local whose outward value interrupts the body stands no job`, () => {
    const after = run(receiver(mode, { asyncAfter: true }), [started([{ name: "flag", value: boolean(false) }, { name: "items", value: integers(1) }]), deliver(1, raised, scratch)]);
    const ended = endedIn(after);
    for (const id of ["H#1:element=completed", "H#1:multiInstanceBody=cancelled"]) assert.ok(ended.includes(id), `${id} in ${ended.join()}`);
    assert.deepEqual(writtenIn(after), ["scratch", "flag"]);
    assert.equal((after as unknown as { status: string }).status, "completed");
  });
}

/** `S → H → HE`; `H` a Multi-Instance User Task over the String List `items` submitting its output data item `flag` into
 * `results`, with the interrupting Conditional boundary `BC` on `flag` (`BC → BCE`). */
const stringLoop = (mode: string, over: Json = {}): Program => program(
  [start("S"), activity("H", userWork(), { boundaries: [boundary("BC", condition("flag"))],
    multiInstance: loop({ mode, inputDataItem: null, elementVariable: "item", outputDataItem: "flag", outputCollection: "results", ...over }) }), end("HE"), end("BCE")],
  [flow("f0", "S", "H"), flow("f1", "H", "HE"), flow("f2", "BC", "BCE")], ["flag", "items", "results"], cibLoop);
const letters = { kind: "stringList", value: ["a"] };

// An instance's completion the count rejects or refuses stays so when its writes interrupt the body: the check runs on the
// interrupted path too (the multi-instance semantics' Interruption), and only the loop's continuation is skipped.
for (const mode of ["parallel", "sequential"]) {
  for (const flag of [true, false]) {
    test(`a ${mode} String List instance's Boolean output is rejected ${flag ? "though it interrupts" : "when it leaves"} the body`, () => {
      const outcome = last(stringLoop(mode), [started([{ name: "flag", value: boolean(false) }, { name: "items", value: letters }]), submit(1, [{ name: "flag", value: boolean(flag) }])]);
      assert.deepEqual(outcome, { ok: false, failure: { tag: "rejected", code: "instance-output-kind" } });
    });
  }
  test(`an asyncAfter ${mode} String List instance's Boolean output that interrupts the body commits, its check being the job's`, () => {
    const after = run(stringLoop(mode, { asyncAfter: true }), [started([{ name: "flag", value: boolean(false) }, { name: "items", value: letters }]), submit(1, raised)]);
    assert.ok(endedIn(after).includes("H#1:multiInstanceBody=cancelled"), endedIn(after).join());
    assert.equal((after as unknown as { status: string }).status, "completed");
  });
}

/** `S → Q → QE`; the Sub-Process `Q` holds `QS → H → HE`, `H` a String List Multi-Instance User Task as `stringLoop`'s or
 * one over integers without an output, interrupted on `flag` by `Q`'s Conditional boundary `QC` (`QC → QCE`) or by its
 * interrupting Conditional Event Sub-Process `QX` (`QXS → QXSEnd`), under CIB's ending of an interrupted Sub-Process. */
const enclosedLoop = (mode: string, by: string, output: boolean): Program => {
  const elements = [start("S"), scope("Q", "embedded", {}, by === "boundary" ? { boundaries: [boundary("QC", condition("flag"))] } : {}), start("QS", null, [], "Q"),
    activity("H", userWork(), { multiInstance: loop(output ? { mode, inputDataItem: null, elementVariable: "item", outputDataItem: "flag", outputCollection: "results" } : { mode, outputDataItem: null }) }, "Q"),
    end("HE", "none", "Q"), end("QE"), ...(by === "boundary" ? [end("QCE")] : [])];
  const flows = [flow("f0", "S", "Q"), flow("f1", "QS", "H"), flow("f2", "H", "HE"), flow("f3", "Q", "QE")];
  return by === "boundary"
    ? program(elements, [...flows, flow("f4", "QC", "QCE")], ["flag", "items", "results"], { ...cibLoop, interruptedScopeEnd: "completed" })
    : program([...elements, scope("QX", eventSubProcess(condition("flag"), true), {}, {}, "Q"), start("QXS", condition("flag"), [], "QX"), end("QXSEnd", "none", "QX")],
      [...flows, flow("x1", "QXS", "QXSEnd")], ["flag", "items", "results"], { ...cibLoop, interruptedScopeEnd: "completed" });
};

// An enclosing scope's interrupt also ends the loop at the instance's offer: the completion hook still finds the instance's
// run and slot, which the firing only queues to remove, and still checks its output.
for (const by of ["boundary", "eventSubProcess"]) {
  for (const mode of ["parallel", "sequential"]) {
    test(`a ${mode} instance's submission that fires its Sub-Process's interrupting Conditional ${by} ends the loop`, () => {
      const after = run(enclosedLoop(mode, by, false), [started([{ name: "flag", value: boolean(false) }, { name: "items", value: integers(2) }]), submit(1, raised)]);
      assert.ok(endedIn(after).includes("H#1:element=completed") && endedIn(after).includes("H#1:multiInstanceBody=cancelled"), endedIn(after).join());
      assert.ok(!startedIn(after).some((key) => key.startsWith("H#") || key.startsWith("HE#")), startedIn(after).join());
      assert.equal((after as unknown as { status: string }).status, "completed");
    });
    test(`a ${mode} String List instance's Boolean output that fires its Sub-Process's interrupting Conditional ${by} is rejected`, () => {
      const outcome = last(enclosedLoop(mode, by, true), [started([{ name: "flag", value: boolean(false) }, { name: "items", value: letters }]), submit(1, raised)]);
      assert.deepEqual(outcome, { ok: false, failure: { tag: "rejected", code: "instance-output-kind" } });
    });
  }
}

const counting = { kind: "set", name: "nrOfInstances", value: { kind: "integer", value: 42 } };
for (const [profile, options] of [["CIB", cibLoop], ["the scope-chain CIB", { ...cibLoop, scopeChainSubmissionBytes: 16384 }]] as const) {
  for (const mode of ["parallel", "sequential"]) {
    for (const flag of [true, false]) {
      test(`a ${mode} script instance's result that sets a counter is unsupported ${flag ? "though its result interrupts" : "when its result leaves"} the body, under ${profile}`, () => {
        const outcome = last(looping(mode, script, { ...options, scriptTask: "javascript" }), [
          started([{ name: "flag", value: boolean(false) }, { name: "items", value: integers(1) }]),
          { kind: "effectResult", occurrence: at("H", 1), outcome: { kind: "success", operations: [counting], outputs: [{ name: "flag", value: boolean(flag) }] } },
        ]);
        assert.deepEqual(outcome, { ok: false, failure: { tag: "unsupported", code: "multiInstance.resultShadowsInstance" } });
      });
    }
  }
}
