/**
 * A write whose Conditional firing interrupts the host its own writer is ending, under the CIB schedule
 * (`declarationDepthFirst`). An external task worker's report whose error definition holds raises with its variables
 * carried to the catcher's begin (CIB-EXT-0066, CIB-EXT-0028): the Error catch wins and the interrupting Conditional
 * boundary the catch removes never fires. Queued ahead of the raise, the write fired that boundary, which queued its
 * host's cancel behind the raise that removed the host (`queued-work-occurrence-gone`).
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { decodeProgram, step, stimulusFromJson } from "./lean-paired.ts";
import type { Program, State } from "./lean-paired.ts";

import { activity, base, boundary, end, errorTrigger, externalWork, flow, scope, serviceWork, start, wired, withOptions } from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";

const condition = (name: string): Json =>
  ({ condition: { payload: { condition: { juel: { nodes: [{ identifier: { name } }] } }, variableName: null, variableEvents: [] } } });

const cibWorker = { evaluator: "juel", errorPathOutputs: "mapped", undeclaredWrite: "atInstanceRoot", localValues: "activityLocals", technicalFailure: "incident", branchSchedule: "declarationDepthFirst" };
const definition = (code: string, name: string): Json => ({ errorRef: "Err", code, expression: { variable: { name } }, codeVariable: null, messageVariable: null });

function program(elements: Json[], flows: Json[], variables: string[], options: Json): Program {
  const decoded = decodeProgram(wired(withOptions({ ...base(), variables, elements, flows }, options)));
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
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

const boolean = (value: boolean): Json => ({ kind: "boolean", value });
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
