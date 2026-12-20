/**
 * A Multi-Instance loop's item is no input admission may count as always available (BPMN 2.0.2 §10.4.2; third and fourth
 * K5b reviews, B5-B7): a command may delete it (`removeVariables`) at any wait before a Data Input Association reads it,
 * an instance's own `asyncBefore` job included, so the reader may hold, the instance itself where it reads its own item;
 * and a write with `WriteRule.own`, a delivery's locals among them, lands it again whatever `UndeclaredWrite` refuses, so
 * a write may release it. Under `UndeclaredWrite.refused` admission once counted an item no process or Scope declares as
 * present, so it admitted an Event Sub-Process catching a raise that reads it, which the deletion held with carried writes
 * (`held-carried-offers`), a framed reader, which the deletion held begun without its frame (R-49), and a reader whose
 * release no static analysis saw.
 *
 * The witness is `held-loop-item-witness.ts`'s; each run deletes `item` through the waiting User Task `U`, then completes
 * it. The catalog profiles' control is `packages/differential/test/held-loop-item-profiles.test.ts`.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { valuesOf } from "./lean-paired.ts";

import {
  activity, append, base, boundary, end, eventSubProcess, flow, message, refusalOf, scope, start, task, text, userWork, wired,
  withEventSubProcessStart, withFlows, withOptions,
} from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";
import { committedState, driveFrom } from "./compensation-support.ts";
import { looped, named, readsItem, variants, witness } from "./held-loop-item-witness.ts";

const at = (elementId: string, activation = 1): Json => ({ processInstanceId: "I", elementId, activation });
const remove = (elementId: string): Json => ({ kind: "command", occurrence: at(elementId), action: { kind: "removeVariables", names: ["item"] } });
const complete = (elementId: string): Json => ({ kind: "command", occurrence: at(elementId), action: { kind: "completeUserTask", values: [] } });
const items: Json[] = [{ name: "items", value: { kind: "stringList", value: ["a"] } }, { name: "tag", value: { kind: "boolean", value: false } }];

for (const variant of variants) {
  test(`an Event Sub-Process catching a raise and reading its loop's item may hold, so it is refused (${named(variant)})`, () => {
    assert.equal(refusalOf(witness(variant)), "flow.heldFrame");
  });
}

test("the witness's twin without the input is admitted and completes after the same deletion", () => {
  for (const variant of variants) {
    const twin = witness(variant, {}, []);
    assert.equal(refusalOf(twin), null, named(variant));
    assert.equal(committedState(driveFrom(wired(twin), items, remove("U"), complete("U"))).status, "completed", named(variant));
  }
});

test("the witness stays refused where a write may land the item again: under atInstanceRoot or a process declaring it", () => {
  for (const variant of variants) {
    assert.equal(refusalOf(witness(variant, { undeclaredWrite: "atInstanceRoot" })), "flow.heldFrame", named(variant));
    assert.equal(refusalOf({ ...witness(variant), variables: ["items", "tag", "item"] }), "flow.heldFrame", named(variant));
  }
});

// R-49: under `activityLocals` a framed occurrence the deletion holds would stand begun without its frame.
test("under activityLocals and JUEL the witness is refused with or without a code variable", () => {
  const juelLocals = {
    localValues: "activityLocals", evaluator: "juel", multiInstanceCounters: "cibLocals", multiInstanceCount: "javaInt",
    multiInstanceInputFailure: "rollback",
  };
  for (const localValues of ["activityLocals", "outputSet"]) {
    for (const codeVariable of ["tag", null]) {
      const variant = { binding: "dataAssociations", mode: "sequential", kind: "error" };
      assert.equal(refusalOf(witness(variant, { ...juelLocals, localValues }, readsItem, codeVariable)), "flow.heldFrame",
        `${localValues}, ${codeVariable}`);
    }
  }
});

/** `T` a loop around `TS -> U -> R -> TE`, `R` an embedded Sub-Process reading `item` through `inputs`. */
function framedReader(mode: string, inputs: Json[]): Json {
  const json = withFlows(append(task(scope("T", "embedded", {}, { multiInstance: looped("dataAssociations", mode) }))(base()),
    start("TS", null, [], "T"), activity("U", userWork(), {}, "T"), scope("R", "embedded", {}, { inputs }, "T"), end("TE", "none", "T"),
    start("RS", null, [], "R"), activity("RU", userWork(), {}, "R"), end("RE", "none", "R")),
  flow("ts", "TS", "U"), flow("ur", "U", "R"), flow("rt", "R", "TE"), flow("r1", "RS", "RU"), flow("r2", "RU", "RE"));
  return withOptions({ ...json, variables: ["items"] }, { localValues: "activityLocals", multiInstanceInputFailure: "rollback" });
}

test("under activityLocals a Sub-Process in a loop reading the item is framed and may hold, so it is refused", () => {
  for (const mode of ["sequential", "parallel"]) {
    assert.equal(refusalOf(framedReader(mode, readsItem)), "flow.heldFrame", mode);
    assert.equal(refusalOf(framedReader(mode, [])), null, `${mode}: without the input`);
  }
});

/**
 * `T` a looping embedded Sub-Process, `TS -> TU -> TE`, reading its own instance's item through its own Data Input
 * Association, each instance staged behind its own job (`loop.asyncBefore`), which runs after the item is installed.
 */
function stagedOwnReader(mode: string, localValues: string): Json {
  const json = withFlows(append(task(scope("T", "embedded", {}, {
    multiInstance: looped("loopReferences", mode, { asyncBefore: true }), inputs: readsItem,
  }))(base()), start("TS", null, [], "T"), activity("TU", userWork(), {}, "T"), end("TE", "none", "T")),
  flow("a", "TS", "TU"), flow("b", "TU", "TE"));
  return withOptions({ ...json, variables: ["items"] }, {
    localValues, multiInstanceBinding: "loopReferences", multiInstanceInputFailure: "rollback",
  });
}

const runJob: Json = { kind: "timerFire", logicalTimeMs: 0, occurrence: at("T") };

test("a staged instance's own item may be deleted before its own input reads it, so the instance holds", () => {
  for (const mode of ["sequential", "parallel"]) {
    const program = stagedOwnReader(mode, "outputSet");
    assert.equal(refusalOf(program), null, mode);
    const state = committedState(driveFrom(wired(program), items, remove("T"), runJob));
    assert.equal(valuesOf(state.slots.held).length, 1, mode);
    assert.equal(refusalOf(stagedOwnReader(mode, "activityLocals")), "flow.heldFrame", `${mode}: a framed instance that may hold`);
  }
});

// The release half: a write may supply a deleted item again, so a write of its name may release its held reader.
test("a delivery's local on the loop host's boundary supplies a deleted item again and releases its held reader", () => {
  const json = withFlows(append(task(scope("T", "embedded", {}, {
    multiInstance: looped("dataAssociations", "sequential"),
    boundaries: [boundary("B", message({ messageRef: "M", name: text("M") }), { interrupting: false })],
  }))(base()), end("BE"), start("TS", null, [], "T"), activity("U", userWork(), {}, "T"), activity("H", userWork(), { inputs: readsItem }, "T"),
  end("TE", "none", "T")), flow("fb", "B", "BE"), flow("a", "TS", "U"), flow("b", "U", "H"), flow("c", "H", "TE"));
  const program = withOptions({ ...json, variables: ["items"] }, {
    localValues: "activityLocals", deliveryVariables: "installs", multiInstanceInputFailure: "rollback",
  });
  assert.equal(refusalOf(program), null);
  const held = committedState(driveFrom(wired(program), items, remove("U"), complete("U")));
  assert.equal(valuesOf(held.slots.held).length, 1);
  const supplied = committedState(driveFrom(wired(program), items, remove("U"), complete("U"), {
    kind: "deliver", occurrence: at("B"), trigger: { kind: "message", channel: { kind: "directMessage", messageId: "M" } },
    localVariables: [{ name: "item", value: { kind: "string", value: "b" } }],
  }));
  assert.equal(valuesOf(supplied.slots.held).length, 0);
  assert.deepEqual(valuesOf(supplied.openItems).map((item) => item.element).sort(), ["B", "H"]);
});


/**
 * Fourth K5b review, B6: `T` a loop around `TS -> U -> H -> TE`, `H` reading `item` through a Data Input Association,
 * and the non-interrupting Message Event Sub-Process `K` of `T`, whose delivery's locals (`deliveryVariables=installs`)
 * land in the instance's scope occurrence with an `own` write, which `UndeclaredWrite.refused` does not restrict.
 */
function messageResupply(mode: string): Json {
  const json = withFlows(append(task(scope("T", "embedded", {}, { multiInstance: looped("dataAssociations", mode) }))(base()),
    start("TS", null, [], "T"), activity("U", userWork(), {}, "T"), activity("H", userWork(), { inputs: readsItem }, "T"),
    end("TE", "none", "T"), scope("K", eventSubProcess(message({ messageRef: "M", name: text("M") }), false), {}, {}, "T")),
  flow("a", "TS", "U"), flow("b", "U", "H"), flow("c", "H", "TE"));
  return withOptions({ ...withEventSubProcessStart(json, "K"), variables: ["items"] }, {
    branchSchedule: "declarationDepthFirst", deliveryVariables: "installs", multiInstanceInputFailure: "rollback",
  });
}

const again: Json = { kind: "string", value: "again" };
const deliver = (field: string, name = "item"): Json => ({
  kind: "deliver", occurrence: at("KS"), trigger: { kind: "message", channel: { kind: "directMessage", messageId: "M" } },
  [field]: [{ name, value: again }],
});
const heldCount = (outcome: ReturnType<typeof driveFrom>): number => valuesOf(committedState(outcome).slots.held).length;

test("an Event Sub-Process delivery's local supplies a deleted undeclared item again and releases its held reader", () => {
  for (const mode of ["sequential", "parallel"]) {
    const program = wired(messageResupply(mode));
    assert.equal(refusalOf(messageResupply(mode)), null, mode);
    assert.equal(heldCount(driveFrom(program, items, remove("U"), complete("U"))), 1, mode);
    const released = committedState(driveFrom(program, items, remove("U"), complete("U"), deliver("localVariables")));
    assert.equal(valuesOf(released.slots.held).length, 0, mode);
    assert.ok(valuesOf(released.openItems).some((item) => item.element === "H"), mode);
  }
});

test("the delivery controls: another local leaves the reader held, an outward write is refused, and without the deletion nothing holds", () => {
  for (const mode of ["sequential", "parallel"]) {
    const program = wired(messageResupply(mode));
    assert.equal(heldCount(driveFrom(program, items, remove("U"), complete("U"), deliver("localVariables", "other"))), 1, mode);
    const outward = driveFrom(program, items, remove("U"), complete("U"), deliver("variables"));
    assert.ok(!outward.ok && JSON.stringify(outward.failure).includes("undeclared-write"), mode);
    assert.equal(heldCount(driveFrom(program, items, complete("U"), deliver("localVariables"))), 0, mode);
    const overwrite: Json = { kind: "command", occurrence: at("U"), action: { kind: "setVariables", values: [{ name: "item", value: again }] } };
    assert.equal(heldCount(driveFrom(program, items, overwrite, complete("U"))), 0, mode);
  }
});

// Fourth K5b review, B7: the element's own instance item, deleted through the staged instance before its job runs, holds
// the instance itself, framed under activityLocals with no catcher in the model.
test("a framed staged instance reading its own item is refused under either undeclaredWrite, in both modes", () => {
  for (const mode of ["sequential", "parallel"]) {
    for (const undeclaredWrite of ["refused", "atInstanceRoot"]) {
      assert.equal(refusalOf(withOptions(stagedOwnReader(mode, "activityLocals"), { evaluator: "simpleBoolean", undeclaredWrite })), "flow.heldFrame",
        `${mode}, ${undeclaredWrite}`);
    }
  }
});

test("the unframed staged instance's controls: without the deletion or after an overwrite it begins, not held", () => {
  const overwrite: Json = { kind: "command", occurrence: at("T"), action: { kind: "setVariables", values: [{ name: "item", value: again }] } };
  for (const mode of ["sequential", "parallel"]) {
    const program = wired(stagedOwnReader(mode, "outputSet"));
    assert.equal(heldCount(driveFrom(program, items, runJob)), 0, mode);
    assert.equal(heldCount(driveFrom(program, items, overwrite, runJob)), 0, mode);
  }
});
