/**
 * What a clearing removes is the scope occurrences strictly below the cleared one, read as one key range (`nestedKeys`,
 * DC21) whose walk asks `below` of each key it meets: the proper tails of the key are below it, the key itself, its tails
 * and its siblings are not.
 *
 * The Sub-Processes nest four deep, `A ⊃ B ⊃ C ⊃ D`, `D` waiting in the User Task `W`; `A` also holds `B2`, a sibling of
 * `B` waiting in `Y`, whose key follows `B`'s subtree in key order, so the walk below `B` meets it and must stop there. In
 * `B` a fork reaches `C` and the User Task `X`, after which a Terminate End Event ends `B` (BPMN 2.0.2 §10.5.3): completing
 * `X` clears `C` and `D` and leaves `A`, `B2` and the root. The profile lets a scope occurrence a Terminate End Event ends
 * complete normally (`abnormalScopeEnd`), so `B` leaves by its outflow.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { admit, decodeProgram, step, stimulusFromJson, valuesOf } from "./lean-paired.ts";
import type { Program, State } from "@bpmn-lean/kernel";

import {
  activity, append, base, end, flow, gateway, replace, scope, start, terminateThrow, userWork, withFlows, withOptions, wired,
} from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";

/** An embedded Sub-Process `id` in `parent` with its start and end events; `nestFlows` runs them around `body`. */
const nest = (id: string, parent: string): Json[] =>
  [scope(id, "embedded", {}, {}, parent), start(`${id}S`, null, [], id), end(`${id}E`, "none", id)];
const nestFlows = (id: string, body: string): Json[] => [flow(`${id}1`, `${id}S`, body), flow(`${id}2`, body, `${id}E`)];

function program(): Program {
  const json = withFlows(
    append(replace(base(), "T", scope("A", "embedded")),
      start("AS", null, [], "A"), gateway("AP", "parallel", { outgoing: ["a1", "a2"] }, "A"),
      end("AE", "none", "A"), end("AE2", "none", "A"),
      scope("B", "embedded", {}, {}, "A"), start("BS", null, [], "B"), gateway("BP", "parallel", { outgoing: ["b1", "b2"] }, "B"),
      end("BE", "none", "B"), activity("X", userWork(), {}, "B"), end("BT", terminateThrow, "B"),
      ...nest("C", "B"), ...nest("D", "C"), activity("W", userWork(), {}, "D"),
      ...nest("B2", "A"), activity("Y", userWork(), {}, "B2")),
    flow("f1", "S", "A"), flow("f2", "A", "E"),
    flow("a0", "AS", "AP"), flow("a1", "AP", "B"), flow("a2", "AP", "B2"), flow("a3", "B", "AE"), flow("a4", "B2", "AE2"),
    flow("b0", "BS", "BP"), flow("b1", "BP", "C"), flow("b2", "BP", "X"), flow("b3", "C", "BE"), flow("b4", "X", "BT"),
    ...nestFlows("C", "D"), ...nestFlows("D", "W"), ...nestFlows("B2", "Y"));
  const decoded = decodeProgram(wired(withOptions(json, { abnormalScopeEnd: "completesNormally", interruptedScopeEnd: "completed" })));
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  assert.equal(admit(decoded.value), null);
  return decoded.value;
}

function run(program: Program, state: State | null, json: Json): State {
  const input = stimulusFromJson(json);
  assert.ok(input.ok, input.ok ? "" : input.refusal);
  const outcome = step(program, state, input.value[1]);
  assert.ok(outcome.ok, JSON.stringify(outcome));
  return outcome.value;
}

const begin: Json = { kind: "start", commandId: "start", instanceId: "I", variables: [] };
const completeX: Json = {
  kind: "command", commandId: "complete-X", occurrence: { processInstanceId: "I", elementId: "X", activation: 1 },
  action: { kind: "completeUserTask", values: [] },
};

const keys = (state: State): readonly string[] => valuesOf(state.scopes).map((entry) => entry.id);

test("the scope occurrences of keys four deep stand in key order, a sibling after the subtree before it", () => {
  assert.deepEqual(keys(run(program(), null, begin)), [
    "", "1:A#0/", "1:B#0/1:A#0/", "1:C#0/1:B#0/1:A#0/", "1:D#0/1:C#0/1:B#0/1:A#0/", "2:B2#0/1:A#0/",
  ]);
});

test("ending a scope occurrence clears the ones below it and keeps its parent, its sibling and the root", () => {
  const model = program();
  const ended = run(model, run(model, null, begin), completeX);
  assert.deepEqual(keys(ended), ["", "1:A#0/", "2:B2#0/1:A#0/"]);
  const cancelled = ended.journal.flatMap((transition) => transition.ended)
    .flatMap(([key, terminal]) => terminal === "cancelled" ? [key.element] : []);
  assert.deepEqual(cancelled, ["W", "D", "C"]);
});
