/**
 * Deferred work (R-15): a token that carries an action instead of a position keeps its scope occurrence busy until the
 * closure reaches it, and each action is refused by a code of its own until its producer is built.
 *
 * No admitted model queues one, so a mutant of `Hooks.outflow` puts one in the place of the flow tokens a completed
 * User Task leaves.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

// guard-exception(16): dynamic-only deferred-fire: a mutant Hooks.outflow queues deferred work, refused as deferred-fire,
// deferred-cancel or deferred-place, which no admitted model queues.
import { decodeProgram, hooks, recountBusy, rootScope, step, stimulusFromJson } from "@bpmn-lean/kernel";
import type { Outcome, State } from "@bpmn-lean/kernel";

import { end, flow, scope, start } from "../../kernel/test/admission-refusal-support.ts";
import type { Json } from "../../kernel/test/admission-refusal-support.ts";
import { chain, committedState, complete, instance, parts, userTask } from "../../kernel/test/compensation-support.ts";

type Hooks = typeof hooks;
type Token = State["batchTokens"][number];

/** The registry's hooks, where leaving `A` queues `action` in `A`'s scope occurrence and takes no flow. */
const deferring = (action: Json): Hooks => ({
  ...hooks,
  outflow: (ctx, occurrence, leave, state) => occurrence.element !== "A" ? hooks.outflow(ctx, occurrence, leave, state)
    : { ok: true, value: recountBusy({ ...state, batchTokens: [...state.batchTokens, { tag: "deferred", scope: occurrence.scope, action } as unknown as Token] }) },
});

/** `S -> Sub[SS -> A -> SE] -> B -> E`, every activity but `Sub` a User Task. */
const program = (schedule: string): Json => {
  const body = [start("SS", null, [], "Sub"), userTask("A", null, "Sub"), end("SE", "none", "Sub")];
  return chain([scope("Sub", "embedded"), userTask("B")], "none", parts({ elements: body, flows: [flow("s0", "SS", "A"), flow("s1", "A", "SE")] }), { branchSchedule: schedule });
};

function apply(under: Hooks, json: Json, state: State | null, stimulus: Json): Outcome {
  const [decoded, parsed] = [decodeProgram(json), stimulusFromJson({ commandId: "c", ...stimulus })];
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  assert.ok(parsed.ok, parsed.ok ? "" : parsed.refusal);
  return step(under, decoded.value, state, parsed.value[1]);
}

const started = (under: Hooks, json: Json): State => committedState(apply(under, json, null, { kind: "start", instanceId: instance, variables: [] }));
const completed = (under: Hooks, json: Json): Outcome => apply(under, json, started(under, json), complete("A"));

const item = { occurrence: "I", role: "wait", ordinal: 1 };
const refused: ReadonlyArray<readonly [string, Json]> = [
  ["deferred-fire", { tag: "fire", item, fired: { tag: "timer", logicalTimeMs: 0 }, recheck: true }],
  ["deferred-cancel", { tag: "cancel", target: { tag: "occurrence", occurrence: "I" } }],
  ["deferred-cancel", { tag: "cancel", target: { tag: "element", element: "B" } }],
  ["deferred-place", { tag: "place", site: { tag: "before", element: "B" }, ancestor: null, variables: [], locals: [] }],
];

test("each deferred action is refused by its own code, under either branch schedule", () => {
  for (const schedule of ["orderInvariant", "declarationDepthFirst"]) {
    assert.ok(completed(hooks, program(schedule)).ok);
    for (const [code, action] of refused) {
      assert.deepEqual(completed(deferring(action), program(schedule)), { ok: false, failure: { tag: "unsupported", code } });
    }
  }
});

test("a deferred action keeps its scope occurrence busy", () => {
  const state = started(hooks, program("orderInvariant"));
  const token = { tag: "deferred", scope: rootScope, action: refused[0]![1] } as unknown as Token;
  const held = (tokens: readonly Token[]): unknown => recountBusy({ ...state, batchTokens: tokens }).busyCount;
  assert.notDeepEqual(held([token]), held([]));
  assert.deepEqual(held([token]), held([{ tag: "begin", scope: rootScope, request: {} } as unknown as Token]));
});
