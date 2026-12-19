/**
 * Concurrent compensable completions and concurrent Calls commit the same state whichever order the closure runs them in
 * (DC13, K5b's settle-agreement): a retained compensation record sits under its completion position and a called
 * instance under its root scope occurrence, and the commit numbers both in the structural order of the units that issued
 * them, never in the order the units ran. Each program forks two branches that both run in the start's closure; the
 * schedule that always takes the first enabled unit and the one that always takes the last run them in opposite orders.
 * Both cases commit different states when a record or an instance is appended in run order (checked 2026-12-09 against
 * the list form this file's change replaced).
 * The journal lists transitions in run order and is compared as a multiset, as K3's sweep compares it.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import {
  activity, base, callWork, definitionRef, end, flow, gateway, start, userWork, wired,
} from "../../kernel/test/admission-refusal-support.ts";
import type { Json } from "../../kernel/test/admission-refusal-support.ts";
import { handlerTask } from "../../kernel/test/compensation-support.ts";
import { outcomeUnder, programOf } from "./schedule-oracle.ts";

/** `S -> F -> A, B -> J -> W`: `A` and `B` run in one closure; `W` waits. */
function forked(branches: Json[], extra: Json[], extraFlows: Json[], over: Json = {}): Json {
  return wired({
    ...base(),
    elements: [start("S"), gateway("F", "parallel"), ...branches, gateway("J", "parallel"), activity("W", userWork()), ...extra],
    flows: [flow("f0", "S", "F"), ...["A", "B"].flatMap((id) => [flow(`in${id}`, "F", id), flow(`out${id}`, id, "J")]),
      flow("fw", "J", "W"), ...extraFlows],
    ...over,
  });
}

/** A value with every keyed family's tree read as its entries in key order and the journal as a multiset. */
function canonical(value: unknown): unknown {
  if (Array.isArray(value)) return value.map(canonical);
  if (value === null || typeof value !== "object") return value;
  const entries = Object.entries(value);
  const keys = entries.map(([key]) => key).sort().join(",");
  if (keys === "height,key,left,right,value" || keys === "key,left,right,value") {
    const found: unknown[] = [];
    const walk = (at: unknown): void => {
      if (at === null) return;
      const node = at as Readonly<{ key: unknown; value: unknown; left: unknown; right: unknown }>;
      walk(node.left);
      found.push([canonical(node.key), canonical(node.value)]);
      walk(node.right);
    };
    walk(value);
    return { entries: found };
  }
  return Object.fromEntries(entries.map(([key, inner]) => [key, key === "journal" && Array.isArray(inner)
    ? inner.map((entry) => JSON.stringify(canonical(entry))).sort() : canonical(inner)]));
}

/** The committed state of starting `json`'s instance under the pick `pick`, canonical, and how many choices it made. */
function committed(json: Json, pick: (options: number) => number): readonly [unknown, number] {
  let choices = 0;
  const outcome = outcomeUnder(programOf(json), [{ kind: "start", instanceId: "I", variables: [] }], (options) => {
    if (options > 1) choices += 1;
    return pick(options);
  });
  assert.ok(outcome.ok, JSON.stringify(outcome));
  return [canonical(outcome.value), choices];
}

/** The two schedules' committed states agree, and the schedules chose, so they ran the branches in opposite orders. */
function agrees(json: Json): void {
  const [first, firstChoices] = committed(json, () => 0);
  const [last, lastChoices] = committed(json, (options) => options - 1);
  assert.ok(firstChoices > 0 && lastChoices > 0, "the closure offered a choice");
  assert.deepEqual(last, first);
}

test("two compensable Manual Tasks completing in one closure commit the same state under either order", () => {
  agrees(forked(["A", "B"].map((id) => activity(id, "manual", { compensationHandlers: [`H${id}`] })),
    ["A", "B"].map((id) => handlerTask(`H${id}`)), []));
});

test("two Calls entered in one closure commit the same state under either order", () => {
  agrees(forked(["A", "B"].map((id) => activity(id, callWork())), [start("CS"), activity("CU", userWork()), end("CE")],
    [flow("c0", "CS", "CU"), flow("c1", "CU", "CE")],
    { processes: [{ definition: definitionRef("Called"), children: ["CS", "CU", "CE"], variables: [], executable: true, declarations: [], priorities: { job: null, task: null }, listeners: [] }] }));
});
