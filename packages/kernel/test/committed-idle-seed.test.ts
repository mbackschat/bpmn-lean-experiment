/**
 * A committed state's idle index (`Laws.State.IdleTracked`, `Step.idleSeed`): every commit leaves its idle scope
 * occurrences other than the root and the frames in `State.idleSeed`, the seed unit's reports of Lean's `State.idled`,
 * which the next input's closure starts its idle index from instead of a pass over the scope occurrences
 * (`IdleRanked.seeded`). A frame is idle as long as its occurrence waits and no idle check completes one, so naming it
 * would have each input pass over every waiting occurrence's.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { entriesOf, rootScope } from "./lean-paired.ts";
import type { State } from "@bpmn-lean/kernel";

import type { Json } from "./admission-refusal-support.ts";
import { activity, base, end, flow, gateway, literalValue, loop, mapping, start, userWork, variable, wired } from "./admission-refusal-support.ts";
import { committedState, compensateAll, complete, driveFrom, handlerTask, userTask } from "./compensation-support.ts";

/** The idle scope occurrences other than the root that are or are not frames, read off the scope occurrences and the busy index. */
function idleScopes(state: State, frame: boolean): string[] {
  const busy = new Set(entriesOf(state.busyCount as never).map(([key]) => key as string));
  return entriesOf(state.scopes as never).filter(([key, entry]) =>
    key !== rootScope && !busy.has(key as string) && (entry as { frame: boolean }).frame === frame).map(([key]) => key as string);
}

const seeded = (state: State): string[] => entriesOf(state.idleSeed as never).map(([key]) => key as string);

test("every commit leaves exactly its idle scope occurrences other than the root and the frames in the committed idle index", () => {
  // `B` reads `y` into a local when it begins, so a frame of `B`'s stands idle while `B` waits (S13k's witness,
  // from `compensation-order.test.ts`). The first of `M`'s two parallel instances completes in a closure that issues
  // nothing, so that commit writes the index itself (`orderJournal`) where every other one rescans it (`renameState`).
  const program = wired({
    ...base(),
    variables: ["items", "x", "y", "z"],
    elements: [
      start("S"), gateway("P", "parallel"),
      activity("A", userWork(), { compensationHandlers: ["HA"], outputs: [mapping("x", literalValue({ kind: "string", value: "a" }))] }),
      activity("B", userWork(), { compensationHandlers: ["HB"], inputs: [mapping("z", variable("y"))] }),
      activity("M", userWork(), { multiInstance: loop() }), end("EM"),
      end("EA"), end("EB"), userTask("X"), end("E", compensateAll), handlerTask("HA"), handlerTask("HB"),
    ],
    flows: [
      flow("s0", "S", "P"), flow("pA", "P", "A"), flow("eA", "A", "EA"), flow("pB", "P", "B"), flow("eB", "B", "EB"),
      flow("pM", "P", "M"), flow("eM", "M", "EM"), flow("x0", "P", "X"), flow("x1", "X", "E"),
    ],
  });
  const items = { kind: "list", value: ["i", "j"].map((value) => ({ kind: "string", value })) };
  const bound = [{ name: "items", value: items }, ...["x", "y"].map((name) => ({ name, value: { kind: "string", value: name } }))];
  const result: [string, Json][] = [["result", { kind: "string", value: "r" }]];
  const stimuli = [complete("M", 1, result), complete("M", 2, result), complete("A"), complete("B"), complete("X"), complete("HA"), complete("HB")];
  const committed = stimuli.map((_, count) => committedState(driveFrom(program, bound, ...stimuli.slice(0, count))));
  for (const state of committed) assert.deepEqual(seeded(state), idleScopes(state, false));
  // Some commit leaves an idle frame out: without one the clause would hold of an index that names frames too.
  assert.ok(committed.some((state) => idleScopes(state, true).length > 0));
});
