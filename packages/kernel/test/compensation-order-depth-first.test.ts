/**
 * The order of records completed in one closure under `BranchSchedule.declarationDepthFirst` (DC13, CIB-OP-0016): the
 * order they completed in, which each record keeps as its completion's place in the closure's run order
 * (`Compensable.rank`), not the breadth-first order of the units that completed them. The witness with CIB evidence is
 * `scenarios/open-rows/compensation-order-and-multiplicity` (`depth-first-completion`).
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { activity, base, end, flow, gateway, refusalOf, scope, start, wired } from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";
import { compensateAll, complete, driveFrom, handlerTask, userTask, waiting } from "./compensation-support.ts";

/** A non-waiting Sub-Process `id` running `<id>S -> <id>T -> <id>E` (a Manual Task), compensable by `H<id>` beside it. */
const quick = (id: string): [Json[], Json[]] => [[
  scope(id, "embedded", {}, { compensationHandlers: [`H${id}`] }), start(`${id}S`, null, [], id),
  activity(`${id}T`, "manual", {}, id), end(`${id}E`, "none", id), handlerTask(`H${id}`),
], [flow(`${id}0`, `${id}S`, `${id}T`), flow(`${id}1`, `${id}T`, `${id}E`)]];

/**
 * `S -> F`, a Parallel fork declaring the branch `A -> A2 -> J` first and `B -> J` second; `J -> W -> E`, `E`
 * compensating every record. Depth first, `A2` completes before `B` though its unit lies deeper, where a breadth-first
 * order of units would place `B` first. The Sub-Processes' footprints meet, so §13.5.5's data clause orders the pair
 * by completion: the later one's handler runs first.
 */
function depthFirst(): Json {
  const [a2, a2Flows] = quick("A2");
  const [b, bFlows] = quick("B");
  const json = wired({
    ...base(),
    options: { ...(base().options as Json), branchSchedule: "declarationDepthFirst" },
    elements: [start("S"), gateway("F", "parallel"), activity("A", "manual"), ...a2, ...b, gateway("J", "parallel"),
      userTask("W"), end("E", compensateAll)],
    flows: [flow("s0", "S", "F"), flow("fa", "F", "A"), flow("fb", "F", "B"), flow("a0", "A", "A2"), flow("a1", "A2", "J"),
      flow("b0", "B", "J"), flow("j0", "J", "W"), flow("w0", "W", "E"), ...a2Flows, ...bFlows],
  });
  assert.equal(refusalOf(json, true), null, "the witness is admitted");
  return json;
}

test("records of one depth-first closure keep the order they completed in, not the breadth order of their units", () => {
  assert.deepEqual(waiting(driveFrom(depthFirst(), [], complete("W"))), ["HB"]);
  assert.deepEqual(waiting(driveFrom(depthFirst(), [], complete("W"), complete("HB"))), ["HA2"]);
});
