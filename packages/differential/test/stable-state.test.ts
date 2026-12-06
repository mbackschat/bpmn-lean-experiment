import assert from "node:assert/strict";
import { test } from "node:test";

import { unstableFinalState, type HostViewJson } from "./stable-state.ts";

const occurrence = (elementId: string, role = "element") => ({ processInstanceId: "I", elementId, activation: 1, role });
const started = (elementId: string, sourceType: string, role = "element") => ({ occurrence: occurrence(elementId, role), sourceType });
const view = (journal: HostViewJson["journal"], status = "running", openWaits: unknown[] = []): HostViewJson => ({ status, openWaits, journal });

test("a final state that ended or waits is stable", () => {
  assert.equal(unstableFinalState([view([], "completed")]), null);
  assert.equal(unstableFinalState([view([{ started: [started("T", "userTask")], ended: [] }], "running", [{}])]), null);
  assert.equal(unstableFinalState([]), null);
});

test("a held occurrence and a parked join arrival, beside their containers, are stable leftovers", () => {
  const held = view([{ started: [started("T", "userTask")], ended: [], ready: [occurrence("T")] }]);
  assert.equal(unstableFinalState([held]), null);
  // The leftover is folded over every view: the join's arrival began one input before the last view.
  const parked = [
    view([{ started: [started("Sub", "subProcess"), started("Join", "parallelGateway"), started("A", "userTask")], ended: [] }], "running", [{}]),
    view([{ started: [], ended: [{ occurrence: occurrence("A") }] }]),
  ];
  assert.equal(unstableFinalState(parked), null);
});

test("a task begun without its open wait, a dropped completion and a lone container are unstable", () => {
  assert.match(unstableFinalState([view([{ started: [started("T", "userTask")], ended: [] }])]) ?? "", /leaving I\/T#1\/element \(userTask\)/u);
  assert.match(unstableFinalState([view([{ started: [started("T", "userTask")], ended: [{ occurrence: occurrence("T") }] }])]) ?? "",
    /nothing started left/u);
  assert.match(unstableFinalState([view([{ started: [started("Sub", "subProcess"), started("B", "userTask", "multiInstanceBody")], ended: [] }])]) ?? "",
    /only containers/u);
});
