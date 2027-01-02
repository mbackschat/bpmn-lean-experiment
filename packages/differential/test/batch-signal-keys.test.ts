/**
 * A signal queued under a group root (DC30) is queued by whichever unit of its group the schedule runs last, so
 * `queueBatch` gives it no place in that unit's batch: the signals behind it keep the keys they have without it, and a
 * closure's keys do not depend on the order its units ran in. `queueBatch` sits behind the kernel's entry point, so the
 * test reads the built module as the checked-cache build does.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import type { ElementId } from "../../kernel/src/il/types.ts";
import type { Signal, State, UnitKey } from "../../kernel/src/state.ts";
import { state as kernel } from "./checked-cache-kernel.ts";

const unit = kernel.unitRoot({ tag: kernel.UnitRootTag.Input });
const empty: State = kernel.initial("i", []);
const scope = kernel.orderedEntries(empty.scopes)[0]![0];
const root = kernel.unitRoot({ tag: kernel.UnitRootTag.Finish, scope, element: "body" as ElementId, ordinal: 0 });
const named = (name: string): Signal =>
  ({ tag: kernel.SignalTag.Remove, scope, names: [name], source: { tag: kernel.WriteSourceTag.Command } });

/** The queue's keys with the name each one's signal removes, the signal `grouped` keyed under `root`. */
function queued(names: readonly string[], grouped: string | null): (readonly [UnitKey, string])[] {
  const batched = names.reduce((state, name) => kernel.signal(state, named(name)), empty);
  const moved = kernel.queueBatch(batched, unit, (index) => names[index] === grouped ? root : null);
  return kernel.orderedEntries(moved.queuedSignals).map(([key, signal]) => {
    assert.equal(signal.tag, kernel.SignalTag.Remove);
    return [key, signal.tag === kernel.SignalTag.Remove ? signal.names.join() : ""];
  });
}

for (const names of [["ready", "a", "b"], ["a", "ready", "b"], ["a", "b", "ready"]]) {
  test(`a grouped signal at place ${String(names.indexOf("ready"))} leaves the others the keys they have without it`, () => {
    const beside = queued(names, "ready");
    assert.deepEqual(beside.filter(([, name]) => name !== "ready"), queued(["a", "b"], null));
    assert.deepEqual(beside.filter(([, name]) => name === "ready"), [[root, "ready"]]);
  });
}
