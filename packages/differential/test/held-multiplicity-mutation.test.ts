/**
 * The seeded witness of the held-record creation law (`docs/REWRITE-2-PROPOSAL.md`, "Collections preserve multiplicity"):
 * holding an occurrence that is not held adds exactly one held entry (`Laws.Hooks.hold_size`), and every begin hands its
 * arrival an occurrence no held entry names (`Laws.Step.begin_unheld`). A held occurrence publishes no open wait and has
 * no CIB counterpart (CIB never holds an unavailable InputSet), so the oracle is the `State`: each hold appends its
 * occurrence's key to the micro-step's Ready list and puts one held entry (`Laws.Hooks.hold_ready`), so the held entries
 * a committed input adds are as many as the Ready keys its journal publishes. The mutant wraps one hook, so it stays
 * outside the kernel's modules.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

// guard-exception(16): harness: a seeded mutant that drops a held unit tests that the size law notices lost multiplicity.
import { decodeProgram, heldList, hooks, step, stimulusFromJson } from "@bpmn-lean/kernel";
import type { State } from "@bpmn-lean/kernel";

import { activity, base, end, flow, gateway, mapping, start, userWork, variable, wired } from "../../kernel/test/admission-refusal-support.ts";

type Hooks = typeof hooks;

/** A Data Input whose association reads the unset `missing`, so the InputSet is unavailable. */
const unavailable = [mapping("context", variable("missing"), "dataAssociation")];

/** `S -> P`, a Parallel fork into the User Tasks `A` and `B`, both held at arrival. */
const program = wired({
  ...base(),
  elements: [
    start("S"), gateway("P", "parallel"), activity("A", userWork(), { inputs: unavailable }),
    activity("B", userWork(), { inputs: unavailable }), end("EA"), end("EB"),
  ],
  flows: [flow("f", "S", "P"), flow("a", "P", "A"), flow("b", "P", "B"), flow("ea", "A", "EA"), flow("eb", "B", "EB")],
});

/** The state a start of `program` commits under `under`. */
function started(under: Hooks): State {
  const decoded = decodeProgram(program);
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  const parsed = stimulusFromJson({ commandId: "c0", kind: "start", instanceId: "I", variables: [] });
  assert.ok(parsed.ok, parsed.ok ? "" : parsed.refusal);
  const outcome = step(under, decoded.value, null, parsed.value[1]);
  assert.ok(outcome.ok, JSON.stringify(outcome));
  return outcome.value;
}

/** The size law over one committed start: the held entries it adds against the Ready keys its journal publishes. */
function law(under: Hooks): void {
  const state = started(under);
  const ready = state.journal.flatMap((transition) => transition.ready).length;
  assert.equal(ready, 2, "both arrivals are held");
  assert.equal(heldList(state.slots.held).length, ready, "each hold adds one held entry");
}

test("a hold that reuses a held occurrence's identity breaks the held entries' size law", () => {
  // The keyed-container form of lost multiplicity: the second arrival is handed the identity of the occurrence already
  // held, so its hold overwrites that entry instead of adding its own. The real begin never does this: it hands over an
  // occurrence no held entry names (`begin_unheld`).
  const reused: Hooks = {
    ...hooks,
    enterActivity: (ctx, header, payload, occurrence, state) => {
      const standing = heldList(state.slots.held).find((entry) => entry.occurrence !== occurrence.id);
      return hooks.enterActivity(ctx, header, payload,
        standing === undefined ? occurrence : { ...occurrence, id: standing.occurrence }, state);
    },
  };
  law(hooks);
  assert.throws(() => law(reused), /each hold adds one held entry/u);
});
