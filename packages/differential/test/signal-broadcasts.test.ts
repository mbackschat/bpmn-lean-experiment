/**
 * The batches of Signal resumptions admission compares (`broadcasts` in `admission/flow/closure.ts`): one per Signal the
 * subscriptions catch, whatever order they are listed in. Read from the kernel's built module, since a subscription that
 * names no Signal is refused before any check that reads batches, so no admission answer shows how it is batched.
 */
import assert from "node:assert/strict";
import path from "node:path";
import { test } from "node:test";


import type * as Walk from "../../kernel/src/admission/flow/closure.ts";
import { base, catchEvent, qName, signal, wired } from "../../kernel/test/admission-refusal-support.ts";
import { decodeProgram } from "../../kernel/test/lean-paired.ts";
import type { Json } from "../../kernel/test/admission-refusal-support.ts";
import { projectRoot } from "./pipeline-target-support.ts";

// guard-exception(16): lean-law Kernel.Admission.Flow.broadcasts: the internal function, read from the built kernel;
// signal-subscriptions/event-subprocess-modes drives it end to end in the paired corpus.
const { broadcasts, catching, signalled } = await import(path.join(projectRoot, "packages/kernel/dist/admission/flow/closure.js")) as typeof Walk;

/** The batches of one catch Event per entry of `names`, each shown by the Signal it names, `null` for none. */
const batchesOf = (names: readonly (string | null)[]): (string | null)[][] => {
  const trigger = (name: string | null): Json =>
    ({ signal: { payload: { ...(signal().signal as { payload: Json }).payload, signalRef: name === null ? null : qName(name) } } });
  const decoded = decodeProgram(wired({ ...base(), elements: names.map((name, at) => catchEvent(`C${String(at)}`, trigger(name))), flows: [] }));
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  const wakes = decoded.value.elements.flatMap((element) => catching(signalled, element));
  assert.equal(wakes.length, names.length);
  return broadcasts(decoded.value, wakes).map(([, batch]) => batch.map((visit) => names[wakes.indexOf(visit)] ?? null));
};

test("a batch holds the subscriptions to one Signal, in whatever order they are listed", () => {
  assert.deepEqual(batchesOf(["One", "Two", "One"]), [["One", "One"], ["Two"]]);
  assert.deepEqual(batchesOf([null, "One", "Two", "One"]), [[null], ["One", "One"], ["Two"]]);
  assert.deepEqual(batchesOf(["One", null, "Two", null]), [["One"], [null, null], ["Two"]]);
});
