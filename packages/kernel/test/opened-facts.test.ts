/**
 * The journal holds every open item a closure adds (R-33): the occurrence it waits for and its detail as it opened, so a
 * wait the same closure also closes is not lost, for which CIB writes a task, job-log or incident row
 * (`DefaultHistoryEventProducer.java:1042-1166`). The runner shows them as `opened` beside each host view; the host's
 * journal does not carry them (`Host.publishedOpened`).
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { decodeProgram, runStimuli } from "./lean-paired.ts";

import { activity, base, boundary, duration, end, flow, gateway, model, start, terminateThrow, userWork, wired } from "./admission-refusal-support.ts";
import { chain, complete, instance, parts } from "./compensation-support.ts";

type Json = Record<string, any>;

/** Each input's opened items as `element#activation role kind`, its open waits' elements and its journal's ended elements. */
function run(program: Json, ...stimuli: Json[]): Json[] {
  const decoded = decodeProgram(program);
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  const all = [{ kind: "start", instanceId: instance, variables: [] }, ...stimuli].map((stimulus, index) => ({ commandId: `c${index}`, ...stimulus }));
  const shown = runStimuli(decoded.value, all) as Json;
  const views = shown.hostViews as Json[];
  assert.equal(views.length, all.length, JSON.stringify(shown.result));
  return views.map((view) => {
    for (const transition of view.journal as Json[]) assert.equal(transition.opened, undefined);
    return {
      opened: ((view.opened ?? []) as Json[]).map((fact) => `${fact.occurrence.elementId}#${fact.occurrence.activation} ${fact.detail.kind}`),
      open: (view.openWaits as Json[]).map((wait) => wait.id.elementId),
      ended: (view.journal as Json[]).flatMap((transition) => (transition.ended as Json[]).map((fact) => `${fact.occurrence.elementId} ${fact.terminal}`)),
    };
  });
}

test("an Activity's wait and its boundary's subscription are recorded as they open, and by no later input", () => {
  const program = chain([activity("A", userWork(), { boundaries: [boundary("B", duration("PT1M"), { outgoing: [] })] })], "none", parts());
  const [begun, completed] = run(program, complete("A"));
  assert.deepEqual([...begun!.opened].sort(), ["A#1 userTask", "B#1 timer"]);
  assert.deepEqual(completed!.opened, []);
});

test("a wait opened and closed in one closure is recorded", () => {
  const program = wired(model([start("S"), gateway("G", "parallel"), activity("A", userWork()), end("N"), end("X", terminateThrow)],
    [flow("f0", "S", "G"), flow("f1", "G", "A"), flow("f2", "G", "X"), flow("f3", "A", "N")])(base() as Json) as Json) as Json;
  const [begun] = run(program);
  assert.deepEqual(begun!.opened, ["A#1 userTask"]);
  assert.deepEqual(begun!.open, []);
  assert.ok((begun!.ended as string[]).some((fact) => fact.startsWith("A ")), JSON.stringify(begun));
});
