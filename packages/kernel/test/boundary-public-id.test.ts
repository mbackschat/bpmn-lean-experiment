/**
 * A boundary publishes the identifier its author wrote (`Boundary.sourceId`), not its program-unique `id`, as an element
 * publishes `ElementOrigin.sourceId`: a callee copied into another deployment's program renames its boundaries to keep
 * them unique (PC-SCOPE-03), and its waits must still publish the callee's own identifiers. So must the arrivals of its
 * journal, whose flows are renamed alike and hold no authored identifier beside their own (`Host.publicFlow`).
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { decodeProgram, hostView, step, stimulusFromJson } from "./lean-paired.ts";

import { activity, base, boundary, duration, flow, task, userWork, withFlows, withOrigin } from "./admission-refusal-support.ts";
import type { Json } from "./admission-refusal-support.ts";

const handlerEnd: Json = {
  event: {
    header: { id: "EB", origin: { definition: null, sourceId: "EB" }, sourceType: "endEvent", parent: null },
    payload: { role: { throw: { record: "none" } }, placement: "finish", incoming: ["fb"], outgoing: [], alternativeThrows: [], definitionRefs: [], envelope: { asyncBefore: false, asyncAfter: false, exclusive: null, retryCycles: [], inputs: [], outputs: [], priorities: { job: null, task: null }, listeners: [] } },
  },
};

test("a renamed boundary's wait publishes the identifier its author wrote", () => {
  const renamed = boundary("Late@2", duration("PT1M"), { sourceId: "Late", outgoing: ["fb"] });
  const host = task(activity("T", userWork(), { boundaries: [renamed] }))(base());
  const decoded = decodeProgram(withFlows({ ...host, elements: [...(host.elements as Json[]), handlerEnd] }, flow("fb", "Late@2", "EB")));
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  const start = stimulusFromJson({ kind: "start", commandId: "start", instanceId: "I", variables: [] });
  assert.ok(start.ok);
  const started = step(decoded.value, null, start.value[1]);
  assert.ok(started.ok, JSON.stringify(started));
  const elements = hostView(decoded.value, started.value).openWaits.map((wait) => wait.id.element);
  assert.ok(elements.includes("Late"), JSON.stringify(elements));
  assert.ok(!elements.includes("Late@2"), JSON.stringify(elements));
});

test("an arrival at a renamed element publishes the identifier its flow's author wrote", () => {
  const program = base();
  const [start, , end] = program.elements as Json[];
  const { header, payload } = (start as { readonly start: { readonly header: Json; readonly payload: Json } }).start;
  const elements = [{ start: { header, payload: { ...payload, outgoing: ["f1@2"] } } }, withOrigin(activity("T@2", userWork()), { definition: null, sourceId: "T" }), end!];
  const decoded = decodeProgram({ ...program, elements, flows: [flow("f1@2", "S", "T@2"), flow("f2@2", "T@2", "E")] });
  assert.ok(decoded.ok, decoded.ok ? "" : decoded.refusal);
  const begin = stimulusFromJson({ kind: "start", commandId: "start", instanceId: "I", variables: [] });
  assert.ok(begin.ok);
  const started = step(decoded.value, null, begin.value[1]);
  assert.ok(started.ok, JSON.stringify(started));
  const arrivals = hostView(decoded.value, started.value).journal.flatMap(({ cause, element }) => cause.tag === "arrive" ? [[element, cause.flow]] : []);
  assert.deepEqual(arrivals, [["T", "f1"]]);
});
