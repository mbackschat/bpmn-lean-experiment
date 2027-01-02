/**
 * S13 (1): the journal publishes one record per process instance when it begins, its name, its definition, its business
 * key and the Call occurrence that called it, so a host publishes `RuntimeService`'s process-instance relations without
 * the platform constructing an identity. A journal fact, not the state observation: `Called` here begins and ends in the
 * start's closure, so no committed state ever holds it. The root instance's record names neither a definition (the
 * program's own process, as an open wait's `definition` does) nor a caller, and the start's first micro-step journals it.
 * The called instance's own occurrences publish no parent (S13 (2)): its root is its process instance.
 *
 * `Start -> T -> End`, `T` a Call of the process `Called`, whose `CS -> CT -> CE` passes through the manual `CT`.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { runHostView } from "./lean-paired.ts";

import {
  activity, append, base, callWork, definitionRef, end, flow, model, start, task, userWork, variable, wired, withFlows,
  withOptions,
} from "./admission-refusal-support.ts";

type Json = Record<string, any>;

test("a called instance's record names its definition, business key and caller", () => {
  const called = withFlows(
    append(task(activity("T", callWork({ businessKeys: [variable("orderId")] })))(base()),
      start("CS"), activity("CT", "manual", { incoming: [], outgoing: [] }), end("CE")),
    flow("CS_out", "CS", "CT"), flow("CE_in", "CT", "CE"));
  const program = wired(withOptions({
    ...called,
    processes: [{ definition: definitionRef("Called"), children: ["CS", "CT", "CE"], variables: [], executable: true, declarations: [], priorities: { job: null, task: null }, listeners: [] }],
  }, { calledBusinessKey: "evaluated" }));
  const run = runHostView(program, { stimuli: [
    { kind: "start", commandId: "start", instanceId: "I", variables: [{ name: "orderId", value: { kind: "string", value: "ORD-7" } }] },
  ] }) as Json;
  assert.equal((run.hostViews as Json[]).length, 1, JSON.stringify(run.result));
  const journal = (run.hostViews as Json[])[0]!.journal as Json[];
  const records = journal.flatMap((transition) => (transition.instances ?? []) as Json[]);
  assert.deepEqual(records, [{ processInstanceId: "I", definition: null, businessKey: null, caller: null }, {
    processInstanceId: "call:1:I:1:T:1",
    definition: { key: "Called", namespace: null, version: null, versionTag: null, deployment: null, tenant: null, sourceSha256: null },
    businessKey: "ORD-7",
    caller: { processInstanceId: "I", elementId: "T", activation: 1, role: "element" },
  }]);
  const calledStarts = journal.flatMap((transition) => transition.started as Json[])
    .filter((fact) => fact.occurrence.processInstanceId === "call:1:I:1:T:1");
  assert.deepEqual(calledStarts.map((fact) => [fact.occurrence.elementId, fact.parent]), [["CS", null], ["CT", null], ["CE", null]]);
  assert.equal((run.hostViews as Json[])[0]!.status, "completed");
});

test("the root instance's record is the start's first fact and carries its business key", () => {
  const program = wired(model([start("Start"), activity("Review", userWork()), end("End")],
    [flow("To_Review", "Start", "Review"), flow("To_End", "Review", "End")])(base()));
  const run = runHostView(program, { stimuli: [
    { kind: "start", commandId: "start", instanceId: "I", businessKey: "ORD-9", variables: [] },
  ] }) as Json;
  const journal = (run.hostViews as Json[])[0]!.journal as Json[];
  assert.deepEqual(journal[0]!.instances, [{ processInstanceId: "I", definition: null, businessKey: "ORD-9", caller: null }]);
  assert.deepEqual(journal.slice(1).map((transition) => transition.instances), journal.slice(1).map(() => undefined));
});
