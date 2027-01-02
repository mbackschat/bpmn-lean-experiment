/**
 * The publication the host derives from the kernel journal: one revision per micro-step, an execution batch and a
 * flow-node-occurrence batch for each committed input, or several pairs of them for a long one, the cursor that carries numbering across Continue-As-New, and the
 * page a reader gets for a revision the current Run still retains or no longer does.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import * as views from "./fixtures/host-views.ts";
import { firstDisagreement } from "./large-values.ts";

const publication = await import(new URL("../dist/publication.js", import.meta.url).href) as
  typeof import("../src/publication.ts");
const { canonicalBytes, chainCapacity } = await import(new URL("../dist/capacity.js", import.meta.url).href) as
  typeof import("../src/capacity.ts");

test("a committed input's journal becomes consecutive revisions with role = cause and the started fact's source type", () => {
  const log = publication.appendJournal(publication.openLog(publication.initialCursor), "start", views.effectOpen.journal);
  assert.deepEqual(log.execution, [{
    commandId: "start",
    fromRevision: 0,
    throughRevision: 3,
    transitions: [
      { revision: 1, role: { kind: "input", input: "start" }, element: "StartEvent_1", sourceType: "startEvent" },
      { revision: 2, role: { kind: "signal", signal: "release" }, element: null, sourceType: null },
      { revision: 3, role: { kind: "arrive", flow: "Flow_StartToTask" }, element: "Task_Probe", sourceType: "task" },
    ],
  }]);
  assert.deepEqual(log.occurrences, [{
    commandId: "start",
    fromRevision: 0,
    throughRevision: 3,
    transitions: [
      {
        revision: 1, started: views.effectOpen.journal[0]!.started, ended: views.effectOpen.journal[0]!.ended,
        instances: views.effectOpen.journal[0]!.instances,
      },
      { revision: 3, started: views.effectOpen.journal[2]!.started, ended: [] },
    ],
  }]);
  assert.equal(log.cursor.revision, 3);
});

test("a held occurrence's Ready list is carried into its occurrence transition, even on a step that starts nothing (PD2)", () => {
  const task = { processInstanceId: views.instance, elementId: "Task_Probe", activation: 1, role: "element" };
  const earlier = { ...task, activation: 2 };
  const log = publication.appendJournal(publication.openLog(publication.initialCursor), "start", [
    { cause: { kind: "input", input: "start" }, element: "Task_Probe", started: [{ occurrence: task, parent: null, sourceType: "userTask" }], ended: [], ready: [task] },
    { cause: { kind: "signal", signal: "release" }, element: null, started: [], ended: [], ready: [earlier] },
  ]);
  assert.deepEqual(log.occurrences[0]!.transitions, [
    { revision: 1, started: [{ occurrence: task, parent: null, sourceType: "userTask" }], ended: [], ready: [task] },
    { revision: 2, started: [], ended: [], ready: [earlier] },
  ]);
});

test("a dropped firing is carried into its occurrence transition, on a step that starts nothing", () => {
  const boundary = { processInstanceId: views.instance, elementId: "Boundary_Probe", activation: 1, role: "element" };
  const dropped = [{ occurrence: boundary, interruptedBy: { ...boundary, elementId: "Boundary_Stop" } }];
  const log = publication.appendJournal(publication.openLog(publication.initialCursor), "update", [
    { cause: { kind: "signal", signal: "write" }, element: null, started: [], ended: [], dropped },
  ]);
  assert.deepEqual(log.occurrences[0]!.transitions, [{ revision: 1, started: [], ended: [], dropped }]);
});

test("a released occurrence's activated list is carried into its occurrence transition, even on a step that starts nothing", () => {
  const task = { processInstanceId: views.instance, elementId: "Task_Probe", activation: 1, role: "element" };
  const log = publication.appendJournal(publication.openLog(publication.initialCursor), "update", [
    { cause: { kind: "input", input: "setVariables" }, element: null, started: [], ended: [] },
    { cause: { kind: "signal", signal: "release" }, element: "Task_Probe", started: [], ended: [], activated: [task] },
  ]);
  assert.deepEqual(log.occurrences[0]!.transitions, [{ revision: 2, started: [], ended: [], activated: [task] }]);
});

test("a micro-step that begins a process instance publishes its record, even when it starts no occurrence (S13)", () => {
  const call = { processInstanceId: views.instance, elementId: "Call", activation: 1, role: "element" };
  const record = {
    processInstanceId: "call:1:Instance_1:1:Call:1",
    definition: { key: "Called", namespace: null, version: null, versionTag: null, deployment: null, tenant: null, sourceSha256: null },
    businessKey: "B-1",
    caller: call,
  };
  const log = publication.appendJournal(publication.openLog(publication.initialCursor), "enter", [
    { cause: { kind: "input", input: "command" }, element: null, started: [], ended: [] },
    { cause: { kind: "signal", signal: "release" }, element: null, started: [], ended: [], instances: [record] },
  ]);
  assert.deepEqual(log.occurrences[0]!.transitions, [{ revision: 2, started: [], ended: [], instances: [record] }]);
});

test("an element that began in an earlier input keeps the source type its start recorded", () => {
  const started = publication.appendJournal(publication.openLog(publication.initialCursor), "start", views.effectOpen.journal);
  const revisit = publication.appendJournal(started, "again", [
    { cause: { kind: "arrive", flow: "Flow_Again" }, element: "Task_Probe", started: [], ended: [] },
  ]);
  assert.equal(revisit.execution[1]!.transitions[0]!.sourceType, "task");
});

test("every execution batch has its occurrence batch over the same revisions, empty when no occurrence started or ended", () => {
  const started = publication.appendJournal(publication.openLog(publication.initialCursor), "start", views.effectOpen.journal);
  const revisit = publication.appendJournal(started, "again", [
    { cause: { kind: "arrive", flow: "Flow_Again" }, element: "Task_Probe", started: [], ended: [] },
  ]);
  const positions = (batches: readonly { commandId: string; fromRevision: number; throughRevision: number }[]) =>
    batches.map(({ commandId, fromRevision, throughRevision }) => [commandId, fromRevision, throughRevision]);
  assert.deepEqual(positions(revisit.occurrences), positions(revisit.execution));
  assert.deepEqual(revisit.occurrences[1], { commandId: "again", fromRevision: 3, throughRevision: 4, transitions: [] });
  const page = publication.readPage(revisit, 3, 10);
  assert.equal(page.kind, publication.PageKind.Available);
  if (page.kind !== publication.PageKind.Available) return;
  assert.deepEqual(positions(page.occurrences), [["again", 3, 4]]);
});

test("the cursor continues numbering in the next Run, which reports earlier revisions as a gap", () => {
  const first = publication.appendJournal(publication.openLog(publication.initialCursor), "start", views.effectOpen.journal);
  const carried = JSON.parse(JSON.stringify(first.cursor)) as typeof first.cursor;
  const next = publication.appendJournal(publication.openLog(carried), "complete", views.completed.journal);
  assert.deepEqual([next.execution[0]!.fromRevision, next.execution[0]!.throughRevision], [3, 5]);
  assert.deepEqual(publication.readPage(next, 0, 10), { kind: publication.PageKind.Gap, retainedAfterRevision: 3 });
  const page = publication.readPage(next, 3, 10);
  assert.equal(page.kind, publication.PageKind.Available);
  assert.equal(page.kind === publication.PageKind.Available ? page.headRevision : null, 5);
});

test("a page holds the batches after the requested revision, at most `limit` of them", () => {
  let log = publication.openLog(publication.initialCursor);
  log = publication.appendJournal(log, "start", views.boundedTask.journal);
  log = publication.appendJournal(log, "complete", views.boundedTaskCompleted.journal);
  log = publication.appendJournal(log, "finish", views.completed.journal);
  const page = publication.readPage(log, 3, 1);
  assert.equal(page.kind, publication.PageKind.Available);
  if (page.kind !== publication.PageKind.Available) return;
  assert.deepEqual(page.execution.map((batch) => batch.commandId), ["complete"]);
  assert.deepEqual(page.occurrences.map((batch) => batch.commandId), ["complete"]);
  assert.equal(page.headRevision, 7);
});

test("an input whose journal is empty publishes nothing", () => {
  const log = publication.appendJournal(publication.openLog(publication.initialCursor), "noop", []);
  assert.deepEqual([log.execution, log.occurrences, log.cursor.revision], [[], [], 0]);
});

/** The pairs `log` holds of its last input beyond those of `before`, each with its bytes as `log` counts them. */
const pairsSince = (before: Log, log: Log) => log.execution.slice(before.execution.length).map((execution, index) =>
  ({ execution, occurrences: log.occurrences[before.execution.length + index]!, bytes: log.batchBytes[before.execution.length + index]! }));
type Log = ReturnType<typeof publication.openLog>;
/** The micro-steps of an instance that steps over `count` Tasks: every third one begins or ends nothing. */
const steps = (count: number, width = 0) => Array.from({ length: count }, (_, index) => {
  const step = views.effectOpen.journal[index % 3]!;
  return { ...step, element: step.element === null ? null : `${step.element}${"x".repeat(index % (width + 1))}` };
});

test("an input is cut into pairs that follow one another, each as full as the batch bound allows and told with its exact bytes", () => {
  const bound = chainCapacity.publicationBatchBytes;
  const before = publication.appendJournal(publication.openLog({ revision: 990, sourceTypes: [] }), "earlier", steps(3));
  const seen = new Set<number>();
  for (let count = 150; count <= 1_000; count += 25) {
    const journal = steps(count, 40);
    const log = publication.appendJournal(before, "long", journal);
    const pairs = pairsSince(before, log);
    if (publication.lastInputBytes(before, log).all > chainCapacity.inputPublicationBytes) break;
    seen.add(pairs.length);
    let from = 993;
    for (const [index, { execution, occurrences, bytes }] of pairs.entries()) {
      assert.deepEqual([execution.commandId, execution.fromRevision, execution.throughRevision], ["long", from, from + execution.transitions.length]);
      assert.deepEqual([occurrences.commandId, occurrences.fromRevision, occurrences.throughRevision], ["long", from, execution.throughRevision]);
      assert.ok(occurrences.transitions.every(({ revision }) => revision > from && revision <= execution.throughRevision));
      from = execution.throughRevision;
      assert.equal(bytes, canonicalBytes(execution) + canonicalBytes(occurrences));
      assert.ok(bytes <= bound);
      const next = pairs[index + 1];
      if (next === undefined) continue;
      const grown = <T extends { readonly revision: number }>(batch: { readonly transitions: readonly T[] }, following: { readonly transitions: readonly T[] }) =>
        ({ ...batch, throughRevision: from + 1, transitions: [...batch.transitions, ...following.transitions.filter(({ revision }) => revision === from + 1)] });
      assert.ok(canonicalBytes(grown(execution, next.execution)) + canonicalBytes(grown(occurrences, next.occurrences)) > bound, "the next micro-step fits no more");
    }
    assert.equal(from, 993 + count);
    assert.equal(log.cursor.revision, from);
    assert.deepEqual(pairs.flatMap(({ execution }) => execution.transitions).map(({ element }) => element), journal.map(({ element }) => element));
    assert.equal(pairs.flatMap(({ occurrences }) => occurrences.transitions).length, journal.filter(({ started }) => started.length > 0).length);
  }
  assert.deepEqual([...seen], [1, 2, 3]);
});

test("an input of three pairs counts all three, and one that appended nothing counts none", () => {
  const before = publication.appendJournal(publication.openLog(publication.initialCursor), "earlier", steps(3));
  const after = publication.appendJournal(before, "long", steps(850));
  const pairs = pairsSince(before, after).map(({ bytes }) => bytes);
  assert.equal(pairs.length, 3);
  assert.deepEqual(publication.lastInputBytes(before, after), { all: pairs[0]! + pairs[1]! + pairs[2]!, largestPair: Math.max(...pairs) });
  assert.equal(after.retainedBytes, before.retainedBytes + pairs[0]! + pairs[1]! + pairs[2]!);
  assert.deepEqual(publication.lastInputBytes(before, publication.appendJournal(before, "noop", [])), { all: 0, largestPair: 0 });
});

test("a micro-step stays whole, so one over the batch bound makes a pair of its own over it, between two others", () => {
  const huge = { ...views.effectOpen.journal[1]!, element: "x".repeat(chainCapacity.publicationBatchBytes) };
  const log = publication.appendJournal(publication.openLog(publication.initialCursor), "large", [...steps(3), huge, ...steps(3)]);
  assert.deepEqual(log.execution.map(({ fromRevision, throughRevision }) => [fromRevision, throughRevision]), [[0, 3], [3, 4]], "what follows shows nothing more");
  assert.ok(publication.lastInputBytes(publication.openLog(publication.initialCursor), log).largestPair > chainCapacity.publicationBatchBytes);
  assert.equal(log.cursor.revision, 7);
});

test("a cancellation is kept whole past the bounds of other inputs, and a page of its own tells the micro-step that is over them", () => {
  const huge = { ...views.effectOpen.journal[1]!, element: "x".repeat(4 * chainCapacity.publicationBatchBytes) };
  const before = publication.appendJournal(publication.openLog(publication.initialCursor), "earlier", steps(3));
  const log = publication.appendJournal(before, "cancel", [...steps(3), huge, ...steps(3)], true);
  assert.deepEqual(log.execution.map(({ fromRevision, throughRevision }) => [fromRevision, throughRevision]), [[0, 3], [3, 6], [6, 7], [7, 10]]);
  const page = publication.readPage(log, 6, 100);
  assert.ok(page.kind === publication.PageKind.Available);
  assert.deepEqual(page.execution.map(({ throughRevision }) => throughRevision), [7], "the next batch has to wait for the next page");
});

test("a reader that stops between two pairs of one input goes on after the one it has, without a gap or a double", () => {
  let log = publication.appendJournal(publication.openLog(publication.initialCursor), "before", steps(3));
  log = publication.appendJournal(log, "long", steps(640));
  log = publication.appendJournal(log, "after", steps(3));
  assert.ok(log.execution.length > 4, "the long one takes three pairs or more");
  for (const limit of [1, 2, 100]) {
    const [execution, occurrences]: [unknown[], unknown[]] = [[], []];
    let through = 0;
    for (let pages = 0; through < log.cursor.revision; pages += 1) {
      assert.ok(pages < 10);
      const page = publication.readPage(log, through, limit);
      assert.ok(page.kind === publication.PageKind.Available && page.headRevision === log.cursor.revision);
      assert.ok(canonicalBytes(page) <= chainCapacity.queryBytes);
      execution.push(...page.execution);
      occurrences.push(...page.occurrences);
      through = page.execution.at(-1)!.throughRevision;
    }
    assert.equal(firstDisagreement([execution, occurrences], [log.execution, log.occurrences]), null);
  }
});
