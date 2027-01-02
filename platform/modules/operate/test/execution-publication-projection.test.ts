import assert from "node:assert/strict";
import test from "node:test";

import {
  ExecutionPublicationIntegrityError,
  ExecutionPublicationProjectionStatus,
  applyExecutionPublicationPage,
  createEmptyExecutionPublicationProjection,
} from "@bpmn-lean/platform-operate";
import { ProcessStop, ProcessStopReason } from "@bpmn-lean/platform-contracts";
import type { ExecutionPublicationPage } from "@bpmn-lean/platform-contracts";

import {
  firstPage,
  headOnlyPage,
  headPageWithoutCurrent,
  identity,
  secondPage,
} from "./execution-publication-fixture.ts";

test("rejects a skipped suffix without changing the prior projection", () => {
  const projection = createEmptyExecutionPublicationProjection(identity);
  const before = structuredClone(projection);
  const source = firstPage();
  const batch = source.batches[0]!;
  const skipped = {
    ...source,
    requestedAfterRevision: 1,
    pageThroughRevision: 3,
    headRevision: 3,
    batches: [{
      ...batch,
      fromRevision: 1,
      throughRevision: 3,
      transitions: batch.transitions.map((record) => ({
        ...record,
        revision: record.revision + 1,
      })),
    }],
    current: { ...source.current!, revision: 3 },
  };

  assert.throws(
    () => applyExecutionPublicationPage(
      projection,
      skipped as unknown as ExecutionPublicationPage,
    ),
    ExecutionPublicationIntegrityError,
  );
  assert.deepEqual(projection, before);
});

test("keeps the state retained at its revision when a head page carries none", () => {
  const prior = applyExecutionPublicationPage(
    createEmptyExecutionPublicationProjection(identity),
    firstPage(),
  );
  const reread = applyExecutionPublicationPage(prior, headOnlyPage(2, false));
  assert.deepEqual(reread.current, prior.current);

  const advanced = applyExecutionPublicationPage(prior, headPageWithoutCurrent(secondPage()));
  assert.equal(advanced.headRevision, 3);
  assert.equal(advanced.producerHeadRevision, 3);
  assert.equal(advanced.current, null);
});

test("drops the retained state once a page shows that the producer is ahead of it", () => {
  const prior = applyExecutionPublicationPage(createEmptyExecutionPublicationProjection(identity), firstPage());
  const behind = applyExecutionPublicationPage(prior, firstPage(3));
  assert.deepEqual([behind.headRevision, behind.producerHeadRevision, behind.current], [2, 3, null]);
});

test("rejects a state that changed at an accepted revision", () => {
  const prior = applyExecutionPublicationPage(
    createEmptyExecutionPublicationProjection(identity),
    firstPage(),
  );
  const page = headOnlyPage(2, true);
  const changed = {
    ...page,
    current: { ...page.current!, state: { ...page.current!.state, logicalTimeMs: 1 } },
  };
  assert.throws(
    () => applyExecutionPublicationPage(prior, changed),
    /current state changed at an accepted revision/u,
  );
});

test("learns at an accepted revision why the instance stopped, and neither forgets nor changes it", () => {
  const prior = applyExecutionPublicationPage(createEmptyExecutionPublicationProjection(identity), firstPage());
  const page = headOnlyPage(2, true);
  const stopped = (reason: ProcessStop) => ({ ...page, current: { ...page.current!, stopped: reason } });
  const marked = applyExecutionPublicationPage(prior, stopped(ProcessStop.StoppedByEngine));
  assert.deepEqual([prior.current?.stopped, marked.current?.stopped], [undefined, "stoppedByEngine"]);
  assert.deepEqual(applyExecutionPublicationPage(marked, page), marked, "a reading that began before the stop");
  assert.throws(() => applyExecutionPublicationPage(marked, stopped(ProcessStop.EndedOutsideEngine)), /current state changed/u);
  const because = (reason: ProcessStopReason) => ({ ...page, current: { ...stopped(ProcessStop.StoppedByEngine).current, stopReason: reason } });
  const told = applyExecutionPublicationPage(marked, because(ProcessStopReason.WaitingInstancesFull));
  assert.deepEqual(told.current, { ...marked.current, stopReason: "waitingInstancesFull" }, "a stop that was stored before its reason was told");
  assert.deepEqual(applyExecutionPublicationPage(told, stopped(ProcessStop.StoppedByEngine)), told);
  assert.throws(() => applyExecutionPublicationPage(told, because(ProcessStopReason.EarlierEntry)), /current state changed/u);
});

test("a Signal thrown at an accepted revision stays known although a later reading, after a rollover, names it no more", () => {
  const page = headOnlyPage(2, true);
  const threw = (name: string) => ({ ...page, current: { ...page.current!, state: { ...page.current!.state, broadcasts: [{
    name, variables: [], origin: { processInstanceId: identity.processInstanceId, elementId: "Throw", activation: 1 },
  }] } } });
  const prior = applyExecutionPublicationPage(createEmptyExecutionPublicationProjection(identity), firstPage());
  const thrown = applyExecutionPublicationPage(prior, threw("Go"));
  assert.deepEqual(thrown.current?.state.broadcasts?.length, 1);
  assert.deepEqual(applyExecutionPublicationPage(thrown, page), thrown);
  const stopped = applyExecutionPublicationPage(thrown, { ...page, current: { ...page.current!, stopped: ProcessStop.StoppedByEngine } });
  assert.deepEqual(stopped.current, { ...thrown.current, stopped: "stoppedByEngine" });
  assert.throws(() => applyExecutionPublicationPage(thrown, threw("Halt")), /current state changed/u);
});

test("treats an exact overlap as a no-op and a changed overlap as integrity failure", () => {
  const first = firstPage();
  const prior = applyExecutionPublicationPage(
    createEmptyExecutionPublicationProjection(identity),
    first,
  );
  assert.deepEqual(applyExecutionPublicationPage(prior, first), prior);

  const changed = {
    ...first,
    batches: [{ ...first.batches[0]!, commandId: "changed-command" }],
  };
  assert.throws(
    () => applyExecutionPublicationPage(
      prior,
      changed as unknown as ExecutionPublicationPage,
    ),
    /overlapping publication batch changed/u,
  );
});

test("a page asked for before the retained head was reached adds nothing, and must agree with it", () => {
  const head = [firstPage(3), secondPage()].reduce(applyExecutionPublicationPage, createEmptyExecutionPublicationProjection(identity));
  assert.deepEqual(applyExecutionPublicationPage(head, firstPage()), head);
  const behind = applyExecutionPublicationPage(createEmptyExecutionPublicationProjection(identity), firstPage(3));
  assert.deepEqual(applyExecutionPublicationPage(behind, firstPage()), behind, "the producer's head stays the later one");
  const changed = { ...firstPage(), batches: [{ ...firstPage().batches[0]!, commandId: "changed-command" }] };
  assert.throws(() => applyExecutionPublicationPage(head, changed as unknown as ExecutionPublicationPage), /overlapping publication batch changed/u);
});

test("a late page that adds nothing takes no mark back, and one asked for from the retained head does", () => {
  const head = [firstPage(3), secondPage()].reduce(applyExecutionPublicationPage, createEmptyExecutionPublicationProjection(identity));
  const { Gap, EndedOutside, Healthy, Unavailable } = ExecutionPublicationProjectionStatus;
  for (const status of [Gap, EndedOutside, Unavailable]) {
    const marked = { ...head, status };
    assert.deepEqual(applyExecutionPublicationPage(marked, firstPage()), marked, status);
    assert.equal(applyExecutionPublicationPage(marked, headOnlyPage(3, true)).status, Healthy, status);
  }
});

test("a producer that is behind the head it was asked from is an integrity failure", () => {
  const behind = applyExecutionPublicationPage(createEmptyExecutionPublicationProjection(identity), firstPage(3));
  assert.throws(() => applyExecutionPublicationPage(behind, headOnlyPage(2, true)), /not monotonic/u);
});
