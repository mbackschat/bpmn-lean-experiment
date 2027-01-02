/**
 * The step of the occurrences reads the ends of the two histories, the open steps and the stored count. Whatever it goes on from, it must
 * leave what folding the whole history leaves, and it must never read that history.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import type { CommittedTransitionBatch, FlowNodeOccurrenceBatch, FlowNodeOccurrenceKey, FlowNodeOccurrencePage } from "@bpmn-lean/platform-contracts";
import {
  applyFlowNodeOccurrencePage,
  createEmptyFlowNodeOccurrenceProjection,
  encodeStepContribution,
  PostgresqlFlowNodeOccurrenceRecoveryStep,
  stepContribution,
  stepCounts,
} from "@bpmn-lean/platform-operate";
import type { ExecutionPublicationProjectionImage, FlowNodeOccurrenceProjectionImage } from "@bpmn-lean/platform-operate";
import { RecoveryItemRefusedError } from "@bpmn-lean/platform-recovery-runtime";

import { countedExecution, countedOccurrences, countedText } from "./counted-steps-fixture.ts";
import { completedPage, current, identity, registration } from "./execution-publication-fixture.ts";
import { storedExecution } from "./stored-occurrence-pair-fixture.ts";
import { occurrenceTables } from "./support/occurrence-tables.ts";

const id = registration.instance.processInstanceId;
const key = new TextEncoder().encode(id);

type Pair = Readonly<{ execution: CommittedTransitionBatch; occurrence: FlowNodeOccurrenceBatch }>;

/** An instance that starts and ends steps as `choose` says: of its own diagram, of a called process, and bodies of a Multi-Instance. */
function engine(choose: (below: number) => number) {
  const open: FlowNodeOccurrenceKey[] = [];
  let [revision, activation, commandId] = [0, 0, ""];
  const start = (): FlowNodeOccurrenceKey => {
    activation += 1;
    const kind = choose(6);
    const started = {
      processInstanceId: kind === 0 ? "called" : id, elementId: `Task_${String(choose(4))}`, activation, role: kind === 1 ? "multiInstanceBody" : "element",
    } as FlowNodeOccurrenceKey;
    open.push(started);
    return started;
  };
  /** One input, or now and then a further batch of the one before. With `last` it starts no step, and ends every open one unless `isWhole` is false. */
  const input = (last: boolean, isWhole = true): Pair => {
    const fromRevision = revision;
    const goesOn = fromRevision > 0 && choose(4) === 0;
    if (!goesOn) commandId = `command-${String(fromRevision)}`;
    const records = 1 + choose(3);
    const occurrence: Record<string, unknown>[] = [];
    const execution: Record<string, unknown>[] = [];
    for (let index = 0; index < records; index += 1) {
      revision += 1;
      const started = last ? [] : Array.from({ length: choose(3) }, start);
      const ended: unknown[] = [];
      for (let place = open.length - 1; place >= 0; place -= 1) {
        if ((last && isWhole) || choose(2) === 0) ended.push({ occurrence: open.splice(place, 1)[0]!, terminal: choose(3) === 0 ? "cancelled" : "completed" });
      }
      if (started.length + ended.length > 0) occurrence.push({ revision, started: started.map((each) => ({ occurrence: each, parent: null, sourceType: "userTask" })), ended });
      execution.push({ revision, role: index === 0 && !goesOn ? { kind: "input", input: fromRevision === 0 ? "start" : "timerFire" } : { kind: "arrive", flow: "Flow_1" }, element: "Task_0", sourceType: "userTask" });
    }
    const range = { commandId, fromRevision, throughRevision: revision };
    return { execution: { ...range, transitions: execution } as never, occurrence: { ...range, transitions: occurrence } as never };
  };
  return { input, anyOpen: () => open.length > 0 };
}

const prepared = async (runtime: object, answer: unknown) => await new PostgresqlFlowNodeOccurrenceRecoveryStep({
  runtime: runtime as never, gateway: { observe: async () => structuredClone(answer) },
}).prepare(key);

/** What is stored of the count, by the whole history: as it is counted, or, while the steps are still being read, as they are. */
function contributionOf(execution: ExecutionPublicationProjectionImage, steps: FlowNodeOccurrenceProjectionImage): string | null {
  const counted = stepContribution(id, execution, steps) ??
    (steps.headRevision === 0 ? null : { headRevision: steps.headRevision, final: false, stopped: null, steps: stepCounts(id, steps.occurrences) });
  return counted === null ? null : encodeStepContribution(counted);
}

test("a step that goes on from the open steps and the stored count leaves what folding the whole history leaves, and never reads that history", async () => {
  let seed = 11;
  const choose = (below: number) => {
    seed = seed * 48_271 % 2_147_483_647;
    return seed % below;
  };
  const seen = new Set<string>();
  for (let history = 0; history < 120; history += 1) {
    const { input } = engine(choose);
    const tables = occurrenceTables();
    const pairs: Pair[] = [];
    let steps: FlowNodeOccurrenceProjectionImage = createEmptyFlowNodeOccurrenceProjection(identity);
    let over = false;
    let isCounted = true;
    for (let round = 0; round < 12; round += 1) {
      // The execution goes on, now and then by more inputs than one page of steps holds.
      for (let count = choose(40) === 0 ? 130 : choose(4); count > 0 && !over; count -= 1) {
        over = round > 6 && choose(6) === 0;
        pairs.push(input(over, choose(4) !== 0));
      }
      if (pairs.length === 0) continue;
      const head = pairs.at(-1)!.execution.throughRevision;
      const execution = {
        identity, status: "healthy", headRevision: head, producerHeadRevision: head, gaps: [], batches: pairs.map((pair) => pair.execution),
        current: over ? { ...completedPage().current!, revision: head } : current(head),
      } as unknown as ExecutionPublicationProjectionImage;
      tables.execution = execution;
      if (choose(9) === 0) {
        // As a migration does that changes what is counted.
        tables.contribution = null;
        isCounted = steps.headRevision === 0;
        seen.add("a count is missing");
      }
      const from = steps.headRevision;
      const batches = pairs.filter(({ occurrence }) => occurrence.fromRevision >= from).slice(0, 1 + choose(120)).slice(0, 100).map((pair) => pair.occurrence);
      const through = batches.at(-1)?.throughRevision ?? from;
      const page = { ...identity, requestedAfterRevision: from, pageThroughRevision: through, headRevision: head, batches } as FlowNodeOccurrencePage;
      const result = await prepared(tables.session, { kind: "available", page });
      if (result.kind !== "complete") return assert.fail(`${JSON.stringify(result)} ${String(result.cause?.error)}`);
      await tables.transaction(result.apply);
      steps = applyFlowNodeOccurrencePage(steps, page, execution, "mayDiffer");
      const [batchesStored, rows] = [steps.batches.map((batch) => JSON.stringify(batch)), steps.occurrences.map((step) => JSON.stringify(step))];
      assert.deepEqual([tables.header?.head_revision, tables.header?.producer_head_revision, tables.header?.status], [steps.headRevision, steps.producerHeadRevision, steps.status]);
      assert.deepEqual([...tables.batches.values()], batchesStored);
      assert.deepEqual([...tables.steps.values()].map(({ text }) => text), rows);
      assert.equal(tables.contribution, isCounted ? contributionOf(execution, steps) : null);
      assert.equal(tables.wholeReads, 0);
      if (!isCounted) {
        await tables.count();
        assert.equal(tables.contribution, contributionOf(execution, steps));
        isCounted = true;
      }
      if (through < head && pairs.find(({ occurrence }) => occurrence.fromRevision === through)!.occurrence.commandId === batches.at(-1)?.commandId) seen.add("a page that ends within an input");
      seen.add(through < head ? "a page before the last" : batches.length === 0 ? "nothing new" : over ? "the end" : "whole");
      if (JSON.parse(tables.contribution!).final === true) seen.add("final");
      else if (over && through === head) seen.add("an end that leaves a step open");
      if (rows.some((text) => text.includes('"called"')) && rows.some((text) => text.includes("multiInstanceBody"))) seen.add("steps that are not counted");
    }
  }
  assert.deepEqual([...seen].toSorted(), ["a count is missing", "a page before the last", "a page that ends within an input", "an end that leaves a step open", "final", "nothing new", "steps that are not counted", "the end", "whole"]);
});

/** An instance whose steps are stored up to its second input, and the page with its third. */
async function atThirdInput() {
  let turn = 0;
  // Of the steps of the instance's own diagram every second one ends at once.
  const { input } = engine((below) => below === 2 ? (turn += 1) % 2 : below - 1);
  const pairs = [input(false), input(false), input(false)];
  const tables = occurrenceTables();
  const pageOf = (from: number, through: number) => ({
    ...identity, requestedAfterRevision: pairs[from]!.occurrence.fromRevision, pageThroughRevision: pairs[through]!.occurrence.throughRevision,
    headRevision: tables.execution!.headRevision, batches: pairs.slice(from, through + 1).map(({ occurrence }) => occurrence),
  });
  const execute = (count: number) => {
    const head = pairs[count - 1]!.execution.throughRevision;
    tables.execution = { identity, status: "healthy", headRevision: head, producerHeadRevision: head, gaps: [], batches: pairs.slice(0, count).map(({ execution }) => execution), current: current(head) } as never;
  };
  execute(2);
  const first = await prepared(tables.session, { kind: "available", page: pageOf(0, 1) });
  assert.ok(first.kind === "complete");
  await tables.transaction(first.apply);
  execute(3);
  return { tables, page: pageOf(2, 2) };
}

test("the step refuses what does not fit together where it goes on, and says nothing of what lies before", async () => {
  const kindOf = async (change: (stored: Awaited<ReturnType<typeof atThirdInput>>["tables"]) => void) => {
    const { tables, page } = await atThirdInput();
    change(tables);
    const result = await prepared(tables.session, { kind: "available", page });
    return "code" in result ? result.code : result.kind;
  };
  const openStep = (tables: ReturnType<typeof occurrenceTables>) => [...tables.steps].find(([, { text }]) => text.endsWith('"terminal":null}'))!;
  assert.equal(await kindOf(() => undefined), "complete");
  assert.equal(await kindOf((tables) => { tables.batches.delete(0); }), "complete", "an old batch is found by whoever reads it");
  for (const [name, change] of Object.entries<(tables: ReturnType<typeof occurrenceTables>) => void>({
    "the last batch of the steps is lost": (tables) => { tables.batches.delete([...tables.batches.keys()].at(-1)!); },
    "an open step is lost, which the count still has": (tables) => { tables.steps.delete(openStep(tables)[0]); },
    "an open step is damaged": (tables) => { const [place, step] = openStep(tables); tables.steps.set(place, { ...step, text: ` ${step.text}` }); },
    "an open step starts after the head": (tables) => { const [, step] = openStep(tables); tables.steps.set("999/0", { ...step, revision: 999 }); },
    "the execution's next batch is lost": (tables) => { tables.execution = { ...tables.execution!, batches: tables.execution!.batches.slice(0, -1) }; },
    "a record of the execution's next batch is lost": (tables) => { tables.lostRecords.add(tables.execution!.headRevision); },
    "the count is damaged": (tables) => { tables.contribution = " {}"; },
    "the steps know of a later head than the execution": (tables) => { tables.header = { ...tables.header!, producer_head_revision: 999 }; },
  })) assert.equal(await kindOf(change), "storedCorruption", name);
});

test("a step that starts again is refused by the open steps or by the index of the keys, and only that index's refusal gives the item up", async () => {
  const { tables, page } = await atThirdInput();
  const [batch] = page.batches;
  const steps = [...tables.steps.values()].map(({ text }) => JSON.parse(text) as { occurrence: unknown; terminal: unknown });
  const again = async (isStored: (terminal: unknown) => boolean) => {
    const { occurrence } = steps.find(({ terminal }) => isStored(terminal))!;
    const transitions = [{ revision: batch!.fromRevision + 1, started: [{ occurrence, parent: null, sourceType: "userTask" }], ended: [] }];
    return await prepared(tables.session, { kind: "available", page: { ...page, batches: [{ ...batch!, transitions }] } });
  };
  const open = await again((terminal) => terminal === null);
  assert.equal("code" in open && open.code, "changedOverlap");
  const stored = await again((terminal) => terminal !== null);
  assert.ok(stored.kind === "complete");
  await assert.rejects(tables.transaction(stored.apply), (error) => error instanceof RecoveryItemRefusedError && error.failureCode === "changedOverlap" &&
    new TextDecoder().decode(error.failureEvidence) === '["changedOverlap","preparedPage"]' && (error.cause as { code?: string }).code === "23505");
  tables.refusingIndex = "operate_flow_node_occurrences_pkey";
  await assert.rejects(tables.transaction(stored.apply), (error) => !(error instanceof RecoveryItemRefusedError) && (error as { code?: string }).code === "23505");
});

test("a page prepared before the instance was counted is refused and written nowhere, and prepared again it keeps the count", async () => {
  const { tables, page } = await atThirdInput();
  tables.contribution = null;
  const early = await prepared(tables.session, { kind: "available", page });
  await tables.count();
  const [steps, counted] = [tables.steps.size, tables.contribution];
  assert.ok(early.kind === "complete" && counted !== null);
  await assert.rejects(tables.transaction(early.apply), { name: "PostgresqlOperateRecoveryFenceError" });
  assert.deepEqual([tables.steps.size, tables.contribution], [steps, counted]);
  const late = await prepared(tables.session, { kind: "available", page });
  assert.ok(late.kind === "complete");
  await tables.transaction(late.apply);
  assert.equal(JSON.parse(tables.contribution!).headRevision, page.headRevision);
});

test("the family of the statistics counts an instance only from whole steps, and stores nothing of a damaged one", async () => {
  const { tables } = await atThirdInput();
  const counted = tables.contribution;
  tables.contribution = null;
  const [place, step] = [...tables.steps][0]!;
  for (const text of ["{}", step.text.slice(0, -1)]) {
    tables.steps.set(place, { ...step, text });
    await assert.rejects(tables.count(), { name: "FlowNodeOccurrenceStoredValueError" });
    assert.equal(tables.contribution, null);
  }
  tables.steps.set(place, step);
  await tables.count();
  assert.equal(tables.contribution, counted);
});

test("what is counted of an instance stays as it was, by its pages, by the family of the statistics and from its whole history", async () => {
  const tables = occurrenceTables();
  const execution = storedExecution(countedExecution);
  tables.execution = execution;
  let steps = createEmptyFlowNodeOccurrenceProjection(identity);
  for (const page of countedOccurrences) {
    const result = await prepared(tables.session, { kind: "available", page });
    assert.ok(result.kind === "complete");
    await tables.transaction(result.apply);
    steps = applyFlowNodeOccurrencePage(steps, page, execution);
  }
  assert.equal(tables.contribution, countedText);
  tables.contribution = null;
  await tables.count();
  assert.equal(tables.contribution, countedText);
  assert.equal(encodeStepContribution(stepContribution(id, execution, steps)!), countedText);
});
