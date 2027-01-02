import assert from "node:assert/strict";
import { test } from "node:test";

import type { CommittedTransitionBatch, CurrentCommittedExecution, ExecutionPublicationPage } from "@bpmn-lean/platform-contracts";
import {
  applyExecutionPublicationPage,
  createEmptyExecutionPublicationProjection,
  PostgresqlExecutionRecoveryStep,
  readPostgresqlOccurrenceSnapshot,
  withExecutionHistoryGap,
} from "@bpmn-lean/platform-operate";
import type { ExecutionPublicationProjectionImage } from "@bpmn-lean/platform-operate";

import { completedPage, current, firstPage, identity, registration, secondPage } from "./execution-publication-fixture.ts";
import { executionRows, storedExecution, storedPairRow } from "./stored-occurrence-pair-fixture.ts";

const id = registration.instance.processInstanceId;
const key = new TextEncoder().encode(id);
const noticedAtEpochMs = 7_000;
type Query = Readonly<{ text: string; values?: readonly unknown[] }>;

/** The tables of an execution as the statements of the recovery step leave them, and how often a whole history was read from them. */
function executionTables() {
  const [none] = executionRows(null);
  let header: Record<string, unknown> = {};
  const batches: Record<string, unknown>[] = [];
  const records: Record<string, unknown>[] = [];
  const gaps: Record<string, unknown>[] = [];
  const reads = { whole: 0 };
  const query = async ({ text, values = [] }: Query) => {
    const [, first, second, third, fourth] = values;
    if (text.includes("INSERT INTO bpmn_platform.operate_execution_publications (")) {
      header = { identity_json: first, status: second, head_revision: String(third), producer_head_revision: fourth === null ? null : String(fourth), current_json: values[5] };
    } else if (text.includes("INSERT INTO bpmn_platform.operate_execution_publication_batches")) {
      batches.push({ from_revision: String(first), through_revision: String(second), command_id_hex: Buffer.from(third as Uint8Array).toString("hex"), batch_json: fourth });
    } else if (text.includes("INSERT INTO bpmn_platform.operate_execution_publication_records")) {
      records.push({ revision: String(first), batch_from_revision: String(second), record_json: third });
    } else if (text.includes("INSERT INTO bpmn_platform.operate_execution_history_gaps")) {
      gaps.push({ after_revision: String(first), through_revision: String(second), noticed_at_epoch_ms: String(third), early: fourth });
    } else if (text.includes("AS now_epoch_ms")) {
      return { rows: [{ now_epoch_ms: String(noticedAtEpochMs) }] };
    } else if (/^\s*WITH registration/u.test(text)) {
      return { rows: [{ ...none, ...header, last_batch_revision: batches.at(-1)?.through_revision ?? null, last_gap_revision: gaps.at(-1)?.through_revision ?? null }] };
    } else if (text.includes("AS execution_records")) {
      reads.whole += 1;
      const head = Object.fromEntries(Object.entries(header).map(([name, value]) => [`execution_${name}`, value]));
      return { rows: [{ ...storedPairRow(null, null), ...head, execution_batches: batches, execution_records: records, execution_gaps: gaps }] };
    }
    return { rows: [], rowCount: 1 };
  };
  return { session: { query } as never, reads };
}

/** What a step does with the engine's `answers`, in turn. */
async function step(session: never, answers: readonly unknown[]) {
  const waiting = [...answers];
  return await new PostgresqlExecutionRecoveryStep({ runtime: session, gateway: { observe: async () => waiting.shift() } as never }).prepare(key);
}

/** An input of the engine after `after` that commits `records` revisions, or as many further ones of the input that `goesOn` is a batch of. */
function batchOf(after: number, records: number, goesOn: CommittedTransitionBatch | null = null): CommittedTransitionBatch {
  const common = { element: "Timer_1", sourceType: "intermediateCatchEvent" } as const;
  return {
    commandId: goesOn?.commandId ?? `command-${String(after)}`, fromRevision: after, throughRevision: after + records,
    transitions: [
      { ...common, revision: after + 1, role: goesOn === null ? { kind: "input", input: after === 0 ? "start" : "timerFire" } : { kind: "arrive", flow: "Flow_1" } },
      ...Array.from({ length: records - 1 }, (_, index) => ({ ...common, revision: after + index + 2, role: { kind: "arrive", flow: "Flow_1" } as const })),
    ],
  };
}

const completed = (revision: number): CurrentCommittedExecution => ({ ...completedPage().current!, revision });
const stopped = (revision: number): CurrentCommittedExecution => ({ ...current(revision), stopped: "stoppedByEngine" as never });

test("a step that goes on from the stored head leaves what folding the whole history makes of the same pages, and never reads that history", async () => {
  let seed = 7;
  const choose = (below: number) => {
    seed = seed * 48_271 % 2_147_483_647;
    return seed % below;
  };
  const seen = new Set<string>();
  for (let history = 0; history < 150; history += 1) {
    const { session, reads } = executionTables();
    let whole: ExecutionPublicationProjectionImage = createEmptyExecutionPublicationProjection(identity);
    for (let round = 0; round < 12; round += 1) {
      const answers: unknown[] = [];
      const after = whole.headRevision;
      const hasEnded = whole.current !== null && whole.current.state.status !== "running";
      const hasStopped = whole.current?.stopped !== undefined;
      const isOver = hasEnded || hasStopped;
      const turn = choose(12);
      if (turn === 0) {
        answers.push({ kind: "unavailable", stopped: "endedOutsideEngine" });
        if (!isOver || whole.status !== "healthy") whole = { ...whole, status: "endedOutside" as never };
        seen.add(isOver ? "a mark after the end" : "a mark");
      } else if (turn === 1) {
        answers.push({ kind: "notFound" });
        seen.add("an unknown instance");
      } else if (hasEnded || (turn === 2 && whole.current !== null)) {
        // The state at the stored head is read again, and may name now why the instance stopped.
        const again = hasEnded ? completed(after) : choose(2) === 0 ? stopped(after) : current(after);
        const page: ExecutionPublicationPage = { ...identity, requestedAfterRevision: after, pageThroughRevision: after, headRevision: after, batches: [], current: again };
        answers.push({ kind: "available", page });
        whole = applyExecutionPublicationPage(whole, page);
        seen.add(hasEnded ? "an ended instance read again" : again.stopped === undefined ? "nothing new" : hasStopped ? "a stop read again" : "a stop learned later");
      } else {
        if (!hasStopped && choose(5) === 0) {
          const throughRevision = after + 1 + choose(3);
          const early = choose(2) === 0;
          answers.push({ kind: "gap", retainedAfterRevision: throughRevision, early });
          whole = withExecutionHistoryGap(whole, { afterRevision: after, throughRevision, noticedAtEpochMs, ...(early ? { early } : {}) });
          seen.add("a gap");
        }
        const batches: CommittedTransitionBatch[] = [];
        let through = whole.headRevision;
        for (let count = 1 + choose(3); count > 0; count -= 1) {
          const before = batches.at(-1) ?? (whole.gaps.at(-1)?.throughRevision === through ? null : whole.batches.at(-1) ?? null);
          const goesOn = choose(4) === 0 ? before : null;
          if (goesOn !== null) seen.add(batches.length === 0 ? "a page that goes on within an input" : "an input of several batches");
          batches.push(batchOf(through, 1 + choose(3), goesOn));
          through = batches.at(-1)!.throughRevision;
        }
        const headRevision = Math.max(whole.producerHeadRevision ?? 0, through + choose(2) * choose(3));
        const state = [null, current, current, current, completed, stopped][choose(6)]!;
        const page: ExecutionPublicationPage = {
          ...identity, requestedAfterRevision: whole.headRevision, pageThroughRevision: through, headRevision, batches,
          current: headRevision === through ? state?.(through) ?? null : null,
        };
        answers.push({ kind: "available", page });
        whole = applyExecutionPublicationPage(whole, page);
        if (batches.some(({ transitions }) => transitions.length > 1)) seen.add("an input of several records");
        if (hasStopped) seen.add("it goes on after a stop");
        seen.add(headRevision > through ? "a page before the last" : page.current === null ? "a head without its state" : page.current.stopped !== undefined ? "a stop" : page.current.state.status);
      }
      const prepared = await step(session, answers);
      if (prepared.kind !== "complete" && prepared.kind !== "undecided") return assert.fail(JSON.stringify(prepared));
      await prepared.apply?.(session);
      assert.equal(reads.whole, 0);
      assert.deepEqual((await readPostgresqlOccurrenceSnapshot(session, id))?.execution ?? createEmptyExecutionPublicationProjection(identity), whole);
      reads.whole = 0;
    }
  }
  assert.deepEqual([...seen].toSorted(), [
    "a gap", "a head without its state", "a mark", "a mark after the end", "a page before the last", "a page that goes on within an input",
    "a stop", "a stop learned later", "a stop read again",
    "an ended instance read again", "an input of several batches", "an input of several records", "an unknown instance", "completed", "it goes on after a stop", "nothing new", "running",
  ]);
});

test("what contradicts the stored head is refused without the history too", async () => {
  const stored = storedExecution(firstPage(4));
  const next = secondPage();
  const [batch] = next.batches;
  const session = (image: ExecutionPublicationProjectionImage) => ({ query: async ({ text }: Query) => ({ rows: /^\s*WITH registration/u.test(text) ? executionRows(image) : [] }) }) as never;
  const whole = storedExecution(firstPage(), completedPage());
  for (const [name, image, page] of [
    ["the engine's head goes back", stored, next],
    ["the state changes at a stored revision", whole, { ...next, requestedAfterRevision: 3, batches: [], current: current(3) }],
    ["a batch that lies further on", storedExecution(firstPage(3)), { ...next, batches: [{ ...batch!, fromRevision: 1 }] }],
  ] as const) {
    const refused = await step(session(image), [{ kind: "available", page }]);
    assert.equal(refused.kind, "fail", name);
  }
});

test("a stored head that its history does not reach, or goes past, is damage, and the engine is not asked", async () => {
  const image = storedExecution(firstPage(3), secondPage());
  const [row] = executionRows(image);
  const nothing = executionRows(null)[0]!;
  for (const [name, damaged] of Object.entries({
    "the last batch is lost": { ...row, last_batch_revision: "2" },
    "every batch is lost": { ...row, last_batch_revision: null },
    "a batch lies past the head": { ...row, last_batch_revision: "4" },
    "a gap lies past the head": { ...row, last_gap_revision: "5" },
    "the engine's head lies before the stored one": { ...row, current_json: null, producer_head_revision: "2" },
    "the engine's head is missing": { ...row, current_json: null, producer_head_revision: null },
    "the header is lost": { ...nothing, last_batch_revision: "3" },
    "an empty history has an engine's head": { ...row, head_revision: "0", current_json: null, last_batch_revision: null },
  })) {
    const refused = await new PostgresqlExecutionRecoveryStep({
      runtime: { query: async () => ({ rows: [damaged] }) } as never, gateway: { observe: async () => assert.fail("the engine was asked") } as never,
    }).prepare(key);
    assert.deepEqual([refused.kind, "code" in refused && refused.code], ["fail", "storedCorruption"], name);
  }
});
