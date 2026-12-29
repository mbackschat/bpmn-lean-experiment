import assert from "node:assert/strict";
import { test } from "node:test";

import type { ExecutionPublicationPage } from "@bpmn-lean/platform-contracts";
import {
  applyExecutionPublicationPage,
  createEmptyExecutionPublicationProjection,
  PostgresqlExecutionRecoveryStep,
  readStoredExecutionPublication,
  withExecutionHistoryGap,
} from "@bpmn-lean/platform-operate";
import type { ExecutionPublicationProjectionImage } from "@bpmn-lean/platform-operate";

import { completedPage, current, firstPage, identity, registration, secondPage } from "./execution-publication-fixture.ts";
import { executionBatch } from "./long-history-fixture.ts";
import { executionRows, storedExecution } from "./stored-occurrence-pair-fixture.ts";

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
      batches.push({ from_revision: String(first), through_revision: String(second), command_id: third, batch_json: fourth });
    } else if (text.includes("INSERT INTO bpmn_platform.operate_execution_publication_records")) {
      records.push({ revision: String(first), batch_from_revision: String(second), record_json: third });
    } else if (text.includes("INSERT INTO bpmn_platform.operate_execution_history_gaps")) {
      gaps.push({ after_revision: String(first), through_revision: String(second), noticed_at_epoch_ms: String(third), early: fourth });
    } else if (text.includes("AS now_epoch_ms")) {
      return { rows: [{ now_epoch_ms: String(noticedAtEpochMs) }] };
    } else if (/^\s*WITH registration/u.test(text)) {
      const row = { ...none, ...header, execution_gaps: gaps, last_batch_revision: batches.at(-1)?.through_revision ?? null, last_gap_revision: gaps.at(-1)?.through_revision ?? null };
      if (!text.includes("record_json")) return { rows: [row] };
      reads.whole += 1;
      return {
        rows: batches.length === 0 ? [row]
          : batches.flatMap((batch) => records.filter((record) => record.batch_from_revision === batch.from_revision).map((record) => ({ ...row, ...batch, ...record }))),
      };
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

test("a step that goes on from the stored head leaves what folding the whole history makes of the same pages, and never reads that history", async () => {
  let seed = 7;
  const choose = (below: number) => {
    seed = seed * 48_271 % 2_147_483_647;
    return seed % below;
  };
  const seen = new Set<string>();
  for (let history = 0; history < 60; history += 1) {
    const { session, reads } = executionTables();
    let whole: ExecutionPublicationProjectionImage = createEmptyExecutionPublicationProjection(identity);
    for (let round = 0; round < 12; round += 1) {
      const answers: unknown[] = [];
      if (choose(8) === 0) {
        answers.push({ kind: "unavailable", stopped: "endedOutsideEngine" });
        whole = { ...whole, status: "endedOutside" as never };
        seen.add("a mark");
      } else {
        const lost = choose(5) === 0 ? 1 + choose(3) : 0;
        if (lost > 0) {
          const throughRevision = whole.headRevision + lost;
          const early = choose(2) === 0;
          answers.push({ kind: "gap", retainedAfterRevision: throughRevision, early });
          whole = withExecutionHistoryGap(whole, { afterRevision: whole.headRevision, throughRevision, noticedAtEpochMs, ...(early ? { early } : {}) });
          seen.add("a gap");
        }
        const after = whole.headRevision;
        const mayRepeat = after > 0 && whole.producerHeadRevision === after;
        const batches = Array.from({ length: mayRepeat ? choose(4) : 1 + choose(3) }, (_, index) => executionBatch(after + index));
        const through = after + batches.length;
        const headRevision = batches.length === 0 ? through : Math.max(whole.producerHeadRevision ?? 0, through + choose(2) * choose(3));
        const page: ExecutionPublicationPage = {
          ...identity, requestedAfterRevision: after, pageThroughRevision: through, headRevision, batches,
          current: headRevision === through && (batches.length === 0 || choose(4) > 0) ? current(through) : null,
        };
        answers.push({ kind: "available", page });
        whole = applyExecutionPublicationPage(whole, page);
        seen.add(batches.length === 0 ? "nothing new" : headRevision > through ? "a page of several" : page.current === null ? "a head without its state" : "the last page");
      }
      const prepared = await step(session, answers);
      if (prepared.kind !== "complete" && prepared.kind !== "undecided") return assert.fail(JSON.stringify(prepared));
      await prepared.apply?.(session);
      assert.equal(reads.whole, 0);
      assert.deepEqual((await readStoredExecutionPublication(session, id))?.image, whole);
      reads.whole = 0;
    }
  }
  assert.equal(seen.size, 6, [...seen].join(", "));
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
