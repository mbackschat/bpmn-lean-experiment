/** What the page of an instance, which stands while the reader is at another tab, still knows at the return. */
import assert from "node:assert/strict";
import { test } from "node:test";

import type { PublicProcessInstanceIdentity } from "@bpmn-lean/platform-contracts";

import type { OperatorAuditDownload } from "../src/operator-audit-api.ts";
import type { ExecutionPublicationDownload } from "../src/process-execution-api.ts";
import { useExecutionDownload } from "../src/use-execution-download.ts";
import { useOperatorHistory } from "../src/use-operator-history.ts";
import { pageOf } from "./hook-page.ts";

const instance = { processInstanceId: "order-1" } as unknown as PublicProcessInstanceIdentity;

test("a download under way when the reader leaves is dropped, tells nothing later and leaves its button free", async () => {
  const asked: PromiseWithResolvers<ExecutionPublicationDownload>[] = [];
  const api = { getExport: () => { asked.push(Promise.withResolvers()); return asked.at(-1)!.promise; } };
  let isActive = true;
  const page = pageOf(() => useExecutionDownload(api, instance, isActive));
  const look = (next: boolean) => { isActive = next; page.draw(); page.draw(); };
  page.result.start();
  page.draw();
  assert.equal(page.result.isPending, true);
  look(false);
  assert.equal(page.result.isPending, false);
  look(true);
  asked[0]!.reject(new Error("superseded"));
  await page.settle();
  page.draw();
  assert.deepEqual([page.result.hasFailed, page.result.isPending], [false, false]);

  page.result.start();
  page.draw();
  asked[1]!.reject(new Error("refused"));
  await page.settle();
  page.draw();
  assert.deepEqual([page.result.hasFailed, page.result.isPending], [true, false], "the hook tells it, and nothing else of the page hears of it");
  page.result.start();
  page.draw();
  assert.equal(page.result.hasFailed, false, "a new download begins without the note of the last");
  asked[2]!.reject(new Error("refused again"));
  await page.settle();
  look(false);
  look(true);
  assert.equal(page.result.hasFailed, false, "what failed before the reader left is no news at the return");
  page.leave();
});

test("the operator history is read anew at each return and not while the reader is away", async () => {
  const asked: PromiseWithResolvers<OperatorAuditDownload>[] = [];
  const api = { get: () => { asked.push(Promise.withResolvers()); return asked.at(-1)!.promise; }, invalidate: () => undefined };
  let isActive = true;
  const page = pageOf(() => useOperatorHistory(api, instance, isActive));
  const look = (next: boolean) => { isActive = next; page.draw(); page.draw(); };
  const [first, second] = [{ filename: "first" }, { filename: "second" }] as unknown as readonly [OperatorAuditDownload, OperatorAuditDownload];
  asked[0]!.resolve(first);
  await page.settle();
  assert.deepEqual(page.result, { kind: "current", download: first });
  look(false);
  assert.equal(asked.length, 1);
  look(true);
  assert.deepEqual([asked.length, page.result], [2, { kind: "pending" }]);
  asked[1]!.resolve(second);
  await page.settle();
  assert.deepEqual(page.result, { kind: "current", download: second });

  look(false);
  look(true);
  look(false);
  asked[2]!.reject(new Error("given up"));
  await page.settle();
  assert.notEqual(page.result.kind, "failed", "an answer to a reading the reader left says nothing");
  page.leave();
});
