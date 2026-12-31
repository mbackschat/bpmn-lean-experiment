/** What the page of an instance, which stands while the reader is at another tab, still knows at the return. */
import assert from "node:assert/strict";
import { test } from "node:test";

import { QueryClientProvider } from "@tanstack/react-query";
import { createElement } from "react";

import type { PublicProcessInstanceIdentity } from "@bpmn-lean/platform-contracts";

import { OperatorAuditApiError } from "../src/operator-audit-api.ts";
import type { OperatorAuditDownload } from "../src/operator-audit-api.ts";
import type { ExecutionPublicationDownload } from "../src/process-execution-api.ts";
import { ProcessExecutionIncompleteDownloadError, ProcessExecutionUnavailableError } from "../src/process-execution-api.ts";
import { useExecutionDownload } from "../src/use-execution-download.ts";
import { useOperatorHistory } from "../src/use-operator-history.ts";
import { createQueryClient } from "../src/query-client.ts";
import { pageOf, visibleBrowser } from "./hook-page.ts";

const instance = { processInstanceId: "order-1" } as unknown as PublicProcessInstanceIdentity;

test("a download under way when the reader leaves is dropped, tells nothing later and leaves its button free", async () => {
  const asked: PromiseWithResolvers<ExecutionPublicationDownload>[] = [];
  const ends: (AbortSignal | undefined)[] = [];
  const api = { getExport: (_instance: unknown, end?: AbortSignal) => { ends.push(end); asked.push(Promise.withResolvers()); return asked.at(-1)!.promise; } };
  let isActive = true;
  const page = pageOf(() => useExecutionDownload(api, instance, isActive));
  const look = (next: boolean) => { isActive = next; page.draw(); page.draw(); };
  page.result.start();
  page.draw();
  assert.equal(page.result.isPending, true);
  assert.equal(ends[0]?.aborted, false);
  look(false);
  assert.equal(page.result.isPending, false);
  assert.equal(ends[0]?.aborted, true, "the server reads on for nobody otherwise");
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
  assert.deepEqual([page.result.hasFailed, page.result.why, page.result.isPending], [true, null, false], "the hook tells it, and nothing else of the page hears of it");
  page.result.start();
  page.draw();
  assert.equal(page.result.hasFailed, false, "a new download begins without the note of the last");
  asked[2]!.reject(new ProcessExecutionUnavailableError("It is too old."));
  await page.settle();
  page.draw();
  assert.deepEqual([page.result.hasFailed, page.result.why], [true, "It is too old."]);
  page.result.start();
  asked[3]!.reject(new ProcessExecutionIncompleteDownloadError());
  await page.settle();
  page.draw();
  assert.deepEqual([page.result.hasFailed, page.result.why],
    [true, "The file arrived incomplete, so it was not saved. The server's log may say why."]);
  look(false);
  look(true);
  assert.equal(page.result.hasFailed, false, "what failed before the reader left is no news at the return");
  page.leave();
});

test("the operator history is read anew at each return, with the last one in its place until the answer and where none comes", async (t) => {
  t.mock.timers.enable({ apis: ["setTimeout", "Date"], now: Date.UTC(2026, 11, 31, 9) });
  visibleBrowser(t);
  const asked: PromiseWithResolvers<OperatorAuditDownload>[] = [];
  const api = { get: () => { asked.push(Promise.withResolvers()); return asked.at(-1)!.promise; } };
  let [isActive, shownInstance] = [true, instance];
  const client = createQueryClient();
  const page = pageOf(() => useOperatorHistory(api, shownInstance, isActive), (inner) => createElement(QueryClientProvider, { client, children: inner }));
  const settle = async (ms = 0) => { t.mock.timers.tick(ms); for (let turn = 0; turn < 3; turn += 1) { await page.settle(); t.mock.timers.tick(0); } };
  const look = async (next: boolean) => { isActive = next; page.draw(); await settle(); };
  const shown = () => { const { readNow: _readNow, ...rest } = page.result; return rest; };
  const nothing = { shown: null, failure: null, isRefused: false, isRefreshing: false, oldSinceMs: null, notReadSinceMs: null };
  const [first, second, other] = ["first", "second", "other"].map((filename) => ({ filename })) as unknown as readonly [OperatorAuditDownload, OperatorAuditDownload, OperatorAuditDownload];
  await settle();
  assert.deepEqual(shown(), nothing);
  asked[0]!.resolve(first);
  await settle();
  assert.deepEqual(shown(), { ...nothing, shown: first });
  await look(false);
  assert.equal(asked.length, 1, "nobody reads for a reader who is away");
  await look(true);
  assert.deepEqual([asked.length, shown()], [2, { ...nothing, shown: first, isRefreshing: true }]);
  asked[1]!.resolve(second);
  await settle();
  assert.deepEqual(shown(), { ...nothing, shown: second });

  await look(false);
  await look(true);
  await look(false);
  await look(true);
  assert.equal(asked.length, 4, "a reading that began before the reader left does not answer the return");
  asked[2]!.resolve(first);
  asked[3]!.reject(new Error("away"));
  await settle();
  assert.deepEqual(shown(), { ...nothing, shown: second }, "one failure passes unnoticed");
  await settle(5_000);
  asked[4]!.reject(new Error("away"));
  await settle();
  assert.deepEqual(shown(), { ...nothing, shown: second, notReadSinceMs: Date.UTC(2026, 11, 31, 9) });

  shownInstance = { processInstanceId: "order-2" } as unknown as PublicProcessInstanceIdentity;
  page.draw();
  assert.deepEqual(shown(), nothing, "the history of another instance never stands under this one");
  await settle();
  asked[5]!.reject(new Error("away"));
  await settle();
  assert.deepEqual([shown().shown, shown().failure?.message, shown().notReadSinceMs], [null, "away", null]);
  shownInstance = instance;
  page.draw();
  await settle();
  asked[6]!.resolve(other);
  await settle();
  assert.deepEqual(shown(), { ...nothing, shown: other });

  await look(false);
  await look(true);
  const refusal = new OperatorAuditApiError(403, "forbidden", "The operator history is forbidden.");
  asked[7]!.reject(refusal);
  await settle();
  await settle(60_000);
  assert.deepEqual([asked.length, shown()], [8, { ...nothing, failure: refusal, isRefused: true }], "a refusal is an answer, and the page does not ask again by itself");
  page.leave();
});
