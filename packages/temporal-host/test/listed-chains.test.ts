/** The list of an engine's chains: what is asked of the server, how a page leads to the next, and what is read of each chain. */
import assert from "node:assert/strict";
import { test } from "node:test";

import { ServiceError, type Client } from "@temporalio/client";

const { ListRefusedError } = await import(new URL("../dist/process-port.js", import.meta.url).href) as typeof import("../src/process-port.ts");
const { listChains } = await import(new URL("../dist/listed-chains.js", import.meta.url).href) as typeof import("../src/listed-chains.ts");

type Execution = Readonly<{ id: string; seconds: number; taskQueue: string; memo?: Readonly<Record<string, string>> }>;

/** A server that keeps `executions` in pages of two, whose tokens are the number of the next one; a memo's payload is JSON text turned round by a codec. */
function server(executions: readonly Execution[]) {
  const asked: { query: string; pageSize: number; token: readonly number[] | null }[] = [];
  const turned = (text: string) => [...text].reverse().join("");
  const client = {
    options: { namespace: "orders", loadedDataConverter: {
      payloadCodecs: [{ decode: async (payloads: readonly string[]) => payloads.map(turned) }],
      payloadConverter: { fromPayload: (payload: string) => JSON.parse(payload) as unknown },
    } },
    workflowService: { listWorkflowExecutions: async ({ namespace, query, pageSize, nextPageToken }: { namespace: string; query: string; pageSize: number; nextPageToken: Uint8Array | null }) => {
      assert.equal(namespace, "orders");
      asked.push({ query, pageSize, token: nextPageToken === null ? null : [...nextPageToken] });
      const from = nextPageToken?.[0] ?? 0;
      return {
        executions: executions.slice(from, from + 2).map(({ id, seconds, taskQueue, memo }) => ({
          execution: { workflowId: id, runId: `run of ${id}` }, taskQueue, startTime: { seconds: { toNumber: () => seconds }, nanos: 7_000_000 },
          memo: memo === undefined ? null : { fields: Object.fromEntries(Object.entries(memo).map(([name, text]) => [name, turned(text)])) },
        })),
        nextPageToken: from + 2 < executions.length ? Uint8Array.of(from + 2) : new Uint8Array(),
      };
    } },
  };
  return { asked, client: client as unknown as Client };
}

test("the chains of a queue are listed page by page with their memos and marks, one whose memo does not decode without either, a Run that made no step with a mark of its own, and those of another queue not", async () => {
  const taskQueue = 'bpmn"\\';
  const { asked, client } = server([
    { id: "a", seconds: 10, taskQueue, memo: { of: '"a"', nested: '{"n":1}', changeMark: "12" } }, { id: "b", seconds: 11, taskQueue, memo: { of: '"b"' } },
    { id: "of a queue that begins alike", seconds: 12, taskQueue: "bpmn-other" }, { id: "c", seconds: 12, taskQueue: "bpmn", memo: { of: "no JSON" } },
  ]);
  const first = await listChains(client, taskQueue, 1_000, null, false);
  assert.deepEqual(first.chains, [{ workflowId: "a", startedMs: 10_007, memo: { of: "a", nested: { n: 1 }, changeMark: 12 }, mark: "run of a:12" },
    { workflowId: "b", startedMs: 11_007, memo: { of: "b" }, mark: "run of b:0" }]);
  assert.deepEqual(await listChains(client, "bpmn", null, first.next, false), { chains: [{ workflowId: "c", startedMs: 12_007, memo: null, mark: null }], next: null });
  await listChains(client, "bpmn", null, null, true);
  assert.deepEqual(asked, [
    { query: 'TaskQueue STARTS_WITH "bpmn" AND WorkflowType = "runProcess" AND ExecutionStatus != "ContinuedAsNew" AND StartTime >= "1970-01-01T00:00:01.000Z"', pageSize: 500, token: null },
    { query: 'TaskQueue = "bpmn" AND WorkflowType = "runProcess" AND ExecutionStatus != "ContinuedAsNew"', pageSize: 500, token: [2] },
    { query: 'TaskQueue = "bpmn" AND WorkflowType = "runProcess" AND ExecutionStatus = "Running"', pageSize: 500, token: null },
  ]);
});

test("a question that the server has no room for is told apart from every other failure", async () => {
  const asked = async (error: Error) => {
    const client = { options: { namespace: "orders" }, workflowService: { listWorkflowExecutions: async () => { throw error; } } } as unknown as Client;
    return await listChains(client, "bpmn", null, null, true).then(() => null, (thrown: unknown) => thrown);
  };
  const failed = (code: number) => Object.assign(new Error("namespace rate limit exceeded"), { code, details: "namespace rate limit exceeded", metadata: {} });
  const [direct, wrapped] = [failed(8), new ServiceError("the SDK's error", { cause: failed(8) })];
  for (const error of [direct, wrapped]) {
    const thrown = await asked(error);
    assert.ok(thrown instanceof ListRefusedError);
    assert.equal(thrown.cause, error);
  }
  for (const other of [failed(14), new Error("no answer")]) assert.equal(await asked(other), other);
});
