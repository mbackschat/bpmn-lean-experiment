/**
 * What becomes of the replay of a closed Run when its process stops: it serves whoever asks next, so it has no reader left whose end
 * would end it, and closing a connection ends no call under way.
 */
import assert from "node:assert/strict";
import { once } from "node:events";
import { test } from "node:test";

import { Client, Connection } from "@temporalio/client";

import type { PublicationPage } from "../src/publication.ts";
import { field, grpcServer, payloads, queryAnswer } from "./fixtures/grpc-server.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../dist/${module}.js`, import.meta.url).href);
const { EarlierRuns, runReads } = await load("earlier-runs") as typeof import("../src/earlier-runs.ts");
const { createHostClientRuntime } = await load("host-runtime") as typeof import("../src/host-runtime.ts");
const { PageKind } = await load("publication") as typeof import("../src/publication.ts");
const { recordingRetries } = await load("transmissions") as typeof import("../src/transmissions.ts");

const pause = (ms: number): Promise<void> => new Promise((resolve) => { setTimeout(resolve, ms); });
const latestPage: PublicationPage = { kind: PageKind.Available, headRevision: 9, execution: [], occurrences: [] };

test("a connection that closes while the server is away is not met by a repeat of the replay, which would end the process", async () => {
  const connection = Connection.lazy({ address: "127.0.0.1:1", interceptors: [recordingRetries] });
  const replays = runReads(new Client({ connection }), new AbortController().signal);
  const runs = new EarlierRuns({
    ...replays, current: async () => "second", beginning: async (_, runId) => ({ base: runId === "second" ? 5 : 0, predecessor: runId === "second" ? "first" : null, startedAtMs: 0 }),
    page: async (workflowId, runId, ...rest) => runId === "second" ? latestPage : await replays.page(workflowId, runId, ...rest),
  });
  assert.deepEqual(await runs.read("W", 0, 100), { kind: "pending", paused: false });
  await pause(100);
  await connection.close();
  // The SDK would repeat the request by then, which a closed channel throws at out of a timer (TD-010); the runner reports it here.
  await pause(700);
});

test("closing a deployment's client ends the replay of a closed Run that is under way", { timeout: 10_000 }, async () => {
  const run = { first: "0f0e0d0c-0000-4000-8000-000000000001", second: "0f0e0d0c-0000-4000-8000-000000000002" };
  const now = field(1, 1_700_000_000);
  const described = field(2, Buffer.concat([
    field(1, Buffer.concat([field(1, "W"), field(2, run.second)])), field(2, field(1, "process")), field(3, now), field(5, 1), field(9, now), field(13, "q"),
  ]));
  /** The first Event of a Run, by what it was handed. */
  const began = (args: unknown, predecessor: string): Buffer => field(1, field(1, Buffer.concat([
    field(1, 1), field(2, now), field(3, 1), field(6, Buffer.concat([field(6, payloads(args)), field(10, predecessor)]))])));
  const { promise: replayed, resolve: replays } = Promise.withResolvers<{ readonly ended: Promise<unknown> }>();
  const server = await grpcServer(({ method, body, stream, reply }) => {
    switch (method) {
      case "DescribeWorkflowExecution": reply(described); break;
      case "GetWorkflowExecutionHistory": reply(body.includes(run.second) ? began({ kind: "continue", cursor: { revision: 5 } }, run.first) : began({ kind: "start" }, "")); break;
      case "QueryWorkflow":
        if (body.includes(run.first)) replays({ ended: once(stream, "close") });
        else reply(queryAnswer(body.includes(run.second) ? latestPage : { kind: PageKind.Gap, retainedAfterRevision: 5 }));
        break;
      default: reply(Buffer.alloc(0));
    }
  });
  try {
    const runtime = createHostClientRuntime({ address: server.address, namespace: "default", taskQueue: "q", tls: null, connectTimeoutMs: 5_000 });
    assert.deepEqual(await runtime.processes.publication("W", 0), { kind: "pending", paused: false });
    const { ended } = await replayed;
    const from = Date.now();
    await runtime.close();
    assert.equal(await Promise.race([ended.then(() => "ended"), pause(2_000).then(() => "goes on")]), "ended");
    assert.ok(Date.now() - from < 1_000);
  } finally {
    server.close();
  }
});
