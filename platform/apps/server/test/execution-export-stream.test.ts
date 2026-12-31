/** The export of a long history over a real socket: how it ends where it cannot be whole, and where nobody waits for it. */
import assert from "node:assert/strict";
import { request as sendNodeRequest } from "node:http";
import type { IncomingMessage, Server } from "node:http";
import type { AddressInfo } from "node:net";
import { test } from "node:test";

import { recordingInternalFailures } from "@bpmn-lean/platform-contracts/testing";
import { ExecutionPublicationHttpRoutes, PostgresqlExecutionProjectionReader } from "@bpmn-lean/platform-operate";
import { createPlatformHttpServer } from "@bpmn-lean/platform-server";

import { exportDatabase } from "../../../modules/operate/test/export-database-fixture.ts";
import { longExecution } from "../../../modules/operate/test/long-history-fixture.ts";

const path = "/api/v1/process-instances/Instance_1/execution/export";

type Queries = Readonly<{ query: (statement: Readonly<{ text: string; values?: readonly unknown[] }>) => Promise<unknown> }>;

/** A server over a history of 250 batches in the shared store, whose statements after the first part wait for `letMore`. */
function exporting() {
  const database = exportDatabase({ batches: longExecution(250).batches, headRevision: 250 });
  const answers: Queries = database.runtime;
  const more = Promise.withResolvers<void>();
  const gate = Promise.withResolvers<void>();
  const runtime: Queries = {
    query: async (statement) => {
      if (statement.text.includes("from_revision < $3") && Number(statement.values![1]) > 0) {
        more.resolve();
        await gate.promise;
      }
      return await answers.query(statement);
    },
  };
  const recorded = recordingInternalFailures();
  const routes = new ExecutionPublicationHttpRoutes({
    actors: { resolveActor: () => ({ id: "operator-1", groups: [] }) },
    authorization: { decide: () => "permitted" },
    projectedReads: new PostgresqlExecutionProjectionReader({ runtime: runtime as never, maxAgeMs: 1_000 }),
    reportInternalFailure: recorded.reporter,
  } as never);
  const server = createPlatformHttpServer({
    publicOrigin: "http://public.example",
    reportInternalFailure: recorded.reporter,
    routes: [(request) => routes.handle(request)],
  });
  const failures = () => recorded.reports.map((report) => [report.method, report.path, (report.error as Error).message]);
  return { server, database, failures, askedForMore: more.promise, letMore: () => { gate.resolve(); } };
}

async function listening(server: Server, run: (port: number) => Promise<void>): Promise<void> {
  await new Promise<void>((resolve) => { server.listen(0, "127.0.0.1", resolve); });
  try {
    await run((server.address() as AddressInfo).port);
  } finally {
    server.closeAllConnections();
    if (server.listening) await new Promise((resolve) => { server.close(resolve); });
  }
}

/** A download that the client has begun to take, and has not taken whole. */
async function begun(port: number) {
  const request = sendNodeRequest({ host: "127.0.0.1", port, path }).on("error", () => undefined);
  request.end();
  const response = await new Promise<IncomingMessage>((resolve) => { request.once("response", resolve); });
  response.on("error", () => undefined).resume();
  return { request, response };
}

test("damage that only a later part of the export holds breaks the download off, and the log names the instance", { timeout: 10_000 }, async () => {
  const at = exporting();
  at.database.damage.set(230, { record_json: "{}" });
  at.letMore();
  await listening(at.server, async (port) => {
    const response = await fetch(`http://127.0.0.1:${port}${path}`);
    assert.equal(response.status, 200);
    assert.ok(Number(response.headers.get("content-length")) > 0);
    await assert.rejects(response.blob(), TypeError);
  });
  assert.deepEqual(at.failures().map(([method, reported]) => [method, reported]), [["GET", path]]);
});

test("a client that hangs up within the export is no failure, and no further part is read for it", { timeout: 10_000 }, async () => {
  const at = exporting();
  const hungUp = Promise.withResolvers<void>();
  at.server.on("connection", (socket) => { socket.once("close", () => { hungUp.resolve(); }); });
  await listening(at.server, async (port) => {
    const { request } = await begun(port);
    await at.askedForMore;
    request.destroy();
    await hungUp.promise;
    at.letMore();
    await new Promise((resolve) => { setTimeout(resolve, 50); });
  });
  assert.deepEqual([at.failures(), at.database.portions], [[], [0, 100]]);
});

test("a server that stops breaks off the export under way without waiting for its client, which is no failure either", { timeout: 10_000 }, async () => {
  const at = exporting();
  await listening(at.server, async (port) => {
    const { response } = await begun(port);
    await at.askedForMore;
    const cut = new Promise((resolve) => { response.once("close", resolve); });
    await new Promise((resolve) => { at.server.close(resolve); });
    await cut;
    assert.equal(response.complete, false);
  });
  at.letMore();
  assert.deepEqual(at.failures(), []);
});
