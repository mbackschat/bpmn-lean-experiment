import assert from "node:assert/strict";
import { request as sendNodeRequest } from "node:http";
import type { ClientRequest } from "node:http";
import { test } from "node:test";

import { AuditSearchService, IncidentAuditSearchService, PostgresqlAuditRepository, PostgresqlIncidentAuditRepository } from "@bpmn-lean/platform-audit";
import type { PublicProcessInstanceIdentity } from "@bpmn-lean/platform-contracts";
import { recordingInternalFailures } from "@bpmn-lean/platform-contracts/testing";
import { FakeActorResolver, OperationsAuthorizationPolicy, TaskAuthorizationPolicy } from "@bpmn-lean/platform-identity-policy";
import { IncidentHttpRoutes, OperatorAuditExportHttpRoutes, OperatorAuditExportService } from "@bpmn-lean/platform-operate";
import type { PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import { createPlatformHttpServer } from "@bpmn-lean/platform-server";
import { WorkAuditService, WorkHttpRoutes } from "@bpmn-lean/platform-work";

/** Longer than a test may take, so that nothing but the request's end or the server's ends a wait. */
const wait = { limitMs: 10_000, intervalMs: 5 };

const definition: PublicProcessInstanceIdentity["definition"] = {
  processId: "Process", version: 1,
  source: { kind: "bpmnSource", id: "process.bpmn", sha256: "a".repeat(64), byteLength: 1, declaredEncoding: "UTF-8", decodedAs: "UTF-8" },
  semanticProfile: "profile", startCapabilities: { messageStarts: [], timerStarts: [] }, sourceOverlay: null,
};

const looks = [
  "/api/v1/work-audit?actionKind=claim",
  "/api/v1/incident-audit",
  "/api/v1/process-instances/Instance_1/operator-audit/export",
] as const;

for (const path of looks) {
  test(`${path.split("?")[0]} stops waiting for a delivery when its client leaves`, { timeout: 5_000 }, async () => {
    const { server, reported, waiting, statements } = await undeliveredServer();
    try {
      const client = await sent(server.port, path);
      await waiting();
      client.destroy();
      let before: number;
      do {
        before = statements();
        await new Promise((resolve) => setTimeout(resolve, 10 * wait.intervalMs));
      } while (statements() !== before);
      assert.equal(reported(), 0, "a client that left is no failure of the server");
    } finally {
      await server.close();
    }
  });

  test(`${path.split("?")[0]} stops waiting for a delivery when the server stops`, { timeout: 5_000 }, async () => {
    const { server, waiting } = await undeliveredServer();
    let answered: Promise<number>;
    try {
      const client = await sent(server.port, path);
      answered = new Promise((resolve, reject) => { client.once("response", (response) => { response.resume(); resolve(response.statusCode ?? 0); }).once("error", reject); });
      await waiting();
    } finally {
      await server.close();
    }
    assert.ok([500, 503].includes(await answered));
  });
}

/** A server whose streams each hold one event that is never delivered. */
async function undeliveredServer() {
  let statements = 0;
  const query = async () => {
    statements += 1;
    return { rows: [{ source_head: "1", sink_head: "0", exceeds: false }], rowCount: 1 };
  };
  const database = { query } as unknown as PostgresqlRuntime;
  const workAudit = new PostgresqlAuditRepository(database, wait);
  const incidentAudit = new PostgresqlIncidentAuditRepository(database, wait);
  const actors = new FakeActorResolver({ id: "operator-1", groups: ["operators"] });
  const authorization = new OperationsAuthorizationPolicy("operators");
  const outbox = { reconcileAll: async () => undefined };
  const recorded = recordingInternalFailures();
  const reportInternalFailure = recorded.reporter;
  const work = new WorkHttpRoutes({
    tasks: {} as never,
    audit: new WorkAuditService({ actors, authorization: new TaskAuthorizationPolicy("operators"), outbox, audit: new AuditSearchService(workAudit) }),
    hasUnrecordedInstances: async () => false, reportInternalFailure,
  });
  const incidents = new IncidentHttpRoutes({
    actors, authorization, aggregation: {} as never, mutations: {} as never,
    audit: new IncidentAuditSearchService(incidentAudit), outbox, reportInternalFailure,
  });
  const exports = new OperatorAuditExportHttpRoutes({
    actors, authorization,
    registrations: { getConfirmed: async (processInstanceId) => ({ processInstanceId, definition }) },
    exports: new OperatorAuditExportService({ workOutbox: outbox, incidentOutbox: outbox, workAudit, incidentAudit, releases: { audit: async () => null } }),
    reportInternalFailure,
  });
  const server = createPlatformHttpServer({
    publicOrigin: "http://public.example", reportInternalFailure,
    routes: [(request) => exports.handle(request), (request) => incidents.handle(request), (request) => work.handle(request)],
  });
  await new Promise<void>((resolve, reject) => { server.once("error", reject).listen(0, "127.0.0.1", resolve); });
  const address = server.address();
  assert.ok(address !== null && typeof address === "object");
  return {
    server: { port: address.port, close: () => new Promise<void>((resolve, reject) => { server.close((error) => error === undefined ? resolve() : reject(error)); }) },
    reported: () => recorded.reports.length,
    statements: () => statements,
    waiting: () => until(() => statements >= 3),
  };
}

async function until(reached: () => boolean): Promise<void> {
  for (let tries = 0; !reached(); tries += 1) {
    assert.ok(tries < 1_000, "the server never came that far");
    await new Promise((resolve) => setTimeout(resolve, 1));
  }
}

async function sent(port: number, path: string): Promise<ClientRequest> {
  const client = sendNodeRequest({ host: "127.0.0.1", port, path, agent: false });
  client.on("error", () => undefined);
  client.end();
  return client;
}
