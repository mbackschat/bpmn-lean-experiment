/** What the page of one Process instance is told of its due steps that wait: the route, and the stored reading it comes from in shared mode. */
import assert from "node:assert/strict";
import { test } from "node:test";

import { instanceWaitingStepsPath, waitingStepsNotKnown } from "@bpmn-lean/platform-contracts";
import type { DiagnosedFailure, PublicInstanceWaitingSteps } from "@bpmn-lean/platform-contracts";
import { recordingInternalFailures } from "@bpmn-lean/platform-contracts/testing";
import { OperationsAuthorizationDecision, OperationsAuthorizationSurface } from "@bpmn-lean/platform-identity-policy";
import { InstanceWaitingStepsHttpRoutes, PostgresqlIncidentSnapshotReader } from "@bpmn-lean/platform-operate";

const occurrence = { processInstanceId: "order/1", elementId: "Remind", activation: 1 };
const reading = { steps: [{ occurrence, dueAt: "2026-12-31T09:12:00.000Z", cause: "earlierSignals" }], moreSteps: 0, awaitedCalls: [], moreAwaitedCalls: 0 } as const;
const address = `http://platform.example${instanceWaitingStepsPath("order/1")}`;

function platform(read: (processInstanceId: string) => Promise<PublicInstanceWaitingSteps | null>, permitted = true) {
  const internal = recordingInternalFailures();
  const asked: string[] = [];
  const surfaces: string[] = [];
  const routes = new InstanceWaitingStepsHttpRoutes({
    actors: { resolveActor: () => ({ id: "someone", groups: [] }) },
    authorization: { decide: (_actor, surface) => { surfaces.push(surface); return permitted ? OperationsAuthorizationDecision.Permitted : OperationsAuthorizationDecision.Forbidden; } },
    read: async (id) => { asked.push(id); return await read(id); },
    reportInternalFailure: internal.reporter,
  });
  const ask = async (init?: RequestInit, url = address) => {
    const response = await routes.handle(new Request(url, init));
    if (response === null) return null;
    return { status: response.status, body: await response.json() as Record<string, unknown> };
  };
  return { ask, asked, surfaces, reports: internal.reports };
}

test("the waiting steps of one instance are told to whoever may see its diagram, and nothing else is answered", async () => {
  const told = { readAt: "2026-12-31T09:20:00.000Z", waitingSteps: reading };
  const { ask, asked, surfaces } = platform(async () => told);
  assert.deepEqual(await ask(), { status: 200, body: told });
  assert.deepEqual([asked, surfaces], [["order/1"], [OperationsAuthorizationSurface.ExecutionDiagram]]);
  assert.equal(await ask(undefined, "http://platform.example/api/v1/process-instances/order/execution?afterRevision=0"), null);
  assert.equal((await ask({ method: "POST" }))?.status, 405);
  assert.equal((await ask(undefined, `${address}?all=1`))?.status, 400);
  assert.equal((await platform(async () => told, false).ask())?.status, 403);
  assert.equal((await platform(async () => null).ask())?.status, 404);
  const failing = platform(async () => { throw new Error("the database is away"); });
  assert.equal((await failing.ask())?.status, 500);
  assert.equal(failing.reports.length, 1);
  // An answer that no page could read is not sent.
  assert.equal((await platform(async () => ({ readAt: null, waitingSteps: reading })).ask())?.status, 500);
});

test("shared mode tells the stored waiting steps with when the engine was asked, and says where it cannot", async () => {
  const stored = async (row: object | null) => {
    const reported: DiagnosedFailure[] = [];
    const reader = new PostgresqlIncidentSnapshotReader({
      runtime: { query: async () => ({ rows: row === null ? [] : [row] }) } as never, maxAgeMs: 60_000, maxIncidentsPerProcess: 10, shownEntries: 10,
      reportUnread: (failure) => { reported.push(failure); },
    });
    return { told: await reader.waitingStepsOf("order/1"), reported: reported.length };
  };
  const row = { read_at_epoch_ms: "1000", unread_cause: null, held_steps_json: "[]", waiting_steps_json: JSON.stringify(reading) };
  const readAt = "1970-01-01T00:00:01.000Z";
  assert.deepEqual(await stored(row), { told: { readAt, waitingSteps: reading }, reported: 0 });
  assert.deepEqual(await stored({ ...row, waiting_steps_json: null }), { told: { readAt, waitingSteps: null }, reported: 0 });
  assert.deepEqual(await stored({ ...row, waiting_steps_json: null, unread_cause: "unanswered" }), { told: { readAt, waitingSteps: waitingStepsNotKnown }, reported: 0 });
  assert.deepEqual(await stored({ ...row, waiting_steps_json: "{}" }), { told: { readAt, waitingSteps: waitingStepsNotKnown }, reported: 1 });
  assert.deepEqual(await stored({ read_at_epoch_ms: null, unread_cause: null, held_steps_json: null, waiting_steps_json: null }), { told: { readAt: null, waitingSteps: null }, reported: 0 });
  // Read before its incidents were asked for: the list calls it not read yet.
  assert.deepEqual(await stored({ ...row, held_steps_json: null, waiting_steps_json: null }), { told: { readAt: null, waitingSteps: null }, reported: 0 });
  assert.deepEqual(await stored(null), { told: null, reported: 0 });
});
