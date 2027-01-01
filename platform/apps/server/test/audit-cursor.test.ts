import assert from "node:assert/strict";
import { test } from "node:test";

import { AuditSearchService, IncidentAuditSearchService } from "@bpmn-lean/platform-audit";
import type { HistoryReading } from "@bpmn-lean/platform-audit";
import type { InternalFailureReporter } from "@bpmn-lean/platform-contracts";
import { recordingInternalFailures, wholeHistory } from "@bpmn-lean/platform-contracts/testing";
import { IncidentHttpRoutes } from "@bpmn-lean/platform-operate";
import { WorkHttpRoutes } from "@bpmn-lean/platform-work";

type Search = () => Promise<HistoryReading<never>>;

const audits = {
  "work-audit": (search: Search, reportInternalFailure: InternalFailureReporter) => {
    const service = new AuditSearchService({ search } as never);
    return new WorkHttpRoutes({
      tasks: {} as never,
      audit: { search: async (request) => await service.search({ ...request, actorId: "actor-1" } as never) },
      hasUnrecordedInstances: async () => false,
      reportInternalFailure,
    });
  },
  "incident-audit": (search: Search, reportInternalFailure: InternalFailureReporter) =>
    new IncidentHttpRoutes({
      actors: { resolveActor: () => ({ id: "operator-1", groups: [] }) },
      authorization: { decide: () => "permitted" },
      aggregation: {},
      mutations: {},
      audit: new IncidentAuditSearchService({ search } as never),
      outbox: { reconcileAll: async () => undefined },
      reportInternalFailure,
    } as never),
} as const;

for (const [path, routesOf] of Object.entries(audits)) {
  test(`${path} blames the caller for a cursor that names no ordinal, before any search`, async () => {
    let searches = 0;
    const recorded = recordingInternalFailures();
    const routes = routesOf(async () => {
      searches += 1;
      return { entries: [], completeness: wholeHistory.completeness };
    }, recorded.reporter);
    const ordinals = ["0", "01", "-1", "x", "9007199254740992"].map((text) => `v1.${Buffer.from(text).toString("base64url")}`);
    for (const cursor of ["v1.!", "v1.MR", ...ordinals]) {
      const response = await routes.handle(new Request(`http://platform.test/api/v1/${path}?cursor=${cursor}`));
      assert.equal(response?.status, 400, cursor);
      assert.equal((await response!.json() as { error: { code: string } }).error.code, "invalidRequest");
    }
    assert.equal(searches, 0);
    assert.deepEqual(recorded.reports, []);
    assert.equal((await routes.handle(new Request(`http://platform.test/api/v1/${path}?cursor=v1.MQ`)))?.status, 200);
    assert.equal(searches, 1);
  });

  test(`${path} answers a type error of its repository as the platform's own failure`, async () => {
    const recorded = recordingInternalFailures();
    const failure = new TypeError("stored audit ordinal must be a positive safe integer");
    const routes = routesOf(async () => { throw failure; }, recorded.reporter);
    const response = await routes.handle(new Request(`http://platform.test/api/v1/${path}?cursor=v1.MQ`));
    assert.equal(response?.status, 500);
    assert.deepEqual(recorded.reports.map(({ error }) => error), [failure]);
  });
}
