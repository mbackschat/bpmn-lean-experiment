import assert from "node:assert/strict";
import test from "node:test";

import {
  OperatorAuditUnavailableMessage,
  operatorAuditExportFilename,
  operatorAuditExportPath,
  serializeOperatorAuditExport,
} from "@bpmn-lean/platform-contracts";
import type { InternalFailureReporter } from "@bpmn-lean/platform-contracts";
import {
  OperatorAuditExportHttpRoutes,
} from "@bpmn-lean/platform-operate";
import {
  OperationsAuthorizationDecision,
  OperationsAuthorizationSurface,
} from "@bpmn-lean/platform-identity-policy";

import {
  recordingInternalFailures,
  unexpectedInternalFailure,
} from "@bpmn-lean/platform-contracts/testing";
import {
  operatorAuditExport,
  operatorAuditInstance,
} from "./operator-audit-export-fixture.ts";

test("serves exact canonical attachment bytes after authorization and confirmed lookup", async () => {
  const calls = counters();
  const routes = createRoutes(calls);
  const response = await routes.handle(request(
    operatorAuditExportPath(operatorAuditInstance.processInstanceId),
  ));
  assert.equal(response?.status, 200);
  assert.equal(response?.headers.get("content-type"), "application/json; charset=utf-8");
  assert.equal(
    response?.headers.get("content-disposition"),
    `attachment; filename="${operatorAuditExportFilename(operatorAuditInstance.processInstanceId, true)}"`,
  );
  assert.deepEqual(
    new Uint8Array(await response!.arrayBuffer()),
    serializeOperatorAuditExport(operatorAuditExport(), operatorAuditInstance),
  );
  assert.deepEqual(calls.surfaces, [OperationsAuthorizationSurface.OperatorAudit]);
  assert.deepEqual(calls.registrations, [operatorAuditInstance.processInstanceId]);
  assert.deepEqual(calls.exports, [operatorAuditInstance.processInstanceId]);
});

test("names an export with gaps INCOMPLETE, whichever of its two lists has them", async () => {
  const whole = operatorAuditExport();
  const gap = { marks: [{ kind: "missing", position: 1, count: 2 }], completeness: { comparison: "compared", damaged: 0, missing: 2, notCopied: 0 } } as const;
  for (const list of ["work", "incidentActions"] as const) {
    const exportBytes = serializeOperatorAuditExport({ ...whole, [list]: { ...whole[list], ...gap } }, operatorAuditInstance);
    const response = await createRoutes(counters(), { exportBytes }).handle(request(operatorAuditExportPath(operatorAuditInstance.processInstanceId)));
    assert.equal(response?.status, 200);
    assert.equal(response?.headers.get("content-disposition"), 'attachment; filename="operator-audit-INCOMPLETE-Instance_1.json"', list);
    assert.deepEqual(new Uint8Array(await response!.arrayBuffer()), exportBytes);
  }
});

test("denies before confirmed lookup or audit work", async () => {
  const calls = counters();
  const routes = createRoutes(calls, { permitted: false });
  const response = await routes.handle(request(operatorAuditExportPath("secret")));
  assert.equal(response?.status, 403);
  await assertError(response, "forbidden", "The requested operator audit is forbidden.");
  assert.deepEqual(calls.registrations, []);
  assert.deepEqual(calls.exports, []);
});

test("distinguishes unknown confirmed identity, audit unavailability, and internal failures", async () => {
  const missingCalls = counters();
  const missing = await createRoutes(missingCalls, { registration: null }).handle(
    request(operatorAuditExportPath("missing")),
  );
  assert.equal(missing?.status, 404);
  await assertError(missing, "notFound", "The Process instance was not found.");
  assert.deepEqual(missingCalls.exports, []);

  const unavailableCalls = counters();
  const exportFailure = new Error("snapshot failed");
  const unavailableReports = recordingInternalFailures();
  const unavailable = await createRoutes(unavailableCalls, {
    exportFailure,
    reportInternalFailure: unavailableReports.reporter,
  }).handle(request(operatorAuditExportPath(operatorAuditInstance.processInstanceId)));
  assert.equal(unavailable?.status, 503);
  await assertError(
    unavailable,
    "operatorAuditUnavailable",
    OperatorAuditUnavailableMessage,
  );
  assert.deepEqual(unavailableReports.reports.map(({ error }) => error), [exportFailure]);

  for (const failure of ["actor", "authorization", "registration"] as const) {
    const calls = counters();
    const recorded = recordingInternalFailures();
    const path = operatorAuditExportPath(operatorAuditInstance.processInstanceId);
    const response = await createRoutes(calls, {
      internalFailure: failure,
      reportInternalFailure: recorded.reporter,
    }).handle(request(path));
    assert.equal(response?.status, 500);
    await assertError(
      response,
      "internalFailure",
      "The operator audit request could not be completed.",
    );
    assert.deepEqual(calls.exports, []);
    assert.equal(recorded.reports.length, 1, failure);
    assert.equal(recorded.reports[0]!.route, "OperatorAuditExportHttpRoutes");
    assert.equal(recorded.reports[0]!.method, "GET");
    assert.equal(recorded.reports[0]!.path, path);
    assert.equal(recorded.reports[0]!.error, internalFailures[failure]);
  }
});

test("rejects noncanonical transport and wrong methods before protected access", async () => {
  const calls = counters();
  const routes = createRoutes(calls);
  const malformed = await routes.handle(request(
    "/api/v1/process-instances/Instance%2f1/operator-audit/export",
  ));
  assert.equal(malformed?.status, 400);
  const method = await routes.handle(request(
    operatorAuditExportPath(operatorAuditInstance.processInstanceId),
    { method: "POST" },
  ));
  assert.equal(method?.status, 405);
  assert.equal(method?.headers.get("allow"), "GET");
  const contentType = await routes.handle(request(
    operatorAuditExportPath(operatorAuditInstance.processInstanceId),
    { headers: { "content-type": "application/json" } },
  ));
  assert.equal(contentType?.status, 400);
  const transferEncoded = await routes.handle(request(
    operatorAuditExportPath(operatorAuditInstance.processInstanceId),
    { headers: { "transfer-encoding": "chunked" } },
  ));
  assert.equal(transferEncoded?.status, 400);
  assert.deepEqual(calls.registrations, []);
  assert.deepEqual(calls.exports, []);
  assert.equal(await routes.handle(request("/api/v1/not-operator-audit")), null);
});

test("refuses private host-field bytes returned across the HTTP service boundary", async () => {
  const privateFields = [
    "locator",
    "workflowId",
    "runId",
    "taskQueue",
    "eventHistory",
    "workflowTask",
    "activityAttempt",
    "temporalRetry",
    "transportPayload",
    "privateOrdinal",
    "databasePath",
    "cursor",
  ] as const;

  for (const privateField of privateFields) {
    const calls = counters();
    const exportBytes = new TextEncoder().encode(JSON.stringify({
      ...operatorAuditExport(),
      nestedPrivateHostFact: { [privateField]: `private-${privateField}` },
    }));
    const recorded = recordingInternalFailures();
    const response = await createRoutes(calls, {
      exportBytes,
      reportInternalFailure: recorded.reporter,
    }).handle(request(
      operatorAuditExportPath(operatorAuditInstance.processInstanceId),
    ));
    assert.equal(response?.status, 503, privateField);
    assert.equal(recorded.reports.length, 1, privateField);
    assert.equal(String(recorded.reports[0]!.error).includes(`private-${privateField}`), false);
    await assertError(response, "operatorAuditUnavailable", OperatorAuditUnavailableMessage);
  }
});

const internalFailures = {
  actor: new Error("actor failure"),
  authorization: new Error("authorization failure"),
  registration: new Error("registration failure"),
} as const;

function createRoutes(
  calls: ReturnType<typeof counters>,
  options: Readonly<{
    permitted?: boolean;
    registration?: typeof operatorAuditInstance | null;
    exportFailure?: Error;
    exportBytes?: Uint8Array;
    internalFailure?: "actor" | "authorization" | "registration";
    reportInternalFailure?: InternalFailureReporter;
  }> = {},
) {
  return new OperatorAuditExportHttpRoutes({
    actors: {
      resolveActor: () => {
        if (options.internalFailure === "actor") throw internalFailures.actor;
        return { id: "operator-1", groups: ["operators"] };
      },
    },
    authorization: {
      decide: (_actor, surface) => {
        calls.surfaces.push(surface);
        if (options.internalFailure === "authorization") {
          throw internalFailures.authorization;
        }
        return options.permitted === false
          ? OperationsAuthorizationDecision.Forbidden
          : OperationsAuthorizationDecision.Permitted;
      },
    },
    registrations: {
      getConfirmed: async (processInstanceId) => {
        calls.registrations.push(processInstanceId);
        if (options.internalFailure === "registration") {
          throw internalFailures.registration;
        }
        return options.registration === undefined
          ? operatorAuditInstance
          : options.registration;
      },
    },
    exports: {
      create: async (instance) => {
        calls.exports.push(instance.processInstanceId);
        if (options.exportFailure !== undefined) throw options.exportFailure;
        if (options.exportBytes !== undefined) return options.exportBytes;
        return serializeOperatorAuditExport(operatorAuditExport(), instance);
      },
    },
    reportInternalFailure: options.reportInternalFailure ?? unexpectedInternalFailure,
  });
}

function counters() {
  return {
    surfaces: [] as OperationsAuthorizationSurface[],
    registrations: [] as string[],
    exports: [] as string[],
  };
}

function request(path: string, init?: RequestInit): Request {
  return new Request(`http://platform.test${path}`, init);
}

async function assertError(
  response: Response | null | undefined,
  code: string,
  message: string,
): Promise<void> {
  assert.deepEqual(await response?.json(), { error: { code, message } });
}
