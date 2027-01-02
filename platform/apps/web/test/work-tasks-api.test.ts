import assert from "node:assert/strict";
import { test } from "node:test";

import {
  WorkApiError,
  WorkApiClient,
  WorkProtocolError,
} from "../src/work-tasks-api.ts";

const taskId = {
  processInstanceId: "process-1",
  elementId: "Review",
  activation: 1,
};

test("refuses a completion response with a different action or task identity", async () => {
  const client = clientReturning({
    state: "committed",
    actionId: "different-action",
    taskId,
  });

  await assert.rejects(
    client.complete("complete-1", {
      taskId,
      expectedClaimGeneration: 1,
      submittedValues: [{
        key: "approved",
        value: { kind: "boolean", value: false },
      }],
    }),
    WorkProtocolError,
  );
});

test("rejects escaped-equivalent duplicate keys in a Work response", async () => {
  const client = new WorkApiClient(
    "https://platform.example",
    async () => new Response('{"tasks":[],"\\u0074asks":[]}', {
      status: 200,
      headers: { "content-type": "application/json" },
    }),
  );

  await assert.rejects(client.listTasks(), WorkProtocolError);
});

test("a list comes with its age where the server tells it, and not with half of one", async () => {
  const told = { "Bpmn-Projection-Observed-After-Epoch-Ms": "1000", "Bpmn-Projection-Now-Epoch-Ms": "6000", "Bpmn-Projection-Max-Age-Ms": "30000" };
  const listed = async (headers: object) => await new WorkApiClient("https://platform.example", async () => Response.json({ tasks: [] }, { headers: { ...headers } })).listTasks();
  const { age, ...list } = await listed(told);
  assert.deepEqual([list, age?.oldestEpochMs, age?.freshForMs], [{ tasks: [] }, 1_000, 25_000]);
  assert.deepEqual(await listed({}), { tasks: [] });
  await assert.rejects(listed({ ...told, "Bpmn-Projection-Now-Epoch-Ms": "soon" }), WorkProtocolError);
});

test("reads the negative Integers of a structured form, and none beside them", async () => {
  const detail = structuredDetail({ minimum: -10, maximum: -1, defaultValue: -3 }, 50);
  assert.deepEqual(await clientReturning(detail).getTask(taskId), detail);
  await assert.rejects(clientReturning(structuredDetail({ minimum: 0, maximum: 1, defaultValue: 0 }, -50)).getTask(taskId), WorkProtocolError);
});

test("refuses Boolean stringification in strict task detail", async () => {
  const client = clientReturning({
    workTask: {
      task: {
        id: taskId,
        name: "Review",
        state: "active",
        metadata: {
          assignment: { candidates: [{ kind: "group", id: "reviewers" }] },
          form: { fields: [{ key: "approved", type: "boolean" }] },
        },
      },
      hostingInstance: {
        processInstanceId: "host-1",
        definition: {
          processId: "Review_Process",
          version: 1,
          source: {
            kind: "bpmnSource",
            id: "review.bpmn",
            sha256: "a".repeat(64),
            byteLength: 42,
            declaredEncoding: null,
            decodedAs: "UTF-8",
          },
          semanticProfile: "profile-1",
          sourceOverlay: null,
          startCapabilities: { messageStarts: [], timerStarts: [] },
        },
      },
      claimGeneration: 1,
      claim: { actorId: "demo-user", generation: 1 },
      claimableByCurrentActor: false,
    },
    form: {
      fields: [{
        key: "approved",
        type: "boolean",
        currentValue: { kind: "string", value: "false" },
        compatibility: "compatible",
      }],
      valueVersions: ["RBNvo1WzZ4oRRq0W9-hkng"],
    },
  });

  await assert.rejects(client.getTask(taskId), WorkProtocolError);
});

test("preserves ordered structured-form validation issues from the Work API", async () => {
  const client = new WorkApiClient(
    "https://platform.example",
    async () => new Response(JSON.stringify({
      error: {
        code: "formValidationFailed",
        message: "Structured form validation failed.",
        issues: [{
          code: "requiredFieldNull",
          target: { kind: "field", key: "resolutionReason" },
        }],
      },
    }), {
      status: 422,
      headers: { "content-type": "application/json" },
    }),
  );

  await assert.rejects(
    client.complete("complete-structured", {
      schemaVersion: "bpmn-lean-structured-work-completion/v1",
      taskId,
      expectedClaimGeneration: 1,
      resolutionActionId: "abort",
      fields: { resolutionReason: null },
    }),
    (error: unknown) => {
      assert.ok(error instanceof WorkApiError);
      assert.equal(error.code, "formValidationFailed");
      assert.deepEqual(error.issues, [{
        code: "requiredFieldNull",
        target: { kind: "field", key: "resolutionReason" },
      }]);
      return true;
    },
  );
});

function clientReturning(body: unknown): WorkApiClient {
  return new WorkApiClient("https://platform.example", async () => new Response(
    JSON.stringify(body),
    { status: 200, headers: { "content-type": "application/json" } },
  ));
}

function structuredDetail(amount: Readonly<{ minimum: number; maximum: number; defaultValue: number }>, worklistPriority: number) {
  const version = { processId: "Review_Process", version: 1, semanticProfile: "profile-1" };
  return {
    workTask: {
      task: { id: taskId, name: "Review", state: "active", metadata: { assignment: { candidates: [{ kind: "group", id: "reviewers" }] } } },
      hostingInstance: {
        processInstanceId: "host-1",
        definition: {
          ...version,
          source: { kind: "bpmnSource", id: "review.bpmn", sha256: "a".repeat(64), byteLength: 42, declaredEncoding: null, decodedAs: "UTF-8" },
          sourceOverlay: null,
          startCapabilities: { messageStarts: [], timerStarts: [] },
        },
      },
      claimGeneration: 1,
      claim: { actorId: "demo-user", generation: 1 },
      claimableByCurrentActor: false,
      catalogPresentation: { worklistPriority },
    },
    form: {
      schemaVersion: "bpmn-lean-structured-task-form/v1",
      catalogIdentity: { ...version, sourceSha256: "a".repeat(64) },
      taskDefinition: {
        elementId: "Review",
        description: "Review",
        worklistPriority,
        form: {
          schemaVersion: "bpmn-lean-structured-form/v1",
          fields: [{ key: "amount", label: "Amount", helpText: null, visibleForActions: "all", requiredForActions: [], kind: "integer", ...amount }],
          actions: [
            { id: "approve", label: "Approve", intent: "primary", resolutionValue: "approved" },
            { id: "abort", label: "Abort", intent: "destructive", resolutionValue: "aborted" },
          ],
          resolutionVariable: "resolution",
        },
      },
      fields: [{ key: "amount", currentValue: { kind: "integer", value: -3 }, compatibility: "compatible" }],
      valueVersions: ["RBNvo1WzZ4oRRq0W9-hkng"],
    },
  };
}

test("asks for a page of both lists by its place, with and without a search", async () => {
  const asked: string[] = [];
  const client = new WorkApiClient("https://platform.example", async (input) => { const { pathname, search } = new URL(String(input)); asked.push(pathname + search); return Response.json({ tasks: [], allTasks: { counted: 0 } }); });
  await client.listTasks(undefined, "W1");
  await client.listTasks("a b", "W1");
  await client.listTasks("a b", "W1", true);
  await client.listTasks(undefined, "W1", true);
  await client.listClaimedTasks("ada", "K1");
  assert.deepEqual(asked, ["/api/v1/work-tasks?after=W1", "/api/v1/work-tasks?find=a%20b&after=W1", "/api/v1/work-tasks?find=a%20b&after=W1&again=true", "/api/v1/work-tasks?after=W1", "/api/v1/claimed-tasks?find=ada&after=K1"]);
});
