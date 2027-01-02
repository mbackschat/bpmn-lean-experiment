import assert from "node:assert/strict";
import { test } from "node:test";

import {
  PostgresqlDefinitionsRecoveryFailureCode,
  PostgresqlDefinitionsRecoveryFailureEvidence,
  PostgresqlDefinitionsRecoveryStepKind,
  startGivenUp,
} from "@bpmn-lean/platform-definitions";
import {
  PostgresqlDirectStartRecoveryStep,
  PostgresqlMessageStartRecoveryStep,
} from "@bpmn-lean/platform-definitions";
import type { DefinitionMetadata, PostgresqlDefinitionsRecoveryStepResult } from "@bpmn-lean/platform-definitions";
import { readyStart } from "./support/direct-start-host.ts";

test("Definitions recovery exposes one erasable closed step result", () => {
  assert.deepEqual(Object.values(PostgresqlDefinitionsRecoveryStepKind), [
    "complete",
    "intermediate",
    "undecided",
    "fail",
  ]);
  assert.deepEqual(Object.values(PostgresqlDefinitionsRecoveryFailureEvidence), [
    "storedRow",
    "retainedIntent",
    "artifact",
    "hostResult",
    "lifecycle",
  ]);
});

test("database driver failures remain infrastructure failures", async () => {
  const recovery = new PostgresqlDirectStartRecoveryStep({
    runtime: {
      query: async () => {
        throw new TypeError("driver decode failed before a row was returned");
      },
    } as never,
    host: {
      ready: readyStart(async () => ({ status: "started" })),
      describe: async () => ({ status: "matching" }),
    },
  });

  await assert.rejects(
    recovery.prepare(new TextEncoder().encode(JSON.stringify(["instance"]))),
    /driver decode failed before a row was returned/u,
  );
});

test("a prepared direct dispatch transition changes nothing until its fence applies", async () => {
  let hostCalls = 0;
  let queryCount = 0;
  const recovery = new PostgresqlDirectStartRecoveryStep({
    runtime: {
      query: async () => {
        queryCount += 1;
        return {
          rowCount: 1,
          rows: [{
            process_instance_id: Uint8Array.from(Buffer.from("instance\u0000😀")),
            public_instance_json: JSON.stringify({
              processInstanceId: "instance\u0000😀",
              definition: {
                processId: "process",
                version: 1,
                source: {
                  kind: "bpmnSource",
                  id: "process.bpmn",
                  sha256: "a".repeat(64),
                  byteLength: 42,
                  declaredEncoding: null,
                  decodedAs: "UTF-8",
                },
                semanticProfile: "profile-1",
                startCapabilities: { messageStarts: [], timerStarts: [] },
                sourceOverlay: null,
              },
            }),
            work_locator: Uint8Array.from(Buffer.from("locator")),
            direct_intent_json: JSON.stringify({
              protocol: "protocol",
              intentSha256: "b".repeat(64),
            }),
            direct_start_command: new TextEncoder().encode('{"initialVariables":[]}'),
            state: "reserved",
            operate_pending: false,
            work_pending: false,
            starter_kind: null,
            started_by: null,
          }],
        };
      },
    } as never,
    host: {
      ready: readyStart(async () => {
        hostCalls += 1;
        return { status: "started" as const };
      }),
      describe: async () => {
        hostCalls += 1;
        return { status: "matching" as const };
      },
    },
  });

  const step = await recovery.prepare(
    new TextEncoder().encode(JSON.stringify(["instance\u0000😀"])),
  );
  assert.equal(step.kind, PostgresqlDefinitionsRecoveryStepKind.Intermediate);
  assert.equal(hostCalls, 0);
  assert.equal(queryCount, 1);
  // Simulated lease loss: the returned apply callback is deliberately discarded.
});

test("PostgreSQL direct recovery rejects missing, empty, and noncanonical command bytes", async () => {
  for (const commandBytes of [
    null,
    new Uint8Array(),
    new TextEncoder().encode('{ "initialVariables": [] }'),
    '{"initialVariables":[]}',
  ]) {
    let hostCalls = 0;
    const recovery = new PostgresqlDirectStartRecoveryStep({
      runtime: {
        query: async () => ({
          rowCount: 1,
          rows: [{
            process_instance_id: new TextEncoder().encode("corrupt-command-instance"),
            public_instance_json: JSON.stringify({
              processInstanceId: "corrupt-command-instance",
              definition: {
                processId: "process",
                version: 1,
                source: {
                  kind: "bpmnSource",
                  id: "process.bpmn",
                  sha256: "a".repeat(64),
                  byteLength: 42,
                  declaredEncoding: null,
                  decodedAs: "UTF-8",
                },
                semanticProfile: "profile-1",
                startCapabilities: { messageStarts: [], timerStarts: [] },
                sourceOverlay: null,
              },
            }),
            work_locator: new TextEncoder().encode("locator"),
            direct_intent_json: JSON.stringify({
              protocol: "bpmn-direct-start-v1",
              intentSha256: "b".repeat(64),
            }),
            direct_start_command: commandBytes,
            state: "reserved",
            operate_pending: false,
            work_pending: false,
            starter_kind: null,
            started_by: null,
          }],
        }),
      } as never,
      host: {
        ready: readyStart(async () => {
          hostCalls += 1;
          return { status: "started" };
        }),
        describe: async () => {
          hostCalls += 1;
          return { status: "matching" };
        },
      },
    });

    const { cause, ...step } = await recovery.prepare(
      new TextEncoder().encode(JSON.stringify(["corrupt-command-instance"])),
    ) as Extract<PostgresqlDefinitionsRecoveryStepResult, { kind: "fail" }>;
    assert.ok(cause?.error instanceof Error && cause.error.cause instanceof Error);
    assert.deepEqual(
      step,
      {
        kind: PostgresqlDefinitionsRecoveryStepKind.Fail,
        code: PostgresqlDefinitionsRecoveryFailureCode.StoredCorruption,
        evidence: PostgresqlDefinitionsRecoveryFailureEvidence.StoredRow,
      },
    );
    assert.equal(hostCalls, 0);
  }
});

test("PostgreSQL recovery clones the driver bytea before deferred host dispatch", async () => {
  const exactText = '{"initialVariables":[{"name":"item","value":{"kind":"string","value":"captured"}}]}';
  const driverBytes = Buffer.from(exactText, "utf8");
  let dispatchedBytes: Uint8Array | null = null;
  const recovery = new PostgresqlDirectStartRecoveryStep({
    runtime: {
      query: async () => ({
        rowCount: 1,
        rows: [{
          process_instance_id: Buffer.from("cloned-driver-bytea", "utf8"),
          public_instance_json: JSON.stringify({
            processInstanceId: "cloned-driver-bytea",
            definition: {
              processId: "process",
              version: 1,
              source: {
                kind: "bpmnSource",
                id: "process.bpmn",
                sha256: "a".repeat(64),
                byteLength: 42,
                declaredEncoding: null,
                decodedAs: "UTF-8",
              },
              semanticProfile: "profile-1",
              startCapabilities: { messageStarts: [], timerStarts: [] },
              sourceOverlay: null,
            },
          }),
          work_locator: Buffer.from("locator", "utf8"),
          direct_intent_json: JSON.stringify({
            protocol: "bpmn-direct-start-v1",
            intentSha256: "b".repeat(64),
          }),
          direct_start_command: driverBytes,
          state: "reserved",
          operate_pending: false,
          work_pending: false,
          starter_kind: null,
          started_by: null,
        }],
      }),
    } as never,
    host: {
      ready: readyStart(async (reservation) => {
        dispatchedBytes = Uint8Array.from(reservation.startCommandBytes);
        return { status: "started" };
      }),
      describe: async () => ({ status: "matching" }),
    },
  });

  const prepared = await recovery.prepare(
    new TextEncoder().encode(JSON.stringify(["cloned-driver-bytea"])),
  );
  assert.equal(prepared.kind, PostgresqlDefinitionsRecoveryStepKind.Intermediate);
  driverBytes.fill(0);
  if (prepared.kind !== PostgresqlDefinitionsRecoveryStepKind.Intermediate) {
    assert.fail("reserved direct recovery must prepare an intermediate dispatch");
  }
  await prepared.continue();

  assert.equal(new TextDecoder().decode(dispatchedBytes!), exactText);
});

// A chain that retains the start's intent is not yet a committed start: recovery leaves an undecided start to its
// dispatcher and records a start the kernel refused, confirming only the kernel's committed verdict. A start the host
// does not know may still have been sent, so its row stays open and must not end its lease.
for (const [state, description, kind, written] of [
  ["starting", "pending", PostgresqlDefinitionsRecoveryStepKind.Undecided, []],
  ["starting", "failing", PostgresqlDefinitionsRecoveryStepKind.Undecided, []],
  ["indeterminate", "failing", PostgresqlDefinitionsRecoveryStepKind.Undecided, []],
  ["starting", "notCommitted", PostgresqlDefinitionsRecoveryStepKind.Complete, ["integrityFailure"]],
  ["starting", "missing", PostgresqlDefinitionsRecoveryStepKind.Undecided, ["indeterminate"]],
  ["indeterminate", "missing", PostgresqlDefinitionsRecoveryStepKind.Undecided, []],
] as const) {
  test(`direct recovery of a row in ${state} described ${description} writes ${JSON.stringify(written)}`, async () => {
    const rows = recoveryRows({ ...directRow(), state });
    const recovery = new PostgresqlDirectStartRecoveryStep({
      runtime: rows.runtime,
      host: {
        ready: readyStart(async () => assert.fail("a dispatched start is described, never dispatched again")),
        describe: async () => ({ status: description }),
      },
    });

    const step = await recovery.prepare(new TextEncoder().encode(JSON.stringify(["described-instance"])));
    assert.equal(step.kind, kind);
    const givenUp = "apply" in step ? await step.apply(rows.runtime) : undefined;
    assert.deepEqual(givenUp, state === "starting" && description === "notCommitted" ? startGivenUp : undefined);
    if ("apply" in step) assert.equal(await step.apply(rows.runtime), undefined, "somebody else changed the row");
    assert.deepEqual(rows.written(), written);
  });

  test(`Message Start recovery of a row in ${state} described ${description} writes ${JSON.stringify(written)}`, async () => {
    const rows = recoveryRows({ ...messageRow(), state });
    const recovery = new PostgresqlMessageStartRecoveryStep({
      runtime: rows.runtime,
      artifacts: {} as never,
      identities: {
        processInstanceId: () => "message-instance",
        commandId: (id) => `command:${id}`,
        workflowId: () => "workflow:described-publication",
      },
      definitions: { decisionFiles: async () => [], get: async () => describedDefinition },
      host: {
        ready: async () => assert.fail("a dispatched start is described, never dispatched again"),
        describe: async () => ({ status: description }),
      },
      locators: { canonicalLocator: (id) => `message:${id}` },
    });

    const step = await recovery.prepare(new TextEncoder().encode(JSON.stringify(["described-publication"])));
    assert.equal(step.kind, kind);
    const givenUp = "apply" in step ? await step.apply(rows.runtime) : undefined;
    assert.deepEqual(givenUp, state === "starting" && description === "notCommitted" ? startGivenUp : undefined);
    if ("apply" in step) assert.equal(await step.apply(rows.runtime), undefined, "somebody else changed the row");
    assert.deepEqual(rows.written(), written);
  });
}

/** One stored row the recovery step reads, and the states its fenced UPDATEs write to it. */
function recoveryRows(row: Record<string, unknown>) {
  const written: unknown[] = [];
  const runtime = {
    query: async ({ text, values }: { text: string; values: readonly unknown[] }) => {
      if (/^\s*SELECT \*/u.test(text)) return { rowCount: 1, rows: [{ ...row }] };
      if (/SET confirmation_stored = true/u.test(text)) return { rowCount: 1, rows: [] };
      if (/^\s*UPDATE/u.test(text)) {
        written.push(values[0]);
        row.state = values[0];
        return { rowCount: 1, rows: [] };
      }
      throw new Error(`the witness runtime does not answer ${text}`);
    },
  } as never;
  return { runtime, written: () => [...written] };
}

const text = (value: string) => Buffer.from(value, "utf8");

const definitionColumns = {
  process_id: text("process"),
  version: 1,
  source_kind: "bpmnSource",
  source_id: text("process.bpmn"),
  source_sha256: "a".repeat(64),
  source_byte_length: 42,
  source_declared_encoding: null,
  source_decoded_as: "UTF-8",
  source_overlay_id: null,
  source_overlay_sha256: null,
  semantic_profile: text("profile-1"),
  start_capabilities_json: JSON.stringify({ messageStarts: [], timerStarts: [] }),
};

const describedDefinition: DefinitionMetadata = {
  processId: "process",
  version: 1,
  source: { kind: "bpmnSource", id: "process.bpmn", sha256: "a".repeat(64), byteLength: 42, declaredEncoding: null, decodedAs: "UTF-8" },
  semanticProfile: "profile-1",
  startCapabilities: {
    messageStarts: [{
      startEventId: "MessageStart",
      channel: { kind: "operationMessage", interfaceId: "Interface", interfaceOperationId: "Operation", messageId: "Message" },
    }],
    timerStarts: [],
  },
  sourceOverlay: null,
};

function directRow() {
  return {
    process_instance_id: text("described-instance"),
    public_instance_json: JSON.stringify({
      processInstanceId: "described-instance",
      definition: {
        processId: "process",
        version: 1,
        source: {
          kind: "bpmnSource",
          id: "process.bpmn",
          sha256: "a".repeat(64),
          byteLength: 42,
          declaredEncoding: null,
          decodedAs: "UTF-8",
        },
        semanticProfile: "profile-1",
        startCapabilities: { messageStarts: [], timerStarts: [] },
        sourceOverlay: null,
      },
    }),
    work_locator: text("locator"),
    direct_intent_json: JSON.stringify({ protocol: "bpmn-direct-start-v1", intentSha256: "b".repeat(64) }),
    direct_start_command: new TextEncoder().encode('{"initialVariables":[]}'),
    operate_pending: false,
    work_pending: false,
    starter_kind: null,
    started_by: null,
  };
}

test("Message Start recovery reads a row without an Operation, and takes one with half of an Operation for damaged", async () => {
  const startCapabilities = { messageStarts: [{ startEventId: "MessageStart", channel: { kind: "directMessage" as const, messageId: "Message" } }], timerStarts: [] };
  const prepared = async (operation: object) => await new PostgresqlMessageStartRecoveryStep({
    runtime: recoveryRows({ ...messageRow(), start_capabilities_json: JSON.stringify(startCapabilities), message_interface_id: null, ...operation, state: "indeterminate" }).runtime,
    artifacts: {} as never,
    identities: { processInstanceId: () => "message-instance", commandId: (id) => `command:${id}`, workflowId: () => "workflow:described-publication" },
    definitions: { decisionFiles: async () => [], get: async () => ({ ...describedDefinition, startCapabilities }) },
    host: { ready: async () => assert.fail("a dispatched start is described, never dispatched again"), describe: async () => ({ status: "missing" }) },
    locators: { canonicalLocator: (id) => `message:${id}` },
  }).prepare(new TextEncoder().encode(JSON.stringify(["described-publication"])));
  assert.equal((await prepared({ message_interface_operation_id: null })).kind, PostgresqlDefinitionsRecoveryStepKind.Undecided);
  assert.equal((await prepared({})).kind, PostgresqlDefinitionsRecoveryStepKind.Fail);
});

function messageRow() {
  return {
    publication_id: text("described-publication"),
    ...definitionColumns,
    start_capabilities_json: JSON.stringify(describedDefinition.startCapabilities),
    message_start_event_id: text("MessageStart"),
    message_interface_id: text("Interface"),
    message_interface_operation_id: text("Operation"),
    message_id: text("Message"),
    process_instance_id: text("message-instance"),
    command_id: text("command:described-publication"),
    workflow_id: text("workflow:described-publication"),
    intent_protocol: text("message-start-v1"),
    intent_sha256: "c".repeat(64),
    business_key: null,
    started_by: null,
  };
}
