import assert from "node:assert/strict";
import { mkdtemp, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { DatabaseSync } from "node:sqlite";
import { test } from "node:test";

import {
  MessageStartPublicationIntegrityError,
  MessageStartPublicationState,
  SqliteMessageStartPublicationRepository,
} from "@bpmn-lean/platform-definitions";
import type {
  MessageStartPublicationRecord,
  NewMessageStartPublicationRecord,
} from "@bpmn-lean/platform-definitions";
import { judgedIn } from "./support/judged-row.ts";

test("round-trips an immutable exact-definition publication snapshot", async () => {
  await withRepository(async (repository) => {
    const candidate = record("publication-1", 1);
    assert.equal((await repository.reserve(candidate)).inserted, true);
    Object.assign(candidate.definition.source, { id: "mutated-after-reserve" });
    Object.assign(candidate.messageStart.channel, { messageId: "mutated" });

    const stored = await repository.get("publication-1");
    assert.equal(stored?.definition.source.id, "message-source");
    assert.deepEqual(stored?.definition.startCapabilities, {
      messageStarts: [messageStart()],
      timerStarts: [],
    });
    assert.deepEqual(stored?.messageStart, messageStart());
    assert.deepEqual(stored?.identity, {
      processInstanceId: "instance-1",
      commandId: "command-1",
      workflowId: "workflow-1",
    });
    assert.deepEqual(stored?.intent, {
      protocol: "message-start-v1",
      intentSha256: "1".repeat(64),
    });
    assert.equal(stored?.state, MessageStartPublicationState.Reserved);
  });
});

test("keeps the business key exactly, also through a take-over, and none where there is none", async () => {
  await withRepository(async (repository) => {
    const businessKey = "\u0000 A 1 \u{1F680}";
    const { record: reserved } = await repository.reserve({ ...record("publication-1", 1), businessKey });
    assert.equal(reserved.businessKey, businessKey);
    assert.equal((await repository.compareAndSet(reserved, MessageStartPublicationState.Starting))?.businessKey, businessKey);
    const { record: without } = await repository.reserve(record("publication-2", 2));
    assert.equal(Object.hasOwn(without, "businessKey"), false);
    assert.equal((await repository.takeOver(without, { ...record("publication-2", 2), businessKey: "4711" }))?.businessKey, "4711");
  });
});

test("enforces independent uniqueness for every generated private identity", async () => {
  await withRepository(async (repository) => {
    await repository.reserve(record("first", 1));
    const collisions = [
      { processInstanceId: "instance-1", commandId: "command-2", workflowId: "workflow-2" },
      { processInstanceId: "instance-2", commandId: "command-1", workflowId: "workflow-2" },
      { processInstanceId: "instance-2", commandId: "command-2", workflowId: "workflow-1" },
    ] as const;
    for (const identity of collisions) {
      const duplicate = record("second", 2);
      Object.assign(duplicate.identity, identity);
      await assert.rejects(
        repository.reserve(duplicate),
        (error: unknown) => error instanceof MessageStartPublicationIntegrityError,
      );
    }
    assert.equal(await repository.get("second"), null);
  });
});

test("persists the closed lifecycle and refuses stale or dispatch-restoring CAS", async () => {
  await withRepository(async (repository) => {
    await repository.reserve(record("lifecycle", 1));
    assert.equal(
      await repository.compareAndSet(
        await judgedIn(MessageStartPublicationState.Starting, repository.get("lifecycle")),
        MessageStartPublicationState.Accepted,
      ),
      null,
    );
    assert.equal(
      (await repository.compareAndSet(
        await judgedIn(MessageStartPublicationState.Reserved, repository.get("lifecycle")),
        MessageStartPublicationState.Starting,
      ))?.state,
      MessageStartPublicationState.Starting,
    );
    assert.equal(
      (await repository.compareAndSet(
        await judgedIn(MessageStartPublicationState.Starting, repository.get("lifecycle")),
        MessageStartPublicationState.Indeterminate,
      ))?.state,
      MessageStartPublicationState.Indeterminate,
    );
    await assert.rejects(
      repository.compareAndSet(
        await judgedIn(MessageStartPublicationState.Indeterminate, repository.get("lifecycle")),
        MessageStartPublicationState.Reserved,
      ),
      /illegal Message Start publication transition/u,
    );
    assert.equal(
      (await repository.compareAndSet(
        await judgedIn(MessageStartPublicationState.Indeterminate, repository.get("lifecycle")),
        MessageStartPublicationState.Accepted,
      ))?.state,
      MessageStartPublicationState.Accepted,
    );
    assert.equal(
      (await repository.compareAndSet(
        await judgedIn(MessageStartPublicationState.Accepted, repository.get("lifecycle")),
        MessageStartPublicationState.IntegrityFailure,
      ))?.state,
      MessageStartPublicationState.IntegrityFailure,
    );
    assert.deepEqual(await repository.listForReconciliation((error) => { throw error; }), []);
  });
});

test("a row that does not decode is found by its identity for recovery", async () => {
  const root = await mkdtemp(join(tmpdir(), "bpmn-lean-publication-undecodable-"));
  const databaseFile = join(root, "definitions.sqlite");
  const repository = new SqliteMessageStartPublicationRepository(databaseFile);
  const database = new DatabaseSync(databaseFile);
  try {
    await repository.reserve(record("broken", 1));
    await repository.reserve(record("sound", 2));
    database.prepare("UPDATE message_start_publications SET start_capabilities_json = '[]' WHERE publication_id = 'broken'").run();

    assert.deepEqual(await repository.listForReconciliation((error) => { throw error; }), ["broken", "sound"]);
    await assert.rejects(repository.get("broken"));
    assert.equal((await repository.get("sound"))?.state, MessageStartPublicationState.Reserved);
  } finally {
    database.close();
    repository.close();
    await rm(root, { recursive: true, force: true });
  }
});

test("reopen preserves starting and indeterminate rows without making them dispatchable", async () => {
  const root = await mkdtemp(join(tmpdir(), "bpmn-lean-publication-reopen-"));
  const databaseFile = join(root, "definitions.sqlite");
  try {
    const first = new SqliteMessageStartPublicationRepository(databaseFile);
    await first.reserve(record("starting", 1));
    await first.compareAndSet(
      await judgedIn(MessageStartPublicationState.Reserved, first.get("starting")),
      MessageStartPublicationState.Starting,
    );
    await first.reserve(record("indeterminate", 2));
    await first.compareAndSet(
      await judgedIn(MessageStartPublicationState.Reserved, first.get("indeterminate")),
      MessageStartPublicationState.Starting,
    );
    await first.compareAndSet(
      await judgedIn(MessageStartPublicationState.Starting, first.get("indeterminate")),
      MessageStartPublicationState.Indeterminate,
    );
    first.close();

    const reopened = new SqliteMessageStartPublicationRepository(databaseFile);
    try {
      assert.deepEqual(
        await Promise.all((await reopened.listForReconciliation((error) => { throw error; })).map(async (publicationId) => ({
          publicationId,
          state: (await reopened.get(publicationId))?.state,
        }))),
        [
          { publicationId: "indeterminate", state: MessageStartPublicationState.Indeterminate },
          { publicationId: "starting", state: MessageStartPublicationState.Starting },
        ],
      );
      assert.equal(
        await reopened.compareAndSet(
          await judgedIn(MessageStartPublicationState.Reserved, reopened.get("starting")),
          MessageStartPublicationState.Starting,
        ),
        null,
      );
    } finally {
      reopened.close();
    }
  } finally {
    await rm(root, { recursive: true, force: true });
  }
});

async function withRepository(
  run: (repository: SqliteMessageStartPublicationRepository) => Promise<void>,
): Promise<void> {
  const root = await mkdtemp(join(tmpdir(), "bpmn-lean-publications-"));
  const repository = new SqliteMessageStartPublicationRepository(
    join(root, "definitions.sqlite"),
  );
  try {
    await run(repository);
  } finally {
    if (repository.isOpen) {
      repository.close();
    }
    await rm(root, { recursive: true, force: true });
  }
}

function record(
  publicationId: string,
  identity: number,
): NewMessageStartPublicationRecord {
  return {
    publicationId,
    definition: definition(),
    messageStart: messageStart(),
    identity: {
      processInstanceId: `instance-${identity}`,
      commandId: `command-${identity}`,
      workflowId: `workflow-${identity}`,
    },
    intent: {
      protocol: "message-start-v1",
      intentSha256: String(identity).repeat(64),
    },
  };
}

function definition(): MessageStartPublicationRecord["definition"] {
  return {
    processId: "Process_Message",
    version: 1,
    source: {
      kind: "bpmnSource",
      id: "message-source",
      sha256: "a".repeat(64),
      byteLength: 22,
      declaredEncoding: null,
      decodedAs: "UTF-8",
    },
    semanticProfile: "message-start-profile",
    startCapabilities: {
      messageStarts: [messageStart()],
      timerStarts: [],
    },
    sourceOverlay: null,
  };
}

function messageStart(): MessageStartPublicationRecord["messageStart"] {
  return {
    startEventId: "MessageStart",
    channel: {
      kind: "operationMessage",
      interfaceId: "Orders",
      interfaceOperationId: "SubmitOrder",
      messageId: "OrderSubmitted",
    },
  };
}
