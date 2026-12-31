import assert from "node:assert/strict";
import { mkdtemp, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { DatabaseSync } from "node:sqlite";
import { test } from "node:test";

import {
  FlowNodeOccurrenceProjectionStatus,
  SqliteExecutionPublicationRepository,
  SqliteFlowNodeOccurrenceRepository,
  SqliteProcessInstanceRepository,
} from "@bpmn-lean/platform-operate";
import { ProcessStop } from "@bpmn-lean/platform-contracts";
import type { FlowNodeOccurrencePage } from "@bpmn-lean/platform-contracts";

import { firstPage, secondPage } from "./execution-publication-fixture.ts";
import {
  droppedOccurrenceFirstPage,
  heldOccurrenceFirstPage,
  nestedOccurrenceFirstPage,
  occurrenceFirstPage,
  occurrenceRegistration,
  occurrenceSecondPage,
  startEventOccurrence,
  taskOccurrence,
} from "./flow-node-occurrence-fixture.ts";

test("rejects a positive-cursor terminal or start that does not fit the retained keys atomically", async () => {
  await withRepositories(async ({ instances, executions, occurrences, databaseFile }) => {
    const registration = await recordRegistration(instances);
    await executions.applyPage(registration, firstPage(3));
    await executions.applyPage(registration, secondPage());
    await occurrences.applyPage(registration, occurrenceFirstPage(3));
    const before = semanticRows(databaseFile);

    for (const transition of [
      { revision: 3, started: [], ended: [{ occurrence: { ...taskOccurrence, activation: 2 }, terminal: "completed" }] },
      { revision: 3, started: [], ended: [{ occurrence: startEventOccurrence, terminal: "cancelled" }] },
      { revision: 3, started: [{ occurrence: taskOccurrence, parent: null, sourceType: "userTask" }], ended: [] },
    ] as const) {
      const page = occurrenceSecondPage();
      await assert.rejects(() => occurrences.applyPage(registration, {
        ...page,
        batches: [{ ...page.batches[0]!, transitions: [transition] }],
      }), { name: "FlowNodeOccurrenceIntegrityError" });
      assert.deepEqual(semanticRows(databaseFile), before);
    }
    assert.equal((await occurrences.get(registration.instance.processInstanceId))?.headRevision, 2);
  });
});

test("rejects transport-valid occurrence pages that drift from retained E1", async () => {
  await withRepositories(async ({ instances, executions, occurrences, databaseFile }) => {
    const registration = await recordRegistration(instances);
    await executions.applyPage(registration, firstPage());
    const changedCommand = occurrenceFirstPage();
    const changedBatch = changedCommand.batches[0];
    assert.ok(changedBatch);
    Reflect.set(changedBatch, "commandId", "different-command");
    await assert.rejects(() => occurrences.applyPage(registration, changedCommand));
    assert.deepEqual(semanticRows(databaseFile), [[], []]);
  });
});

test("reopen reconstructs exact rows and revision-zero replacement is atomic", async () => {
  const root = await mkdtemp(join(tmpdir(), "bpmn-lean-occurrence-reopen-"));
  const databaseFile = join(root, "operate.sqlite");
  let instances: SqliteProcessInstanceRepository | undefined;
  let executions: SqliteExecutionPublicationRepository | undefined;
  let occurrences: SqliteFlowNodeOccurrenceRepository | undefined;
  try {
    instances = new SqliteProcessInstanceRepository(databaseFile);
    executions = new SqliteExecutionPublicationRepository(databaseFile);
    occurrences = new SqliteFlowNodeOccurrenceRepository(databaseFile, executions);
    const registration = await recordRegistration(instances);
    await executions.applyPage(registration, firstPage(3));
    await executions.applyPage(registration, secondPage());
    await occurrences.applyPage(registration, occurrenceFirstPage(3));
    await occurrences.applyPage(registration, occurrenceSecondPage());
    const expected = await occurrences.get(registration.instance.processInstanceId);
    occurrences.close();
    occurrences = new SqliteFlowNodeOccurrenceRepository(databaseFile, executions);
    assert.deepEqual(await occurrences.get(registration.instance.processInstanceId), expected);

    const before = semanticRows(databaseFile);
    const malformed = occurrenceSecondPage();
    const malformedBatch = malformed.batches[0];
    assert.ok(malformedBatch);
    Reflect.set(malformedBatch, "commandId", "drift");
    assert.ok(occurrences);
    const reopenedOccurrences = occurrences;
    await assert.rejects(() => reopenedOccurrences.replaceFromPages(
      registration,
      [occurrenceFirstPage(3), malformed],
    ));
    assert.deepEqual(semanticRows(databaseFile), before);
    assert.equal(expected?.status, FlowNodeOccurrenceProjectionStatus.Healthy);
  } finally {
    occurrences?.close();
    executions?.close();
    instances?.close();
    await rm(root, { recursive: true, force: true });
  }
});

test("retains a held occurrence's Ready list through storage and reopen (PD2)", async () => {
  const root = await mkdtemp(join(tmpdir(), "bpmn-lean-occurrence-held-"));
  const databaseFile = join(root, "operate.sqlite");
  const instances = new SqliteProcessInstanceRepository(databaseFile);
  const executions = new SqliteExecutionPublicationRepository(databaseFile);
  let occurrences = new SqliteFlowNodeOccurrenceRepository(databaseFile, executions);
  try {
    const registration = await recordRegistration(instances);
    await executions.applyPage(registration, firstPage());
    await occurrences.applyPage(registration, heldOccurrenceFirstPage());
    const stored = await occurrences.get(registration.instance.processInstanceId);
    assert.deepEqual(stored?.batches, heldOccurrenceFirstPage().batches);
    occurrences.close();
    occurrences = new SqliteFlowNodeOccurrenceRepository(databaseFile, executions);
    assert.deepEqual(await occurrences.get(registration.instance.processInstanceId), stored);
  } finally {
    occurrences.close();
    executions.close();
    instances.close();
    await rm(root, { recursive: true, force: true });
  }
});

test("retains a step's dropped firings through storage and reopen", async () => {
  const root = await mkdtemp(join(tmpdir(), "bpmn-lean-occurrence-dropped-"));
  const databaseFile = join(root, "operate.sqlite");
  const instances = new SqliteProcessInstanceRepository(databaseFile);
  const executions = new SqliteExecutionPublicationRepository(databaseFile);
  let occurrences = new SqliteFlowNodeOccurrenceRepository(databaseFile, executions);
  try {
    const registration = await recordRegistration(instances);
    await executions.applyPage(registration, firstPage());
    await occurrences.applyPage(registration, droppedOccurrenceFirstPage());
    const stored = await occurrences.get(registration.instance.processInstanceId);
    assert.deepEqual(stored?.batches, droppedOccurrenceFirstPage().batches);
    occurrences.close();
    occurrences = new SqliteFlowNodeOccurrenceRepository(databaseFile, executions);
    assert.deepEqual(await occurrences.get(registration.instance.processInstanceId), stored);
  } finally {
    occurrences.close();
    executions.close();
    instances.close();
    await rm(root, { recursive: true, force: true });
  }
});

test("retains a started occurrence's parent and a step's process-instance records through storage and reopen (S13)", async () => {
  const root = await mkdtemp(join(tmpdir(), "bpmn-lean-occurrence-parent-"));
  const databaseFile = join(root, "operate.sqlite");
  const instances = new SqliteProcessInstanceRepository(databaseFile);
  const executions = new SqliteExecutionPublicationRepository(databaseFile);
  let occurrences = new SqliteFlowNodeOccurrenceRepository(databaseFile, executions);
  try {
    const registration = await recordRegistration(instances);
    await executions.applyPage(registration, firstPage());
    await occurrences.applyPage(registration, nestedOccurrenceFirstPage());
    const stored = await occurrences.get(registration.instance.processInstanceId);
    assert.deepEqual(stored?.batches, nestedOccurrenceFirstPage().batches);
    occurrences.close();
    occurrences = new SqliteFlowNodeOccurrenceRepository(databaseFile, executions);
    assert.deepEqual(await occurrences.get(registration.instance.processInstanceId), stored);
  } finally {
    occurrences.close();
    executions.close();
    instances.close();
    await rm(root, { recursive: true, force: true });
  }
});

test("a called instance has the business key its call gave it, and none of its own where that is empty or missing", async () => {
  await withRepositories(async ({ instances, executions, occurrences }) => {
    const registration = await recordRegistration(instances);
    const hostingProcessInstanceId = registration.instance.processInstanceId;
    await executions.applyPage(registration, firstPage());
    const page = nestedOccurrenceFirstPage();
    const [batch] = page.batches;
    const [passed, started] = batch!.transitions;
    const [called] = started!.instances!;
    const root = { processInstanceId: hostingProcessInstanceId, definition: null, businessKey: "4711", caller: null };
    await occurrences.applyPage(registration, { ...page, batches: [{ ...batch!, transitions: [{ ...passed!, instances: [root] }, {
      ...started!, instances: [called!, { ...called!, processInstanceId: "empty", businessKey: "" }, { ...called!, processInstanceId: "none", businessKey: null }],
    }] }] });
    const ids = [hostingProcessInstanceId, "called-instance-1", "empty", "none"];
    assert.deepEqual((await instances.readBusinessKeys(ids.map((processInstanceId) => ({ hostingProcessInstanceId, processInstanceId })))).keys, [
      { hostingProcessInstanceId, processInstanceId: hostingProcessInstanceId, processId: registration.instance.definition.processId, businessKey: "4711" },
      { hostingProcessInstanceId, processInstanceId: "called-instance-1", processId: "Called", businessKey: "B-1" },
    ]);
  });
});

test("appends, advances, and marks occurrences without deleting accepted rows", async () => {
  await withRepositories(async ({
    instances,
    executions,
    occurrences,
    databaseFile,
  }) => {
    const registration = await recordRegistration(instances);
    await executions.applyPage(registration, firstPage(3));
    await executions.applyPage(registration, secondPage());
    await occurrences.applyPage(registration, occurrenceFirstPage(3));
    const prefixBatches = semanticRows(databaseFile)[0];
    installDeleteGuards(databaseFile, [
      "flow_node_occurrence_batches",
      "flow_node_occurrences",
    ]);

    await occurrences.applyPage(registration, occurrenceSuffixWithSuccessor());
    await occurrences.mark(registration, FlowNodeOccurrenceProjectionStatus.Gap);
    const image = await occurrences.get(registration.instance.processInstanceId);
    assert.equal(image?.headRevision, 3);
    assert.equal(image?.status, FlowNodeOccurrenceProjectionStatus.Gap);
    assert.deepEqual(
      image?.occurrences.map(({ occurrence, startRevision, terminal }) =>
        [occurrence.elementId, startRevision, terminal]),
      [["StartEvent_1", 1, "completed"], ["Task_1", 2, "completed"], ["Task_2", 3, null]],
    );
    assert.deepEqual(semanticRows(databaseFile)[0].slice(0, prefixBatches.length), prefixBatches);
  });
});

test("waits where another process stored occurrences beyond the execution it has read", async () => {
  await withRepositories(async ({ instances, executions, occurrences, databaseFile }) => {
    const registration = await recordRegistration(instances);
    await executions.applyPage(registration, firstPage());
    const earlier = await executions.get(registration.instance.processInstanceId);
    await executions.applyPage(registration, secondPage());
    await occurrences.applyPage(registration, occurrenceFirstPage(3));
    await occurrences.applyPage(registration, occurrenceSecondPage());
    const before = semanticRows(databaseFile);
    const behind = new SqliteFlowNodeOccurrenceRepository(databaseFile, { get: async () => earlier } as never);
    try {
      await assert.rejects(() => behind.applyPage(registration, occurrenceFirstPage()),
        { name: "FlowNodeOccurrenceAuthorityNotReadyError" });
    } finally {
      behind.close();
    }
    assert.deepEqual(semanticRows(databaseFile), before);
  });
});

test("judges a mark by the execution stored when it is written, not by one read before", async () => {
  await withRepositories(async ({ instances, executions, occurrences, databaseFile }) => {
    const registration = await recordRegistration(instances);
    await executions.applyPage(registration, firstPage());
    await occurrences.applyPage(registration, occurrenceFirstPage());
    const running = await executions.get(registration.instance.processInstanceId);
    await executions.applyPage(registration, { ...firstPage(), current: { ...firstPage().current!, stopped: ProcessStop.StoppedByEngine } });
    const behind = new SqliteFlowNodeOccurrenceRepository(databaseFile, { get: async () => running } as never);
    try {
      for (const status of [FlowNodeOccurrenceProjectionStatus.Unavailable, FlowNodeOccurrenceProjectionStatus.Gap] as const) {
        assert.equal(await behind.mark(registration, status, 2), false, status);
      }
    } finally {
      behind.close();
    }
    assert.equal((await occurrences.get(registration.instance.processInstanceId))?.status, "healthy");
  });
});

async function recordRegistration(instances: SqliteProcessInstanceRepository) {
  await instances.recordConfirmed({
    instance: occurrenceRegistration.instance,
    locator: occurrenceRegistration.locator,
  });
  const registration = await instances.getRegistration(
    occurrenceRegistration.instance.processInstanceId,
  );
  assert.ok(registration);
  return registration;
}

async function withRepositories(
  run: (owners: Readonly<{
    instances: SqliteProcessInstanceRepository;
    executions: SqliteExecutionPublicationRepository;
    occurrences: SqliteFlowNodeOccurrenceRepository;
    databaseFile: string;
  }>) => Promise<void>,
): Promise<void> {
  const root = await mkdtemp(join(tmpdir(), "bpmn-lean-occurrence-store-"));
  const databaseFile = join(root, "operate.sqlite");
  const instances = new SqliteProcessInstanceRepository(databaseFile);
  const executions = new SqliteExecutionPublicationRepository(databaseFile);
  const occurrences = new SqliteFlowNodeOccurrenceRepository(databaseFile, executions);
  try {
    await run({ instances, executions, occurrences, databaseFile });
  } finally {
    occurrences.close();
    executions.close();
    instances.close();
    await rm(root, { recursive: true, force: true });
  }
}

function semanticRows(databaseFile: string): readonly [unknown[], unknown[]] {
  const database = new DatabaseSync(databaseFile, { readOnly: true });
  try {
    return [
      database.prepare(`
        SELECT * FROM flow_node_occurrence_batches
        ORDER BY process_instance_id, from_revision
      `).all(),
      database.prepare(`
        SELECT * FROM flow_node_occurrences
        ORDER BY hosting_process_instance_id, start_revision, start_index
      `).all(),
    ];
  } finally {
    database.close();
  }
}

function occurrenceSuffixWithSuccessor(): FlowNodeOccurrencePage {
  const page = occurrenceSecondPage();
  const batch = page.batches[0];
  const transition = batch?.transitions[0];
  assert.ok(batch);
  assert.ok(transition);
  return {
    ...page,
    batches: [{
      ...batch,
      transitions: [{
        ...transition,
        started: [{
          occurrence: { ...taskOccurrence, elementId: "Task_2" },
          parent: null,
          sourceType: "userTask",
        }],
      }],
    }],
  };
}

function installDeleteGuards(databaseFile: string, tables: readonly string[]): void {
  const database = new DatabaseSync(databaseFile);
  try {
    for (const table of tables) {
      database.exec(`
        CREATE TRIGGER reject_delete_${table}
        BEFORE DELETE ON ${table}
        BEGIN
          SELECT RAISE(ABORT, 'accepted occurrence prefix was deleted');
        END
      `);
    }
  } finally {
    database.close();
  }
}
