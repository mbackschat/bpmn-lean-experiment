import assert from "node:assert/strict";
import { mkdtemp, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { DatabaseSync } from "node:sqlite";
import { test } from "node:test";
import { mistake, withMistakeAt } from "../../../contracts/test/support/mistaken-decoder.ts";

import {
  ProcessInstanceIdentityIntegrityError,
  ProcessInstanceStoredValueError,
  SqliteProcessInstanceRepository,
} from "@bpmn-lean/platform-operate";
import type { UnreadableProcessInstance } from "@bpmn-lean/platform-operate";
import type { PublicProcessInstanceIdentity } from "@bpmn-lean/platform-contracts";

test("round-trips a defensive exact public snapshot without private facts", async () => {
  await withRepository(async (repository, databaseFile) => {
    const candidate = instance("instance-1", 1);
    const ordinal = await repository.recordConfirmed(publication(candidate));
    Object.assign(candidate.definition.source, { id: "mutated-source" });
    Object.assign(candidate.definition.startCapabilities, {
      timerStarts: [{ startEventId: "mutated", durationMs: 99_000 }],
    });

    const row = (await repository.search({ limit: 1 }))[0];
    assert.equal(ordinal, 1);
    assert.equal(row?.ordinal, 1);
    assert.equal(row?.instance.definition.source.id, "source-1");
    assert.deepEqual(row?.instance.definition.startCapabilities, {
      messageStarts: [{
        startEventId: "MessageStart",
        channel: {
          kind: "operationMessage",
          interfaceId: "Orders",
          interfaceOperationId: "receive",
          messageId: "OrderReceived",
        },
      }],
      timerStarts: [{ startEventId: "TimerStart", durationMs: 1_000 }],
    });
    Object.assign(row?.instance.definition.source ?? {}, { id: "mutated-read" });
    assert.equal(
      (await repository.search({ limit: 1 }))[0]?.instance.definition.source.id,
      "source-1",
    );

    const database = new DatabaseSync(databaseFile, { readOnly: true });
    try {
      const stored = database.prepare(`
        SELECT public_identity_json FROM process_instances
      `).get()?.public_identity_json;
      assert.equal(typeof stored, "string");
      assert.doesNotMatch(String(stored), /workflow|runId|taskQueue|ordinal/u);
    } finally {
      database.close();
    }
  });
});

test("reopen preserves one ordinal and refuses a changed same-ID identity", async () => {
  const root = await mkdtemp(join(tmpdir(), "bpmn-lean-operate-reopen-"));
  const databaseFile = join(root, "process-instances.sqlite");
  try {
    const first = new SqliteProcessInstanceRepository(databaseFile);
    assert.equal(await first.recordConfirmed(publication(instance("durable", 1))), 1);
    first.close();

    const reopened = new SqliteProcessInstanceRepository(databaseFile);
    try {
      assert.equal(await reopened.recordConfirmed(publication(instance("durable", 1))), 1);
      await assert.rejects(
        () => reopened.recordConfirmed(publication(instance("durable", 2))),
        (error: unknown) =>
          error instanceof ProcessInstanceIdentityIntegrityError,
      );
      await assert.rejects(
        () => reopened.recordConfirmed({
          ...publication(instance("durable", 1)),
          locator: "bpmn-process-work-v1:changed-locator",
        }),
        (error: unknown) =>
          error instanceof ProcessInstanceIdentityIntegrityError,
      );
      assert.deepEqual(
        (await reopened.search({ limit: 10 })).map(({ ordinal, instance: value }) => ({
          ordinal,
          id: value.processInstanceId,
          version: value.definition.version,
        })),
        [{ ordinal: 1, id: "durable", version: 1 }],
      );
    } finally {
      reopened.close();
    }
  } finally {
    await rm(root, { recursive: true, force: true });
  }
});

test("persists private classification across independent connections without a current-incident table", async () => {
  await withDatabaseFile(async (databaseFile) => {
    const first = new SqliteProcessInstanceRepository(databaseFile);
    await first.recordConfirmed(publication(instance("classified", 1)));
    await first.recordObservation("classified", "indeterminate");

    const second = new SqliteProcessInstanceRepository(databaseFile);
    try {
      assert.equal((await second.getRegistration("classified"))?.observation, "indeterminate");
      await second.recordObservation("classified", "active");
      assert.equal((await first.getRegistration("classified"))?.observation, "active");
      const database = new DatabaseSync(databaseFile, { readOnly: true });
      try {
        const tables = database.prepare(`
          SELECT name FROM sqlite_schema
          WHERE type = 'table' AND name NOT LIKE 'sqlite_%'
          ORDER BY name
        `).all().map(({ name }) => name);
        assert.deepEqual(tables, [
          "business_keys",
          "engine_population",
          "engine_readings",
          "execution_history_gaps",
          "execution_publication_batches",
          "execution_publication_records",
          "execution_publications",
          "flow_node_occurrence_batches",
          "flow_node_occurrence_publications",
          "flow_node_occurrences",
          "incident_action_audit_outbox",
          "incident_actions",
          "instance_releases",
          "instance_search",
          "noticed_stops",
          "process_instances",
          "released_instances",
          "sent_commands",
          "short_instance_search",
          "step_contributions",
          "step_population_totals",
          "step_totals",
          "taken_up_instances",
          "unrecorded_deployments",
          "unrecorded_instances",
        ]);
        assert.equal(tables.some((name) => String(name).includes("current")), false);
      } finally {
        database.close();
      }
    } finally {
      second.close();
      first.close();
    }
  });
});

test("keeps the business key of a started instance, which several may share, and adds it where the instance was found before its start was told", async () => {
  await withRepository(async (repository) => {
    const keysOf = async (...ids: string[]) => await repository.readBusinessKeys(ids.map((id) => ({ hostingProcessInstanceId: id, processInstanceId: id })));
    const start = (id: string) => ({ ...publication(instance(id, 1)), businessKey: "4711" });
    const { processId } = instance("first", 1).definition;
    const stored = (id: string) => ({ hostingProcessInstanceId: id, processInstanceId: id, processId, businessKey: "4711" });
    await repository.recordConfirmed(start("first"));
    await repository.recordConfirmed(start("first"));
    await repository.takeUp(publication(instance("second", 1)), false, false);
    await repository.recordConfirmed(publication(instance("without", 1)));
    assert.deepEqual(await keysOf("first", "second", "without", "unknown"), { keys: [stored("first")], damaged: 0 });
    await repository.recordConfirmed(start("second"));
    assert.deepEqual(await keysOf("first", "second"), { keys: [stored("first"), stored("second")], damaged: 0 });
    assert.deepEqual(await keysOf(), { keys: [], damaged: 0 });
    await assert.rejects(repository.recordConfirmed({ ...start("third"), businessKey: "" }), TypeError);
  });
});

test("finds by the exact key the instances that have it or call one that has it, page by page and with the other filters", async () => {
  await withRepository(async (repository, databaseFile) => {
    for (const [id, businessKey] of [["order", "4711"], ["again", "4711"], ["longer", "47110"], ["calls", "4712"]] as const) {
      await repository.recordConfirmed({ ...publication(instance(id, 1)), businessKey });
    }
    await repository.recordConfirmed(publication(instance("without", 1)));
    const database = new DatabaseSync(databaseFile);
    for (const id of ["item-2", "item-1"]) database.prepare("INSERT INTO business_keys VALUES ('calls', ?, 'Items', '4711')").run(id);
    database.close();
    const search = async (query: object) => (await repository.search({ limit: 10, ...query })).map(({ instance: { processInstanceId } }) => processInstanceId);
    assert.deepEqual(await search({ businessKey: "4711" }), ["calls", "again", "order"]);
    assert.deepEqual(await search({ businessKey: "4711", processInstanceId: "order" }), ["order"]);
    const [first] = await repository.search({ businessKey: "4711", limit: 1 });
    assert.deepEqual(await search({ businessKey: "4711", beforeOrdinal: first?.ordinal }), ["again", "order"]);
    for (const businessKey of ["471", "4711 ", "x".repeat(1_024)]) assert.deepEqual(await search({ businessKey }), []);
    assert.deepEqual(await repository.findCalledWithBusinessKey(["order", "calls", "without"], "4711"), [
      { hostingProcessInstanceId: "calls", processInstanceId: "item-1", processId: "Items", businessKey: "4711" },
    ]);
  });
});

test("a key whose stored bytes are no text is counted and never shown, and keeps nobody from the others", async () => {
  await withRepository(async (repository, databaseFile) => {
    await repository.recordConfirmed({ ...publication(instance("damaged", 1)), businessKey: "4711" });
    await repository.recordConfirmed({ ...publication(instance("whole", 1)), businessKey: "\u0000 \u{1F680}" });
    const database = new DatabaseSync(databaseFile);
    database.exec("UPDATE business_keys SET business_key = CAST(X'ff' AS TEXT) WHERE process_instance_id = 'damaged'");
    database.close();
    const { keys, damaged } = await repository.readBusinessKeys(["damaged", "whole"].map((id) => ({ hostingProcessInstanceId: id, processInstanceId: id })));
    assert.deepEqual([keys.map(({ businessKey }) => businessKey), damaged], [["\u0000 \u{1F680}"], 1]);
  });
});

test("lists the open instances page by page, without closed ones", async () => {
  await withRepository(async (repository) => {
    for (const id of ["closed", "open-1", "open-2", "open-3"]) await repository.recordConfirmed(publication(instance(id, 1)));
    await repository.recordObservation("closed", "closed");
    const [first, ...others] = await repository.listNonclosed(1);
    assert.deepEqual([first?.instance.processInstanceId, others], ["open-1", []]);
    assert.deepEqual((await repository.listNonclosed(5, first)).map(({ instance: { processInstanceId } }) => processInstanceId), ["open-2", "open-3"]);
  });
});

test("does not reopen a closed registration after a delayed active observation", async () => {
  await withRepository(async (repository) => {
    await repository.recordConfirmed(publication(instance("closed-before-active", 1)));
    await repository.recordObservation("closed-before-active", "closed");

    await repository.recordObservation("closed-before-active", "active");

    assert.equal(
      (await repository.getRegistration("closed-before-active"))?.observation,
      "closed",
    );
    assert.deepEqual(await repository.listNonclosed(10), []);
  });
});

test("does not reopen a closed registration after a delayed indeterminate observation", async () => {
  await withRepository(async (repository) => {
    await repository.recordConfirmed(publication(instance("closed-before-indeterminate", 1)));
    await repository.recordObservation("closed-before-indeterminate", "closed");

    await repository.recordObservation("closed-before-indeterminate", "indeterminate");

    assert.equal(
      (await repository.getRegistration("closed-before-indeterminate"))?.observation,
      "closed",
    );
    assert.deepEqual(await repository.listNonclosed(10), []);
  });
});

test("sequential equivalent records converge to one row and ordinal", async () => {
  await withRepository(async (repository) => {
    const exact = publication(instance("equivalent", 1));
    assert.equal(await repository.recordConfirmed(exact), 1);
    assert.equal(await repository.recordConfirmed(exact), 1);
    assert.equal((await repository.search({ limit: 10 })).length, 1);
  });
});

test("sequential conflicting records reject drift and preserve the first record", async () => {
  await withRepository(async (repository) => {
    const exact = instance("conflict", 1);
    assert.equal(await repository.recordConfirmed(publication(exact)), 1);
    await assert.rejects(
      repository.recordConfirmed(publication(instance("conflict", 2))),
      ProcessInstanceIdentityIntegrityError,
    );
    const rows = await repository.search({ limit: 10 });
    assert.equal(rows.length, 1);
    assert.deepEqual(rows[0]?.instance, exact);
    assert.equal(rows[0]?.ordinal, 1);
  });
});

test("uses exact filters and stable keyset boundaries", async () => {
  await withRepository(async (repository) => {
    await repository.recordConfirmed(publication(instance("first", 1, "Alpha", "a".repeat(64))));
    await repository.recordConfirmed(publication(instance("second", 2, "Beta", "b".repeat(64))));
    await repository.recordConfirmed(publication(instance("third", 2, "Alpha", "b".repeat(64))));

    const firstPage = await repository.search({ processId: "Alpha", limit: 1 });
    assert.equal(firstPage[0]?.instance.processInstanceId, "third");
    await repository.recordConfirmed(publication(instance("newer", 3, "Alpha", "c".repeat(64))));
    assert.deepEqual(
      (await repository.search({
        processId: "Alpha",
        beforeOrdinal: firstPage[0]?.ordinal,
        limit: 10,
      })).map(({ instance: value }) => value.processInstanceId),
      ["first"],
    );
    assert.equal(
      (await repository.search({
        processInstanceId: "second",
        processId: "Beta",
        version: 2,
        sourceSha256: "b".repeat(64),
        limit: 10,
      }))[0]?.instance.processInstanceId,
      "second",
    );
  });
});

test("rejects private input", async () => {
  await withRepository(async (repository) => {
    const privateCandidate = { ...instance("private", 1), workflowId: "forbidden-host-id" };
    await assert.rejects(() => repository.recordConfirmed(publication(privateCandidate)));
  });
});

// A row that cannot be read once refused the whole list, which kept everybody from every other instance.
test("a row that cannot be read, or whose index copies contradict it, is told apart in its place, and without that question refuses the search", async () => {
  await withRepository(async (repository, databaseFile) => {
    for (const id of ["first", "contradicts", "cut", "last"]) await repository.recordConfirmed(publication(instance(id, 1)));
    const database = new DatabaseSync(databaseFile);
    database.exec("UPDATE process_instances SET process_id = 'another' WHERE process_instance_id = 'contradicts'");
    database.exec("UPDATE process_instances SET public_identity_json = '{}' WHERE process_instance_id = 'cut'");
    database.close();

    const passedOver: UnreadableProcessInstance[] = [];
    const found = await repository.search({ limit: 3 }, (row) => { passedOver.push(row); });
    assert.deepEqual(found.map((row) => [row.ordinal, row.instance.processInstanceId]), [[4, "last"]]);
    assert.deepEqual(passedOver.map(({ ordinal, processInstanceId, cause }) => [ordinal, processInstanceId, cause instanceof ProcessInstanceStoredValueError]), [[3, "cut", true], [2, "contradicts", true]]);
    await assert.rejects(repository.search({ limit: 10 }), ProcessInstanceStoredValueError);

    // Each page is full as long as there are more, since a short one says that it is the last.
    const [first] = await repository.listNonclosed(1);
    assert.equal(first?.instance.processInstanceId, "first");
    assert.deepEqual((await repository.listNonclosed(1, first)).map(({ instance: { processInstanceId } }) => processInstanceId), ["last"]);
    assert.deepEqual(repository.listOpenOrBegunAfter(0).map(({ instance: { processInstanceId } }) => processInstanceId), ["first", "last"]);
    assert.deepEqual((await repository.listUnreadable()).map(({ processInstanceId }) => processInstanceId), ["contradicts", "cut"]);
    await repository.recordObservation("cut", "closed");
    assert.deepEqual((await repository.listUnreadable()).map(({ processInstanceId }) => processInstanceId), ["contradicts"]);
    await assert.rejects(repository.getRegistration("cut"), ProcessInstanceStoredValueError);
  });
});

test("a mistake at one row leaves it alone out of the open ones, and fails who asks for it", async () => {
  await withRepository(async (repository) => {
    for (const id of ["first", "hit", "last"]) await repository.recordConfirmed(publication(instance(id, 1)));
    await withMistakeAt("hit", async () => {
      assert.deepEqual((await repository.listNonclosed(2)).map((row) => row.instance.processInstanceId), ["first", "last"]);
      assert.deepEqual(await repository.listUnreadable(), [{ processInstanceId: "hit", cause: mistake }]);
      await assert.rejects(repository.getRegistration("hit"), mistake);
    });
  });
});

test("under a filter, a row counts as damaged that belongs to it by one of its copies or cannot say", async () => {
  await withRepository(async (repository, databaseFile) => {
    for (const id of ["sound", "column", "cut", "other"]) await repository.recordConfirmed(publication(instance(id, id === "other" ? 2 : 1, id === "other" ? "Beta" : "Alpha")));
    const database = new DatabaseSync(databaseFile);
    database.exec(`UPDATE process_instances SET process_id = 'another', definition_version = 7, source_sha256 = '${"b".repeat(64)}' WHERE process_instance_id = 'column'`);
    database.exec("UPDATE process_instances SET public_identity_json = substr(public_identity_json, 1, 20) WHERE process_instance_id = 'cut'");
    database.close();
    const asked = async (query: Parameters<typeof repository.search>[0]) => {
      const passedOver: string[] = [];
      const found = await repository.search(query, ({ processInstanceId }) => { passedOver.push(processInstanceId); });
      return [found.map(({ instance: { processInstanceId } }) => processInstanceId), passedOver];
    };
    for (const filter of [{ processId: "Alpha" }, { version: 1 }, { sourceSha256: "a".repeat(64), processId: "Alpha", version: 1 }]) {
      assert.deepEqual(await asked({ ...filter, limit: 10 }), [["sound"], ["cut", "column"]], JSON.stringify(filter));
    }
    assert.deepEqual(await asked({ processId: "Beta", limit: 10 }), [["other"], ["cut"]]);
    assert.deepEqual(await asked({ processId: "Beta", limit: 1 }), [["other"], []]);
  });
});

test("a mistake anywhere in the comparison with a confirmed start is told as one, and leaves the record as it was and uncompared", async () => {
  await withRepository(async (repository, databaseFile) => {
    await repository.recordConfirmed(publication(instance("hit", 1)));
    const database = new DatabaseSync(databaseFile);
    const records = () => database.prepare("SELECT (SELECT json_group_array(process_instance_id) FROM process_instances) AS instances, (SELECT count(*) FROM business_keys) AS keys").get();
    try {
      const start = { ...publication(instance("hit", 1)), businessKey: "order 7" };
      let sound = 0;
      for (; ; sound += 1) {
        const found = await withMistakeAt("hit", async () => await repository.replayConfirmed(start), sound);
        if (found === null) break;
        assert.deepEqual(found, { damage: mistake, mayBeSound: true }, `after ${String(sound)} checks`);
      }
      assert.ok(sound > 4, "the reading of the record and its comparison were met too");
      for (let checks = 0; checks < 3; checks += 1) {
        assert.equal((await withMistakeAt("absent", async () => await repository.replayConfirmed({ ...publication(instance("absent", 1)), businessKey: "order 8" }), checks))?.damage, mistake);
      }
      assert.deepEqual({ ...records() }, { instances: '["hit"]', keys: 1 }, "nothing is recorded for what was not compared");
      assert.equal(await repository.replayConfirmed(publication(instance("absent", 1))), null);

      // Nobody compared it, so it may contradict its start: it is held back until a start compares it, and not as damaged.
      repository.refuse("hit", mistake);
      await assert.rejects(repository.getRegistration("hit"), mistake);
      assert.deepEqual([(await repository.listNonclosed(10)).length, await repository.listUnreadable()], [1, [{ processInstanceId: "hit", cause: mistake }]]);
    } finally {
      database.close();
    }
  });
});

test("a readable record that contradicts its confirmed start is refused like a damaged one, and only damage is told as such", async () => {
  await withRepository(async (repository, databaseFile) => {
    for (const id of ["sound", "wrong", "cut"]) await repository.recordConfirmed(publication(instance(id, 1)));
    const database = new DatabaseSync(databaseFile);
    try {
      database.prepare("UPDATE process_instances SET definition_version = 2, public_identity_json = replace(public_identity_json, '\"version\":1', '\"version\":2') WHERE process_instance_id = 'wrong'").run();
      database.exec("UPDATE process_instances SET public_identity_json = '{' WHERE process_instance_id = 'cut'");
      assert.equal((await repository.getRegistration("wrong"))?.instance.definition.version, 2, "it can be read as right");

      assert.equal(await repository.replayConfirmed(publication(instance("sound", 1))), null);
      const contradicting = await repository.replayConfirmed(publication(instance("wrong", 1)));
      assert.ok(contradicting?.damage instanceof ProcessInstanceIdentityIntegrityError);
      assert.equal(contradicting.held?.instance.definition.version, 2);
      assert.equal((await repository.getRegistration("wrong"))?.instance.definition.version, 2, "only who has heard all records decides");
      repository.refuse("wrong", contradicting.damage);
      assert.ok((await repository.replayConfirmed(publication(instance("cut", 1))))?.damage instanceof ProcessInstanceStoredValueError);

      await assert.rejects(repository.getRegistration("wrong"), ProcessInstanceStoredValueError);
      assert.deepEqual((await repository.listNonclosed(10)).map(({ instance: { processInstanceId } }) => processInstanceId), ["sound"]);
      assert.deepEqual(repository.listOpenOrBegunAfter(0).map(({ instance: { processInstanceId } }) => processInstanceId), ["sound"]);
      assert.deepEqual((await repository.listUnreadable()).map(({ processInstanceId }) => processInstanceId), ["wrong", "cut"]);
      for (const filter of [{}, { version: 1 }, { version: 2 }]) {
        const passedOver: string[] = [];
        await repository.search({ ...filter, limit: 10 }, ({ processInstanceId }) => { passedOver.push(processInstanceId); });
        assert.deepEqual(passedOver, ["cut", "wrong"]);
      }
    } finally {
      database.close();
    }
  });
});

test("a locked file is no damage: the replay fails with SQLite's own error", async () => {
  await withDatabaseFile(async (databaseFile) => {
    const repository = new SqliteProcessInstanceRepository(databaseFile, 1);
    const other = new DatabaseSync(databaseFile);
    try {
      await repository.recordConfirmed(publication(instance("sound", 1)));
      other.exec("BEGIN EXCLUSIVE");
      await assert.rejects(repository.replayConfirmed(publication(instance("sound", 1))), { code: "ERR_SQLITE_ERROR", errcode: 5 });
    } finally {
      other.close();
      repository.close();
    }
  });
});

async function withRepository(
  run: (
    repository: SqliteProcessInstanceRepository,
    databaseFile: string,
  ) => Promise<void>,
): Promise<void> {
  await withDatabaseFile(async (databaseFile) => {
    const repository = new SqliteProcessInstanceRepository(databaseFile);
    try {
      await run(repository, databaseFile);
    } finally {
      if (repository.isOpen) {
        repository.close();
      }
    }
  });
}

async function withDatabaseFile(
  run: (databaseFile: string) => Promise<void>,
): Promise<void> {
  const root = await mkdtemp(join(tmpdir(), "bpmn-lean-operate-index-"));
  try {
    await run(join(root, "process-instances.sqlite"));
  } finally {
    await rm(root, { recursive: true, force: true });
  }
}

function instance(
  processInstanceId: string,
  version: number,
  processId = "Process_Search",
  sha256 = "a".repeat(64),
): PublicProcessInstanceIdentity {
  return {
    processInstanceId,
    definition: {
      processId,
      version,
      source: {
        kind: "bpmnSource",
        id: `source-${version}`,
        sha256,
        byteLength: 21,
        declaredEncoding: null,
        decodedAs: "UTF-8",
      },
      semanticProfile: "search-profile",
      startCapabilities: {
        messageStarts: [{
          startEventId: "MessageStart",
          channel: {
            kind: "operationMessage",
            interfaceId: "Orders",
            interfaceOperationId: "receive",
            messageId: "OrderReceived",
          },
        }],
        timerStarts: [{ startEventId: "TimerStart", durationMs: 1_000 }],
      },
      sourceOverlay: null,
    },
  };
}

function publication(instanceValue: PublicProcessInstanceIdentity) {
  return {
    instance: instanceValue,
    locator: `bpmn-process-work-v1:${instanceValue.processInstanceId}`,
  };
}
