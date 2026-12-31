import assert from "node:assert/strict";
import { mkdtemp, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { DatabaseSync } from "node:sqlite";
import { test } from "node:test";

import { serializeDefinitionVersionStartCommand, UndecodableValueError } from "@bpmn-lean/platform-contracts";
import {
  ConfirmedProcessInstanceIntegrityError,
  ConfirmedProcessInstanceState,
  ConfirmedProcessInstanceStoredValueError,
  SqliteConfirmedProcessInstanceRepository,
} from "@bpmn-lean/platform-definitions";
import { damagedJson } from "../../../contracts/test/support/damaged-json.ts";
import { judgedIn } from "./support/judged-row.ts";

const publication = {
  instance: {
    processInstanceId: "instance-1",
    definition: {
      processId: "Review_Process",
      version: 2,
      source: {
        kind: "bpmnSource" as const,
        id: "review.bpmn",
        sha256: "1".repeat(64),
        byteLength: 42,
        declaredEncoding: "UTF-8",
        decodedAs: "UTF-8" as const,
      },
      semanticProfile: "profile-1",
      startCapabilities: { messageStarts: [], timerStarts: [] },
      sourceOverlay: null,
    },
  },
  locator: "bpmn-process-work-v1:private-address",
};

test("persists one exact confirmed publication and independent delivery acknowledgements", async () => {
  const root = await mkdtemp(join(tmpdir(), "bpmn-lean-confirmed-publication-"));
  const databaseFile = join(root, "definitions.sqlite");
  try {
    const repository = new SqliteConfirmedProcessInstanceRepository(databaseFile);
    const reserved = await repository.confirm(publication);
    assert.equal(reserved.inserted, true);
    assert.equal(reserved.record.state, ConfirmedProcessInstanceState.Confirmed);
    assert.equal(reserved.record.operatePending, true);
    assert.equal(reserved.record.workPending, true);

    const afterOperate = await repository.acknowledge(
      await judgedIn("confirmed", repository.get(publication.instance.processInstanceId)),
      "operate",
    );
    assert.equal(afterOperate?.operatePending, false);
    assert.equal(afterOperate?.workPending, true);
    repository.close();

    const reopened = new SqliteConfirmedProcessInstanceRepository(databaseFile);
    assert.deepEqual(
      await reopened.get(publication.instance.processInstanceId),
      afterOperate,
    );
    const fullyAcknowledged = await reopened.acknowledge(await judgedIn("confirmed", reopened.get(publication.instance.processInstanceId)), "work");
    assert.deepEqual(await reopened.listForReconciliation((error) => { throw error; }), []);
    assert.deepEqual(await reopened.listConfirmed((error) => { throw error; }), [publication.instance.processInstanceId]);
    const equivalent = await reopened.confirm(structuredClone(publication));
    assert.equal(equivalent.inserted, false);
    assert.deepEqual(equivalent.record, fullyAcknowledged);
    await assert.rejects(
      reopened.confirm({ ...publication, locator: "bpmn-process-work-v1:other" }),
      (error: unknown) => error instanceof ConfirmedProcessInstanceIntegrityError,
    );
    reopened.close();
  } finally {
    await rm(root, { recursive: true, force: true });
  }
});

test("serializes the closed direct-start state graph and refuses stale transitions", async () => {
  const root = await mkdtemp(join(tmpdir(), "bpmn-lean-direct-publication-"));
  const databaseFile = join(root, "definitions.sqlite");
  try {
    const repository = new SqliteConfirmedProcessInstanceRepository(databaseFile);
    const reservation = await repository.reserveDirect({
      ...publication,
      intent: {
        protocol: "bpmn-direct-start-v1",
        intentSha256: "2".repeat(64),
      },
      startCommandBytes: new TextEncoder().encode('{"initialVariables":[]}'),
    });
    assert.equal(reservation.record.state, ConfirmedProcessInstanceState.Reserved);
    assert.equal(reservation.record.operatePending, false);
    assert.equal(reservation.record.workPending, false);
    assert.deepEqual(await repository.listConfirmed((error) => { throw error; }), []);
    repository.close();

    const reopened = new SqliteConfirmedProcessInstanceRepository(databaseFile);
    assert.deepEqual(await reopened.listForReconciliation((error) => { throw error; }), [publication.instance.processInstanceId]);

    const starting = await reopened.compareAndSetState(
      await judgedIn(ConfirmedProcessInstanceState.Reserved, reopened.get(publication.instance.processInstanceId)),
      ConfirmedProcessInstanceState.Starting,
    );
    assert.equal(starting?.state, ConfirmedProcessInstanceState.Starting);
    assert.deepEqual(await reopened.listConfirmed((error) => { throw error; }), []);
    assert.equal(
      await reopened.compareAndSetState(
        await judgedIn(ConfirmedProcessInstanceState.Reserved, reopened.get(publication.instance.processInstanceId)),
        ConfirmedProcessInstanceState.Starting,
      ),
      null,
    );
    const indeterminate = await reopened.compareAndSetState(
      await judgedIn(ConfirmedProcessInstanceState.Starting, reopened.get(publication.instance.processInstanceId)),
      ConfirmedProcessInstanceState.Indeterminate,
    );
    assert.equal(indeterminate?.state, ConfirmedProcessInstanceState.Indeterminate);
    assert.deepEqual(await reopened.listConfirmed((error) => { throw error; }), []);
    const confirmed = await reopened.compareAndSetState(
      await judgedIn(ConfirmedProcessInstanceState.Indeterminate, reopened.get(publication.instance.processInstanceId)),
      ConfirmedProcessInstanceState.Confirmed,
    );
    assert.equal(confirmed?.operatePending, true);
    assert.equal(confirmed?.workPending, true);
    assert.deepEqual(await reopened.listForReconciliation((error) => { throw error; }), [publication.instance.processInstanceId]);
    assert.deepEqual(await reopened.listConfirmed((error) => { throw error; }), [publication.instance.processInstanceId]);
    reopened.close();
  } finally {
    await rm(root, { recursive: true, force: true });
  }
});

test("refuses missing and noncanonical command bytes in post-migration direct rows", async () => {
  const root = await mkdtemp(join(tmpdir(), "bpmn-lean-direct-command-corruption-"));
  const exactBytes = new TextEncoder().encode('{"initialVariables":[]}');
  try {
    for (const [name, corrupt] of [
      ["missing", null],
      ["noncanonical", new TextEncoder().encode('{ "initialVariables": [] }')],
    ] as const) {
      const databaseFile = join(root, `${name}.sqlite`);
      const repository = new SqliteConfirmedProcessInstanceRepository(databaseFile);
      const reservation = {
        ...publication,
        instance: {
          ...publication.instance,
          processInstanceId: `instance-${name}`,
        },
        intent: {
          protocol: "bpmn-direct-start-v1",
          intentSha256: "8".repeat(64),
        },
        startCommandBytes: Uint8Array.from(exactBytes),
      };
      await repository.reserveDirect(reservation);
      repository.close();

      const database = new DatabaseSync(databaseFile);
      database.exec("PRAGMA ignore_check_constraints = ON");
      database.prepare(`
        UPDATE confirmed_process_instances SET direct_start_command = ?
      `).run(corrupt);
      database.close();

      const reopened = new SqliteConfirmedProcessInstanceRepository(databaseFile);
      await assert.rejects(
        reopened.get(`instance-${name}`),
        (error: unknown) => error instanceof ConfirmedProcessInstanceStoredValueError,
      );
      reopened.close();
    }
  } finally {
    await rm(root, { recursive: true, force: true });
  }
});

test("whatever is damaged of a stored start is told as damage, and a mistake in the program is not", async (t) => {
  const root = await mkdtemp(join(tmpdir(), "bpmn-lean-damaged-start-"));
  const databaseFile = join(root, "definitions.sqlite");
  const repository = new SqliteConfirmedProcessInstanceRepository(databaseFile);
  const database = new DatabaseSync(databaseFile);
  t.after(async () => { database.close(); repository.close(); await rm(root, { recursive: true, force: true }); });
  database.exec("PRAGMA ignore_check_constraints = ON");
  const { instance: { processInstanceId } } = publication;
  const command = serializeDefinitionVersionStartCommand({ businessKey: "4711", initialVariables: [{ name: "amount", value: { kind: "integer", value: 7 } }, { name: "note", value: { kind: "string", value: "Urgent" } }] });
  await repository.reserveDirect({ ...publication, intent: { protocol: "bpmn-direct-start-v1", intentSha256: "8".repeat(64) }, startCommandBytes: command });
  const sound = database.prepare("SELECT * FROM confirmed_process_instances").get()!;
  const cause = async () => await repository.get(processInstanceId).then(() => null, (error: Error) => {
    assert.ok(error instanceof ConfirmedProcessInstanceStoredValueError);
    return error.cause;
  });
  let refused = 0;
  for (const [column, damages] of Object.entries({
    public_instance_json: damagedJson(String(sound.public_instance_json)), direct_intent_json: damagedJson(String(sound.direct_intent_json)),
    direct_start_command: [null, ...Array.from(damagedJson(new TextDecoder().decode(command)), (text) => new TextEncoder().encode(text)), Uint8Array.of(0xff)],
    work_locator: [""], state: ["", "lost"], operate_pending: [2], work_pending: [-1],
  })) {
    for (const damage of damages) {
      database.prepare(`UPDATE confirmed_process_instances SET ${column} = ?`).run(damage);
      const found = await cause();
      if (found === null) continue;
      assert.ok(found instanceof UndecodableValueError || found instanceof SyntaxError, `${column} ${String(damage)}: ${String(found)}`);
      refused += 1;
    }
    database.prepare(`UPDATE confirmed_process_instances SET ${column} = ?`).run(sound[column]!);
  }
  assert.ok(refused > 50, String(refused));
  assert.equal(await cause(), null);
  const mistake = new RangeError("a mistake in a decoder");
  t.mock.method(JSON, "parse", () => { throw mistake; });
  assert.equal(await cause(), mistake);
});
