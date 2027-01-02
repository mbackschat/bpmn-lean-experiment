/** Migrations 0037, 0038 and 0057 over a database that holds a direct start and a Message start in every state from before them. */
import assert from "node:assert/strict";
import { randomUUID } from "node:crypto";
import { copyFile, mkdtemp, readdir, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { after, before, test } from "node:test";
import { fileURLToPath } from "node:url";

import { PostgresqlExactArtifactStore } from "@bpmn-lean/platform-artifact-store";
import { PostgresqlConfirmedProcessInstanceRepository, PostgresqlMessageStartPublicationRepository } from "@bpmn-lean/platform-definitions";
import { createPostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import { runPostgresqlMigrations } from "@bpmn-lean/platform-postgresql-runtime/migrations";

import { confirmedPublication, messageMetadata, messagePublication, sourceBytes, sourceSha256 } from "../support/definitions-repository-contract.ts";

const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;
const migrationDirectories = ["foundation/artifact-store", "modules/definitions", "modules/operate", "modules/work", "foundation/audit", "foundation/recovery-runtime"]
  .map((owner) => fileURLToPath(new URL(`../../../../${owner}/migrations`, import.meta.url)));

if (baseUrl === undefined) {
  test("the upgrade of the starts requires the explicit real-database witness", { skip: "BPMN_TEST_POSTGRES_URL is not set" });
} else {
  const databaseName = `bpmn_taken_address_upgrade_${randomUUID().replaceAll("-", "")}`;
  const databaseUrl = new URL(baseUrl);
  databaseUrl.pathname = `/${databaseName}`;
  const connectionString = databaseUrl.toString();
  const connect = (target: string, applicationName: string) => createPostgresqlRuntime({
    connectionString: target, applicationName, maxConnections: 4, connectionTimeoutMs: 2_000, idleTimeoutMs: 2_000, queryTimeoutMs: 5_000,
    statementTimeoutMs: 5_000, lockTimeoutMs: 2_000, idleInTransactionSessionTimeoutMs: 5_000,
  });
  const admin = connect(baseUrl, "taken-address-upgrade-admin");
  const runtime = connect(connectionString, "taken-address-upgrade");

  before(async () => {
    await admin.query({ text: `CREATE DATABASE "${databaseName}"` });
    const prefix = await mkdtemp(join(tmpdir(), "taken-address-upgrade-prefix-"));
    try {
      for (const directory of migrationDirectories) for (const name of await readdir(directory)) {
        if (Number(name.slice(0, 4)) <= 36) await copyFile(join(directory, name), join(prefix, name));
      }
      await runPostgresqlMigrations({ connectionString, migrationDirectories: [prefix] });
    } finally { await rm(prefix, { recursive: true, force: true }); }
  });

  after(async () => {
    try { await runtime.close(); } finally {
      try { await admin.query({ text: `DROP DATABASE IF EXISTS "${databaseName}" WITH (FORCE)` }); }
      finally { await admin.close(); }
    }
  });

  /**
   * The version as a server of that time stored it. A server of this release writes no version into the older schema: every process is
   * stopped before the migrations run, and a server refuses an epoch that is not its own.
   */
  async function storeAsBefore(metadata: ReturnType<typeof messageMetadata>) {
    const text = (value: string | null): Buffer | null => value === null ? null : Buffer.from(value, "utf8");
    const { source, startCapabilities } = metadata;
    await runtime.query({
      text: `
        INSERT INTO bpmn_platform.definition_versions (process_id, version, source_kind, source_id, source_sha256, source_byte_length,
          source_declared_encoding, source_decoded_as, semantic_profile, start_capabilities_json)
        VALUES ($1, 1, $2, $3, $4, $5, $6, $7, $8, $9)
      `,
      values: [text(metadata.processId), source.kind, text(source.id), source.sha256, source.byteLength, text(source.declaredEncoding), source.decodedAs,
        text(metadata.semanticProfile), JSON.stringify(startCapabilities)],
    });
    return { ...metadata, version: 1 };
  }

  test("every start from before the upgrade is unchanged after it, and only then may one end with its address taken or be taken up without its command", async () => {
    const direct = new PostgresqlConfirmedProcessInstanceRepository(runtime);
    const messages = new PostgresqlMessageStartPublicationRepository(runtime);
    // The repositories write the business key, which the table has only since migration 0050, and the starter, since 0058. Their columns stand here until the upgrade.
    await runtime.query({ text: "ALTER TABLE bpmn_platform.message_start_publications ADD COLUMN business_key bytea, ADD COLUMN started_by bytea" });
    await runtime.query({ text: "ALTER TABLE bpmn_platform.confirmed_process_instances ADD COLUMN starter_kind text, ADD COLUMN started_by bytea" });
    await new PostgresqlExactArtifactStore(runtime).put({ sha256: sourceSha256, bytes: sourceBytes });
    const definition = await storeAsBefore(messageMetadata());

    const intent = { protocol: "direct-v1", intentSha256: "4".repeat(64) };
    await direct.confirm(confirmedPublication("by schedule"));
    for (const path of [[], ["starting"], ["starting", "indeterminate"], ["starting", "confirmed"], ["starting", "integrityFailure"]] as const) {
      const id = `direct ${path.at(-1) ?? "reserved"}`;
      await direct.reserveDirect({
        ...confirmedPublication(id), intent, startCommandBytes: new TextEncoder().encode('{"initialVariables":[]}'),
      });
      for (const state of path) assert.ok(await direct.compareAndSetState((await direct.get(id))!, state) !== null, `${id}: ${state}`);
    }
    for (const [index, path] of ([[], ["starting"], ["starting", "indeterminate"], ["starting", "accepted"], ["starting", "integrityFailure"]] as const).entries()) {
      const id = `message ${path.at(-1) ?? "reserved"}`;
      await messages.reserve(messagePublication(definition, id, index));
      for (const state of path) assert.ok(await messages.compareAndSet((await messages.get(id))!, state) !== null, `${id}: ${state}`);
    }
    const confirmed = messagePublication(definition, "message confirmed", 5);
    await messages.reserve(confirmed);
    for (const state of ["starting", "accepted"] as const) await messages.compareAndSet((await messages.get(confirmed.publicationId))!, state);
    await direct.confirm(confirmedPublication(confirmed.identity.processInstanceId));

    const stored = async () => (await runtime.query({
      text: `
        SELECT 'direct' AS kind, state, (to_jsonb(one) - 'deleted_at_epoch_ms' - 'deleted_after_days')::text AS stored FROM bpmn_platform.confirmed_process_instances AS one
        UNION ALL SELECT 'message', state, (to_jsonb(one) - 'confirmation_stored')::text FROM bpmn_platform.message_start_publications AS one
        ORDER BY kind, stored
      `,
    })).rows;
    const earlier = await stored();
    const states = (kind: string) => new Set(earlier.filter((row) => row.kind === kind).map(({ state }) => state));
    assert.deepEqual([states("direct").size, states("message").size, earlier.length], [5, 5, 13]);
    const [directOpen, messageOpen] = [(await direct.get("direct indeterminate"))!, (await messages.get("message indeterminate"))!];
    await assert.rejects(direct.compareAndSetState(directOpen, "addressTaken"));
    await assert.rejects(messages.compareAndSet(messageOpen, "addressTaken"));
    await assert.rejects(direct.confirm(confirmedPublication("found"), intent));

    await runtime.query({ text: "ALTER TABLE bpmn_platform.message_start_publications DROP COLUMN business_key, DROP COLUMN started_by" });
    await runtime.query({ text: "ALTER TABLE bpmn_platform.confirmed_process_instances DROP COLUMN starter_kind, DROP COLUMN started_by" });
    await runPostgresqlMigrations({ connectionString, migrationDirectories });
    assert.deepEqual(await stored(), earlier);
    assert.deepEqual((await runtime.query({ text: "SELECT DISTINCT business_key FROM bpmn_platform.message_start_publications" })).rows, [{ business_key: null }],
      "no start from before migration 0050 has a key");
    assert.deepEqual((await runtime.query({ text: "SELECT DISTINCT deleted_at_epoch_ms, deleted_after_days FROM bpmn_platform.confirmed_process_instances" })).rows,
      [{ deleted_at_epoch_ms: null, deleted_after_days: null }], "no start from before migration 0065 is noted as deleted");
    assert.deepEqual((await runtime.query({
      text: "SELECT convert_from(publication_id, 'UTF8') AS id FROM bpmn_platform.message_start_publications WHERE confirmation_stored",
    })).rows, [{ id: "message confirmed" }], "migration 0044 marks only an accepted start whose instance is confirmed");
    assert.equal((await direct.compareAndSetState(directOpen, "addressTaken"))?.state, "addressTaken");
    assert.equal((await messages.compareAndSet(messageOpen, "addressTaken"))?.state, "addressTaken");
    const { record } = await direct.confirm(confirmedPublication("found"), intent);
    assert.deepEqual([record.intent, record.startCommandBytes, record.state], [intent, null, "confirmed"]);

    // Migration 0057: a start without an Operation stands beside the earlier ones, which keep theirs, and none has half of one.
    const messageStart = { startEventId: "MessageStart", channel: { kind: "directMessage", messageId: "Order" } } as const;
    const withoutOperation = { ...messagePublication(definition, "message without an Operation", 6), messageStart };
    await messages.reserve(withoutOperation);
    assert.deepEqual((await messages.get(withoutOperation.publicationId))?.messageStart, messageStart);
    assert.deepEqual((await messages.get("message reserved"))?.messageStart, messagePublication(definition, "message reserved", 0).messageStart);
    await assert.rejects(runtime.query({ text: "UPDATE bpmn_platform.message_start_publications SET message_interface_id = NULL WHERE message_interface_id IS NOT NULL" }));

    // Migration 0058: no earlier start says who began it, a later one does, and the table takes no half of it.
    assert.deepEqual([(await direct.get("direct confirmed"))?.starter, (await messages.get("message confirmed"))?.startedBy], [undefined, undefined]);
    for (const [id, person] of [["by a person", "anna"], ["by nobody", null]] as const) {
      assert.deepEqual((await direct.confirm(confirmedPublication(id), null, { person })).record.starter, { person });
    }
    for (const wrong of ["starter_kind = 'person'", "started_by = 'anna'", "starter_kind = 'timer'", "starter_kind = 'person', started_by = ''"]) {
      await assert.rejects(runtime.query({ text: `UPDATE bpmn_platform.confirmed_process_instances SET ${wrong} WHERE starter_kind = 'nobody'` }), { code: "23514" }, wrong);
    }
  });
}
