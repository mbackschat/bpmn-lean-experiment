/** Migrations 0037, 0038 and 0057 over a database that holds a direct start and a Message start in every state from before them. */
import assert from "node:assert/strict";
import { after, before, test } from "node:test";

import { PostgresqlExactArtifactStore } from "@bpmn-lean/platform-artifact-store";
import { PostgresqlConfirmedProcessInstanceRepository, PostgresqlMessageStartPublicationRepository } from "@bpmn-lean/platform-definitions";

import { copyStored, migratedDatabase } from "../../../../foundation/postgresql-runtime/test/support/migrated-database.ts";
import { confirmedPublication, messageMetadata, messagePublication, sourceBytes, sourceSha256 } from "../support/definitions-repository-contract.ts";

const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;

if (baseUrl === undefined) {
  test("the upgrade of the starts requires the explicit real-database witness", { skip: "BPMN_TEST_POSTGRES_URL is not set" });
} else {
  // The states are filled by the repositories of today, in a database of today, whose rows come into the earlier one in the columns that it has.
  const [now, upgraded] = [migratedDatabase(baseUrl, "taken-address-now"), migratedDatabase(baseUrl, "taken-address-upgrade")];
  const { runtime } = upgraded;
  before(async () => {
    await now.createMigrated();
    await upgraded.create();
    await upgraded.migrate(36);
  });
  after(async () => { try { await now.drop(); } finally { await upgraded.drop(); } });

  /** The version as a server of that time stored it. */
  async function storeAsBefore(metadata: ReturnType<typeof messageMetadata>) {
    const text = (value: string | null): Buffer | null => value === null ? null : Buffer.from(value, "utf8");
    const { source, startCapabilities } = metadata;
    await now.runtime.query({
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
    const [direct, messages] = [new PostgresqlConfirmedProcessInstanceRepository(runtime), new PostgresqlMessageStartPublicationRepository(runtime)];
    const [filling, fillingMessages] = [new PostgresqlConfirmedProcessInstanceRepository(now.runtime), new PostgresqlMessageStartPublicationRepository(now.runtime)];
    await new PostgresqlExactArtifactStore(now.runtime).put({ sha256: sourceSha256, bytes: sourceBytes });
    const definition = await storeAsBefore(messageMetadata());

    const intent = { protocol: "direct-v1", intentSha256: "4".repeat(64) };
    await filling.confirm(confirmedPublication("by schedule"));
    for (const path of [[], ["starting"], ["starting", "indeterminate"], ["starting", "confirmed"], ["starting", "integrityFailure"]] as const) {
      const id = `direct ${path.at(-1) ?? "reserved"}`;
      await filling.reserveDirect({
        ...confirmedPublication(id), intent, startCommandBytes: new TextEncoder().encode('{"initialVariables":[]}'),
      });
      for (const state of path) assert.ok(await filling.compareAndSetState((await filling.get(id))!, state) !== null, `${id}: ${state}`);
    }
    for (const [index, path] of ([[], ["starting"], ["starting", "indeterminate"], ["starting", "accepted"], ["starting", "integrityFailure"]] as const).entries()) {
      const id = `message ${path.at(-1) ?? "reserved"}`;
      await fillingMessages.reserve(messagePublication(definition, id, index));
      for (const state of path) assert.ok(await fillingMessages.compareAndSet((await fillingMessages.get(id))!, state) !== null, `${id}: ${state}`);
    }
    const confirmed = messagePublication(definition, "message confirmed", 5);
    await fillingMessages.reserve(confirmed);
    for (const state of ["starting", "accepted"] as const) await fillingMessages.compareAndSet((await fillingMessages.get(confirmed.publicationId))!, state);
    await filling.confirm(confirmedPublication(confirmed.identity.processInstanceId));

    await copyStored(now.runtime, runtime, ["exact_artifacts", "definition_versions", "confirmed_process_instances", "message_start_publications"]);

    // Without the columns that came since, each of which is looked at by itself below.
    const stored = async () => (await runtime.query({
      text: `
        SELECT 'direct' AS kind, state, (to_jsonb(one) - ARRAY['deleted_at_epoch_ms', 'deleted_after_days', 'starter_kind', 'started_by'])::text AS stored FROM bpmn_platform.confirmed_process_instances AS one
        UNION ALL SELECT 'message', state, (to_jsonb(one) - ARRAY['confirmation_stored', 'business_key', 'started_by'])::text FROM bpmn_platform.message_start_publications AS one
        ORDER BY kind, stored
      `,
    })).rows;
    const earlier = await stored();
    const states = (kind: string) => new Set(earlier.filter((row) => row.kind === kind).map(({ state }) => state));
    assert.deepEqual([states("direct").size, states("message").size, earlier.length], [5, 5, 13]);
    for (const change of [
      "confirmed_process_instances SET state = 'addressTaken' WHERE state = 'indeterminate'", "message_start_publications SET state = 'addressTaken' WHERE state = 'indeterminate'",
      "confirmed_process_instances SET direct_start_command = NULL WHERE state = 'confirmed' AND direct_intent_json IS NOT NULL",
    ]) await assert.rejects(runtime.query({ text: `UPDATE bpmn_platform.${change}` }), { code: "23514" }, change);

    await upgraded.migrate();
    const [directOpen, messageOpen] = [(await direct.get("direct indeterminate"))!, (await messages.get("message indeterminate"))!];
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
