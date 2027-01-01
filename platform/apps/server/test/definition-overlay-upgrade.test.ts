import { DefinitionStartDescriptionStatus, DefinitionStartReadinessStatus, DefinitionStartStatus } from "@bpmn-lean/platform-engine-gateway";
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { mkdtemp, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { DatabaseSync } from "node:sqlite";
import { test } from "node:test";
import { SqliteDefinitionRepository, SqliteConfirmedProcessInstanceRepository, ConfirmedProcessInstancePublicationService, DefinitionStartService } from "@bpmn-lean/platform-definitions";
import { SqliteWorkRepository } from "@bpmn-lean/platform-work";
import type { DefinitionVersionStarter } from "@bpmn-lean/platform-engine-gateway";

const bytes = new TextEncoder().encode("retained old public source");
const source = { kind: "bpmnSource", id: "old-🚀\u0000.bpmn", sha256: createHash("sha256").update(bytes).digest("hex"), byteLength: bytes.length, declaredEncoding: null, decodedAs: "UTF-8" } as const;
const metadata = { processId: "Process-🚀\u0000", source, semanticProfile: "old-profile", startCapabilities: { messageStarts: [], timerStarts: [] }, sourceOverlay: null } as const;
const command = new TextEncoder().encode('{"initialVariables":[]}');
const intent = { protocol: "bpmn-direct-start-v1", intentSha256: "d".repeat(64) } as const;

test("populated previous SQLite schemas upgrade to strict current Definitions, start and Work readers", async () => {
  const root = await mkdtemp(join(tmpdir(), "overlay-previous-schema-"));
  const definitionsFile = join(root, "definitions.sqlite");
  const workFile = join(root, "work.sqlite");
  try {
    let definitions = new SqliteDefinitionRepository(definitionsFile);
    const definition = await definitions.allocateNext(metadata, null, []);
    definitions.close();
    let confirmed = new SqliteConfirmedProcessInstanceRepository(definitionsFile);
    for (const processInstanceId of ["reserved-🚀\u0000", "uncertain-🚀\u0000"]) {
      const { record } = await confirmed.reserveDirect({ instance: { processInstanceId, definition }, locator: "opaque-" + processInstanceId, intent, startCommandBytes: command });
      if (!processInstanceId.startsWith("uncertain")) continue;
      const starting = await confirmed.compareAndSetState(record, "starting");
      assert(starting !== null);
      await confirmed.compareAndSetState(starting, "indeterminate");
    }
    confirmed.close();
    const publicInstance = { processInstanceId: "retained-🚀\u0000", definition };
    let work = new SqliteWorkRepository(workFile);
    await work.recordConfirmedProcessInstance({ instance: publicInstance, locator: "opaque" }); work.close();

    const oldDefinitions = new DatabaseSync(definitionsFile);
    const { sql } = oldDefinitions.prepare("SELECT sql FROM sqlite_schema WHERE name = 'confirmed_process_instances'").get() as { sql: string };
    const oldSql = sql.replace(", 'addressTaken'", "").replace("(direct_start_command IS NULL AND", "(direct_intent_json IS NULL AND direct_start_command IS NULL AND")
      .replace(/\s*(?:starter_kind|started_by) TEXT CHECK [^\n]*,(?=\n)/gu, "").replace(/,\s*CHECK \(\(starter_kind [^\n]*/u, "");
    assert.doesNotMatch(oldSql, /starter/u);
    oldDefinitions.exec(`ALTER TABLE confirmed_process_instances RENAME TO present; ${oldSql}; INSERT INTO confirmed_process_instances SELECT process_instance_id, public_instance_json, work_locator, direct_intent_json, direct_start_command, state, operate_pending, work_pending FROM present; DROP TABLE present`);
    oldDefinitions.exec("DROP TABLE definition_decision_files; DROP TABLE definition_timer_starts");
    oldDefinitions.exec("ALTER TABLE definition_versions DROP COLUMN source_overlay_id; ALTER TABLE definition_versions DROP COLUMN source_overlay_sha256; UPDATE confirmed_process_instances SET public_instance_json = json_remove(public_instance_json, '$.definition.sourceOverlay'); PRAGMA user_version = 4");
    const priorPrivate = oldDefinitions.prepare("SELECT direct_intent_json, direct_start_command FROM confirmed_process_instances ORDER BY process_instance_id").all(); oldDefinitions.close();
    const oldWork = new DatabaseSync(workFile);
    oldWork.exec("UPDATE work_processes SET public_instance_json = json_remove(public_instance_json, '$.definition.sourceOverlay'); PRAGMA user_version = 3"); oldWork.close();
    definitions = new SqliteDefinitionRepository(definitionsFile);
    confirmed = new SqliteConfirmedProcessInstanceRepository(definitionsFile);
    work = new SqliteWorkRepository(workFile);
    try {
      assert.equal((await definitions.get(definition))?.sourceOverlay, null);
      assert.equal((await confirmed.get("reserved-🚀\u0000"))?.instance.definition.sourceOverlay, null);
      assert.equal((await work.listNonclosed(1))[0]?.instance.definition.sourceOverlay, null);
      const readback = new DatabaseSync(definitionsFile, { readOnly: true });
      assert.deepEqual(readback.prepare("SELECT direct_intent_json, direct_start_command FROM confirmed_process_instances ORDER BY process_instance_id").all(), priorPrivate); readback.close();
      const dispatched: string[] = []; const described: string[] = [];
      const starter: DefinitionVersionStarter = {
        prepareDefinitionVersion: async () => { throw new Error("recovery cannot reprepare"); },
        startDefinitionVersion: async () => { throw new Error("recovery cannot unconditionally start"); },
        readyDefinitionVersionStart: async (request) => ({
          status: DefinitionStartReadinessStatus.Ready,
          send: async () => { dispatched.push(request.processInstanceId); return { status: DefinitionStartStatus.Started, processInstanceId: request.processInstanceId, source, definition: { processId: metadata.processId, semanticProfile: metadata.semanticProfile, sourceOverlay: null } }; },
        }),
        describeDefinitionVersionStart: async (request) => { described.push(request.processInstanceId); return { status: DefinitionStartDescriptionStatus.Matching }; },
      };
      const publication = new ConfirmedProcessInstancePublicationService({ reportFailure: () => undefined, repository: confirmed, operate: { recordConfirmedProcessInstance: async () => {} }, work: { recordConfirmedProcessInstance: async () => {} } });
      const service = new DefinitionStartService(starter, { get: async () => Uint8Array.from(bytes), put: async () => ({ status: "stored" }) }, definitions, () => { throw new Error("recovery cannot allocate identity"); }, publication);
      await service.reconcileAll({ reportFailure: (error) => assert.fail(String(error)) });
      assert.deepEqual(dispatched, ["reserved-🚀\u0000"]);
      assert.deepEqual(described, ["uncertain-🚀\u0000"]);
      assert.equal((await confirmed.get("reserved-🚀\u0000"))?.state, "confirmed");
      assert.equal((await confirmed.get("uncertain-🚀\u0000"))?.state, "confirmed");
    } finally { definitions.close(); confirmed.close(); work.close(); }
  } finally { await rm(root, { recursive: true, force: true }); }
});
