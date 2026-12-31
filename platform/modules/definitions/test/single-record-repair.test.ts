/** The backup guide's repairs of a single record in local mode, over the files as the server has them. */
import { mkdtemp, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { DatabaseSync } from "node:sqlite";

import {
  SqliteDefinitionRepository, SqliteDefinitionScheduleRepository, SqliteDefinitionTimerStartRepository,
} from "@bpmn-lean/platform-definitions";

import { inLocalMode } from "../../../../scripts/backup-guide-commands.ts";
import { changeFirstByte } from "../../../foundation/recovery-runtime/test/support/changed-byte.ts";
import { registerSingleRecordRepairContract } from "./support/single-record-repair-contract.ts";

registerSingleRecordRepairContract("the local store", { places: ["index", "table", "index and table"], lostVersion: -1 }, async () => {
  const root = await mkdtemp(join(tmpdir(), "bpmn-lean-single-record-"));
  const file = join(root, "definitions.sqlite");
  const [definitions, timers, schedules] = [new SqliteDefinitionRepository(file), new SqliteDefinitionTimerStartRepository(file), new SqliteDefinitionScheduleRepository(file)];
  const content = new Map<string, Uint8Array>();
  return {
    definitions, timers, schedules, unreadableText: "CAST(X'ff' AS TEXT)",
    artifacts: {
      put: async ({ sha256, bytes }) => { content.set(sha256, Uint8Array.from(bytes)); return { status: "stored" }; },
      get: async (sha256) => content.get(sha256)?.slice() ?? null,
    },
    damage: async ({ table, column, processId, version, byte }, place) => {
      changeFirstByte(file, { table, column, where: `process_id = '${processId}' AND version = ${version}` }, (["index", "table"] as const).filter((one) => place.includes(one)), byte);
    },
    run: async (statement) => {
      const database = new DatabaseSync(file);
      try {
        return database.prepare(inLocalMode(statement)).all();
      } finally {
        database.close();
      }
    },
    round: async ({ deployment, timers: service }, reportFailure) => {
      await deployment.reconcileAll({ reportFailure });
      for (const processId of await timers.listDue(Date.now(), 100)) await service.settle(processId).catch(reportFailure);
    },
    close: async () => {
      for (const store of [definitions, timers, schedules]) store.close();
      await rm(root, { recursive: true, force: true });
    },
  };
});
