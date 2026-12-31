/** The backup guide's repairs of a single record in local mode, over the files as the server has them. */
import assert from "node:assert/strict";
import { readFileSync, writeFileSync } from "node:fs";
import { mkdtemp, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { DatabaseSync } from "node:sqlite";

import {
  SqliteDefinitionRepository, SqliteDefinitionScheduleRepository, SqliteDefinitionTimerStartRepository,
} from "@bpmn-lean/platform-definitions";

import { inLocalMode } from "../../../../scripts/backup-guide-commands.ts";
import { registerSingleRecordRepairContract, type DamagedPlace } from "./support/single-record-repair-contract.ts";

/** Changes the first byte of a process in the file, on the page of the versions or on that of their index, as a failing disk does. No statement of SQLite's can: it keeps both alike. */
function changeFirstByte(file: string, processId: string, place: Exclude<DamagedPlace, "index and table">): void {
  const database = new DatabaseSync(file);
  const page = database.prepare("SELECT rootpage FROM sqlite_schema WHERE tbl_name = 'definition_versions' AND type = ?").get(place)!.rootpage as number;
  const size = database.prepare("PRAGMA page_size").get()!.page_size as number;
  database.close();
  const bytes = readFileSync(file);
  const at = bytes.subarray((page - 1) * size, page * size);
  assert.deepEqual([bytes[18], at[0]], [1, place === "table" ? 0x0d : 0x0a], "no log beside the file, and all entries on the one page");
  const cells = Array.from({ length: at.readUInt16BE(3) }, (_, cell) => at.indexOf(processId, at.readUInt16BE(8 + 2 * cell)));
  const [name, ...others] = new Set(cells.filter((found) => found !== -1));
  assert.ok(name !== undefined && others.length === 0);
  at[name] = 0xff;
  // Tells the connections that are open that the file is another one.
  bytes.writeUInt32BE(bytes.readUInt32BE(24) + 1, 24);
  writeFileSync(file, bytes);
}

registerSingleRecordRepairContract("the local store", ["index", "table", "index and table"], async () => {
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
    hideProcess: async (processId, place) => { for (const one of ["index", "table"] as const) if (place.includes(one)) changeFirstByte(file, processId, one); },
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
