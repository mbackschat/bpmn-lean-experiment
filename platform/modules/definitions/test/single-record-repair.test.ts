/** The backup guide's repairs of a single record in local mode, over the files as the server has them. */
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { cp, mkdir, mkdtemp, readFile, realpath, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { DatabaseSync } from "node:sqlite";
import { test } from "node:test";
import { fileURLToPath } from "node:url";

import {
  SqliteDefinitionRepository, SqliteDefinitionScheduleRepository, SqliteDefinitionTimerStartRepository,
} from "@bpmn-lean/platform-definitions";

import { damagedRecordsQuery, guide, inLocalMode, printedBlocks } from "../../../../scripts/backup-guide-commands.ts";
import { changeFirstByte } from "../../../foundation/recovery-runtime/test/support/changed-byte.ts";
import { callingFile } from "./support/calling-files.ts";
import { decisionPlatform } from "./support/decision-file-platform.ts";
import { mendedAlone, sweptStores, sweepDamagedRecords, sweptTables } from "./support/damaged-records-sweep.ts";
import { registerSingleRecordRepairContract } from "./support/single-record-repair-contract.ts";

registerSingleRecordRepairContract("the local store", { places: ["index", "table", "index and table"], lostVersion: -1 }, async () => {
  const root = await mkdtemp(join(tmpdir(), "bpmn-lean-single-record-"));
  const file = join(root, "definitions.sqlite");
  const [definitions, timers, schedules] = [new SqliteDefinitionRepository(file), new SqliteDefinitionTimerStartRepository(file), new SqliteDefinitionScheduleRepository(file)];
  const content = new Map<string, Uint8Array>();
  return {
    definitions, timers, schedules, query: damagedRecordsQuery.local, unreadableText: "CAST(X'ff' AS TEXT)",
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

test("a person finds and mends a damaged record of the local store with what the guide prints and the checkout holds", async () => {
  const checkout = await mkdtemp(join(tmpdir(), "bpmn-lean-single-record-by-hand-"));
  try {
    const root = new URL("../../../../", import.meta.url);
    for (const file of ["scripts/local-database.ts", "deploy/repair"]) await cp(fileURLToPath(new URL(file, root)), join(checkout, file), { recursive: true });
    const file = join(checkout, ".data", "platform", "definitions.sqlite");
    await mkdir(join(checkout, ".data", "platform"), { recursive: true });
    const { deploy, definitions } = decisionPlatform(undefined, file);
    for (const _ of [1, 2]) assert.equal((await deploy(callingFile({ id: "Score" }), [])).status, "deployed");
    for (const store of [definitions, new SqliteDefinitionTimerStartRepository(file), new SqliteDefinitionScheduleRepository(file)]) store.close();
    changeFirstByte(file, { table: "definition_versions", column: "process_id", where: "process_id = 'Score' AND version = 2" }, ["index", "table"]);

    const heading = "Before every repair";
    const command = "node scripts/local-database.ts .data/platform/definitions.sqlite";
    const run = (block: string, input = ""): string => {
      const { status, stdout, stderr } = spawnSync("bash", ["-c", block], { cwd: checkout, encoding: "utf8", input, env: { PATH: process.env["PATH"] } });
      assert.deepEqual([status, stderr], [0, ""]);
      return stdout;
    };
    const look = (await printedBlocks(guide, heading)).filter((block) => block.startsWith("node "));
    assert.deepEqual(look.map((block) => block.startsWith(`${command} <`)), [true]);
    assert.equal(run(command, (await printedBlocks(guide, heading, "sql"))[1]!), "REINDEX\n".repeat(5));
    const repair = "UPDATE definition_versions SET process_id = 'Score', version = 2 WHERE lower(hex(process_id)) = 'ff636f7265' AND version = 2;";
    const database = `database | ${await realpath(file)}`;
    assert.equal(run(look[0]!), `-[ RECORD 1 ]-
${database}
record   | definition_versions
stored   | ff636f7265
version  | 2
repair   | ${repair}
answer   | UPDATE 1
`);
    assert.deepEqual([run(command, repair), run(command, repair), run(look[0]!)], ["UPDATE 1\n", "UPDATE 0\n", `-[ RECORD 1 ]-\n${database}\nrecord   | \nstored   | \nversion  | \nrepair   | \nanswer   | \n`]);
  } finally {
    await rm(checkout, { recursive: true, force: true });
  }
});

test("whatever one or two damaged or lost records are, a printed repair gives back what stood there or changes nothing", async () => {
  const database = new DatabaseSync(":memory:");
  const prepared = new Map<string, ReturnType<DatabaseSync["prepare"]>>();
  try {
    for (const table of sweptTables) database.exec(inLocalMode(table).replace("bytea", "text"));
    const query = await readFile(damagedRecordsQuery.local, "utf8");
    const store = {
      query, name: (hex: string) => `CAST(X'${hex}' AS TEXT)`,
      run: async (statement: string) => {
        const ready = prepared.get(statement) ?? database.prepare(inLocalMode(statement));
        prepared.set(statement, ready);
        return ready.columns().length > 0 ? { rows: ready.all(), changed: 0 } : { rows: [], changed: Number(ready.run().changes) };
      },
    };
    for (const [at, stored] of sweptStores.entries()) assert.deepEqual(await sweepDamagedRecords(store, stored, () => true), mendedAlone[at]);
  } finally {
    database.close();
  }
});
