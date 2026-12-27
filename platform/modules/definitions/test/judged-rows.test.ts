import { mkdtemp, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { DatabaseSync } from "node:sqlite";
import type { SQLInputValue } from "node:sqlite";

import {
  PostgresqlConfirmedProcessInstanceRepository,
  PostgresqlDefinitionScheduleRepository,
  PostgresqlMessageStartPublicationRepository,
  SqliteConfirmedProcessInstanceRepository,
  SqliteDefinitionScheduleRepository,
  SqliteMessageStartPublicationRepository,
} from "@bpmn-lean/platform-definitions";

import { ByteKeyedPostgresql } from "./support/byte-keyed-postgresql.ts";
import { judgedRowMetadata, registerJudgedRowContract } from "./support/judged-row-contract.ts";
import type { StoredRowAddress } from "./support/judged-row-contract.ts";

const definition = {
  ...judgedRowMetadata({ kind: "bpmnSource", id: "source", sha256: "a".repeat(64), byteLength: 22, declaredEncoding: null, decodedAs: "UTF-8" }),
  version: 1,
};

registerJudgedRowContract("the shared stores", false, async () => {
  const stored = new ByteKeyedPostgresql();
  const row = ({ table, key, id }: StoredRowAddress) =>
    stored.rows(table).find((each) => Buffer.from(id).equals(each[key] as Uint8Array)) ?? {};
  return {
    definition,
    publications: new PostgresqlMessageStartPublicationRepository(stored.runtime),
    schedules: new PostgresqlDefinitionScheduleRepository(stored.runtime),
    instances: new PostgresqlConfirmedProcessInstanceRepository(stored.runtime),
    read: async (address) => ({ ...row(address) }),
    rewrite: async (address, column, value) => { row(address)[column] = value; },
    close: async () => undefined,
  };
});

registerJudgedRowContract("the local stores", false, async () => {
  const root = await mkdtemp(join(tmpdir(), "bpmn-lean-judged-rows-"));
  const file = join(root, "definitions.sqlite");
  const publications = new SqliteMessageStartPublicationRepository(file);
  const schedules = new SqliteDefinitionScheduleRepository(file);
  const instances = new SqliteConfirmedProcessInstanceRepository(file);
  const database = new DatabaseSync(file);
  database.exec("PRAGMA ignore_check_constraints = ON");
  return {
    definition, publications, schedules, instances,
    read: async ({ table, key, id }) => ({ ...database.prepare(`SELECT * FROM ${table} WHERE ${key} = ?`).get(id) }),
    rewrite: async ({ table, key, id }, column, value) => {
      database.prepare(`UPDATE ${table} SET ${column} = ? WHERE ${key} = ?`).run(value as SQLInputValue, id);
    },
    close: async () => {
      for (const each of [database, publications, schedules, instances]) each.close();
      await rm(root, { recursive: true, force: true });
    },
  };
});
