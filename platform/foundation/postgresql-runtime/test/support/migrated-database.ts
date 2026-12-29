/** A migrated database of its own for one test file, for the tests of every platform application. */
import { randomUUID } from "node:crypto";
import { copyFile, mkdtemp, readdir, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";

import { createPostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import { runPostgresqlMigrations } from "@bpmn-lean/platform-postgresql-runtime/migrations";

const migrationDirectories = ["foundation/artifact-store", "modules/definitions", "modules/operate", "modules/work", "foundation/audit", "foundation/recovery-runtime"]
  .map((owner) => fileURLToPath(new URL(`../../../../${owner}/migrations`, import.meta.url)));

/** A database of its own beside the one of `baseUrl`, empty until it is created and migrated. */
export function migratedDatabase(baseUrl: string, name: string) {
  const databaseName = `bpmn_${name.replaceAll("-", "_")}_${randomUUID().replaceAll("-", "")}`;
  const databaseUrl = new URL(baseUrl);
  databaseUrl.pathname = `/${databaseName}`;
  const connectionString = databaseUrl.toString();
  const connect = (target: string, applicationName: string, maxConnections: number) => createPostgresqlRuntime({
    connectionString: target, applicationName, maxConnections, connectionTimeoutMs: 2_000, idleTimeoutMs: 2_000, queryTimeoutMs: 5_000,
    statementTimeoutMs: 5_000, lockTimeoutMs: 2_000, idleInTransactionSessionTimeoutMs: 5_000,
  });
  const admin = connect(baseUrl, `${name}-admin`, 1);
  const runtime = connect(connectionString, name, 12);
  return {
    runtime,
    connectionString,
    create: async () => { await admin.query({ text: `CREATE DATABASE "${databaseName}"` }); },
    /** Applies the migrations up to `last`, by default all of them. */
    migrate: async (last = Number.MAX_SAFE_INTEGER) => {
      const prefix = await mkdtemp(join(tmpdir(), `${name}-`));
      try {
        for (const directory of migrationDirectories) for (const file of await readdir(directory)) {
          if (Number(file.slice(0, 4)) <= last) await copyFile(join(directory, file), join(prefix, file));
        }
        await runPostgresqlMigrations({ connectionString, migrationDirectories: [prefix] });
      } finally { await rm(prefix, { recursive: true, force: true }); }
    },
    drop: async () => {
      try { await runtime.close(); } finally {
        try { await admin.query({ text: `DROP DATABASE IF EXISTS "${databaseName}" WITH (FORCE)` }); }
        finally { await admin.close(); }
      }
    },
  };
}
