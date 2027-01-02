import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import path from "node:path";
import { test } from "node:test";
import { fileURLToPath } from "node:url";

import {
  platformPostgresqlMigrationDirectories,
  readPlatformPostgresqlMigrationConfig,
  reportPlatformPostgresqlMigrationFailure,
} from "@bpmn-lean/platform-postgresql-migrate";
import { MigrationPrefixMismatchError } from "@bpmn-lean/platform-postgresql-runtime/migrations";

const projectRoot = fileURLToPath(new URL("../../../..", import.meta.url));
const executablePath = fileURLToPath(new URL("../dist/main.js", import.meta.url));

test("requires the dedicated migration credential without retaining its environment", () => {
  const environment: NodeJS.ProcessEnv = {
    PLATFORM_POSTGRESQL_MIGRATION_URL:
      "postgresql://migration-user:secret@127.0.0.1:5432/platform",
    PLATFORM_POSTGRESQL_URL:
      "postgresql://runtime-user:runtime-secret@127.0.0.1:5432/platform",
  };
  const config = readPlatformPostgresqlMigrationConfig(environment);
  environment.PLATFORM_POSTGRESQL_MIGRATION_URL = "postgresql://attacker.invalid/platform";
  assert.deepEqual(config, {
    connectionString:
      "postgresql://migration-user:secret@127.0.0.1:5432/platform",
  });

  for (const malformed of [undefined, "", "   ", "not-a-url", "https://database.invalid/platform"]) {
    assert.throws(
      () => readPlatformPostgresqlMigrationConfig(
        malformed === undefined
          ? {}
          : { PLATFORM_POSTGRESQL_MIGRATION_URL: malformed },
      ),
      /PLATFORM_POSTGRESQL_MIGRATION_URL/u,
    );
  }
  assert.throws(
    () => readPlatformPostgresqlMigrationConfig({
      PLATFORM_POSTGRESQL_URL:
        "postgresql://runtime-user:runtime-secret@127.0.0.1:5432/platform",
    }),
    /PLATFORM_POSTGRESQL_MIGRATION_URL/u,
  );
  assert.throws(
    () => readPlatformPostgresqlMigrationConfig({
      PLATFORM_POSTGRESQL_MIGRATION_URL: 42,
    } as unknown as NodeJS.ProcessEnv),
    /PLATFORM_POSTGRESQL_MIGRATION_URL/u,
  );
});

test("binds the six migration owners in exact order without consulting cwd", () => {
  const before = platformPostgresqlMigrationDirectories();
  const originalDirectory = process.cwd();
  try {
    process.chdir(path.parse(originalDirectory).root);
    assert.deepEqual(platformPostgresqlMigrationDirectories(), before);
  } finally {
    process.chdir(originalDirectory);
  }
  assert.deepEqual(before, [
    path.join(projectRoot, "platform/foundation/artifact-store/migrations"),
    path.join(projectRoot, "platform/modules/definitions/migrations"),
    path.join(projectRoot, "platform/modules/operate/migrations"),
    path.join(projectRoot, "platform/modules/work/migrations"),
    path.join(projectRoot, "platform/foundation/audit/migrations"),
    path.join(projectRoot, "platform/foundation/recovery-runtime/migrations"),
  ]);
  assert.ok(Object.isFrozen(before));
});

const migrateWith = (connectionString: string) => {
  const { status, stdout, stderr } = spawnSync(process.execPath, [executablePath], {
    cwd: path.parse(process.cwd()).root,
    encoding: "utf8",
    env: { ...process.env, PLATFORM_POSTGRESQL_MIGRATION_URL: connectionString },
  });
  return { status, stdout, stderr };
};

test("tells a rejected setting by its name and never by its value", () => {
  assert.deepEqual(migrateWith("https://migration-user:do-not-print@database.invalid/platform"), {
    status: 1, stdout: "", stderr: "PLATFORM_POSTGRESQL_MIGRATION_URL must use the postgresql scheme and name a host\n",
  });
});

test("tells the class and the code of what kept it from the database, and nothing of the address", () => {
  const { status, stdout, stderr } = migrateWith("postgresql://migration-user:do-not-print@127.0.0.1:1/platform");
  const { error, ...facts } = JSON.parse(stderr);
  assert.deepEqual([status, stdout, facts], [1, "", { event: "migrationFailure", message: "The PostgreSQL migration failed" }]);
  assert.deepEqual([error.name, error.code, "message" in error], ["Error", "ECONNREFUSED", false]);
  assert.doesNotMatch(stderr, /do-not-print|migration-user|127\.0\.0\.1/u);
});

test("tells a migration that refused from one that the database or its release stopped", () => {
  const told = (error: Error) => {
    const lines: string[] = [];
    reportPlatformPostgresqlMigrationFailure(error, (line) => { lines.push(line); });
    assert.equal(lines.length, 1);
    assert.doesNotMatch(lines[0]!, /quoted/u);
    const { name, code } = JSON.parse(lines[0]!).error;
    return [name, code];
  };
  class DatabaseError extends Error { code = "P0001"; }
  assert.deepEqual(told(new DatabaseError("the instance quoted is stored twice")), ["DatabaseError", "P0001"]);
  assert.deepEqual(told(new MigrationPrefixMismatchError(["quoted"], [])), ["MigrationPrefixMismatchError", undefined]);
});
