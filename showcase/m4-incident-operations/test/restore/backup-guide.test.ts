/**
 * The commands of the backup and restore guide, run as they stand there: a backup of a used database is put back on a server that has
 * nothing of the platform, and the platform goes on over it. Then two databases of Temporal's names, and the files of a server. All servers run in containers of the image whose programs the commands need.
 */
import assert from "node:assert/strict";
import { execFile } from "node:child_process";
import { createHash } from "node:crypto";
import { mkdtemp, readdir, readFile, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { after, before, test } from "node:test";
import { setTimeout as delay } from "node:timers/promises";
import { fileURLToPath } from "node:url";
import { promisify } from "node:util";

import {
  decodeDefinitionDeployResult, decodeLostDefinitionVersionsResponse, decodeProcessInstanceStartResult, decodeWorkTaskSnapshot, definitionVersionStartPath,
  lostDefinitionVersionsPath, workTasksPath,
} from "@bpmn-lean/platform-contracts";

import { backupGuideCommands, blocksMissingFrom, guide as text, headingsRunOnServers, printedBlocks } from "../../../../scripts/backup-guide-commands.ts";
import { completeTask, migrate, startTemporal, withPlatform } from "./restore-support.ts";
import type { Platform, Temporal } from "./restore-support.ts";

const image = "postgres:18.7-bookworm@sha256:d010eedf02d9fddccef1645e12d6ea4154b2b412606e130bc2149740613fcbc0";
const root = new URL("../../../../", import.meta.url);
const source = await readFile(new URL("scenarios/user-task-assignment-form-metadata/process.bpmn", root), "utf8");
const changed = `${source}\n<!-- another version -->\n`;
const processId = "Process_UserTaskMetadata";
/** What the shipped roles have, so that a reader who takes them from there is right. */
const roles = { migration: "bpmn-migration-evaluation", runtime: "bpmn-runtime-evaluation" };
/** All that a reader sets; the guide's own block of settings has these names and no other. */
const settings = {
  PGHOST: "127.0.0.1", PGPORT: "5432", PGUSER: "bpmn_admin", DATABASE: "bpmn_platform", BACKUPS: "/backups",
  MIGRATION_PASSWORD: roles.migration, RUNTIME_PASSWORD: roles.runtime, BEFORE: "before_20261231_102619",
};
/** The same for a Temporal in PostgreSQL. */
const temporalSettings = { TEMPORAL_DATABASE: "temporal", VISIBILITY_DATABASE: "temporal_visibility", TEMPORAL_ROLE: "temporal", TEMPORAL_PASSWORD: "temporal-evaluation" };

type Server = Readonly<{ container: string; port: string }>;
type Ran = Readonly<{ code: number; output: string }>;

const directory = await mkdtemp(join(tmpdir(), "bpmn-lean-backup-guide-"));
const containers: string[] = [];
/** The commands that ended without an error, in any container. */
const succeeded = new Set<string>();
let temporal: Temporal | null = null;
let old: Server;
let fresh: Server;

before(async () => {
  // The first is set up as the shipped installation is, the second has an administrator and nothing else.
  [old, fresh] = await Promise.all([
    startPostgresql("old", ["-e", "POSTGRES_DB=bpmn_platform", "-v", `${fileURLToPath(new URL("deploy/evaluation/postgresql/001_roles.sql", root))}:/docker-entrypoint-initdb.d/001_roles.sql:ro`]),
    startPostgresql("fresh", ["-e", "POSTGRES_DB=postgres"]),
  ]);
  await migrate(url(old, "migration"));
  temporal = await startTemporal(join(directory, "temporal.db"));
  await temporal.serve();
});

after(async () => {
  try {
    await temporal?.stop();
  } finally {
    for (const container of containers) await docker(["rm", "--force", "--volumes", container]);
    await rm(directory, { recursive: true, force: true });
  }
});

test("the guide's commands take a used database to a server without the roles, and nothing of it is missing there", async () => {
  const named = [...(await backupGuideCommands("What to set first")).matchAll(/\b([A-Z_]+)=/gu)].map(([, name]) => name!);
  assert.deepEqual(named.toSorted(), Object.keys(settings).toSorted());

  const known = await withPlatform(url(old, "runtime"), temporal!, async (platform) => {
    assert.equal((await deploy(platform, source))[0], 1);
    const instance = await start(platform);
    await untilTasksOf(platform, [instance]);
    return instance;
  });
  assert.match(await guide(old, ["Taking a backup"]), /^The backup is complete\.$/mu);
  const [backup, ...others] = (await readdir(directory)).filter((name) => name.endsWith(".dump"));
  assert.ok(backup !== undefined && others.length === 0);
  await withPlatform(url(old, "runtime"), temporal!, async (platform) => {
    assert.equal((await deploy(platform, changed))[0], 2);
  });

  await untilNobodyIsConnected(old);
  assert.match(await guide(old, ["Keeping the database that is there"]), /^The database that was there is kept\.$/mu);

  // Without the roles it stops, as the guide's table says, and can be begun again as the guide says below it.
  const restored = { BACKUP: `/backups/${backup}` };
  const refused = await inside(fresh, await backupGuideCommands("Putting the backup back"), restored);
  assert.notEqual(refused.code, 0);
  assert.match(refused.output, /role "bpmn_(?:migration|runtime)" does not exist/u);
  assert.doesNotMatch(refused.output, /The backup is put back/u);
  assert.match(await guide(fresh, ["Beginning again"]), /^The unfinished database has another name\.$/mu);

  assert.equal((await guide(fresh, ["The two roles"])).match(/^CREATE ROLE$/gmu)?.length, 2);
  assert.match(await guide(fresh, ["Putting the backup back"], restored), /^ANALYZE\nThe backup is put back\.$/mu);
  const seen = await guide(fresh, ["Seeing that it is back"]);
  assert.match(seen, new RegExp(`${processId} +\\| +1$`, "mu"));
  const schema = /schema *\n-+\n +(\d+)/u.exec(seen)?.[1];
  assert.match(await guide(fresh, ["Seeing which versions waited for the engine"]), /^\(0 rows\)$/mu);
  assert.match(await migrate(url(fresh, "migration")), new RegExp(`^${String(schema)} PostgreSQL migrations are applied\\.$`, "mu"), "the number the guide says it ends with");

  await withPlatform(url(fresh, "runtime"), temporal!, async (platform) => {
    const lost = decodeLostDefinitionVersionsResponse((await platform.ask("GET", lostDefinitionVersionsPath())).body).versions;
    assert.deepEqual(lost.map(({ version }) => version), [2]);
    const checksum = createHash("sha256").update(changed).digest("hex");
    assert.ok(JSON.stringify(lost).includes(checksum), "the page names the checksum that the guide asks for");
    assert.match(await guide(old, ["Getting the file of a lost version"], { CHECKSUM: checksum }, "/backups"), /^The file is there\.$/mu);
    assert.match(await guide(old, ["The names of the files in the old database"]), new RegExp(`^ *restore\\.bpmn +\\| ${checksum}$`, "mu"));
    assert.deepEqual(await deploy(platform, await readFile(join(directory, checksum), "utf8")), [2, "platform.versionRestored"]);

    await untilTasksOf(platform, [known]);
    const [open] = decodeWorkTaskSnapshot((await platform.ask("GET", workTasksPath())).body).tasks;
    await completeTask(platform, open!.task.id, "complete", [{ key: "approved", value: { kind: "boolean", value: true } }]);
    await untilTasksOf(platform, []);
  });

  // What the guide has done before every repair, with the delivered file, on a version that lost its name.
  const onFresh = async (statements: string): Promise<string> => (await inside(fresh, `psql -X --dbname="$DATABASE" --set=ON_ERROR_STOP=1 <<'SQL'\n${statements}\nSQL`)).output;
  const look = async (): Promise<string> => (await inside(fresh, (await printedBlocks(text, "Before every repair")).find((block) => block.startsWith("psql "))!)).output;
  assert.match(await onFresh("SET session_replication_role = replica;\nUPDATE bpmn_platform.definition_versions SET process_id = set_byte(process_id, 0, 255) WHERE version = 2;"), /^UPDATE 1$/mu);
  assert.equal((await onFresh((await printedBlocks(text, "Before every repair", "sql"))[0]!)).match(/^REINDEX$/gmu)?.length, 5);
  const found = await look();
  const repair = /^repair +\| (UPDATE .*;) *$/mu.exec(found)?.[1];
  assert.match(found, /^database +\| bpmn_platform *$/mu);
  assert.match(found, /^answer +\| UPDATE 1 *$/mu);
  assert.ok(repair !== undefined && repair.includes(`'${processId}'`), repair);
  assert.match(await onFresh(repair), /^UPDATE 1$/mu);
  assert.match(await look(), /^record +\| *$/mu);

  assert.match(await query(old, "What the copy tells of the timers", '"${DATABASE}_$BEFORE"'), new RegExp(`^ *${processId} +\\| +2 `, "mu"));
  assert.match(await query(fresh, "A start that was cancelled since the backup", '"$DATABASE"'), /^ *process +\| version +\| schedule +\| due_at/mu);
  assert.match(await guide(old, ["Removing what was kept"]), new RegExp(`^ *bpmn_platform_${settings.BEFORE} +\\| \\d+ `, "mu"));
  assert.match(await guide(fresh, ["Removing what was kept"]), /^ *bpmn_platform_unfinished_\d{8}_\d{6} +\| \d+ /mu);
});

test("the guide's commands take both databases of a Temporal in PostgreSQL to another server, and keep what stood there", async () => {
  const [setting, backup, keep, role, putBack, back, again, ...others] = await printedBlocks(text, "Temporal in PostgreSQL");
  assert.equal(others.length, 0);
  assert.deepEqual([...setting!.matchAll(/\b([A-Z_]+)=/gu)].map(([, name]) => name!).toSorted(), Object.keys(temporalSettings).toSorted());
  const on = async (server: Server, block: string, more: Readonly<Record<string, string>> = {}): Promise<Ran> => await inside(server, block, { ...temporalSettings, ...more });
  const works = async (server: Server, block: string, sign: RegExp, more: Readonly<Record<string, string>> = {}): Promise<void> => {
    const { code, output } = await on(server, block, more);
    assert.equal(code, 0, output);
    assert.match(output, sign);
  };
  // What the guide asks of Temporal's own tables; the names are those of its schema, read on 2026-12-31.
  await works(old, role!, /^The role of Temporal is there\.$/mu);
  await works(old, `psql -X --dbname=postgres --set=ON_ERROR_STOP=1 <<'SQL'
CREATE DATABASE temporal OWNER temporal;
CREATE DATABASE temporal_visibility OWNER temporal;
\\connect temporal
SET ROLE temporal;
CREATE TABLE namespaces (name varchar(255) NOT NULL);
INSERT INTO namespaces VALUES ('bpmn-kept');
\\connect temporal_visibility
SET ROLE temporal;
CREATE TABLE executions_visibility (run_id char(64) NOT NULL, status integer NOT NULL);
INSERT INTO executions_visibility VALUES ('a', 1), ('b', 1), ('c', 2);
SQL`, /^INSERT 0 3$/mu);

  const before = new Set(await readdir(directory));
  await works(old, backup!, /^The backup of Temporal is complete\.$/mu);
  const files = (await readdir(directory)).filter((name) => !before.has(name)).toSorted();
  assert.equal(files.length, 2);
  const more = { TEMPORAL_BACKUP: `/backups/${files.find((name) => name.startsWith("temporal-"))!}`, VISIBILITY_BACKUP: `/backups/${files.find((name) => name.startsWith("temporal_visibility-"))!}` };

  // Without the role it stops; what is half there gets another name.
  const refused = await on(fresh, putBack!, more);
  assert.notEqual(refused.code, 0);
  assert.match(refused.output, /role "temporal" does not exist/u);
  assert.doesNotMatch(refused.output, /Temporal is put back/u);
  await works(fresh, again!, /^ALTER DATABASE$/mu);
  await works(fresh, role!, /^The role of Temporal is there\.$/mu);
  await works(fresh, putBack!, /^Temporal is put back\.$/mu, more);
  await works(fresh, back!, /^ *bpmn-kept$[^]*^ *2$/mu);
  await works(fresh, `PGUSER="$TEMPORAL_ROLE" PGPASSWORD="$TEMPORAL_PASSWORD" psql -X --dbname="$TEMPORAL_DATABASE" --command="INSERT INTO namespaces VALUES ('written')"`, /^INSERT 0 1$/mu);

  await works(old, keep!, /^What Temporal had is kept\.$/mu, more);
  await works(old, putBack!, /^Temporal is put back\.$/mu, more);
  const kept = await guide(old, ["Removing what was kept"]);
  for (const name of ["temporal", "temporal_visibility"]) assert.match(kept, new RegExp(`^ *${name}_${settings.BEFORE} `, "mu"));
});

test("the guide's commands copy the files of a stopped server, and PostgreSQL goes on on the copy", async () => {
  const [ask, setting, copy, unpack, ...others] = await printedBlocks(text, "Copying PostgreSQL's files");
  assert.equal(others.length, 0);
  const told = await inside(old, ask!);
  assert.equal(told.code, 0, told.output);
  const DATA_DIRECTORY = /data_directory *\n-+\n *(\S+)/u.exec(told.output)![1]!;
  assert.deepEqual([...setting!.matchAll(/\b([A-Z_]+)=/gu)].map(([, name]) => name!), ["DATA_DIRECTORY", "COPY"]);

  // A copy of a server that still runs may differ from it, so the text has it stopped first; here that is its container.
  assert.equal((await docker(["stop", old.container])).code, 0);
  const files = ["-e", `DATA_DIRECTORY=${DATA_DIRECTORY}`, "-e", "COPY=/backups/postgresql.tar"];
  const copied = await docker(["run", "--rm", "--volumes-from", old.container, ...files, "--entrypoint", "bash", image, "-c", copy!]);
  assert.equal(copied.code, 0, copied.output);
  assert.match(copied.output, /^The copy is whole\.$/mu);

  const NEW_DIRECTORY = /^export NEW_DIRECTORY=(\S+)$/mu.exec(unpack!)![1]!;
  const moved = await startPostgresql("copy", [...files, "-e", `PGDATA=${NEW_DIRECTORY}`, "--entrypoint", "bash"], ["-euc", `${unpack!}\nexec docker-entrypoint.sh postgres`]);
  assert.match((await inside(moved, ask!)).output, new RegExp(`^ *${NEW_DIRECTORY}$`, "mu"));
  assert.match(await guide(moved, ["Removing what was kept"]), new RegExp(`^ *bpmn_platform_${settings.BEFORE} `, "mu"));
});

test("every block under the headings of this file has run without an error", async () => {
  assert.deepEqual(await blocksMissingFrom(succeeded, text, headingsRunOnServers), []);
});

/** Runs the one query that the guide prints below `heading`, on the database that its text names. */
async function query(server: Server, heading: string, database: string): Promise<string> {
  const [sql, ...others] = await printedBlocks(text, heading, "sql");
  assert.equal(others.length, 0);
  const { code, output } = await inside(server, `psql -X --dbname=${database} --set=ON_ERROR_STOP=1 <<'SQL'\n${sql!}\nSQL`);
  assert.equal(code, 0, output);
  return output;
}

/** Runs the guide's commands below `headings` on the server's computer and returns what they print. */
async function guide(server: Server, headings: readonly string[], more: Readonly<Record<string, string>> = {}, folder = "/"): Promise<string> {
  const { code, output } = await inside(server, (await Promise.all(headings.map(backupGuideCommands))).join("\n"), more, folder);
  assert.equal(code, 0, `${headings.join(", ")}:\n${output}`);
  return output;
}

async function inside({ container }: Server, script: string, more: Readonly<Record<string, string>> = {}, folder = "/"): Promise<Ran> {
  const environment = Object.entries({ ...settings, PGPASSWORD: "postgres", ...more }).flatMap(([name, value]) => ["-e", `${name}=${value}`]);
  return await docker(["exec", "--workdir", folder, ...environment, container, "bash", "-euo", "pipefail", "-c", script]);
}

/** A closed connection can stay in the server's list for a moment. */
async function untilNobodyIsConnected(server: Server): Promise<void> {
  for (let left = 20; ; left -= 1) {
    const seen = await guide(server, ["Seeing that nobody is connected"]);
    if (/^\(0 rows\)$/mu.test(seen)) return;
    if (left === 0) throw new Error(seen);
    await delay(250);
  }
}

async function startPostgresql(name: string, options: readonly string[], command: readonly string[] = []): Promise<Server> {
  const container = `bpmn-backup-guide-${name}-${String(process.pid)}`;
  containers.push(container);
  const started = await docker([
    "run", "--detach", "--name", container, "-e", "POSTGRES_USER=bpmn_admin", "-e", "POSTGRES_PASSWORD=postgres",
    "-p", "127.0.0.1::5432", "-v", `${directory}:/backups`, "-v", `${fileURLToPath(new URL("deploy/repair", root))}:/deploy/repair:ro`, ...options, image, ...command,
  ]);
  assert.equal(started.code, 0, started.output);
  // While the image sets the database up, its server listens on no address yet.
  for (let left = 120; (await docker(["exec", container, "pg_isready", "--host=127.0.0.1", "--username=bpmn_admin"])).code !== 0; left -= 1) {
    if (left === 0) throw new Error((await docker(["logs", container])).output);
    await delay(250);
  }
  const { output } = await docker(["port", container, "5432/tcp"]);
  return { container, port: /:(\d+)\s*$/u.exec(output)![1]! };
}

async function docker(args: readonly string[]): Promise<Ran> {
  try {
    const { stdout, stderr } = await promisify(execFile)("docker", [...args], { timeout: 60_000 });
    succeeded.add(args.at(-1)!);
    return { code: 0, output: `${stdout}${stderr}` };
  } catch (error: unknown) {
    const { code, stdout = "", stderr = "" } = error as Readonly<{ code?: unknown; stdout?: string; stderr?: string }>;
    if (typeof code !== "number") throw error;
    return { code, output: `${stdout}${stderr}` };
  }
}

function url({ port }: Server, role: keyof typeof roles): string {
  return `postgresql://bpmn_${role}:${roles[role]}@127.0.0.1:${port}/bpmn_platform`;
}

async function deploy(platform: Platform, content: string): Promise<readonly unknown[]> {
  const { status, body } = await platform.ask("POST", "/api/v1/definitions?sourceId=restore.bpmn&semanticProfile=cibseven-2.2.0", { type: "application/bpmn+xml", content });
  assert.equal(status, 201, JSON.stringify(body));
  const result = decodeDefinitionDeployResult(body);
  if (result.status !== "deployed") throw new Error(JSON.stringify(result));
  return [result.definition.version, ...result.notices.map(({ code }) => code)];
}

async function start(platform: Platform): Promise<string> {
  const { status, body } = await platform.ask("PUT", definitionVersionStartPath(processId, 1, "before"), { type: "application/json", content: '{"initialVariables":[]}' });
  assert.equal(status, 201, JSON.stringify(body));
  const result = decodeProcessInstanceStartResult(body);
  if (result.status !== "started") throw new Error(JSON.stringify(result));
  return result.instance.processInstanceId;
}

/** Waits until the task list is whole and holds one task of each of `instances` and no other. */
async function untilTasksOf(platform: Platform, instances: readonly string[]): Promise<void> {
  await platform.until(workTasksPath(), `the tasks of ${String(instances.length)} instances alone`, (body) => {
    const { tasks, unread } = decodeWorkTaskSnapshot(body);
    return unread === undefined && JSON.stringify(tasks.map(({ hostingInstance }) => hostingInstance.processInstanceId).sort()) === JSON.stringify([...instances].sort());
  });
}
