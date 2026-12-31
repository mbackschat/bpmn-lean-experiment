/**
 * The commands of the backup and restore guide, run as they stand there: a backup of a used database is put back on a server that has
 * nothing of the platform, and the platform goes on over it. Both servers run in containers of the image whose programs the commands need.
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

import { backupGuideCommands } from "../../../../scripts/backup-guide-commands.ts";
import { completeTask, migrate, startTemporal, withPlatform } from "./restore-support.ts";
import type { Platform, Temporal } from "./restore-support.ts";

const image = "postgres:18.4";
const root = new URL("../../../../", import.meta.url);
const source = await readFile(new URL("scenarios/user-task-assignment-form-metadata/process.bpmn", root), "utf8");
const changed = `${source}\n<!-- another version -->\n`;
const processId = "Process_UserTaskMetadata";
/** What the shipped roles have, so that a reader who takes them from there is right. */
const roles = { migration: "bpmn-migration-evaluation", runtime: "bpmn-runtime-evaluation" };
/** All that a reader sets; the guide's own block of settings has these names and no other. */
const settings = {
  PGHOST: "127.0.0.1", PGPORT: "5432", PGUSER: "bpmn_admin", DATABASE: "bpmn_platform", BACKUPS: "/backups",
  MIGRATION_PASSWORD: roles.migration, RUNTIME_PASSWORD: roles.runtime,
};

type Server = Readonly<{ container: string; port: string }>;
type Ran = Readonly<{ code: number; output: string }>;

const directory = await mkdtemp(join(tmpdir(), "bpmn-lean-backup-guide-"));
const containers: string[] = [];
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
  await guide(old, ["Taking a backup"]);
  const [backup, ...others] = (await readdir(directory)).filter((name) => name.endsWith(".dump"));
  assert.ok(backup !== undefined && others.length === 0);
  await withPlatform(url(old, "runtime"), temporal!, async (platform) => {
    assert.equal((await deploy(platform, changed))[0], 2);
  });

  await untilNobodyIsConnected(old);
  assert.match(await guide(old, ["Keeping the database that is there"]), /^ALTER DATABASE$/mu);

  // Without the roles it stops, as the guide's table says, and can be begun again as the guide says below it.
  const restored = { BACKUP: `/backups/${backup}` };
  const refused = await inside(fresh, await backupGuideCommands("Putting the backup back"), restored);
  assert.notEqual(refused.code, 0);
  assert.match(refused.output, /role "bpmn_(?:migration|runtime)" does not exist/u);
  const again = 'dropdb "$DATABASE"';
  assert.ok((await readFile(new URL("docs/BACKUP-AND-RESTORE-GUIDE.md", root), "utf8")).includes(`\`${again}\``));
  assert.equal((await inside(fresh, again)).code, 0);

  assert.equal((await guide(fresh, ["The two roles"])).match(/^CREATE ROLE$/gmu)?.length, 2);
  assert.match(await guide(fresh, ["Putting the backup back"], restored), /^ANALYZE$/mu);
  const seen = await guide(fresh, ["Seeing that it is back"]);
  assert.match(seen, new RegExp(`${processId} +\\| +1$`, "mu"));
  const schema = /schema *\n-+\n +(\d+)/u.exec(seen)?.[1];
  assert.match(await migrate(url(fresh, "migration")), new RegExp(`^${String(schema)} PostgreSQL migrations are applied\\.$`, "mu"), "the number the guide says it ends with");

  await withPlatform(url(fresh, "runtime"), temporal!, async (platform) => {
    const lost = decodeLostDefinitionVersionsResponse((await platform.ask("GET", lostDefinitionVersionsPath())).body).versions;
    assert.deepEqual(lost.map(({ version }) => version), [2]);
    const checksum = createHash("sha256").update(changed).digest("hex");
    assert.ok(JSON.stringify(lost).includes(checksum), "the page names the checksum that the guide asks for");
    assert.match(await guide(old, ["Getting the file of a lost version"], { CHECKSUM: checksum }, "/backups"), new RegExp(`^${checksum} `, "mu"));
    assert.deepEqual(await deploy(platform, await readFile(join(directory, checksum), "utf8")), [2, "platform.versionRestored"]);

    await untilTasksOf(platform, [known]);
    const [open] = decodeWorkTaskSnapshot((await platform.ask("GET", workTasksPath())).body).tasks;
    await completeTask(platform, open!.task.id, "complete", [{ key: "approved", value: { kind: "boolean", value: true } }]);
    await untilTasksOf(platform, []);
  });
});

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

async function startPostgresql(name: string, options: readonly string[]): Promise<Server> {
  const container = `bpmn-backup-guide-${name}-${String(process.pid)}`;
  containers.push(container);
  const started = await docker([
    "run", "--detach", "--name", container, "-e", "POSTGRES_USER=bpmn_admin", "-e", "POSTGRES_PASSWORD=postgres",
    "-p", "127.0.0.1::5432", "-v", `${directory}:/backups`, ...options, image,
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
