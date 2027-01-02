/**
 * Every block of commands that the backup guide and the quick start print has a test that runs it, or stands here with the reason why
 * not. That the blocks really ran is held elsewhere for the two long lists: the hosted guide test notes what succeeded, and the walk
 * for Compose is compared with the guide. For "If records of instances are lost" and the quick start only the heading is looked for here.
 */
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { mkdir, mkdtemp, readdir, readFile, rm, symlink, writeFile } from "node:fs/promises";
import os from "node:os";
import path from "node:path";
import { DatabaseSync } from "node:sqlite";
import test from "node:test";
import { fileURLToPath } from "node:url";

import { LocalStoreFile } from "../platform/contracts/src/diagnosed-failure.ts";
import { damagedRecordsQuery, everyPrintedBlock, guide, headingsOfDefinitionRepairs, headingsRunOnServers, headingsRunWithCompose, inLocalMode, printedBlocks } from "./backup-guide-commands.ts";

const read = (file: string): Promise<string> => readFile(new URL(`../${file}`, import.meta.url), "utf8");
const readme = new URL("../platform/apps/server/README.md", import.meta.url);

type Runner = Readonly<{ file: string; headings: readonly string[] }>;

/** What each test runs, by headings. */
const guideRunners: readonly Runner[] = [
  { file: "showcase/m4-incident-operations/test/restore/backup-guide.test.ts", headings: headingsRunOnServers },
  { file: "platform/apps/recovery-worker/test/postgresql/lists/postgresql-lists-during-starts.test.ts", headings: ["If records of instances are lost"] },
  { file: "platform/modules/definitions/test/support/single-record-repair-contract.ts", headings: headingsOfDefinitionRepairs },
  { file: "platform/modules/operate/test/support/instance-search-anew-contract.ts", headings: ["Beginning the search for instances anew"] },
  { file: "platform/modules/operate/test/support/incident-action-repository-contract.ts", headings: ["Who acted on an instance"] },
  { file: "platform/modules/operate/test/support/instance-release-repository-contract.ts", headings: ["Who acted on an instance"] },
  { file: "platform/modules/work/test/support/work-repository-contract.ts", headings: ["Who acted on an instance"] },
  { file: "platform/foundation/audit/test/support/audit-repository-contract.ts", headings: ["The second copy of who acted"] },
  { file: "platform/foundation/audit/test/postgresql/postgresql-unreadable-pages.test.ts", headings: ["When the database cannot read one of the two"] },
  { file: "packages/temporal-host/test/silent/silent-sender.temporal-test.ts", headings: ["If the engine waits for one instance without an end"] },
  { file: "scripts/evaluation-distribution-restart.ts", headings: headingsRunWithCompose },
  { file: "scripts/backup-guide-commands.platform-test.ts", headings: ["Local mode", "If a file of the local mode is damaged or missing"] },
];
const quickStartRunners: readonly Runner[] = [
  { file: "scripts/local-mode-quick-start.ts", headings: [
    "1. Install and build", "2. Write the settings into a file", "3. Start Temporal, in the first terminal",
    "4. Set the engine up once, then start its Worker, in the second terminal", "5. Start the server, in the third terminal", "Start again the next day",
    "Long instances after a restart",
  ] },
];
const notRun: Readonly<Record<string, string>> = {
  "What to set first": "its values are a reader's own; the guide's test compares its names with those that it sets",
  "With Compose": "its names are compared with those of the bundle's start script below",
  "Begin anew": "deletes a folder, by one command",
};

test("every printed block of the guide and the quick start is run by a test or excused", async () => {
  const quickStart = (await everyPrintedBlock(readme)).slice(0, await blocksBefore("Running the server"));
  for (const [blocks, runners] of [[await everyPrintedBlock(guide), guideRunners], [quickStart, quickStartRunners]] as const) {
    assert.ok(blocks.length > 0);
    const known = new Set(runners.flatMap(({ headings }) => headings));
    const unseen = blocks.filter(({ heading, language }) => !(known.has(heading) || notRun[heading] !== undefined) || !["sh", "sql"].includes(language));
    assert.deepEqual(unseen.map(({ heading, language }) => `${heading} (${language})`), [], "a block that no test runs");
    for (const { file, headings } of runners) {
      const text = await read(file);
      for (const heading of headings) {
        assert.ok(blocks.some((block) => block.heading === heading), `${heading} prints no block any more`);
        assert.ok(text.includes(heading), `${file} does not name "${heading}"`);
      }
    }
  }
});

test("every local file that the guide names is one that the server opens", async () => {
  const named = new Set((await readFile(guide, "utf8")).match(/[\w-]+\.sqlite\b/gu));
  const opened: ReadonlySet<string> = new Set(Object.values(LocalStoreFile));
  assert.ok(named.size > 0);
  assert.deepEqual([...named].filter((file) => !opened.has(file)), []);
});

test("who acted on an instance is asked in the same words of the one shared database and of the two local files", async () => {
  const [shared, ...local] = await printedBlocks(guide, "Who acted on an instance", "sql");
  assert.deepEqual([local.length, local.join("\n\n")], [2, inLocalMode(shared!)]);
});

test("the two files with the query for damaged records ask the same, and each kind of installation has its own", async () => {
  const [shared, local] = [await readFile(damagedRecordsQuery.shared, "utf8"), await readFile(damagedRecordsQuery.local, "utf8")];
  assert.equal(local, inLocalMode(shared));
  assert.notEqual(local, shared);
  const root = fileURLToPath(new URL("../", import.meta.url));
  const named = (await printedBlocks(guide, "Before every repair")).map((block) => /deploy\/repair\/\S+$/u.exec(block)?.[0]);
  const [forShared, forLocal] = [damagedRecordsQuery.shared, damagedRecordsQuery.local].map((file) => path.relative(root, fileURLToPath(file)));
  assert.deepEqual(named, [forShared, forShared, forLocal]);
  // The published bundle has no checkout beside it, and runs with Compose alone.
  assert.ok((await read(".github/workflows/evaluation-distribution.yml")).includes(`cp ${forShared!} "$bundle_root/deploy/repair/"\n`));
});

test("in the published bundle the guide's commands mean the installation that its start script starts", async () => {
  const [names, ...others] = await printedBlocks(guide, "With Compose");
  assert.equal(others.length, 0);
  const script = await read("deploy/evaluation/demo");
  const folder = "deploy/evaluation";
  const [, project] = /project_name=\$\{\w+:-([\w-]+)\}/u.exec(script)!;
  const [, environment] = /environment_file=\$\{\w+:-"\$script_directory\/([\w.-]+)"\}/u.exec(script)!;
  const files = [...script.matchAll(/ -f "\$(\w+)\/([\w.-]+)"/gu)].map(([, from, name]) => from === "bundle_root" ? name! : `${folder}/${name!}`);
  assert.equal(names, `export COMPOSE_PROJECT_NAME=${project!}
export COMPOSE_ENV_FILES=${folder}/${environment!}
export COMPOSE_FILE=${files.reduce((all, one) => `${all}:${one}`)}`);
});

test("the local command goes on after a refused statement, stops at what is none, and makes no file", async () => {
  const folder = await mkdtemp(path.join(os.tmpdir(), "bpmn-lean-local-database-"));
  try {
    const file = path.join(folder, "some.sqlite");
    const run = (name: string, input: string) => {
      const { status, stdout, stderr } = spawnSync("node", [fileURLToPath(new URL("local-database.ts", import.meta.url)), name], { encoding: "utf8", input });
      return [status, stdout, stderr];
    };
    const mistyped = path.join(folder, "other.sqlite");
    assert.deepEqual(run(mistyped, "SELECT 1;"), [1, "", `error: there is no file ${mistyped}\n`]);
    assert.deepEqual(await readdir(folder), []);
    new DatabaseSync(file).close();
    assert.deepEqual(run(file, "CREATE TABLE a (b TEXT UNIQUE);\nINSERT INTO a VALUES ('x;'), (NULL);\nINSERT INTO a VALUES ('x;');\n-- both\nSELECT b, X'ff' AS bytes FROM a ORDER BY b DESC;\n"), [
      1, "CREATE\nINSERT 2\nerror: UNIQUE constraint failed: a.b\nINSERT INTO a VALUES ('x;');\n-[ RECORD 1 ]-\nb     | x;\nbytes | ff\n-[ RECORD 2 ]-\nb     | \nbytes | ff\n", "",
    ]);
    assert.deepEqual(run(file, "DELETE FROM a WHERE b = 'x;'; DELET FROM a; DELETE FROM a;"), [1, "DELETE 1\n", 'error: near "DELET": syntax error\n']);
    assert.deepEqual(run(file, "BEGIN;\nDELETE FROM a;\n"), [1, "BEGIN\nDELETE 1\n", "error: a transaction was begun and not ended, so nothing of it is kept\n"]);
    assert.deepEqual(run(file, "BEGIN; COMMIT; -- the end\n/* of all */ "), [0, "BEGIN\nCOMMIT\n", ""]);
    assert.match(String(run(file, "SELECT count(*) AS n FROM a;")[1]), /^n \| 1$/mu);
  } finally {
    await rm(folder, { recursive: true, force: true });
  }
});

test("no block of the guide deletes a database", async () => {
  const deleting = (await everyPrintedBlock(guide)).filter(({ text }) => /\bdropdb\b|\bDROP\b|--volumes|\bprune\b|(?<![-\w])rm +/iu.test(text));
  assert.deepEqual(deleting.map(({ heading }) => heading), []);
});

test("the guide's check of the local files finds each that is damaged, empty or missing, and an index that disagrees is made anew", async () => {
  const folder = await mkdtemp(path.join(os.tmpdir(), "bpmn-lean-local-check-"));
  try {
    const data = path.join(folder, ".data", "platform");
    await mkdir(data, { recursive: true });
    await symlink(fileURLToPath(new URL(".", import.meta.url)), path.join(folder, "scripts"));
    const [check, ...others] = await printedBlocks(guide, "If a file of the local mode is damaged or missing");
    assert.equal(others.length, 0);
    const run = (command: string, input = "") => {
      const { stdout, stderr } = spawnSync("bash", ["-c", command], { cwd: folder, encoding: "utf8", input });
      assert.equal(stderr, "");
      return stdout;
    };
    const named = (found: string) => [...found.matchAll(/^\.data\/platform\/(\S+):$/gmu)].map(([, name]) => name);
    const names = Object.values(LocalStoreFile);
    assert.deepEqual(named(run(check!)), names);
    const change = (name: string, sql: string) => {
      const database = new DatabaseSync(path.join(data, name));
      database.enableDefensive(false);
      database.exec(sql);
      database.close();
    };
    for (const name of names) change(name, "CREATE TABLE one (a TEXT); CREATE TABLE two (a TEXT); CREATE INDEX of_one ON one (a); CREATE INDEX of_two ON two (a); INSERT INTO one VALUES ('x'), ('y')");
    assert.equal(run(check!), "All five files are sound.\n");

    const [indexed, broken, empty] = names;
    // Each index gets the pages of the other.
    change(indexed!, "PRAGMA writable_schema = ON; UPDATE sqlite_schema SET rootpage = (SELECT sum(rootpage) FROM sqlite_schema WHERE type = 'index') - rootpage WHERE type = 'index'");
    await writeFile(path.join(data, broken!), "no database at all ".repeat(99));
    await writeFile(path.join(data, empty!), "");
    const found = run(check!);
    assert.deepEqual(named(found), [indexed, broken, empty]);
    assert.doesNotMatch(found, /sound/u);
    for (const words of [/^integrity_check \| row 1 missing from index of_one$/mu, /file is not a database/u, /^it is missing or empty$/mu]) assert.match(found, words);

    assert.match(run(`node scripts/local-database.ts .data/platform/${indexed!}`, "REINDEX;\n"), /^REINDEX/mu);
    assert.deepEqual(named(run(check!)), [broken, empty]);
  } finally {
    await rm(folder, { recursive: true, force: true });
  }
});

test("the copy of the local mode comes back whole, beside what was there", async () => {
  const folder = await mkdtemp(path.join(os.tmpdir(), "bpmn-lean-local-copy-"));
  try {
    const checkout = path.join(folder, "checkout");
    await mkdir(path.join(checkout, ".data", "platform"), { recursive: true });
    const data = path.join(checkout, ".data", "platform", "definitions.sqlite");
    await Promise.all([writeFile(data, "copied"), writeFile(path.join(checkout, ".data", "temporal.db"), "engine")]);
    const [copy, keep, putBack] = await printedBlocks(guide, "Local mode");
    const run = (block: string, COPY = ""): ReturnType<typeof spawnSync> => spawnSync("bash", ["-c", block], { cwd: checkout, encoding: "utf8", env: { PATH: process.env["PATH"], COPY } });

    assert.equal(run(copy!).status, 0);
    const [taken] = (await readdir(folder)).filter((name) => name.startsWith("bpmn-local-"));
    await writeFile(data, "later");
    const absent = run(keep!, "../bpmn-local-of-another-day");
    assert.doesNotMatch(String(absent.stdout), /is kept/u);
    assert.equal(await readFile(data, "utf8"), "later", "without a copy nothing is moved");

    assert.match(String(run(keep!, `../${taken!}`).stdout), /^What was there is kept\.$/mu);
    assert.match(String(run(putBack!, `../${taken!}`).stdout), /^The copy is put back\.$/mu);
    assert.equal(await readFile(data, "utf8"), "copied");
    const [kept] = (await readdir(folder)).filter((name) => name.startsWith("bpmn-local-before_"));
    assert.equal(await readFile(path.join(folder, kept!, ".data", "platform", "definitions.sqlite"), "utf8"), "later");
  } finally {
    await rm(folder, { recursive: true, force: true });
  }
});

/** The number of blocks that the README of the server prints before the section `heading`. */
async function blocksBefore(heading: string): Promise<number> {
  const text = await readFile(readme, "utf8");
  const end = text.indexOf(`\n## ${heading}\n`);
  assert.notEqual(end, -1);
  return text.slice(0, end).split("\n").filter((line) => /^\s*```\S/u.test(line)).length;
}
