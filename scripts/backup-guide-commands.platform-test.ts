/**
 * Every block of commands that the backup guide and the quick start print has a test that runs it, or stands here with the reason why
 * not. That the blocks really ran is held elsewhere for the two long lists: the hosted guide test notes what succeeded, and the walk
 * for Compose is compared with the guide. For "If records of instances are lost" and the quick start only the heading is looked for here.
 */
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { mkdir, mkdtemp, readdir, readFile, rm, writeFile } from "node:fs/promises";
import os from "node:os";
import path from "node:path";
import test from "node:test";

import { everyPrintedBlock, guide, headingsOfDefinitionRepairs, headingsRunOnServers, headingsRunWithCompose, printedBlocks } from "./backup-guide-commands.ts";

const read = (file: string): Promise<string> => readFile(new URL(`../${file}`, import.meta.url), "utf8");
const readme = new URL("../platform/apps/server/README.md", import.meta.url);

type Runner = Readonly<{ file: string; headings: readonly string[] }>;

/** What each test runs, by headings. */
const guideRunners: readonly Runner[] = [
  { file: "showcase/m4-incident-operations/test/restore/backup-guide.test.ts", headings: headingsRunOnServers },
  { file: "platform/apps/recovery-worker/test/postgresql/postgresql-lists-during-starts.test.ts", headings: ["If records of instances are lost"] },
  { file: "platform/modules/definitions/test/support/single-record-repair-contract.ts", headings: headingsOfDefinitionRepairs },
  { file: "platform/modules/operate/test/support/instance-search-anew-contract.ts", headings: ["Beginning the search for instances anew"] },
  { file: "scripts/evaluation-distribution-restart.ts", headings: headingsRunWithCompose },
  { file: "scripts/backup-guide-commands.platform-test.ts", headings: ["Local mode"] },
];
const quickStartRunners: readonly Runner[] = [
  { file: "scripts/local-mode-quick-start.ts", headings: [
    "1. Install and build", "2. Write the settings into a file", "3. Start Temporal, in the first terminal",
    "4. Set the engine up once, then start its Worker, in the second terminal", "5. Start the server, in the third terminal", "Start again the next day",
  ] },
];
const notRun: Readonly<Record<string, string>> = {
  "What to set first": "its values are a reader's own; the guide's test compares its names with those that it sets",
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
  const server = await read("platform/apps/server/src/composition.ts");
  assert.ok(named.size > 0);
  assert.deepEqual([...named].filter((file) => !server.includes(`"${file}"`)), []);
});

test("no block of the guide deletes a database", async () => {
  const deleting = (await everyPrintedBlock(guide)).filter(({ text }) => /\bdropdb\b|\bDROP\b|--volumes|\bprune\b|(?<![-\w])rm +/iu.test(text));
  assert.deepEqual(deleting.map(({ heading }) => heading), []);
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
