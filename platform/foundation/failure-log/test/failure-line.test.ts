import assert from "node:assert/strict";
import { cp, mkdir, mkdtemp, realpath, rm, writeFile } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";
import { fileURLToPath, pathToFileURL } from "node:url";

/** `pnpm deploy` puts this package below the application's node_modules, and the application's own files outside of it. */
test("a deployed application's line names its own files and those of its dependencies, and nothing outside", async () => {
  const root = await realpath(await mkdtemp(join(tmpdir(), "failure-log-")));
  try {
    const modules = join(root, "app/node_modules/.pnpm/failure-log/node_modules/@bpmn-lean");
    const installed = join(modules, "platform-failure-log");
    await cp(fileURLToPath(new URL("../dist", import.meta.url)), join(installed, "dist"), { recursive: true });
    await writeFile(join(installed, "package.json"), '{"type":"module"}');
    await mkdir(join(modules, "platform-contracts"), { recursive: true });
    await writeFile(join(modules, "platform-contracts/package.json"), '{"type":"module","exports":"./index.js"}');
    await writeFile(join(modules, "platform-contracts/index.js"), "export class DiagnosedFailure extends Error {}\nexport const DamagedEntryKind = {};\nexport const FailureDiagnosis = {};\nexport const LocalStoreFile = {};\n");
    const thrower = "export const fail = () => new Error('stored value');\n";
    await mkdir(join(root, "app/dist"));
    await writeFile(join(root, "app/package.json"), '{"type":"module"}');
    await writeFile(join(root, "app/dist/main.js"), thrower);
    await writeFile(join(root, "outside.mjs"), thrower);
    const load = async (path: string) => await import(pathToFileURL(join(root, path)).href) as Readonly<{ fail(): Error }>;
    const { writeFailureLine } = await import(pathToFileURL(join(installed, "dist/index.js")).href) as typeof import("@bpmn-lean/platform-failure-log");

    const lines: string[] = [];
    for (const path of ["app/dist/main.js", "outside.mjs"]) {
      writeFailureLine({ event: "test" }, (await load(path)).fail(), (line) => { lines.push(line); });
    }
    const stacks = lines.map((line) => (JSON.parse(line) as { error: { stack: readonly string[] } }).error.stack);
    assert.deepEqual(stacks[0]?.map((site) => site.replace(/:\d+:\d+$/u, "")), [pathToFileURL(join(root, "app/dist/main.js")).href]);
    assert.deepEqual(stacks[1], []);
  } finally {
    await rm(root, { recursive: true, force: true });
  }
});

test("a line of facts is one JSON line, and a sink that fails changes nothing", async () => {
  const { writeFactLine } = await import("@bpmn-lean/platform-failure-log");
  const lines: string[] = [];
  writeFactLine({ event: "completionRefused", code: null, elementId: "a\nb", activation: 1 }, (line) => { lines.push(line); });
  assert.deepEqual(lines, ['{"event":"completionRefused","code":null,"elementId":"a\\nb","activation":1}\n']);
  assert.doesNotThrow(() => { writeFactLine({ event: "x" }, () => { throw new Error("closed"); }); });
});

test("a program tells the release that its image was built from, and nothing it cannot know", async () => {
  const { writeStartLine } = await import("@bpmn-lean/platform-failure-log");
  const lines: string[] = [];
  const revision = "0123456789abcdef0123456789abcdef01234567";
  for (const told of [revision, undefined, "unbound", "", `${revision}\n`]) writeStartLine("server", { BPMN_RELEASE_REVISION: told }, (line) => { lines.push(line); });
  assert.deepEqual(lines.map((line) => JSON.parse(line) as unknown), [revision, null, null, null, null].map((known) => ({ event: "starting", program: "server", revision: known })));
});

test("a line says that a local file is damaged and which one, and quotes neither SQLite's message nor any other name", async () => {
  const { writeFailureLine } = await import("@bpmn-lean/platform-failure-log");
  const { FailureDiagnosis, LocalStoreFile } = await import("@bpmn-lean/platform-contracts");
  const told = (given: object) => {
    const lines: string[] = [];
    writeFailureLine({ event: "test" }, Object.assign(new Error("malformed database schema (stored value)"), { code: "ERR_SQLITE_ERROR" }, given), (line) => { lines.push(line); });
    const { message, file } = (JSON.parse(lines.join()) as { error: { message?: string; file?: string } }).error;
    return [message, file];
  };
  const { LocalFileDamaged } = FailureDiagnosis;
  // 779 is SQLITE_CORRUPT_INDEX, an extended code of 11.
  for (const errcode of [11, 26, 779]) assert.deepEqual(told({ errcode, file: LocalStoreFile.Work }), [LocalFileDamaged, "work.sqlite"]);
  for (const file of [undefined, "/somewhere/work.sqlite", "stored value", {}]) assert.deepEqual(told({ errcode: 11, file }), [LocalFileDamaged, undefined]);
  for (const given of [{ errcode: 5 }, { errcode: "11" }, { errcode: 11, code: "XX001" }]) assert.deepEqual(told({ ...given, file: LocalStoreFile.Work }), [undefined, undefined]);
});

test("a line says how a process ended, by its number and its signal alone, and nothing else an error calls so", async () => {
  const { writeFailureLine } = await import("@bpmn-lean/platform-failure-log");
  const facts = (given: object) => {
    const lines: string[] = [];
    writeFailureLine({ event: "test" }, Object.assign(new Error("stored value"), given), (line) => { lines.push(line); });
    const { exitCode, signal } = (JSON.parse(lines.join()) as { error: { exitCode?: unknown; signal?: unknown } }).error;
    return { exitCode, signal };
  };
  assert.deepEqual(facts({ exitCode: 3 }), { exitCode: 3, signal: undefined });
  assert.deepEqual(facts({ signal: "SIGKILL" }), { exitCode: undefined, signal: "SIGKILL" });
  for (const given of [{ exitCode: 1.5 }, { exitCode: 4_711 }, { exitCode: "stored value" }, { signal: "stored value" }, { signal: new AbortController().signal }]) {
    assert.deepEqual(facts(given), { exitCode: undefined, signal: undefined });
  }
});
