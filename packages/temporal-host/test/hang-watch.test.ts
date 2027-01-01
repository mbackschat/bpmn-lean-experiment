/**
 * The end of an engine's Worker that hangs: only one whose main thread really stands is ended, with word of it and without
 * leaving a process behind. Each case is a process of its own with short limits, which ends by itself where nothing ends it.
 */
import assert from "node:assert/strict";
import { fork, type ChildProcess } from "node:child_process";
import { once } from "node:events";
import { mkdtemp, readFile, rm, writeFile } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { after, test } from "node:test";
import { setTimeout as delay } from "node:timers/promises";
import { fileURLToPath, pathToFileURL } from "node:url";

import { ends, lives } from "./fixtures/living-processes.ts";

const tickMs = 100;
const ticks = 10;
const entry = fileURLToPath(new URL("./fixtures/hang-watch/watched.ts", import.meta.url));
const begun: ChildProcess[] = [];
after(() => { for (const child of begun) child.kill("SIGKILL"); });

interface Watched { readonly child: ChildProcess; readonly helper: number | null; readonly told: () => string; readonly ended: Promise<readonly [number | null, string | null]> }

async function watched(does: "hangs" | "hangsWithHelper" | "unheard" | "busy" | "idle", { execArgv = [], env = {}, thread }: { execArgv?: string[]; env?: Record<string, string>; thread?: string } = {}): Promise<Watched> {
  const child = fork(entry, [does, String(tickMs), String(ticks), ...thread === undefined ? [] : [thread]], { execArgv, env, stdio: ["ignore", "ignore", "pipe", "ipc"] });
  begun.push(child);
  let text = "";
  if (does !== "unheard") child.stderr!.on("data", (chunk: Buffer) => { text += chunk.toString(); });
  // Its error output is never at its end where nobody reads it.
  const ended = once(child, does === "unheard" ? "exit" : "close") as Promise<[number | null, string | null]>;
  const [{ helper }] = await once(child, "message") as [{ helper: number | null }];
  return { child, helper, told: () => text, ended };
}

test("a process whose main thread stands is ended, and says since when and what to do", { timeout: 30_000 }, async () => {
  const { child, told, ended } = await watched("hangs");
  const before = Date.now();
  child.send(15_000);
  assert.deepEqual(await ended, [null, "SIGKILL"]);
  const [line, ...others] = told().trimEnd().split("\n");
  assert.deepEqual(others, []);
  const since = /^A watched Worker hangs and ends itself: its main thread has not run for 1 s, since (\S+)\. Somebody repeats what it had taken\. If nothing starts it again, as Compose does, start it yourself\.$/u.exec(line!)?.[1];
  assert.ok(since !== undefined && Math.abs(Date.parse(since) - before) < 1_000, line);
});

test("its processes end with it, also one that is at work", { timeout: 30_000 }, async () => {
  const { child, helper, ended } = await watched("hangsWithHelper");
  assert.ok(helper !== null && lives(helper));
  // A stopped one does not hear that its owner is gone, as one at work does not before its work has ended.
  process.kill(helper, "SIGSTOP");
  child.send(15_000);
  assert.deepEqual(await ended, [null, "SIGKILL"]);
  assert.ok(await ends(helper, 2_000), "the helper stayed behind");
});

test("one that hangs since nobody takes its output is ended without word", { timeout: 30_000 }, async () => {
  const { child, ended } = await watched("unheard");
  child.send(15_000);
  assert.deepEqual(await ended, [null, "SIGKILL"]);
});

test("one that is busy for longer than the limit, but turns its loop, lives on", { timeout: 30_000 }, async () => {
  const { child, told } = await watched("busy");
  child.send(15_000);
  assert.deepEqual((await once(child, "message"))[0], "done");
  assert.equal(told(), "");
});

test("one that was stopped as a whole for longer than the limit lives on, as after a computer's sleep", { timeout: 30_000 }, async () => {
  const { child, told } = await watched("idle");
  child.kill("SIGSTOP");
  await delay(3 * ticks * tickMs);
  child.kill("SIGCONT");
  await delay(2 * ticks * tickMs);
  child.send(15_000);
  assert.deepEqual((await once(child, "message"))[0], "done");
  assert.equal(told(), "");
});

test("one that a debugger may hold is not ended", { timeout: 60_000 }, async () => {
  for (const options of [{ execArgv: ["--inspect=127.0.0.1:0"] }, { env: { TEMPORAL_DEBUG: "1" } }]) {
    const { child, told } = await watched("hangs", options);
    child.send(15_000);
    await delay(3 * ticks * tickMs);
    assert.ok(lives(child.pid!), JSON.stringify(options));
    assert.doesNotMatch(told(), /hangs/u);
    child.kill("SIGKILL");
  }
});

test("one that cannot end itself says so, and is watched on once it runs again", { timeout: 40_000 }, async () => {
  // As the first process of a container, which gets no such signal from inside: the thread's own code without its last act.
  const folder = await mkdtemp(join(tmpdir(), "hang-watch-"));
  try {
    const code = await readFile(new URL("../dist/hang-watch-thread.js", import.meta.url), "utf8");
    const last = "end(process.pid);";
    assert.equal(code.split(last).length, 2);
    const thread = join(folder, "thread.mjs");
    await writeFile(thread, code.replace(last, ""));
    const { child, told } = await watched("hangs", { thread: pathToFileURL(thread).href });
    for (const stands of [1, 2]) {
      child.send(8_000);
      await once(child, "message");
      assert.equal(told().match(/hangs and ends itself/gu)?.length, stands);
      assert.equal(told().match(/A watched Worker still hangs: it is the first process of its container/gu)?.length, stands);
    }
  } finally {
    await rm(folder, { recursive: true, force: true });
  }
});

test("one whose watch cannot begin says so and lives on", { timeout: 30_000 }, async () => {
  const { child, told } = await watched("idle", { thread: "https://example.invalid/thread.js" });
  child.send(0);
  await once(child, "message");
  assert.match(told(), /^A watched Worker is no longer watched, so it does not end itself if it hangs: \S/u);
});
