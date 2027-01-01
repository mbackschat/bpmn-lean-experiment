import assert from "node:assert/strict";
import { spawn, spawnSync } from "node:child_process";
import { once } from "node:events";
import { mkdtemp, rm, writeFile } from "node:fs/promises";
import { tmpdir } from "node:os";
import path from "node:path";
import { test } from "node:test";
import { fileURLToPath } from "node:url";

const script = fileURLToPath(new URL("./run-every.ts", import.meta.url));

function runEvery(...commands: readonly string[]) {
  const { status, stderr, stdout } = spawnSync(process.execPath, [script, ...commands], { encoding: "utf8", timeout: 30_000, env: { ...process.env, RUN_EVERY_SILENCE_MS: "1500", RUN_EVERY_GRACE_MS: "1000" } });
  return { status, ran: stdout.trim().split("\n"), failures: stderr.split("\n").filter((line) => line.startsWith("RUN_EVERY_FAILED")) };
}

test("a failed command hides none after it and fails the whole", () => {
  assert.deepEqual(runEvery("echo first; exit 3", "echo second", "echo third; exit 4"), {
    status: 1, ran: ["first", "second", "third"],
    failures: ["RUN_EVERY_FAILED echo first; exit 3: exit 3", "RUN_EVERY_FAILED echo third; exit 4: exit 4"],
  });
});

test("a command ended by a signal counts as failed", () => {
  assert.equal(runEvery("kill -TERM $$", "echo after").status, 1);
});

test("it succeeds only when it ran something and all of it succeeded", () => {
  assert.deepEqual(runEvery("echo one", "echo two"), { status: 0, ran: ["one", "two"], failures: [] });
  assert.equal(runEvery().status, 1);
});

test("a command that falls silent is ended with all it started, and the next one runs", () => {
  assert.deepEqual(runEvery("echo begun; (sleep 20; echo late) | cat", "echo after"), {
    status: 1, ran: ["begun", "after"],
    failures: ["RUN_EVERY_FAILED echo begun; (sleep 20; echo late) | cat: ended after 1.5 s without a line"],
  });
});

test("a command may take longer than the silence as long as it writes", () => {
  assert.equal(runEvery("for i in 1 2 3; do sleep 0.7; echo $i; done").status, 0);
});

test("of a test file that waits for good the runner names the file", async (t) => {
  const directory = await mkdtemp(path.join(tmpdir(), "run-every-"));
  t.after(() => rm(directory, { recursive: true, force: true }));
  const file = path.join(directory, "waits-for-good.test.mjs");
  await writeFile(file, 'import { test } from "node:test";\ntest("waits", async () => { for (;;) await new Promise(setImmediate); });\n');
  // Of a test that is itself run by Node the child would take itself for a part, and say nothing.
  const { ran, status } = runEvery(`env -u NODE_TEST_CONTEXT node --test --test-concurrency=1 ${file}`);
  assert.equal(status, 1);
  assert.match(ran.join("\n"), /waits-for-good\.test\.mjs/u);
});

test("what ends it ends the command under way too, names it and begins no other", async () => {
  const child = spawn(process.execPath, [script, "echo $$; exec sleep 20", "echo after"], { stdio: ["ignore", "pipe", "pipe"] });
  let [told, ran] = ["", ""];
  child.stderr.on("data", (written: Buffer) => { told += written.toString(); });
  const begun = once(child.stdout, "data");
  child.stdout.on("data", (written: Buffer) => { ran += written.toString(); });
  await begun;
  child.kill("SIGINT");
  await once(child, "close");
  assert.equal(child.exitCode, 1);
  assert.match(told, /^RUN_EVERY_FAILED echo \$\$; exec sleep 20: ended by SIGINT$/mu);
  assert.throws(() => process.kill(Number(ran.trim()), 0), { code: "ESRCH" }, `only the command ran, and it is gone: ${ran}`);
});

test("what a command leaves behind holds nothing up and fails nothing", () => {
  const began = performance.now();
  assert.deepEqual(runEvery("(sleep 12) & echo done", "echo after"), { status: 0, ran: ["done", "after"], failures: [] });
  assert.ok(performance.now() - began < 10_000);
});

test("of commands that write nothing the one that hangs is named, also where such a list is itself in one", () => {
  const { failures } = runEvery(`${process.execPath} ${script} true "sleep 20"`);
  assert.ok(failures.some((line) => line.startsWith("RUN_EVERY_FAILED sleep 20: ended")), failures.join("\n"));
});

test("what takes no notice of the signal is killed", () => {
  const { ran, status } = runEvery(`${process.execPath} -e 'process.on("SIGTERM", () => {}); console.log(process.pid); setInterval(() => {}, 1000)' | cat`);
  assert.equal(status, 1);
  assert.throws(() => process.kill(Number(ran[0]), 0), { code: "ESRCH" });
});
