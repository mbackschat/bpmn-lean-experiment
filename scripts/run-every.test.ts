import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { test } from "node:test";
import { fileURLToPath } from "node:url";

const script = fileURLToPath(new URL("./run-every.ts", import.meta.url));

function runEvery(...commands: readonly string[]) {
  const { status, stderr, stdout } = spawnSync(process.execPath, [script, ...commands], { encoding: "utf8" });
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
