import assert from "node:assert/strict";
import { spawn } from "node:child_process";
import { access, mkdtemp, readFile, rm, writeFile } from "node:fs/promises";
import { tmpdir } from "node:os";
import path from "node:path";
import { pathToFileURL } from "node:url";
import { setTimeout as delay } from "node:timers/promises";
import test from "node:test";

import { CommandTimeoutError, runCommand } from "./run-command.ts";

async function waitForPathBefore(
  targetPath: string,
  boundary: Promise<unknown>,
  boundaryMessage: () => string,
): Promise<void> {
  const boundaryFailure = boundary.then(() => {
    throw new Error(boundaryMessage());
  });
  // Observed at once: when the path exists at the first check the loop never races the boundary, whose later settling
  // then rejected unobserved and failed the caller long after this returned (Verify 46562822578, 2026-12-01).
  boundaryFailure.catch(() => undefined);
  for (;;) {
    try {
      await access(targetPath);
      return;
    } catch (error) {
      if (
        !(error instanceof Error && "code" in error && error.code === "ENOENT")
      ) {
        throw error;
      }
    }
    await Promise.race([delay(25), boundaryFailure]);
  }
}

test("waiting for a path that exists at once leaves no failure for its boundary to raise unobserved", async () => {
  const directory = await mkdtemp(path.join(tmpdir(), "bpmn-run-command-wait-test-"));
  try {
    const readyPath = path.join(directory, "ready");
    await writeFile(readyPath, "1");
    const boundary = delay(25);
    await waitForPathBefore(readyPath, boundary, () => "boundary reached");
    // An unobserved rejection raised once the boundary settles fails this test, as it failed the witness below.
    await boundary;
    await delay(25);
  } finally {
    await rm(directory, { recursive: true, force: true });
  }
});

function isAlive(pid: number): boolean {
  try {
    process.kill(pid, 0);
    return true;
  } catch (error) {
    if (error instanceof Error && "code" in error && error.code === "ESRCH") return false;
    throw error;
  }
}

/**
 * Waits until the descendant is gone. An escaped descendant never exits, so the test's own timeout reports the escape;
 * a wall-clock marker instead failed whenever load delayed the group signal past the marker's deadline.
 */
async function waitForExit(pid: number): Promise<void> {
  while (isAlive(pid)) await delay(25);
}

function killIfAlive(pid: number | undefined): void {
  if (pid !== undefined && isAlive(pid)) process.kill(pid, "SIGKILL");
}

/**
 * A shell parent that starts a descendant (`sleep`, which keeps the default SIGTERM action), reports its process id in
 * `readyPath` through a rename, so the test never reads a partial id, then lives for `lifetimeSeconds` unless signalled;
 * with `ignoresSigterm` the parent and its foreground wait ignore SIGTERM, so only the group's SIGKILL ends them. A shell
 * and `sleep` start in milliseconds: two Node processes took over the command's 2.5 s deadline at load 86 (2026-11-30).
 */
function parentScript(lifetimeSeconds: number, ignoresSigterm: boolean): string {
  return [
    `sleep ${lifetimeSeconds} &`,
    'echo "$!" > "$1.partial" && mv "$1.partial" "$1"',
    ignoresSigterm ? "trap '' TERM" : "",
    `sleep ${lifetimeSeconds}`,
  ].filter((line) => line !== "").join("\n");
}

test(
  "terminates a timed-out process group before descendants can escape",
  { timeout: 6_000 },
  async () => {
    const directory = await mkdtemp(
      path.join(tmpdir(), "bpmn-run-command-test-"),
    );
    const readyPath = path.join(directory, "ready");
    let descendant: number | undefined;
    // The command's own output, which names a failed fork when the shell could not start its descendant.
    let timedOut = "";

    try {
      const rejected = assert.rejects(
        runCommand("/bin/sh", ["-c", parentScript(30, true), "parent", readyPath], {
          cwd: directory,
          env: process.env,
          timeoutMs: 2_500,
          terminationGraceMs: 50,
        }),
        (error: unknown) => {
          assert.ok(error instanceof CommandTimeoutError);
          timedOut = error.message;
          assert.equal(error.timeoutMs, 2_500);
          assert.match(error.message, /exceeded 2500ms/u);
          return true;
        },
      );
      await waitForPathBefore(
        readyPath,
        rejected,
        () => `command timed out before establishing its descendant process: ${timedOut}`,
      );
      descendant = Number(await readFile(readyPath, "utf8"));
      await rejected;
      await waitForExit(descendant);
    } finally {
      killIfAlive(descendant);
      await rm(directory, { recursive: true, force: true });
    }
  },
);

// Only the interrupt phase is timed: the controller's cold start and TypeScript import took 0.3–1.0 s at 48 parallel
// copies on 8 cores and over 3 s in a guard run beside Lean builds (2026-12-05), so a test-wide 3 s bound failed on load
// rather than on an escape. The outer bound only catches a controller that never starts; the parent and the runner's
// deadline (30 s) outlive both bounds, so only the interrupt can end the group in time.
test(
  "terminates the owned process group when the command runner is interrupted",
  { timeout: 20_000 },
  async (t) => {
    const directory = await mkdtemp(
      path.join(tmpdir(), "bpmn-run-command-interrupt-test-"),
    );
    const readyPath = path.join(directory, "ready");
    const runnerUrl = pathToFileURL(
      path.join(process.cwd(), "scripts/run-command.ts"),
    ).href;
    const controllerSource = [
      `import { runCommand } from ${JSON.stringify(runnerUrl)};`,
      `await runCommand("/bin/sh", ["-c", ${JSON.stringify(parentScript(30, false))}, "parent", ${JSON.stringify(readyPath)}], {`,
      `  cwd: ${JSON.stringify(directory)},`,
      "  env: process.env,",
      "  timeoutMs: 30_000,",
      "  terminationGraceMs: 50,",
      "});",
    ].join("\n");
    const controller = spawn(
      process.execPath,
      ["--input-type=module", "-e", controllerSource],
      { cwd: directory, stdio: "ignore" },
    );
    const controllerClosed = new Promise<void>((resolve, reject) => {
      controller.once("error", reject);
      controller.once("close", resolve);
    });
    let descendant: number | undefined;

    try {
      await waitForPathBefore(
        readyPath,
        controllerClosed,
        () => "controller exited before establishing its process group",
      );
      const established = Number(await readFile(readyPath, "utf8"));
      descendant = established;
      await t.test("the interrupt ends the group", { timeout: 3_000 }, async () => {
        controller.kill("SIGTERM");
        await controllerClosed;
        await waitForExit(established);
      });
    } finally {
      controller.kill("SIGKILL");
      killIfAlive(descendant);
      await rm(directory, { recursive: true, force: true });
    }
  },
);
