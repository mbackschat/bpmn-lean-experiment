import assert from "node:assert/strict";
import { spawn } from "node:child_process";
import { access, mkdtemp, readdir, readFile, rm } from "node:fs/promises";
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

function isGone(error: unknown): boolean {
  return error instanceof Error && "code" in error && (error.code === "ENOENT" || error.code === "ESRCH");
}

/**
 * On Linux, what the kernel reports for each process whose command line names `marker` (the shell parent and its `mv`;
 * the `sleep` descendant's does not), with the host's load and pressure. A hosted run (Verify 46498931082, 2026-11-30)
 * timed out with no ready file and empty output, so the shell had not failed a fork; its scheduling state separates CPU
 * starvation (`R`) from an I/O or memory stall (`D` and its `wchan`).
 */
async function processSnapshot(marker: string): Promise<string> {
  if (process.platform !== "linux") return "no /proc snapshot off Linux";
  const lines: string[] = [];
  for (const entry of await readdir("/proc")) {
    if (!/^\d+$/u.test(entry)) continue;
    try {
      const commandLine = await readFile(`/proc/${entry}/cmdline`, "utf8");
      if (!commandLine.includes(marker)) continue;
      const stat = await readFile(`/proc/${entry}/stat`, "utf8");
      const waiting = await readFile(`/proc/${entry}/wchan`, "utf8").catch(() => "?");
      lines.push(`pid ${entry}: ${commandLine.replaceAll("\0", " ").trim()} | stat ${stat.trim()} | wchan ${waiting}`);
    } catch (error) {
      if (!isGone(error)) throw error;
    }
  }
  for (const file of ["/proc/loadavg", "/proc/pressure/cpu", "/proc/pressure/io", "/proc/pressure/memory"]) {
    lines.push(`${file}: ${(await readFile(file, "utf8").catch(() => "unavailable")).trim()}`);
  }
  return lines.join("\n");
}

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
    // The kernel's view of the shell, taken while the deadline still lets it finish if it is merely slow.
    let ready = false;
    let slow = "snapshot pending";
    const snapshot = delay(1_500).then(async () => {
      slow = ready ? "" : await processSnapshot(readyPath);
    }).catch((error: unknown) => {
      // A diagnostic only: its own failure must not replace the witness's.
      slow = `snapshot failed: ${String(error)}`;
    });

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
        () => `command timed out before establishing its descendant process: ${timedOut}\n${slow}`,
      );
      ready = true;
      descendant = Number(await readFile(readyPath, "utf8"));
      await rejected;
      await waitForExit(descendant);
    } finally {
      killIfAlive(descendant);
      await snapshot;
      await rm(directory, { recursive: true, force: true });
    }
  },
);

test(
  "terminates the owned process group when the command runner is interrupted",
  { timeout: 3_000 },
  async () => {
    const directory = await mkdtemp(
      path.join(tmpdir(), "bpmn-run-command-interrupt-test-"),
    );
    const readyPath = path.join(directory, "ready");
    const runnerUrl = pathToFileURL(
      path.join(process.cwd(), "scripts/run-command.ts"),
    ).href;
    // The parent and the runner's own deadline outlive the test, so only the interrupt can end the group in time.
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
      descendant = Number(await readFile(readyPath, "utf8"));
      controller.kill("SIGTERM");
      await controllerClosed;
      await waitForExit(descendant);
    } finally {
      controller.kill("SIGKILL");
      killIfAlive(descendant);
      await rm(directory, { recursive: true, force: true });
    }
  },
);
