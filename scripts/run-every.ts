/**
 * Runs every command given as an argument, one after another, also behind a failed one, so that one hosted run reports
 * every independent failure; it fails when any of them did, naming each at the end. What a later command needs from an
 * earlier one, such as a build, stays joined by `&&` in the manifest.
 *
 * A command that writes nothing for `RUN_EVERY_SILENCE_MS` is ended. On 2027-01-01 one test that waited for good held the
 * platform tests in silence for 989 seconds, until the job's own limit ended it without naming anything. A test runner that
 * is told to end names the file it was at. In green runs of that day no command was silent here for more than 22 seconds.
 */
import { spawn } from "node:child_process";

const silenceMs = Number(process.env.RUN_EVERY_SILENCE_MS ?? 180_000);
/** How long a command has to say where it was before it is killed. */
const graceMs = 10_000;

/** Runs `command` and returns what was wrong with it, or `null`. */
function failureOf(command: string): Promise<string | null> {
  return new Promise((resolve) => {
    // A process group of its own, since the shell passes no signal on to what it started.
    const child = spawn(command, { shell: true, detached: true, stdio: ["inherit", "pipe", "pipe"] });
    const signalAll = (signal: NodeJS.Signals): void => {
      try {
        if (child.pid !== undefined) process.kill(-child.pid, signal);
      } catch {
        // The group has ended by itself.
      }
    };
    let isSilent = false;
    let killing: NodeJS.Timeout | undefined;
    const silence = setTimeout(() => {
      isSilent = true;
      signalAll("SIGTERM");
      killing = setTimeout(() => { signalAll("SIGKILL"); }, graceMs);
    }, silenceMs);
    for (const [from, to] of [[child.stdout, process.stdout], [child.stderr, process.stderr]] as const) {
      from.on("data", (written: Buffer) => {
        if (!isSilent) silence.refresh();
        to.write(written);
      });
    }
    // In a group of its own the command hears nothing of what ends this process.
    const passOn = (signal: NodeJS.Signals): void => {
      signalAll(signal);
      process.exit(1);
    };
    process.once("SIGINT", passOn).once("SIGTERM", passOn);
    const end = (failure: string | null): void => {
      clearTimeout(silence);
      clearTimeout(killing);
      process.off("SIGINT", passOn).off("SIGTERM", passOn);
      resolve(isSilent ? `ended after ${String(silenceMs / 1_000)} s without a line` : failure);
    };
    child.once("error", ({ message }) => { end(message); });
    child.once("close", (status, signal) => { end(status === 0 ? null : signal ?? `exit ${String(status)}`); });
  });
}

const commands = process.argv.slice(2);
const failed: string[] = [];
for (const command of commands) {
  const failure = await failureOf(command);
  if (failure !== null) failed.push(`${command}: ${failure}`);
}
for (const failure of failed) process.stderr.write(`RUN_EVERY_FAILED ${failure}\n`);
if (commands.length === 0) process.stderr.write("RUN_EVERY_FAILED no command was given\n");
process.exitCode = failed.length > 0 || commands.length === 0 ? 1 : 0;
