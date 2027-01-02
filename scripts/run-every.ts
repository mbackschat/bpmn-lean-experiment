/**
 * Runs every command given as an argument, one after another, also behind a failed one, so that one hosted run reports
 * every independent failure; it fails when any of them did, naming each at the end. What a later command needs from an
 * earlier one, such as a build, stays joined by `&&` in the manifest.
 *
 * A command that writes nothing for `RUN_EVERY_SILENCE_MS` is ended. On 2027-01-01 one test that waited for good held the
 * platform tests in silence for 989 seconds, until the job's own limit ended it without naming anything. A test runner that
 * is told to end names the file it was at. In green runs of that day all TypeScript projects together took 27 seconds and no
 * test was silent for longer.
 */
import { spawn } from "node:child_process";

const silenceMs = Number(process.env.RUN_EVERY_SILENCE_MS ?? 180_000);
/** How long a command that is ended has to say where it was before it is killed. */
const graceMs = Number(process.env.RUN_EVERY_GRACE_MS ?? 10_000);
/** How long the output of a command that has ended is waited for, which something it left behind can hold open for good. */
const drainMs = 1_000;

/** The signal that ends this process, and with it the command under way; no further one is begun. */
let stopped: NodeJS.Signals | null = null;
let stopCommand: (signal: NodeJS.Signals) => void = () => undefined;
for (const signal of ["SIGINT", "SIGTERM"] as const) {
  process.on(signal, () => {
    stopped ??= signal;
    stopCommand(signal);
  });
}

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
    let killing: NodeJS.Timeout | undefined;
    const endAll = (signal: NodeJS.Signals): void => {
      signalAll(signal);
      killing ??= setTimeout(() => { signalAll("SIGKILL"); }, graceMs);
    };
    stopCommand = endAll;
    let isSilent = false;
    const silence = setTimeout(() => {
      isSilent = true;
      endAll("SIGTERM");
    }, silenceMs);
    for (const [from, to] of [[child.stdout, process.stdout], [child.stderr, process.stderr]] as const) {
      from.on("data", (written: Buffer) => {
        if (!isSilent) silence.refresh();
        to.write(written);
      });
    }
    let draining: NodeJS.Timeout | undefined;
    const isEnded = (): boolean => isSilent || stopped !== null;
    const end = (failure: string | null): void => {
      // The shell ends at once; what it started may take no notice of the signal.
      if (isEnded()) signalAll("SIGKILL");
      for (const timer of [silence, killing, draining]) clearTimeout(timer);
      stopCommand = () => undefined;
      child.stdout.destroy();
      child.stderr.destroy();
      resolve(stopped !== null ? `ended by ${stopped}` : isSilent ? `ended after ${String(silenceMs / 1_000)} s without a line` : failure);
    };
    child.once("error", ({ message }) => { end(message); });
    child.once("exit", (status, signal) => {
      clearTimeout(silence);
      const failure = status === 0 ? null : signal ?? `exit ${String(status)}`;
      child.once("close", () => { end(failure); });
      draining = setTimeout(() => { end(failure); }, isEnded() ? graceMs : drainMs);
    });
  });
}

const commands = process.argv.slice(2);
const failed: string[] = [];
for (const command of commands) {
  if (stopped !== null) break;
  // Names what hangs also where it writes nothing itself, as a compiler does.
  process.stderr.write(`RUN_EVERY ${command}\n`);
  const failure = await failureOf(command);
  if (failure !== null) failed.push(`${command}: ${failure}`);
}
for (const failure of failed) process.stderr.write(`RUN_EVERY_FAILED ${failure}\n`);
if (commands.length === 0) process.stderr.write("RUN_EVERY_FAILED no command was given\n");
process.exitCode = failed.length > 0 || commands.length === 0 ? 1 : 0;
