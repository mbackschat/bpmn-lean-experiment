/**
 * Runs every command given as an argument, one after another, also behind a failed one, so that one hosted run reports
 * every independent failure; it fails when any of them did, naming each at the end. What a later command needs from an
 * earlier one, such as a build, stays joined by `&&` in the manifest.
 */
import { spawnSync } from "node:child_process";

const failed = process.argv.slice(2).flatMap((command) => {
  const { error, signal, status } = spawnSync(command, { shell: true, stdio: "inherit" });
  return status === 0 ? [] : [`${command}: ${error?.message ?? signal ?? `exit ${String(status)}`}`];
});
for (const failure of failed) process.stderr.write(`RUN_EVERY_FAILED ${failure}\n`);
if (process.argv.length <= 2) process.stderr.write("RUN_EVERY_FAILED no command was given\n");
process.exitCode = failed.length > 0 || process.argv.length <= 2 ? 1 : 0;
