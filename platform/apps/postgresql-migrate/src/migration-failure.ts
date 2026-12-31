import { writeFailureLine, writeToStderr } from "@bpmn-lean/platform-failure-log";

import { InvalidPlatformPostgresqlMigrationConfigError } from "./config.js";

/** Tells once why the command failed: a wrong setting in its own words, which quote no value, anything else as the applications do. */
export function reportPlatformPostgresqlMigrationFailure(
  error: unknown,
  writeLine: (line: string) => void = writeToStderr,
): void {
  if (error instanceof InvalidPlatformPostgresqlMigrationConfigError) {
    writeLine(`${error.message}\n`);
    return;
  }
  writeFailureLine({ event: "migrationFailure", message: "The PostgreSQL migration failed" }, error, writeLine);
}
