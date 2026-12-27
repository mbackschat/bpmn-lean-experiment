import { resolve } from "node:path";
import { pathToFileURL } from "node:url";

import { createPlatformServer } from "./composition.js";
import { readPlatformServerConfig } from "./config.js";
import { PlatformConfigurationError } from "./configuration-error.js";
import { writeFailureLine, writeToStderr } from "./internal-failure-stderr-reporter.js";
import type { PlatformServerRuntime } from "./runtime.js";

export type PlatformServerLifecycle = Readonly<{
  once(signal: "SIGINT" | "SIGTERM", listener: () => void): unknown;
  off(signal: "SIGINT" | "SIGTERM", listener: () => void): unknown;
}>;

export type PlatformServerMainOverrides = Readonly<{
  createServer?: typeof createPlatformServer;
  lifecycle?: PlatformServerLifecycle;
  writeOrigin?: (origin: string) => void;
}>;

/** The server was asked to stop and could not close; `cause` says why. */
class PlatformServerCloseError extends Error {
  constructor(cause: unknown) {
    super("The platform server could not close", { cause });
    this.name = "PlatformServerCloseError";
  }
}

/** Runs one server until a termination signal or fatal lifecycle failure. */
export async function runPlatformServer(
  environment: NodeJS.ProcessEnv = process.env,
  overrides: PlatformServerMainOverrides = {},
): Promise<void> {
  const runtime = await (overrides.createServer ?? createPlatformServer)(
    readPlatformServerConfig(environment),
  );
  const lifecycle = overrides.lifecycle ?? process;
  let shutdown: Promise<void> | null = null;
  let resolveStopped: (() => void) | null = null;
  let rejectStopped: ((error: unknown) => void) | null = null;
  const stopped = new Promise<void>((resolve, reject) => {
    resolveStopped = resolve;
    rejectStopped = reject;
  });
  const stop = (): void => {
    shutdown ??= runtime.close();
    void shutdown.then(resolveStopped!, rejectStopped!);
  };
  lifecycle.once("SIGINT", stop);
  lifecycle.once("SIGTERM", stop);
  try {
    let origin: string;
    try {
      origin = await runtime.listen();
    } catch (error: unknown) {
      return await closeAfterFailure(runtime, error);
    }
    try {
      (overrides.writeOrigin ?? writeOrigin)(origin);
      await stopped;
    } catch (error: unknown) {
      if (shutdown !== null) throw new PlatformServerCloseError(error);
      return await closeAfterFailure(runtime, error);
    }
  } finally {
    lifecycle.off("SIGINT", stop);
    lifecycle.off("SIGTERM", stop);
  }
}

async function closeAfterFailure(
  runtime: PlatformServerRuntime,
  error: unknown,
): Promise<never> {
  try {
    await runtime.close();
  } catch (cleanupError: unknown) {
    throw new AggregateError(
      [error, cleanupError],
      "Platform server and cleanup both failed",
    );
  }
  throw error;
}

/** Tells the operator once why the server ended: a wrong setting in its own words, anything else as the HTTP log does. */
export function reportPlatformServerFailure(
  error: unknown,
  writeLine: (line: string) => void = writeToStderr,
): void {
  if (error instanceof PlatformConfigurationError) {
    try {
      writeLine(`${error.message}\n`);
    } catch {
      // Nothing left to tell: the process ends with this line.
    }
    return;
  }
  const [message, cause] = error instanceof PlatformServerCloseError
    ? [error.message, error.cause]
    : ["The platform server could not start", error];
  writeFailureLine({ event: "serverFailure", message }, cause, writeLine);
}

function writeOrigin(origin: string): void {
  process.stdout.write(`${origin}\n`);
}

function isEntryPoint(moduleUrl: string, argvEntry: string | undefined): boolean {
  return argvEntry !== undefined
    && pathToFileURL(resolve(argvEntry)).href === moduleUrl;
}

if (isEntryPoint(import.meta.url, process.argv[1])) {
  void runPlatformServer().catch((error: unknown) => {
    process.exitCode = 1;
    reportPlatformServerFailure(error);
  });
}
