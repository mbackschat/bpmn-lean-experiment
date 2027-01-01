import { resolve } from "node:path";
import { pathToFileURL } from "node:url";

import { writeFactLine, writeFailureLine, writeToStderr } from "@bpmn-lean/platform-failure-log";

import { createPlatformServer } from "./composition.js";
import { PlatformIdentity, readPlatformServerConfig } from "./config.js";
import type { PlatformServerConfig } from "./config.js";
import { PlatformConfigurationError } from "./configuration-error.js";
import { closeAfterFailure } from "./runtime.js";

export type PlatformServerLifecycle = Readonly<{
  once(signal: "SIGINT" | "SIGTERM", listener: () => void): unknown;
  off(signal: "SIGINT" | "SIGTERM", listener: () => void): unknown;
}>;

export type PlatformServerMainOverrides = Readonly<{
  createServer?: typeof createPlatformServer;
  lifecycle?: PlatformServerLifecycle;
  writeOrigin?: (origin: string) => void;
  writeLine?: (line: string) => void;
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
  requireFinishedIdentity(environment);
  const config = readPlatformServerConfig(environment);
  tellWithoutOperator(config, overrides.writeLine);
  const runtime = await (overrides.createServer ?? createPlatformServer)(config);
  const lifecycle = overrides.lifecycle ?? process;
  let shutdown: Promise<void> | null = null;
  let resolveStopped: (() => void) | null = null;
  let rejectStopped: ((error: unknown) => void) | null = null;
  const stopped = new Promise<void>((resolve, reject) => {
    resolveStopped = resolve;
    rejectStopped = reject;
  });
  // A signal during a listen that fails settles this before anybody awaits it; that path reports the close by itself.
  stopped.catch(() => undefined);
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
      return await closeAfterFailure(error, () => runtime.close());
    }
    try {
      (overrides.writeOrigin ?? writeOrigin)(origin);
      await stopped;
    } catch (error: unknown) {
      if (shutdown !== null) throw new PlatformServerCloseError(error);
      return await closeAfterFailure(error, () => runtime.close());
    }
  } finally {
    lifecycle.off("SIGINT", stop);
    lifecycle.off("SIGTERM", stop);
  }
}

/**
 * Says at the start that the one person of this server is no operator, which two settings decide together and nobody would else hear before
 * a deployment is refused. Where a gateway says who somebody is, the groups come with each request and nothing is known at the start.
 */
export function tellWithoutOperator({ gateway, fakeActorGroups, operationsGroupId }: PlatformServerConfig, writeLine?: (line: string) => void): void {
  if (gateway != null || fakeActorGroups.includes(operationsGroupId)) return;
  writeFactLine({
    event: "nobodyIsOperator",
    message: "Nobody can deploy a process model, plan a start for a date, send a Message to a waiting instance, free a task that somebody else has claimed or repair an incident, and nobody sees a task for which the model names no group: the group of PLATFORM_OPERATIONS_GROUP_ID is not among those of PLATFORM_FAKE_ACTOR_GROUPS_JSON.",
  }, writeLine);
}

/**
 * Ends a start with a gateway, which the server itself supports and an installation may not use yet: the page names no person with
 * a change, so each one would be refused.
 */
function requireFinishedIdentity({ PLATFORM_IDENTITY }: NodeJS.ProcessEnv): void {
  if (PLATFORM_IDENTITY !== PlatformIdentity.Gateway) return;
  throw new PlatformConfigurationError("PLATFORM_IDENTITY gateway is not ready for use in this version: its web pages cannot make changes for a signed-in person; only singleUser can be used");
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

/**
 * Runs one server as this process and ends with it. Closing a connection to Temporal does not end a call that waits on it, which
 * without a Worker would keep the process alive as long as that lasts. Once the server closed, its stores are closed as
 * well, so what still runs could record nothing any more: all that is lost is the line it would have ended with.
 */
export async function runPlatformServerProcess(
  environment: NodeJS.ProcessEnv = process.env,
  overrides: PlatformServerMainOverrides = {},
): Promise<never> {
  try {
    await runPlatformServer(environment, overrides);
  } catch (error: unknown) {
    process.exitCode = 1;
    reportPlatformServerFailure(error);
  }
  // `process.exit` drops what a pipe has not taken yet, and the callback comes after every line before it.
  await new Promise<void>((resolve) => { process.stderr.write("", () => { resolve(); }); });
  process.exit();
}

function writeOrigin(origin: string): void {
  process.stdout.write(`${origin}\n`);
}

function isEntryPoint(moduleUrl: string, argvEntry: string | undefined): boolean {
  return argvEntry !== undefined
    && pathToFileURL(resolve(argvEntry)).href === moduleUrl;
}

if (isEntryPoint(import.meta.url, process.argv[1])) {
  void runPlatformServerProcess();
}
