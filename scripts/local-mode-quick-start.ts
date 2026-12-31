/**
 * Walks through the quick start of the local mode (`platform/apps/server/README.md`) with the commands it prints, unchanged, for the
 * `Evaluation distribution` workflow: from a checkout to a deployed, started and claimed task, everything stopped and started again
 * as on the next day, the one-time setup refused, and the same task completed. The API takes the place of the browser, whose clicks
 * `showcase/m3-human-work/e2e/corpus-user-task-journey.spec.ts` makes.
 *
 * Only two things come from here: `nvm` does nothing, since the job has installed Node, and `temporal` is the version that
 * the project's other hosted tests download.
 *
 * Usage: `node scripts/local-mode-quick-start.ts <directory for the logs>`, in a checkout that has no `.data`.
 */
import { existsSync } from "node:fs";
import { mkdir, readFile, symlink } from "node:fs/promises";
import path from "node:path";
import { setTimeout as delay } from "node:timers/promises";
import { fileURLToPath } from "node:url";

import { printedBlocks } from "./backup-guide-commands.ts";
import { proofModelUrl, proveRestartPreservesWork } from "./evaluation-distribution-restart.ts";
import { Terminal } from "./terminal.ts";

const root = fileURLToPath(new URL("..", import.meta.url));
const readme = new URL("../platform/apps/server/README.md", import.meta.url);

/** What the text says a step prints when it worked. */
export const signs = {
  persistence: "Temporal Persistence:",
  setUp: "The engine is set up.",
  alreadySetUp: "already exists",
  ready: "204",
  engineRecorded: '"event":"engineRecorded"',
  namespace: '"temporalNamespace":"bpmn-local"',
  origin: "http://127.0.0.1:3000",
} as const;

const installMs = 360_000;
const commandMs = 90_000;
const startMs = 90_000;
/** The server lets a request wait for the engine for 30 seconds, and closes after it. */
const stopMs = 60_000;

export type QuickStart = Readonly<{
  install: string;
  settings: string;
  temporal: string;
  setUp: string;
  worker: string;
  question: string;
  server: string;
  nextDay: Readonly<{ temporal: string; worker: string; server: string }>;
  secondWorker: string;
}>;

/** The blocks of the quick start by what they are for; fails where the text has another number of them than this walk knows. */
export async function quickStart(): Promise<QuickStart> {
  const under = async (heading: string, count: number): Promise<readonly string[]> => {
    const blocks = await printedBlocks(readme, heading);
    if (blocks.length !== count) throw new Error(`"${heading}" prints ${String(blocks.length)} blocks of commands instead of ${String(count)}`);
    return blocks;
  };
  const [install] = await under("1. Install and build", 1);
  const [settings] = await under("2. Write the settings into a file", 1);
  const [temporal] = await under("3. Start Temporal, in the first terminal", 1);
  const [setUp, worker] = await under("4. Set the engine up once, then start its Worker, in the second terminal", 2);
  const [question, server] = await under("5. Start the server, in the third terminal", 2);
  const [temporalAgain, workerAgain, serverAgain] = await under("Start again the next day", 3);
  const [secondWorker] = await under("Long instances after a restart", 1);
  return {
    install: install!, settings: settings!, temporal: temporal!, setUp: setUp!, worker: worker!, question: question!, server: server!,
    nextDay: { temporal: temporalAgain!, worker: workerAgain!, server: serverAgain! }, secondWorker: secondWorker!,
  };
}

/** Every terminal opened, so that none outlives this process. */
const terminals: Terminal[] = [];

function endAll(): void {
  for (const terminal of terminals) terminal.kill();
}

async function walk(logs: string): Promise<void> {
  if (existsSync(path.join(root, ".data"))) throw new Error("the quick start begins without a directory .data, and this checkout has one");
  await mkdir(logs, { recursive: true });
  const text = await quickStart();
  const programs = path.join(logs, "bin");
  const environment = { ...process.env, PATH: `${programs}${path.delimiter}${process.env["PATH"] ?? ""}` };
  const open = (name: string, ...blocks: readonly string[]): Terminal => {
    process.stdout.write(`QUICK_START ${name}\n`);
    const terminal = new Terminal(name, ["nvm() { :; }", ...blocks].join("\n"), root, logs, environment);
    terminals.push(terminal);
    return terminal;
  };
  const succeeds = async (name: string, block: string, withinMs: number): Promise<void> => {
    const end = await open(name, block).ended(withinMs);
    if (end !== "0") throw new Error(`${name} ended with ${end}`);
  };

  await succeeds("1-install", text.install, installMs);
  await provideTemporal(programs);
  await succeeds("2-settings", text.settings, commandMs);

  let asked = 0;
  /** Asks what the text asks before the server is started, again after a few seconds as it says. */
  const ready = async (ask = text.question): Promise<void> => {
    const until = Date.now() + startMs;
    for (;;) {
      const question = open(`5-question-${String(asked += 1)}`, ask);
      await question.ended(commandMs);
      if (question.output.trimEnd().endsWith(signs.ready)) return;
      if (Date.now() >= until) throw new Error(`the Worker was not ready within ${String(startMs)} ms: ${question.output}`);
      await delay(3_000);
    }
  };
  const persists = new RegExp(`${escaped(signs.persistence)}.*temporal\\.db`, "u");
  const listens = new RegExp(`^${escaped(signs.origin)}$`, "mu");

  let temporal = open("3-temporal", text.temporal);
  await temporal.shows(persists, startMs);
  let worker = open("4-worker", text.setUp, text.worker);
  await worker.shows(new RegExp(`^${escaped(signs.setUp)}$`, "mu"), commandMs);
  await ready();
  let server = open("5-server", text.question, text.server);
  await server.shows(listens, startMs);
  if (!server.output.split("\n").some((line) => line.includes(signs.engineRecorded) && line.includes(signs.namespace))) {
    throw new Error("the server did not print that it found the engine");
  }
  const page = await fetch(`${signs.origin}/`, { signal: AbortSignal.timeout(15_000) });
  if (!page.ok || !/<script[^>]+src=/u.test(await page.text())) throw new Error(`${signs.origin}/ is not the web application: HTTP ${String(page.status)}`);

  let secondWorker: Terminal | undefined;
  await proveRestartPreservesWork({
    origin: signs.origin,
    fetch,
    restart: async () => {
      for (const terminal of [server, worker, temporal]) await terminal.interrupt(stopMs);
      temporal = open("next-day-temporal", text.nextDay.temporal);
      await temporal.shows(persists, startMs);
      worker = open("next-day-worker", text.nextDay.worker);
      await ready();
      server = open("next-day-server", text.nextDay.server);
      await server.shows(listens, startMs);
      const again = open("set-up-again", text.setUp);
      const end = await again.ended(commandMs);
      if (end === "0" || !again.output.includes(signs.alreadySetUp) || again.output.includes(signs.setUp)) {
        throw new Error(`a second setup was not refused; it ended with ${end}`);
      }
      const port = /\bBPMN_WORKER_HEALTH_PORT=(\d+)/u.exec(text.secondWorker)?.[1];
      if (port === undefined || text.question.includes(`:${port}/`)) throw new Error("the second Worker has no port of its own");
      secondWorker = open("second-worker", text.secondWorker);
      await ready(text.question.replace(/:\d+\//u, `:${port}/`));
    },
    sleep: (ms) => delay(ms),
    now: () => Date.now(),
    source: new Uint8Array(await readFile(proofModelUrl)),
    token: "quick-start",
    log: (line) => process.stdout.write(`${line}\n`),
  });
  if (secondWorker === undefined) throw new Error("the second Worker was never started");
  for (const terminal of [server, secondWorker, worker, temporal]) await terminal.interrupt(stopMs);
}

/** Puts `temporal` into `programs`: the file that the project's own test server is started from, which downloads it where it is missing. */
async function provideTemporal(programs: string): Promise<void> {
  const cache = path.join(root, ".cache/temporal-cli");
  const { createCachedLocalEnvironment, temporalCliVersion } = await import(
    new URL("../packages/temporal-host/dist/ephemeral-server.js", import.meta.url).href) as typeof import("../packages/temporal-host/src/ephemeral-server.ts");
  const server = await createCachedLocalEnvironment({ identity: "quick-start-download", downloadDirectory: cache });
  await server.teardown();
  await mkdir(programs, { recursive: true });
  await symlink(path.join(cache, `temporal-${temporalCliVersion}`), path.join(programs, "temporal"));
}

function escaped(words: string): string {
  return words.replace(/[.*+?^${}()|[\]\\]/gu, String.raw`\$&`);
}

if (process.argv[1] !== undefined && path.resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  const [logs, ...rest] = process.argv.slice(2);
  for (const signal of ["SIGINT", "SIGTERM"] as const) {
    process.once(signal, () => {
      endAll();
      process.exit(1);
    });
  }
  try {
    if (logs === undefined || rest.length > 0) throw new TypeError("usage: node scripts/local-mode-quick-start.ts <directory for the logs>");
    await walk(path.resolve(logs));
    process.stdout.write("QUICK_START_PASSED\n");
  } catch (error) {
    process.stderr.write(`Quick start failed: ${error instanceof Error ? error.message : String(error)}\n`);
    process.exitCode = 1;
  } finally {
    endAll();
  }
}
