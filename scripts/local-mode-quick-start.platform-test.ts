/**
 * What the quick start of the local mode prints, held without starting any of it: the settings are complete, the versions are the
 * repository's, and the words by which a reader sees that a step worked are those the hosted walk (`local-mode-quick-start.ts`) waits for.
 */
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { mkdtemp, readFile, rm } from "node:fs/promises";
import os from "node:os";
import path from "node:path";
import test from "node:test";
import { fileURLToPath } from "node:url";

import { showcaseEngineDeployment } from "../showcase/engine-deployment.ts";
import { quickStart, signs } from "./local-mode-quick-start.ts";
import { Terminal } from "./terminal.ts";

const root = fileURLToPath(new URL("..", import.meta.url));
const read = (file: string): Promise<string> => readFile(new URL(`../${file}`, import.meta.url), "utf8");
const readme = await read("platform/apps/server/README.md");
const text = /^## Quick start\n(?<body>.*?)^## /msu.exec(readme)?.groups?.["body"] ?? "";

test("the quick start gives the Worker and the server every setting they need, for one engine", async () => {
  const compose = await read("compose.yaml");
  // Written and read as the text says, from the root, with nothing set before.
  const { settings } = await quickStart();
  const file = /^cat > \.data\/local-mode\.sh <<'END'\n(?<file>.*?)^END$/msu.exec(settings)?.groups?.["file"];
  assert.ok(file !== undefined, "the second step writes the settings");
  const sourced = spawnSync("bash", ["-euc", `${file}\nenv -0`], { cwd: root, encoding: "utf8", env: { PATH: process.env["PATH"] } });
  assert.equal(sourced.status, 0, sourced.stderr);
  const given = new Map(sourced.stdout.split("\0").map((entry): [string, string] => [entry.slice(0, entry.indexOf("=")), entry.slice(entry.indexOf("=") + 1)]));
  // The Worker requires each of its settings and refuses any other, so Compose's own are the complete list.
  const worker = /^ {2}bpmn-worker:\n(?<body>(?: {4}.*\n)*)/mu.exec(compose)?.groups?.["body"] ?? "";
  assert.deepEqual([...given.keys()].filter((name) => name.startsWith("BPMN_")).sort(), [...worker.matchAll(/^ {6}(BPMN_\w+):/gmu)].map((match) => match[1]!).sort());
  for (const name of ["ADDRESS", "TLS", "NAMESPACE", "TASK_QUEUE"]) assert.equal(given.get(`PLATFORM_TEMPORAL_${name}`), given.get(`BPMN_TEMPORAL_${name}`), name);
  assert.deepEqual(JSON.parse(given.get("PLATFORM_ENGINE_DEPLOYMENT_JSON")!), showcaseEngineDeployment());
  // Fresh setup refuses the Namespace that the development server makes by itself.
  assert.notEqual(given.get("BPMN_TEMPORAL_NAMESPACE"), "default");
});

test("the quick start names the repository's versions and scripts, and the first model of its hosted walk", async () => {
  const { engines, packageManager, scripts } = JSON.parse(await read("package.json")) as
    { engines: { node: string }; packageManager: string; scripts: Record<string, string> };
  const { install } = await quickStart();
  assert.ok(text.includes(`**Node \`${engines.node}\`**`));
  assert.ok(text.includes(`\`Node ${engines.node} is required\``));
  assert.equal((await read(".nvmrc")).trim(), engines.node);
  assert.ok(install.split("\n").some((line) => line.startsWith("npm install --global ") && line.endsWith(` ${packageManager}`)));
  for (const [, script] of text.matchAll(/pnpm\.sh run (\S+)/gu)) assert.ok(scripts[script!] !== undefined, script);
  const temporal = /^export const temporalCliVersion = "v(?<version>[0-9.]+)";$/mu.exec(await read("packages/temporal-host/src/ephemeral-server.ts"))?.groups?.["version"];
  assert.ok(temporal !== undefined && text.includes(`version \`${temporal}\``), "the Temporal that the hosted tests start");
  assert.match(text, /`scenarios\/user-task-assignment-form-metadata\/process\.bpmn`[^\n]+`cibseven-2\.2\.0`/u);
});

test("the quick start tells the signs that its hosted walk waits for, and the order of stopping", () => {
  const prose = text.replaceAll(/^```sh\n.*?^```$/gmsu, "");
  for (const sign of Object.values(signs)) assert.ok(prose.includes(sign), sign);
  assert.ok(prose.includes("**the server, the Worker, Temporal.**"));
});

test("every dispatch of the evaluation workflow walks through the quick start and shows its terminals when it fails", async () => {
  const job = /^ {2}local-mode-quick-start:\n(?<body>(?: {4}.*\n|\n)*)/mu.exec(await read(".github/workflows/evaluation-distribution.yml"))?.groups?.["body"] ?? "";
  assert.doesNotMatch(job, /^ {4}(?:if|needs):/mu);
  assert.match(job, /^ {8}run: node scripts\/local-mode-quick-start\.ts "\$RUNNER_TEMP\/quick-start"$/mu);
  assert.match(job, /^ {8}if: failure\(\)\n {8}run: tail -n 300 "\$RUNNER_TEMP"\/quick-start\/\*\.log$/mu);
});

test("a terminal shows what its programs print, and Ctrl-C ends all of them", async () => {
  const logs = await mkdtemp(path.join(os.tmpdir(), "terminal-"));
  const opened: Terminal[] = [];
  const open = (name: string, script: string): Terminal => {
    const terminal = new Terminal(name, script, root, logs, process.env);
    opened.push(terminal);
    return terminal;
  };
  try {
    const running = open("running", "echo begun\nnode -e 'console.log(process.pid); setTimeout(() => {}, 20000)'\necho 'went on'");
    await running.shows(/^begun\n\d+$/mu, 10_000);
    const program = Number(/^\d+$/mu.exec(running.output)![0]);
    await running.interrupt(10_000);
    assert.throws(() => process.kill(program, 0), { code: "ESRCH" });
    assert.doesNotMatch(running.output, /went on/u);
    assert.equal(await readFile(path.join(logs, "running.log"), "utf8"), running.output);

    const broken = open("broken", "echo tried\nfalse\necho reached");
    await assert.rejects(broken.shows(/reached/u, 10_000), /broken ended with 1 and never printed/u);
    await assert.rejects(broken.interrupt(10_000), /had ended with 1 before it was stopped/u);

    const deaf = open("deaf", "node -e 'process.on(\"SIGINT\", () => {}); console.log(\"deaf\"); setTimeout(() => {}, 20000)'");
    await deaf.shows(/deaf/u, 10_000);
    await assert.rejects(deaf.interrupt(300), /did not end within 300 ms/u);
    deaf.kill();
    assert.equal(await deaf.ended(10_000), "SIGKILL");
  } finally {
    for (const terminal of opened) terminal.kill();
    await rm(logs, { recursive: true, force: true });
  }
});
