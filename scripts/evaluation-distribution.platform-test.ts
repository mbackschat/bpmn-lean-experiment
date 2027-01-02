import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { copyFile, mkdir, mkdtemp, readFile, readdir, rm, stat, writeFile } from "node:fs/promises";
import os from "node:os";
import path from "node:path";
import test from "node:test";
import { fileURLToPath } from "node:url";
import { runInNewContext } from "node:vm";
import { showcaseEngineDeployment } from "../showcase/engine-deployment.ts";
import { rcShowcases } from "../model-corpus/rc-showcases.ts";
import { buildProcessShowcaseCatalog } from "./rc-showcase-catalog.ts";
import { writeEvaluationShowcases } from "./write-evaluation-showcases.ts";

const composePath = new URL("../compose.yaml", import.meta.url);
const dockerfilePath = new URL("../Dockerfile", import.meta.url);
const dockerignorePath = new URL("../.dockerignore", import.meta.url);
const workflowPath = new URL(
  "../.github/workflows/evaluation-distribution.yml",
  import.meta.url,
);
const publishedComposePath = new URL(
  "../deploy/evaluation/published-images.compose.yaml",
  import.meta.url,
);
const publishedLauncherPath = new URL(
  "../deploy/evaluation/demo",
  import.meta.url,
);
const postgresqlRolesPath = new URL(
  "../deploy/evaluation/postgresql/001_roles.sql",
  import.meta.url,
);

test("published bundle prepares exactly the retained interactive human journeys", async () => {
  const projectRoot = fileURLToPath(new URL("..", import.meta.url));
  const bundleRoot = await mkdtemp(path.join(os.tmpdir(), "evaluation-showcases-"));
  try {
    await writeEvaluationShowcases(projectRoot, bundleRoot);
    const catalog = await buildProcessShowcaseCatalog(projectRoot);
    const human = catalog.filter((entry) => entry.showcase?.mode === "human");
    const manifest = await readFile(path.join(bundleRoot, "deploy/evaluation/prepared-human-showcases.txt"), "utf8");
    assert.deepEqual(manifest.trimEnd().split("\n"), human.map((model) =>
      [model.id, model.sourcePath, model.profile, model.sha256].join("|")));
    for (const model of human) {
      assert.equal(await readFile(path.join(bundleRoot, model.sourcePath), "utf8"), model.xml);
    }
  } finally {
    await rm(bundleRoot, { recursive: true, force: true });
  }
});

test("Docker-only launcher admits all prepared human processes and refuses altered source", async () => {
  const projectRoot = fileURLToPath(new URL("..", import.meta.url));
  const temporary = await mkdtemp(path.join(os.tmpdir(), "evaluation-launcher-"));
  const bundleRoot = path.join(temporary, "bundle");
  const launcher = path.join(bundleRoot, "deploy/evaluation/demo");
  const curlLog = path.join(temporary, "curl.log");
  const addressLog = path.join(temporary, "address.log");
  const fakeBin = path.join(temporary, "bin");
  const revision = "a".repeat(40);
  const sourceTree = "b".repeat(64);
  try {
    await writeEvaluationShowcases(projectRoot, bundleRoot);
    await copyFile(fileURLToPath(publishedLauncherPath), launcher);
    await mkdir(fakeBin);
    await writeFile(path.join(fakeBin, "docker"), `#!/bin/sh
if [ "$1" = compose ]; then printf '%s\\n' "$BPMN_EVALUATION_ADDRESS" >> "$EVALUATION_ADDRESS_LOG"; fi
if [ "$1" = image ]; then
  case "$4" in
    *source-tree-sha256*) printf '%s\\n' '${sourceTree}' ;;
    *) printf '%s\\n' '${revision}' ;;
  esac
fi
`, { mode: 0o755 });
    await writeFile(path.join(fakeBin, "curl"), `#!/bin/sh
printf '%s\\n' "$*" >> "$EVALUATION_CURL_LOG"
printf '201'
`, { mode: 0o755 });
    const image = (target: string): string =>
      `ghcr.io/mbackschat/bpmn-lean-experiment/evaluation-${target}@sha256:${"c".repeat(64)}`;
    await writeFile(path.join(bundleRoot, "deploy/evaluation/published-images.env"), [
      `BPMN_EVALUATION_SOURCE_REVISION=${revision}`,
      `BPMN_EVALUATION_SOURCE_TREE_SHA256=${sourceTree}`,
      "BPMN_EVALUATION_ORIGIN=http://127.0.0.1:3000",
      `BPMN_EVALUATION_PLATFORM_MIGRATE_IMAGE=${image("platform-migrate")}`,
      `BPMN_EVALUATION_BPMN_WORKER_IMAGE=${image("bpmn-worker")}`,
      `BPMN_EVALUATION_PLATFORM_API_IMAGE=${image("platform-api")}`,
      `BPMN_EVALUATION_PLATFORM_RECOVERY_WORKER_IMAGE=${image("platform-recovery-worker")}`,
    ].join("\n") + "\n");
    const run = () => spawnSync("sh", [launcher, "prepare"], {
      encoding: "utf8", env: { ...process.env, PATH: `${fakeBin}:${process.env.PATH ?? ""}`, EVALUATION_CURL_LOG: curlLog,
        EVALUATION_ADDRESS_LOG: addressLog, BPMN_EVALUATION_ADDRESS: "192.0.2.7" },
    });
    const prepared = run();
    assert.equal(prepared.status, 0, prepared.stderr);
    // The origin that the launcher asks is this address, whatever the terminal says for a stack of its own.
    assert.deepEqual([...new Set((await readFile(addressLog, "utf8")).trimEnd().split("\n"))], ["127.0.0.1"]);
    const catalog = await buildProcessShowcaseCatalog(projectRoot);
    const human = catalog.filter((entry) => entry.showcase?.mode === "human");
    const requests = (await readFile(curlLog, "utf8")).trimEnd().split("\n");
    assert.equal(requests.length, human.length);
    for (const [index, model] of human.entries()) {
      assert.match(requests[index]!, new RegExp(`semanticProfile=${model.profile.replaceAll(".", "\\.")}`, "u"));
      assert.match(prepared.stdout, new RegExp(`PREPARED_HUMAN_SHOWCASE model=${model.id}`, "u"));
    }
    await writeFile(path.join(bundleRoot, human[0]!.sourcePath), "altered source");
    const rejected = run();
    assert.notEqual(rejected.status, 0);
    assert.match(rejected.stderr, /source differs from its retained digest/u);
    assert.equal((await readFile(curlLog, "utf8")).trimEnd().split("\n").length, human.length);
  } finally {
    await rm(temporary, { recursive: true, force: true });
  }
});

test("evaluation distribution has the closed healthy topology", async () => {
  const compose = await readFile(composePath, "utf8");

  for (const service of [
    "postgresql",
    "temporal",
    "platform-migrate",
    "bpmn-worker",
    "platform-api",
    "platform-recovery-worker",
  ]) {
    assert.match(compose, new RegExp(`^  ${service}:$`, "mu"));
  }
  assert.match(
    serviceBlock(compose, "platform-api"),
    /platform-migrate:\n\s+condition: service_completed_successfully/u,
  );
  // Its pages tell why the Worker is not ready, so it does not wait for that; that it depends on it at all has it stop first.
  assert.match(serviceBlock(compose, "platform-api"), /bpmn-worker:\n\s+condition: service_started/u);
  assert.match(
    serviceBlock(compose, "platform-recovery-worker"),
    /platform-migrate:\n\s+condition: service_completed_successfully/u,
  );
  assert.doesNotMatch(
    compose,
    /platform-migrate:\n\s+condition: service_started/u,
  );
  assert.match(compose, /^volumes:\n  postgresql-data:\n  temporal-data:$/mu);
  assert.match(
    serviceBlock(compose, "postgresql"),
    /postgresql-data:\/var\/lib\/postgresql/u,
  );
  assert.match(
    serviceBlock(compose, "temporal"),
    /temporal-data:\/var\/lib\/temporal/u,
  );
  assert.match(
    serviceBlock(compose, "temporal"),
    /chown temporal:temporal \/var\/lib\/temporal.*exec su temporal/su,
  );
  assert.match(
    serviceBlock(compose, "platform-api"),
    /^ {4}ports:\n(?: {6}#[^\n]*\n)*? {6}- "\$\{BPMN_EVALUATION_ADDRESS:-127\.0\.0\.1\}:\$\{BPMN_EVALUATION_PORT:-3000\}:3000"\n {4}[a-z]/mu,
    "without a sign-in only this computer reaches the page, unless somebody opens it on purpose",
  );
  assert.equal(compose.match(/^\s+ports:/gmu)?.length, 1, "no other service is published");
  assert.match(
    serviceBlock(compose, "platform-api"),
    /test: \["CMD", "node", "-e", "fetch\('http:\/\/127\.0\.0\.1:3000\/readyz'\)/u,
  );
  assert.match(
    serviceBlock(compose, "platform-api"),
    /PLATFORM_PUBLIC_ORIGIN: \$\{BPMN_EVALUATION_ORIGIN:-http:\/\/localhost:3000\}/u,
  );
  assert.match(serviceBlock(compose, "platform-api"), /^ {6}PLATFORM_IDENTITY: singleUser$/mu, "a shared server does not start without it");
  assert.match(
    serviceBlock(compose, "platform-api"),
    /PLATFORM_PROJECTION_MAX_AGE_MS: \$\{BPMN_EVALUATION_PROJECTION_MAX_AGE_MS:-30000\}/u,
  );
  assert.match(
    serviceBlock(compose, "platform-recovery-worker"),
    /PLATFORM_PROJECTION_REFRESH_AFTER_MS: \$\{BPMN_EVALUATION_PROJECTION_REFRESH_AFTER_MS:-5000\}/u,
  );
  assert.doesNotMatch(
    serviceBlock(compose, "platform-recovery-worker"),
    /PLATFORM_PROJECTION_MAX_AGE_MS/u,
  );
  assert.doesNotMatch(serviceBlock(compose, "temporal"), /^\s+ports:/mu);
});

test("no service's log can fill the disk that PostgreSQL and Temporal write to", async () => {
  const compose = await readFile(composePath, "utf8");
  assert.match(compose, /^x-logging: &logging\n {2}driver: json-file\n {2}options:\n {4}max-size: 10m\n {4}max-file: "5"$/mu);
  const services = compose.slice(compose.indexOf("\nservices:\n"), compose.indexOf("\nvolumes:\n"));
  const names = [...services.matchAll(/^ {2}(?<name>[a-z][a-z-]*):$/gmu)].map((match) => match.groups!.name!);
  assert.equal(names.length, 6);
  for (const name of names) assert.match(serviceBlock(compose, name), /^ {4}logging: \*logging$/mu, name);
});

test("the recovery Worker's health check fails before its start succeeded and while a family fails, and names the family", async () => {
  const block = serviceBlock(await readFile(composePath, "utf8"), "platform-recovery-worker");
  const [command, ...args] = (JSON.parse(/^ {6}test: (?<test>\[.+\])$/mu.exec(block)?.groups?.["test"] ?? "[]") as string[]).slice(1);
  assert.equal(command, "node");
  assert.match(block, /PLATFORM_RECOVERY_WORKER_HEALTH_FILE: \/tmp\//u);
  const directory = await mkdtemp(path.join(os.tmpdir(), "recovery-worker-health-"));
  const file = path.join(directory, "health");
  const check = () => spawnSync(process.execPath, args, { encoding: "utf8", env: { PLATFORM_RECOVERY_WORKER_HEALTH_FILE: file } });
  try {
    assert.equal(check().status, 1);
    await writeFile(file, "");
    assert.equal(check().status, 0);
    await writeFile(file, "work.audit cannot list or claim its items since 2026-12-29T10:00:00.000Z\n");
    const { status, stdout } = check();
    assert.equal(status, 1);
    assert.match(stdout, /^work\.audit cannot list or claim its items since 2026-/u);
  } finally {
    await rm(directory, { recursive: true, force: true });
  }
});

test("the API and the recovery Worker read one engine deployment, the repository's profile catalog", async () => {
  const compose = await readFile(composePath, "utf8");
  const anchor = /^x-engine-deployment: &engine-deployment '(?<json>[^'\n]+)'$/mu.exec(compose);
  assert.ok(anchor?.groups?.json, "compose.yaml must define the engine deployment once, as a YAML anchor");
  // The evaluation BPMN Worker, like a showcase Worker, serves every capability with its own effect handler, so
  // the showcase deployment is the expected value and profiles/ stays its only source.
  assert.deepEqual(JSON.parse(anchor.groups.json), showcaseEngineDeployment(),
    "compose.yaml's engine deployment is stale: run node scripts/compose-engine-deployment.ts --write");
  for (const service of ["platform-api", "platform-recovery-worker"]) {
    assert.match(serviceBlock(compose, service), /^ {6}PLATFORM_ENGINE_DEPLOYMENT_JSON: \*engine-deployment$/mu);
  }
});

test("runtime images contain only deployed production closures", async () => {
  const [dockerfile, dockerignore] = await Promise.all([
    readFile(dockerfilePath, "utf8"),
    readFile(dockerignorePath, "utf8"),
  ]);

  for (const target of [
    "platform-api",
    "platform-recovery-worker",
    "platform-migrate",
    "bpmn-worker",
  ]) {
    const stage = runtimeStage(dockerfile, target);
    assert.match(stage, /COPY --from=packager/u);
    assert.doesNotMatch(stage, /^COPY\s+\.\s/u);
    assert.doesNotMatch(stage, /(?:testkit|showcase|Kernel\/|runners\/cibseven|docs\/research)/u);
  }
  assert.match(dockerfile, /--config\.inject-workspace-packages=true/u);
  assert.match(
    dockerfile,
    /^# syntax=docker\/dockerfile:1\.7@sha256:a57df69d0ea827fb7266491f2813635de6f17269be881f696fbfdf2d83dda33e$/mu,
  );
  assert.match(dockerfile, /pnpm install --frozen-lockfile --prefer-offline/u);
  assert.doesNotMatch(dockerfile, /deploy .*--legacy/u);
  for (const ignored of [
    "Kernel",
    ".pnpm-store",
    ".uv-cache",
    "runners",
    "showcase",
    "docs/research",
    "**/test",
    "**/node_modules",
    "**/dist",
  ]) {
    assert.match(dockerignore, new RegExp(`^${escapeRegex(ignored)}$`, "mu"));
  }
});

test("every runtime target runs an entry that the package it deploys builds", async () => {
  const dockerfile = await readFile(dockerfilePath, "utf8");
  const root = fileURLToPath(new URL("..", import.meta.url));
  const packageDirectories = new Map<string, string>();
  for (const manifest of (await Promise.all(["packages", "platform"].map((workspace) => manifestPaths(path.join(root, workspace))))).flat()) {
    const name = (JSON.parse(await readFile(manifest, "utf8")) as { name?: string }).name;
    if (name !== undefined) packageDirectories.set(name, path.dirname(manifest));
  }
  const deployed = new Map([...dockerfile.matchAll(/--filter (?<name>@[\w./-]+) deploy --prod \/out\/(?<out>[\w-]+)$/gmu)]
    .map((match) => [match.groups!.out!, match.groups!.name!]));
  const builderFilters = [...dockerfile.matchAll(/--filter (?<name>@[\w./-]+)\.\.\. /gu)].map((match) => match.groups!.name!);
  for (const target of ["platform-api", "platform-recovery-worker", "platform-migrate", "bpmn-worker"]) {
    const stage = runtimeStage(dockerfile, target);
    const out = /^COPY --from=packager --chown=node:node \/out\/(?<out>[\w-]+)\/ /mu.exec(stage)?.groups?.out;
    assert.ok(out !== undefined, `${target} must copy one deployed closure`);
    const name = deployed.get(out);
    assert.ok(name !== undefined, `${target}: /out/${out} must be produced by a pnpm deploy`);
    assert.ok(builderFilters.includes(name), `${target}: the builder must build ${name} and its dependencies`);
    const directory = packageDirectories.get(name);
    assert.ok(directory !== undefined, `${target}: ${name} is not a workspace package`);
    const entry = /^(?:ENTRYPOINT|CMD) \["node", "dist\/(?<entry>[\w-]+)\.js"/mu.exec(stage)?.groups?.entry;
    assert.ok(entry !== undefined, `${target} must run one built entry`);
    await stat(path.join(directory, "src", `${entry}.ts`));
  }
});

test("the Worker and both platform processes serve one Task Queue", async () => {
  const compose = await readFile(composePath, "utf8");
  const queue = (service: string, variable: string): string | undefined =>
    new RegExp(`^ {6}${variable}: (\\S+)$`, "mu").exec(serviceBlock(compose, service))?.[1];
  const worker = queue("bpmn-worker", "BPMN_TEMPORAL_TASK_QUEUE");
  assert.ok(worker !== undefined);
  assert.equal(queue("platform-api", "PLATFORM_TEMPORAL_TASK_QUEUE"), worker);
  assert.equal(queue("platform-recovery-worker", "PLATFORM_TEMPORAL_TASK_QUEUE"), worker);
});

test("evaluation readiness and fresh setup share one explicitly selected Namespace", async () => {
  const [compose, dockerfile, launcher, workflow] = await Promise.all([
    readFile(composePath, "utf8"), readFile(dockerfilePath, "utf8"),
    readFile(publishedLauncherPath, "utf8"), readFile(workflowPath, "utf8"),
  ]);
  for (const service of ["bpmn-worker", "platform-api", "platform-recovery-worker"]) {
    assert.match(serviceBlock(compose, service), /(?:BPMN|PLATFORM)_TEMPORAL_NAMESPACE: \$\{BPMN_EVALUATION_NAMESPACE:-bpmn-evaluation\}/u);
  }
  assert.match(launcher, /^BPMN_EVALUATION_NAMESPACE=\$\{BPMN_EVALUATION_NAMESPACE:-bpmn-evaluation\}$/mu);
  // The development server makes this one by itself, as the health check before any setup relies on, and fresh setup refuses it.
  assert.match(serviceBlock(compose, "temporal"), /"describe", .*"--namespace", "default"/u);
  assert.match(serviceBlock(compose, "bpmn-worker"), /8080\/readyz/u);
  assert.match(runtimeStage(dockerfile, "bpmn-worker"), /ENTRYPOINT \["node", "dist\/evaluation-worker-main\.js"\]\nCMD \[\]/u);
  assert.match(launcher, /bpmn-lean-evaluation-published/u);
  assert.match(launcher, /export BPMN_EVALUATION_NAMESPACE/u);
  const prepare = launcher.slice(launcher.indexOf("  prepare)"), launcher.indexOf("  start)"));
  const start = launcher.slice(launcher.indexOf("  start)"), launcher.indexOf("  status)"));
  const command = "bpmn-worker initialize-fresh-namespace --retention-seconds 604800";
  assert.match(prepare, new RegExp(String.raw`compose up --no-build --pull never --wait temporal\n\s+compose run --rm --no-deps --pull never ${command}\n\s+compose up --no-build --pull never --wait`, "u"));
  assert.doesNotMatch(start, /initialize-fresh-namespace/u);
  // The hosted job runs what the README prints, on the Namespace a newcomer gets.
  assert.doesNotMatch(workflow, /BPMN_EVALUATION_NAMESPACE/u);
  const extraction = /^ {10}(?<line>commands="\$\(awk .*README\.md\)")\n {10}bash -euxc "\$\{commands:\?[^}]+\}"$/mu.exec(workflow)?.groups?.["line"];
  assert.ok(extraction !== undefined, "the workflow takes its commands from the README");
  const printed = spawnSync("bash", ["-c", `${extraction}; printf '%s' "$commands"`], { cwd: fileURLToPath(new URL("..", import.meta.url)), encoding: "utf8" });
  assert.deepEqual(printed.stdout.split("\n"), ["docker compose build", "docker compose up --no-build --wait temporal",
    `docker compose run --rm --no-deps ${command}`, "docker compose up --no-build --wait"], printed.stderr);
});

const walkthroughPath = new URL("../docs/BPM-PLATFORM-BROWSER-WALKTHROUGH.md", import.meta.url);

/** The reader the platform admits definitions with; its declarations come from `build:temporal-host`. */
async function sourceReader(): Promise<typeof import("../packages/bpmn-source/src/index.ts")> {
  return await import(new URL("../packages/bpmn-source/dist/index.js", import.meta.url).href).catch((cause: unknown) => {
    throw new Error("build @bpmn-lean/bpmn-source first (./scripts/pnpm.sh run build:temporal-host)", { cause });
  }) as typeof import("../packages/bpmn-source/src/index.ts");
}

type Descriptor = Readonly<{ protocol: string; operation: string }>;

const descriptorText = (descriptor: Descriptor): string => JSON.stringify([descriptor.protocol, descriptor.operation]);

/** The effect descriptors a program binds: the IL names an effect only by its binding's protocol and operation. */
function boundDescriptors(program: unknown): readonly Descriptor[] {
  const found = new Map<string, Descriptor>();
  JSON.stringify(program, (_key, value: unknown) => {
    if (typeof value === "object" && value !== null && "protocol" in value && "operation" in value) {
      const { protocol, operation } = value as { protocol: unknown; operation: unknown };
      if (typeof protocol === "string" && typeof operation === "string") found.set(descriptorText({ protocol, operation }), { protocol, operation });
    }
    return value;
  });
  return [...found.values()];
}

test("every effect descriptor an advertised model binds has a declared handler with its configured result", async () => {
  const projectRoot = fileURLToPath(new URL("..", import.meta.url));
  const [compose, workflow, walkthrough, catalog, reader] = await Promise.all([
    readFile(composePath, "utf8"), readFile(workflowPath, "utf8"), readFile(walkthroughPath, "utf8"),
    buildProcessShowcaseCatalog(projectRoot), sourceReader(),
  ]);
  const declaredText = /^ {6}BPMN_WORKER_EFFECTS_JSON: '(?<json>[^'\n]+)'$/mu.exec(serviceBlock(compose, "bpmn-worker"))?.groups?.["json"];
  assert.ok(declaredText !== undefined, "the bpmn-worker must declare its handlers in BPMN_WORKER_EFFECTS_JSON");
  const declared = new Map((JSON.parse(declaredText) as Array<Descriptor & { result: unknown }>)
    .map((effect) => [descriptorText(effect), effect]));

  // What the distribution advertises: every catalog showcase its web bundle lists (guided ones included, though this
  // host disables their preparation), the scenarios its published bundle ships, and those its walkthrough names.
  const bundled = [...(/cp -R (?<directories>(?:scenarios\/[a-z0-9-]+ )+)"\$bundle_root\/scenarios\/"/u.exec(workflow)?.groups?.["directories"] ?? "")
    .matchAll(/scenarios\/(?<name>[a-z0-9-]+)/gu)].map((match) => `scenarios/${match.groups!["name"]!}/process.bpmn`);
  const walked = [...walkthrough.matchAll(/scenarios\/(?<name>[a-z0-9-]+)\/process\.bpmn/gu)].map((match) => `scenarios/${match.groups!["name"]!}/process.bpmn`);
  const advertised = new Map<string, string>([
    ...catalog.filter((entry) => entry.showcase !== null).map((entry): [string, string] => [entry.sourcePath, entry.profile]),
    ...[...bundled, ...walked].map((source): [string, string] => [source, "bpmn-2.0.2"]),
  ]);
  assert.ok(bundled.length >= 3 && walked.length >= 2 && advertised.size >= 12, "the advertised model set must not be vacuous");

  const bound = new Map<string, string[]>();
  for (const [source, profile] of advertised) {
    // The platform reads under the profile's relations (`engine-api` `definition.ts`), which decide its parser warnings.
    const relations = (JSON.parse(await readFile(path.join(projectRoot, "profiles", profile, "profile.json"), "utf8")) as
      { bpmn: { relationships: string[] } }).bpmn.relationships;
    const read = await reader.readKernelProgram({
      bytes: new Uint8Array(await readFile(path.join(projectRoot, source))), overlay: null, profile,
      limits: { maxBytes: 1 << 20 },
    }, reader.kernelProfileOptions(relations));
    assert.equal(read.kind, "read", `${source} must be readable by the reader the platform uses`);
    if (read.kind !== "read") continue;
    for (const descriptor of boundDescriptors(read.program)) {
      bound.set(descriptorText(descriptor), [...bound.get(descriptorText(descriptor)) ?? [], source]);
    }
  }
  assert.ok(bound.size >= 3, "the advertised models must bind effects, or this guard sees nothing");
  for (const [descriptor, sources] of bound) {
    assert.ok(declared.has(descriptor), `${descriptor} is bound by ${sources.join(", ")} but BPMN_WORKER_EFFECTS_JSON declares no handler for it`);
  }

  // Each catalog showcase's neutral configuration states the result its descriptors answer with; the distribution
  // serves the same, so the showcase behaves as its description says.
  const examples = new Set(catalog.filter((entry) => entry.showcase !== null).map((entry) => entry.id));
  for (const selection of rcShowcases.filter(({ modelId }) => examples.has(modelId))) {
    const configuration = JSON.parse(await readFile(path.join(projectRoot, "examples/temporal-mvp", selection.configuration), "utf8")) as
      { effectHandlers?: Array<Descriptor & { result: unknown }> };
    for (const effect of configuration.effectHandlers ?? []) {
      assert.deepEqual(declared.get(descriptorText(effect))?.result, effect.result, `${selection.modelId}: ${effect.operation} answers differently from its configuration`);
    }
  }
});

test("PostgreSQL's health check leaves no process behind that could restart the server", async () => {
  const service = serviceBlock(await readFile(composePath, "utf8"), "postgresql");
  const [, own] = /^ {6}test: \["CMD", "pg_isready", "--timeout=(\d+)", "--username=bpmn_admin", "--dbname=postgres"\]$/mu.exec(service) ?? [];
  const [, allowed] = /^ {6}timeout: (\d+)s$/mu.exec(service) ?? [];
  assert.ok(Number(own) < Number(allowed), "it runs without a shell, not on the database that a restore renames, and ends by itself");
});

test("the BPMN Worker's health check allows for the Workflow bundle it builds first", async () => {
  const healthcheck = /healthcheck:\n(?<body>(?: {6}.*\n)+)/u.exec(serviceBlock(await readFile(composePath, "utf8"), "bpmn-worker"))?.groups?.["body"];
  assert.ok(healthcheck !== undefined);
  assert.match(healthcheck, /^ {6}start_period: (?:[3-9][0-9]|[1-9][0-9]{2,})s$/mu, "start_period must cover the measured bundle build with a margin");
});

test("the BPMN Worker and the recovery Worker can end themselves: neither is the first process of its container, and Docker starts them again", async () => {
  const compose = await readFile(composePath, "utf8");
  for (const service of ["bpmn-worker", "platform-recovery-worker"]) {
    assert.match(serviceBlock(compose, service), /^ {4}init: true$/mu, service);
    assert.match(serviceBlock(compose, service), /^ {4}restart: unless-stopped$/mu, service);
  }
  assert.doesNotMatch(await readFile(publishedComposePath, "utf8"), /^ {4}(?:init|restart):/mu, "the published stack keeps both");
});

test("the dispatch restarts every stack it brings up and requires its open work to survive", async () => {
  const workflow = await readFile(workflowPath, "utf8");
  const step = (name: string): string => {
    const block = workflow.split(`      - name: ${name}\n`)[1]?.split("\n      - name:")[0];
    assert.ok(block !== undefined, `missing workflow step ${name}`);
    return block;
  };
  const order = (names: readonly string[]): void => {
    const positions = names.map((name) => workflow.indexOf(`      - name: ${name}\n`));
    assert.ok(positions.every((position, index) => position >= 0 && (index === 0 || positions[index - 1]! < position)), `steps out of order: ${names.join(" < ")}`);
  };
  order([
    "Verify the public application origin", "Set up Node for the restart proofs",
    "Prove that a no-build, no-pull restart preserves open work", "Prove that an engine Worker that hangs ends itself and a Message still arrives",
    "Prove that the guide's commands bring back open work after both volumes are gone", "Show service state after failure", "Stop the evaluation distribution",
  ]);
  assert.match(step("Set up Node for the restart proofs"), /node-version-file: \.node-version/u);
  assert.match(step("Prove that a no-build, no-pull restart preserves open work"), /^ {8}run: node scripts\/evaluation-distribution-restart\.ts source$/mu);
  assert.match(step("Prove that the guide's commands bring back open work after both volumes are gone"), /^ {8}run: node scripts\/evaluation-distribution-restart\.ts restored$/mu);
  assert.match(step("Prove that an engine Worker that hangs ends itself and a Message still arrives"), /^ {8}run: node scripts\/evaluation-distribution-restart\.ts hung$/mu);
  assert.doesNotMatch(step("Prove that a no-build, no-pull restart preserves open work"), /^ {8}if:/mu, "the source stack is proven on every dispatch");
  order([
    "Prove anonymous zero-build startup from exact published digests",
    "Prove that a no-build, no-pull restart of the published bundle preserves open work",
    "Show published service state after failure", "Stop the published evaluation distribution",
  ]);
  const published = step("Prove that a no-build, no-pull restart of the published bundle preserves open work");
  assert.match(published, /^ {8}run: node scripts\/evaluation-distribution-restart\.ts published \.artifacts\/mue-evaluation-demo\/deploy\/evaluation\/demo$/mu);
  assert.equal(
    /^ {8}if: (.+)$/mu.exec(published)?.[1],
    /^ {8}if: (.+)$/mu.exec(step("Prove anonymous zero-build startup from exact published digests"))?.[1],
    "the published bundle is restarted exactly when it is started",
  );
});

test("project images carry fail-closed demo source provenance", async () => {
  const [compose, dockerfile] = await Promise.all([
    readFile(composePath, "utf8"),
    readFile(dockerfilePath, "utf8"),
  ]);

  assert.match(
    compose,
    /org\.opencontainers\.image\.revision: \$\{BPMN_EVALUATION_SOURCE_REVISION:-unbound\}/u,
  );
  assert.match(
    compose,
    /io\.bpmn-lean\.evaluation\.source-tree-sha256: \$\{BPMN_EVALUATION_SOURCE_TREE_SHA256:-unbound\}/u,
  );
  for (const service of [
    "platform-migrate",
    "bpmn-worker",
    "platform-api",
    "platform-recovery-worker",
  ]) {
    assert.match(serviceBlock(compose, service), /<<: \*project-build/u);
  }
  assert.match(
    dockerfile,
    /org\.opencontainers\.image\.source="https:\/\/github\.com\/mbackschat\/bpmn-lean-experiment"/u,
  );
  assert.match(
    dockerfile,
    /org\.opencontainers\.image\.revision="\$\{BPMN_EVALUATION_SOURCE_REVISION\}"/u,
  );
  assert.match(dockerfile, /^ENV BPMN_RELEASE_REVISION=\$\{BPMN_EVALUATION_SOURCE_REVISION\}$/mu, "what a program tells of itself is what its image's label says");
  assert.match(compose, /^ {2}args:\n {4}BPMN_EVALUATION_SOURCE_REVISION: \$\{BPMN_EVALUATION_SOURCE_REVISION:-unbound\}$/mu);
  assert.match(
    dockerfile,
    /io\.bpmn-lean\.evaluation\.source-tree-sha256="\$\{BPMN_EVALUATION_SOURCE_TREE_SHA256\}"/u,
  );
});

test("published demo bundle replaces every project build with one exact image", async () => {
  const compose = await readFile(publishedComposePath, "utf8");
  const imageVariables = new Map([
    ["platform-migrate", "BPMN_EVALUATION_PLATFORM_MIGRATE_IMAGE"],
    ["bpmn-worker", "BPMN_EVALUATION_BPMN_WORKER_IMAGE"],
    ["platform-api", "BPMN_EVALUATION_PLATFORM_API_IMAGE"],
    ["platform-recovery-worker", "BPMN_EVALUATION_PLATFORM_RECOVERY_WORKER_IMAGE"],
  ]);

  for (const [service, variable] of imageVariables) {
    const block = serviceBlock(compose, service);
    assert.match(
      block,
      new RegExp(
        `${escapeRegex(`image: \${${variable}:?`)}[^}]+${escapeRegex("}")}`,
        "u",
      ),
    );
    assert.match(block, /build: !reset null/u);
  }
  assert.doesNotMatch(compose, /:local/u);
});

test("published demo launcher needs Docker but can never build", async () => {
  const launcher = await readFile(publishedLauncherPath, "utf8");

  assert.match(launcher, /^#!\/bin\/sh$/mu);
  assert.doesNotMatch(launcher, /mue-preview-alpha-native/u);
  assert.match(launcher, /docker compose/u);
  assert.match(launcher, /--no-build/u);
  assert.match(launcher, /--pull never/u);
  assert.match(launcher, /prepare\)/u);
  assert.match(launcher, /start\)/u);
  assert.match(launcher, /status\)/u);
  assert.match(launcher, /stop\)/u);
  assert.match(launcher, /@sha256:\[0-9a-f\]\{64\}/u);
  assert.match(launcher, /prepared-human-showcases\.txt/u);
  assert.match(launcher, /shasum -a 256/u);
  assert.match(launcher, /api\/v1\/definitions\?sourceId=/u);
  assert.doesNotMatch(launcher, /^\. "\$environment_file"$/mu);
  assert.doesNotMatch(launcher, /(?:pnpm|npm|node|git|docker (?:compose )?build)/u);
});

test("evaluation workflow is manual or tagged and never routine", async () => {
  const workflow = await readFile(workflowPath, "utf8");

  assert.match(workflow, /^  workflow_dispatch:$/mu);
  assert.match(workflow, /^  push:\n    tags:\n      - "v\*"$/mu);
  assert.match(workflow, /if: github\.ref_type == 'tag'/u);
  assert.match(workflow, /root_version="\$\(jq -r \.version package\.json\)"/u);
  assert.match(workflow, /web_version="\$\(jq -r \.version platform\/apps\/web\/package\.json\)"/u);
  assert.match(workflow, /\[ "\$root_version" != "\$web_version" \] \|\| \[ "\$GITHUB_REF_NAME" != "v\$root_version" \]/u);
  assert.doesNotMatch(workflow, /^  pull_request:/mu);
  assert.doesNotMatch(workflow, /^    branches:/mu);
  assert.match(workflow, /runs-on: ubuntu-latest/u);
  assert.doesNotMatch(workflow, /macos-/u);
  assert.match(workflow, /^      refresh_walkthrough_screenshots:$/mu);
  assert.match(
    workflow,
    /run: \.\/scripts\/pnpm\.sh run walkthrough:screenshots:refresh/u,
  );
  assert.match(
    workflow,
    /path: docs\/assets\/bpm-platform-browser-walkthrough\//u,
  );
  assert.match(
    workflow,
    /uses: docker\/setup-qemu-action@99012661954931238ded8c8b007157a8430204e1 # v4\.4\.0/u,
  );
  assert.match(
    workflow,
    /uses: docker\/setup-buildx-action@f87e5991a6d7451dcb8d9637bfbc97413f497069 # v4\.4\.1/u,
  );
  assert.match(workflow, /--platform linux\/amd64,linux\/arm64/u);
  assert.match(workflow, /--tag "\$image:sha-\$GITHUB_SHA"/u);
  assert.match(workflow, /--provenance=mode=max/u);
  assert.match(workflow, /--sbom=true/u);
  assert.match(workflow, /--metadata-file "\$metadata_file"/u);
  assert.match(workflow, /containerimage\.digest/u);
  assert.match(
    workflow,
    /imagetools inspect "\$image:\$image_tag" --format '\{\{json \.Manifest\}\}'/u,
  );
  assert.match(workflow, /jq -er '\.digest'/u);
  assert.doesNotMatch(workflow, /imagetools inspect[^\n]+--raw[^\n]+sha256sum/u);
  assert.match(workflow, /published-images\.env/u);
  assert.match(workflow, /published-images\.compose\.yaml/u);
  assert.match(workflow, /cp docs\/BPM-PLATFORM-BROWSER-WALKTHROUGH\.md/u);
  assert.match(workflow, /scenarios\/expense-exception-review/u);
  assert.match(workflow, /write-evaluation-showcases\.ts/u);
  assert.match(workflow, /contents: write/u);
  assert.match(workflow, /gh release create/u);
  assert.match(workflow, /--verify-tag --prerelease/u);
  assert.doesNotMatch(workflow, /docs\/assets\/mue-preview-alpha-demo/u);
  assert.match(
    workflow,
    /\.artifacts\/mue-evaluation-demo\/deploy\/evaluation\/demo prepare/u,
  );
  assert.doesNotMatch(workflow, /mue-preview-alpha-demo|mue-preview-alpha-native/u);
  assert.match(workflow, /name: mue-evaluation-\$\{\{ github\.ref_type == 'tag' && github\.ref_name \|\| github\.sha \}\}/u);
});

test("manual evaluation respects publishing intent and prepares the publisher toolchain", async () => {
  const workflow = await readFile(workflowPath, "utf8");
  const enabled = (name: string, event: string, refType: string, refName: string, publish: boolean, screenshots: boolean): boolean => {
    const step = workflow.split(`      - name: ${name}\n`)[1]?.split("      - name:")[0];
    const condition = step?.match(/^        if: (.+)$/mu)?.[1];
    assert.ok(condition, `missing condition for ${name}`);
    return runInNewContext(condition, {
      github: { event_name: event, ref_type: refType, ref_name: refName },
      inputs: { publish_images: publish, refresh_walkthrough_screenshots: screenshots },
      startsWith: (value: string, prefix: string) => value.startsWith(prefix),
    }, { timeout: 1000 }) as boolean;
  };
  for (const event of ["push", "workflow_dispatch"]) {
    for (const [refType, refName] of [["branch", "main"], ["tag", "phase/mue-release-candidate"], ["tag", "v0.2.0-rc.1"]] as const) {
      if (event === "push" && !refName.startsWith("v")) continue;
      for (const publish of [false, true]) {
        for (const screenshots of [false, true]) {
          const context = [event, refType, refName, publish, screenshots] as const;
          const buildsBundle = enabled("Publish immutable multi-platform evaluation images and bundle", ...context);
          const releases = event === "push" || (publish && refName.startsWith("v"));
          for (const step of ["Verify release tag and displayed product version", "Publish qualified prerelease bundle"]) {
            assert.equal(enabled(step, ...context), releases, `${step}: ${JSON.stringify(context)}`);
          }
          if (buildsBundle) {
            for (const step of ["Resolve pinned toolchain versions", "Set up pnpm", "Set up Node"]) {
              assert.equal(enabled(step, ...context), true, `${step}: publisher needs pinned Node for its TypeScript bundle writer`);
            }
          }
          assert.equal(enabled("Install screenshot Chromium", ...context), event === "push" || screenshots);
        }
      }
    }
  }
});

test("migration and runtime database credentials stay separate", async () => {
  const roles = await readFile(postgresqlRolesPath, "utf8");

  assert.match(roles, /GRANT CREATE ON DATABASE bpmn_platform TO bpmn_migration;/u);
  assert.doesNotMatch(roles, /GRANT CREATE ON DATABASE bpmn_platform TO [^;]*bpmn_runtime/u);
  assert.match(
    roles,
    /GRANT SELECT, INSERT, UPDATE, DELETE ON TABLES TO bpmn_runtime;/u,
  );
  assert.match(roles, /IN SCHEMA bpmn_platform\n  GRANT USAGE, SELECT ON SEQUENCES TO bpmn_runtime;/u, "a deployment takes its place among the stored files from a sequence");
});

function serviceBlock(compose: string, service: string): string {
  const match = new RegExp(
    `^  ${escapeRegex(service)}:\n(?<body>(?: {4}.*(?:\\n|$))*)`,
    "mu",
  ).exec(compose);
  assert.ok(match?.groups?.body, `missing Compose service ${service}`);
  return match.groups.body;
}

function runtimeStage(dockerfile: string, target: string): string {
  const marker = `FROM runtime-base AS ${target}`;
  const start = dockerfile.indexOf(marker);
  assert.notEqual(start, -1, `missing Docker runtime target ${target}`);
  const next = dockerfile.indexOf("\nFROM ", start + marker.length);
  return dockerfile.slice(start, next === -1 ? undefined : next);
}

async function manifestPaths(directory: string): Promise<string[]> {
  const found: string[] = [];
  for (const entry of await readdir(directory, { withFileTypes: true })) {
    if (entry.isDirectory() && !["node_modules", "dist"].includes(entry.name)) {
      found.push(...await manifestPaths(path.join(directory, entry.name)));
    } else if (entry.isFile() && entry.name === "package.json") {
      found.push(path.join(directory, entry.name));
    }
  }
  return found;
}

function escapeRegex(value: string): string {
  return value.replace(/[.*+?^${}()|[\]\\]/gu, "\\$&");
}
