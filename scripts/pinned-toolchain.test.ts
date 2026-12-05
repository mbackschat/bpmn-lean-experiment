import assert from "node:assert/strict";
import { glob, readFile } from "node:fs/promises";
import path from "node:path";
import { test } from "node:test";
import { fileURLToPath } from "node:url";

import { runCommand } from "./run-command.ts";

const projectRoot = fileURLToPath(new URL("..", import.meta.url));

/**
 * Files that must derive both pins from the single owner rather than restate them.
 *
 * Each is asserted to reference `pinned-toolchain.sh`, because a consumer that stops
 * deriving is the regression this list exists to catch.
 */
const derivedConsumers = [
  "scripts/pnpm.sh",
  "scripts/doctor.sh",
] as const;

/** Prose that states the pins for contributors and therefore must state the current ones. */
const documentedPins = [
  "README.md",
  "docs/CONTRIBUTOR-SETUP-GUIDE.md",
  "docs/SOURCES.md",
] as const;

/**
 * Matches only pin phrasing — the version directly after the tool name, separated by
 * spaces, backticks, or `@`. Two exclusions are deliberate: a declared range such as
 * Node `>=20.3.0` is not a pin statement, and the lookbehind keeps a package whose
 * name merely ends in the tool name, such as `@types/node`, from being read as one.
 */
function pinnedVersions(text: string, tool: RegExp): readonly string[] {
  const pattern = new RegExp(
    `(?<![\\w/@-])${tool.source}[ \`@]+\`?(\\d+\\.\\d+\\.\\d+)`,
    "gu",
  );
  return [...text.matchAll(pattern)].map(([, version]) => version ?? "");
}

async function readProjectFile(relativePath: string): Promise<string> {
  return readFile(path.join(projectRoot, relativePath), "utf8");
}

type ManifestPins = Readonly<{
  node: string; pnpm: string; leanThreads: string; leanMemoryBrakeMib: string; leanCiThreads: string; leanCiMemoryBrakeMib: string;
  nodeMemoryBrakeMib: string; nodeCiMemoryBrakeMib: string;
}>;

async function ownerPins(): Promise<ManifestPins> {
  const manifest = JSON.parse(await readProjectFile("package.json")) as Readonly<{
    packageManager: string;
    engines: Readonly<Record<string, string>>;
    config: Readonly<Record<string, string>>;
  }>;
  const [manager, pnpmVersion] = manifest.packageManager.split("@");
  assert.equal(manager, "pnpm");
  assert.match(pnpmVersion ?? "", /^\d+\.\d+\.\d+$/u);
  assert.match(manifest.engines.node ?? "", /^\d+\.\d+\.\d+$/u);
  return {
    node: manifest.engines.node ?? "",
    pnpm: pnpmVersion ?? "",
    leanThreads: manifest.config.leanBuildThreads ?? "",
    leanMemoryBrakeMib: manifest.config.leanMemoryBrakeMiB ?? "",
    leanCiThreads: manifest.config.leanCiBuildThreads ?? "",
    leanCiMemoryBrakeMib: manifest.config.leanCiMemoryBrakeMiB ?? "",
    nodeMemoryBrakeMib: manifest.config.nodeMemoryBrakeMiB ?? "",
    nodeCiMemoryBrakeMib: manifest.config.nodeCiMemoryBrakeMiB ?? "",
  };
}

test("resolves the manifest pins for shell consumers", async () => {
  const pins = await ownerPins();
  const resolved = await runCommand("./scripts/pinned-toolchain.sh", [], {
    cwd: projectRoot,
    env: process.env,
    timeoutMs: 10_000,
  });

  // Locks the script's own manifest reader against a `package.json` shape change:
  // a second `"node"` key or a reordered `packageManager` would drift here first.
  assert.equal(
    resolved.stdout,
    `required_node_version=${pins.node}\n` +
      `required_pnpm_version=${pins.pnpm}\n` +
      `required_lean_build_threads=${pins.leanThreads}\n` +
      `required_lean_memory_brake_mib=${pins.leanMemoryBrakeMib}\n` +
      `required_lean_ci_build_threads=${pins.leanCiThreads}\n` +
      `required_lean_ci_memory_brake_mib=${pins.leanCiMemoryBrakeMib}\n` +
      `required_node_memory_brake_mib=${pins.nodeMemoryBrakeMib}\n` +
      `required_node_ci_memory_brake_mib=${pins.nodeCiMemoryBrakeMib}\n`,
  );
});

test("keeps every machine-readable pin copy on the owner's versions", async () => {
  const pins = await ownerPins();
  const manifest = JSON.parse(await readProjectFile("package.json")) as Readonly<{
    engines: Readonly<Record<string, string>>;
  }>;

  assert.equal(manifest.engines.pnpm, pins.pnpm);
  for (const nodeSelector of [".nvmrc", ".node-version"]) {
    assert.equal((await readProjectFile(nodeSelector)).trim(), pins.node);
  }
});

// Locks the owner's development-host bound (2026-10-25, docs/kernel/ENGINEERING-POLICY.md#local-loop): local Lean
// work stays within 5 GB, and the threads that Lake runs concurrently, each capped by the lakefile's `-M`, must
// fit below the brake with room left for Lake itself, so a full build stops at Lean's limit before the brake.
test("keeps concurrent local Lean processes below the brake and the brake within 5 GB", async () => {
  const pins = await ownerPins();
  const perProcessMib = Number(/^moreLeanArgs = \["-M(\d+)"\]$/mu.exec(await readProjectFile("lakefile.toml"))?.[1]);
  assert.ok(perProcessMib > 0, "the lakefile must cap every Lean process with -M");
  const brakeMib = Number(pins.leanMemoryBrakeMib);
  assert.ok(Number(pins.leanThreads) * perProcessMib < brakeMib);
  assert.ok(brakeMib <= Math.floor(5e9 / 2 ** 20));
});

// The brakes and thread pins, local and CI, change only by owner decision (docs/kernel/ENGINEERING-POLICY.md, the Lean
// and Node bullets). The figures are restated here, as `pipeline-budget.test.ts` restates its budget, so that a change shows
// as a guard edit in review and never as a silent manifest edit; the environment can only lower them (`memory-brake.test.ts`).
test("pins the Node and Lean memory-brake figures and the Lean thread pins, which only an owner decision changes", async () => {
  const pins = await ownerPins();
  assert.equal(pins.leanThreads, "2", "config.leanBuildThreads changed: a different local thread pin is an owner decision, edited here only with that approval");
  assert.equal(pins.leanCiThreads, "3", "config.leanCiBuildThreads changed: a different CI thread pin is an owner decision, edited here only with that approval");
  assert.equal(pins.leanCiMemoryBrakeMib, "12288", "config.leanCiMemoryBrakeMiB changed: a different CI Lean brake is an owner decision, edited here only with that approval");
  assert.equal(pins.nodeMemoryBrakeMib, "2048", "config.nodeMemoryBrakeMiB changed: a different Node brake is an owner decision, edited here only with that approval");
  assert.equal(pins.leanMemoryBrakeMib, "4768", "config.leanMemoryBrakeMiB changed: a different Lean brake is an owner decision, edited here only with that approval");
  assert.equal(pins.nodeCiMemoryBrakeMib, "12288", "config.nodeCiMemoryBrakeMiB changed: a different CI Node brake is an owner decision, edited here only with that approval");
});

test("derives the pins in every wrapper, doctor, and CI consumer", async () => {
  const pins = await ownerPins();
  const workflows: string[] = [];
  for await (const workflow of glob(".github/workflows/*.{yml,yaml}", { cwd: projectRoot })) {
    workflows.push(workflow);
  }
  assert.ok(workflows.length > 0, "no workflows checked for derived pins");

  for (const consumer of [...derivedConsumers, ...workflows]) {
    const text = await readProjectFile(consumer);
    assert.match(text, /pinned-toolchain\.sh/u, consumer);
    assert.deepEqual(pinnedVersions(text, /pnpm/u), [], consumer);
    assert.deepEqual(pinnedVersions(text, /[Nn]ode/u), [], consumer);
  }

  // Anti-vacuity: the regex must actually find the pins it is asked to compare, or
  // this guard would pass on prose that never mentions a version at all.
  for (const document of documentedPins) {
    const text = await readProjectFile(document);
    const statedPnpm = pinnedVersions(text, /pnpm/u);
    const statedNode = pinnedVersions(text, /[Nn]ode/u);
    assert.ok(statedPnpm.length > 0, `${document} states no pnpm pin`);
    assert.ok(statedNode.length > 0, `${document} states no Node pin`);
    assert.deepEqual(new Set(statedPnpm), new Set([pins.pnpm]), document);
    assert.deepEqual(new Set(statedNode), new Set([pins.node]), document);
  }
});

function assertEvaluationNodeImage(dockerfile: string, sources: string, nodeVersion: string): void {
  const image = /^ARG NODE_IMAGE=(node:(\d+\.\d+\.\d+)-[^@\s]+)@(sha256:[0-9a-f]{64})$/mu.exec(dockerfile);
  assert.ok(image, "the evaluation Node image must have an exact version and digest");
  const [, imageName, imageVersion, digest] = image;
  assert.ok(imageName && digest);
  assert.equal(imageVersion, nodeVersion);
  const provenance = sources.split("\n").find((line) => line.startsWith("| Evaluation Node base image |"));
  assert.ok(provenance, "the evaluation Node image must have recorded provenance");
  assert.ok(provenance.includes(imageName), "the documented Node image differs");
  assert.ok(provenance.includes(digest), "the documented Node image digest differs");
}

test("keeps the evaluation Node image on the runtime pin and recorded digest", async () => {
  const pins = await ownerPins();
  const [dockerfile, sources] = await Promise.all([
    readProjectFile("Dockerfile"),
    readProjectFile("docs/SOURCES.md"),
  ]);
  assertEvaluationNodeImage(dockerfile, sources, pins.node);
});

test("rejects a stale evaluation runtime or mismatched image provenance", () => {
  const digest = `sha256:${"a".repeat(64)}`;
  const dockerfile = `ARG NODE_IMAGE=node:26.10.0-bookworm-slim@${digest}`;
  const sources = `| Evaluation Node base image | node:26.10.0-bookworm-slim | ${digest} |`;
  assertEvaluationNodeImage(dockerfile, sources, "26.10.0");
  assert.throws(() => assertEvaluationNodeImage(dockerfile, sources, "24.18.0"));
  assert.throws(() => assertEvaluationNodeImage(dockerfile, sources.replace(digest, "different"), "26.10.0"));
  assert.throws(() => assertEvaluationNodeImage(dockerfile, sources.replace("26.10.0", "24.18.0"), "26.10.0"));
  assert.throws(() => assertEvaluationNodeImage(dockerfile.replace(`@${digest}`, ""), sources, "26.10.0"));
});
