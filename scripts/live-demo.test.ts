import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import test from "node:test";

import {
  inspectLiveDemo,
  prepareLiveDemo,
  startLiveDemo,
  stopLiveDemo,
} from "./live-demo.ts";
import type {
  LiveDemoBuildIdentity,
  LiveDemoCommandInvocation,
  LiveDemoImageProvenance,
  LiveDemoSession,
} from "./live-demo.ts";

const buildIdentity: LiveDemoBuildIdentity = Object.freeze({
  revision: "0123456789abcdef0123456789abcdef01234567",
  sourceTreeSha256: "89abcdef0123456789abcdef0123456789abcdef0123456789abcdef01234567",
});

const session: LiveDemoSession = Object.freeze({
  kind: "bpmnLeanLiveDemoSession",
  origin: "http://127.0.0.1:38121",
  port: 38121,
  projectName: "bpmn-lean-live-demo-native",
  sourceRevision: buildIdentity.revision,
  sourceTreeSha256: buildIdentity.sourceTreeSha256,
});

const applicationImages = Object.freeze([
  "bpmn-lean/evaluation-platform-migrate:local",
  "bpmn-lean/evaluation-bpmn-worker:local",
  "bpmn-lean/evaluation-platform-api:local",
  "bpmn-lean/evaluation-platform-recovery-worker:local",
]);

test("publishes the four demo lifecycle commands", async () => {
  const manifestSource = await readFile(new URL("../package.json", import.meta.url), "utf8");
  const manifest = JSON.parse(manifestSource) as Readonly<{
    scripts?: Readonly<Record<string, string>>;
  }>;

  assert.equal(manifest.scripts?.["demo:prepare"], "node scripts/live-demo.ts prepare");
  assert.equal(manifest.scripts?.["demo:start"], "node scripts/live-demo.ts start");
  assert.equal(manifest.scripts?.["demo:status"], "node scripts/live-demo.ts status");
  assert.equal(manifest.scripts?.["demo:stop"], "node scripts/live-demo.ts stop");
});

test("the demo opens its port where its session and its probe look for it, wherever this terminal opens another stack", async (t) => {
  const before = process.env["BPMN_EVALUATION_ADDRESS"];
  process.env["BPMN_EVALUATION_ADDRESS"] = "192.0.2.7";
  t.after(() => {
    if (before === undefined) delete process.env["BPMN_EVALUATION_ADDRESS"];
    else process.env["BPMN_EVALUATION_ADDRESS"] = before;
  });
  const addresses: unknown[] = [];
  await startLiveDemo({
    allocatePort: async () => session.port,
    resolveBuildIdentity: async () => buildIdentity,
    readImageProvenance: matchingImageProvenance,
    verifyFixtures: async () => {},
    run: async ({ environment }) => { addresses.push(environment["BPMN_EVALUATION_ADDRESS"]); },
    probe: async () => {},
    writeSession: async () => {},
    writeLine: () => {},
  });
  assert.deepEqual([...new Set(addresses)], [new URL(session.origin).hostname]);
});

test("prepares one fresh isolated evaluation stack and reports exact public demo inputs", async () => {
  const commands: LiveDemoCommandInvocation[] = [];
  const probes: string[] = [];
  const written: LiveDemoSession[] = [];
  const output: string[] = [];

  const prepared = await prepareLiveDemo({
    allocatePort: async () => session.port,
    resolveBuildIdentity: async () => buildIdentity,
    readImageProvenance: matchingImageProvenance,
    verifyFixtures: async () => {},
    run: async (invocation) => { commands.push(invocation); },
    probe: async (origin) => { probes.push(origin); },
    writeSession: async (value) => { written.push(value); },
    writeLine: (line) => { output.push(line); },
  });

  assert.deepEqual(prepared, session);
  assert.deepEqual(probes, [session.origin]);
  assert.deepEqual(written, [session]);
  assert.deepEqual(commands.map(({ command, args }) => ({ command, args })), [
    { command: "docker", args: ["info", "--format", "{{.ServerVersion}}"] },
    {
      command: "docker",
      args: ["compose", "--project-name", session.projectName, "down", "--volumes", "--remove-orphans"],
    },
    {
      command: "docker",
      args: ["compose", "--project-name", session.projectName, "build"],
    },
    {
      command: "docker",
      args: ["compose", "--project-name", session.projectName, "up", "--no-build", "--wait", "temporal"],
    },
    {
      command: "docker",
      args: ["compose", "--project-name", session.projectName, "run", "--rm", "--no-deps", "bpmn-worker", "initialize-fresh-namespace", "--retention-seconds", "604800"],
    },
    {
      command: "docker",
      args: ["compose", "--project-name", session.projectName, "up", "--no-build", "--wait"],
    },
  ]);
  for (const invocation of commands) {
    assert.equal(invocation.environment.BPMN_EVALUATION_ORIGIN, session.origin);
    assert.equal(invocation.environment.BPMN_EVALUATION_PORT, String(session.port));
    assert.equal(invocation.environment.BPMN_EVALUATION_NAMESPACE, "bpmn-evaluation");
    assert.equal(invocation.environment.BPMN_EVALUATION_SOURCE_REVISION, buildIdentity.revision);
    assert.equal(invocation.environment.BPMN_EVALUATION_SOURCE_TREE_SHA256, buildIdentity.sourceTreeSha256);
  }
  assert.equal(output.some((line) => line.includes("mode=prepared-online")), true);
  assert.equal(output.some((line) => line.includes("scenarios/expense-exception-review/process.bpmn")), true);
  assert.equal(output.some((line) => line.includes("scenarios/service-task-effect/process.bpmn")), true);
  assert.equal(output.some((line) => line.includes("demo:mue-headline")), true);
  assert.equal(output.some((line) => line.includes("demo:mue-preview-alpha")), true);
});

test("removes a partial isolated stack when public readiness fails", async () => {
  const commands: LiveDemoCommandInvocation[] = [];
  const failure = new Error("public origin unavailable");

  await assert.rejects(prepareLiveDemo({
    allocatePort: async () => session.port,
    resolveBuildIdentity: async () => buildIdentity,
    readImageProvenance: matchingImageProvenance,
    verifyFixtures: async () => {},
    run: async (invocation) => { commands.push(invocation); },
    probe: async () => { throw failure; },
    writeSession: async () => { throw new Error("a failed preparation must not publish a session"); },
    writeLine: () => {},
  }), failure);

  assert.equal(commands.length, 7);
  assert.deepEqual(commands.at(-1)?.args, [
    "compose",
    "--project-name",
    session.projectName,
    "down",
    "--volumes",
    "--remove-orphans",
  ]);
});

test("starts only commit-bound cached images without build or pull", async () => {
  const commands: LiveDemoCommandInvocation[] = [];
  const output: string[] = [];

  const started = await startLiveDemo({
    allocatePort: async () => session.port,
    resolveBuildIdentity: async () => buildIdentity,
    readImageProvenance: matchingImageProvenance,
    verifyFixtures: async () => {},
    run: async (invocation) => { commands.push(invocation); },
    probe: async () => {},
    writeSession: async () => {},
    writeLine: (line) => { output.push(line); },
  });

  assert.deepEqual(started, session);
  assert.deepEqual(commands.map(({ command, args }) => ({ command, args })), [
    { command: "docker", args: ["info", "--format", "{{.ServerVersion}}"] },
    {
      command: "docker",
      args: ["compose", "--project-name", session.projectName, "down", "--remove-orphans"],
    },
    {
      command: "docker",
      args: [
        "compose",
        "--project-name",
        session.projectName,
        "up",
        "--no-build",
        "--pull",
        "never",
        "--wait",
      ],
    },
  ]);
  assert.equal(output.some((line) => line.includes("mode=started-offline")), true);
  assert.ok(commands.every(({ args, environment }) =>
    !args.includes("initialize-fresh-namespace") && environment.BPMN_EVALUATION_NAMESPACE === "bpmn-evaluation"));
});

test("failed fresh enrollment prevents serving or publishing a demo session", async () => {
  const commands: LiveDemoCommandInvocation[] = [];
  const failure = new Error("NamespaceAlreadyExists");
  await assert.rejects(prepareLiveDemo({
    allocatePort: async () => session.port,
    resolveBuildIdentity: async () => buildIdentity,
    readImageProvenance: matchingImageProvenance,
    verifyFixtures: async () => {},
    run: async (invocation) => {
      commands.push(invocation);
      if (invocation.args.includes("initialize-fresh-namespace")) throw failure;
    },
    probe: async () => assert.fail("failed enrollment must not reach the API"),
    writeSession: async () => assert.fail("failed enrollment must not publish a session"),
    writeLine: () => {},
  }), failure);
  assert.equal(commands.filter(({ args }) => args.includes("up")).length, 1);
  assert.ok(commands.at(-1)?.args.includes("down"));
});

test("refuses a stale cached image before changing the Compose project", async () => {
  const commands: LiveDemoCommandInvocation[] = [];

  await assert.rejects(startLiveDemo({
    allocatePort: async () => session.port,
    resolveBuildIdentity: async () => buildIdentity,
    readImageProvenance: async (image) => ({
      image,
      sourceRevision: "ffffffffffffffffffffffffffffffffffffffff",
      sourceTreeSha256: buildIdentity.sourceTreeSha256,
    }),
    verifyFixtures: async () => {},
    run: async (invocation) => { commands.push(invocation); },
    writeLine: () => {},
  }), /does not match current committed source/u);

  assert.deepEqual(commands.map(({ args }) => args), [
    ["info", "--format", "{{.ServerVersion}}"],
  ]);
});

test("inspects and stops only the recorded demo project", async () => {
  const commands: LiveDemoCommandInvocation[] = [];
  const probes: string[] = [];
  let removed = false;
  const options = {
    readSession: async () => session,
    run: async (invocation: LiveDemoCommandInvocation) => { commands.push(invocation); },
    probe: async (origin: string) => { probes.push(origin); },
    removeSession: async () => { removed = true; },
    writeLine: () => {},
  };

  assert.deepEqual(await inspectLiveDemo(options), session);
  await stopLiveDemo(options);

  assert.deepEqual(probes, [session.origin]);
  assert.deepEqual(commands.map(({ args }) => args), [
    ["compose", "--project-name", session.projectName, "ps"],
    ["compose", "--project-name", session.projectName, "down", "--remove-orphans"],
  ]);
  assert.equal(commands[1]?.args.includes("--volumes"), false);
  assert.equal(removed, true);
});

async function matchingImageProvenance(image: string): Promise<LiveDemoImageProvenance> {
  assert.equal(applicationImages.includes(image), true);
  return {
    image,
    sourceRevision: buildIdentity.revision,
    sourceTreeSha256: buildIdentity.sourceTreeSha256,
  };
}
