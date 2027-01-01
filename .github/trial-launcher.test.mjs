// deploy/evaluation/demo as it stands in a bundle, with images built here. TRIAL_BUNDLE is the bundle's folder.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import path from "node:path";
import { test } from "node:test";

import { ask, outside, run } from "./trial-stack.mjs";

const folder = path.join(process.env.TRIAL_BUNDLE, "deploy/evaluation");
const launcher = path.join(folder, "demo");

async function startsForThisComputerAlone(command, settings) {
  const { status, text } = await run(launcher, [command], settings);
  assert.equal(status, 0, text.slice(-1_500));
  assert.match(text, /^LIVE_DEMO_READY origin=http:\/\/127\.0\.0\.1:3000$/mu);
  const { printed } = await run("docker", ["ps", "--filter", "label=com.docker.compose.service=platform-api", "--format", "{{.Ports}}"]);
  assert.equal(printed, "127.0.0.1:3000->3000/tcp");
  assert.equal((await ask("/readyz")).status, 200);
  assert.equal((await ask("/readyz", outside)).status, "ECONNREFUSED", `the page answers at ${outside}`);
  return text;
}

test("prepare starts a fresh stack with every prepared process", async () => {
  const wanted = readFileSync(path.join(folder, "prepared-human-showcases.txt"), "utf8").trim().split("\n").map((line) => line.split("|")[0]);
  const text = await startsForThisComputerAlone("prepare", {});
  assert.deepEqual([...text.matchAll(/^PREPARED_HUMAN_SHOWCASE model=(.+)$/gmu)].map(([, model]) => model), wanted);
  assert.ok(wanted.length > 0);
});

test("start with BPMN_EVALUATION_ADDRESS set to 127.0.0.1 in the shell", async () => {
  await startsForThisComputerAlone("start", { BPMN_EVALUATION_ADDRESS: "127.0.0.1" });
});

test("start does not open the page to others, though the shell says 0.0.0.0 for a stack of its own", async () => {
  await startsForThisComputerAlone("start", { BPMN_EVALUATION_ADDRESS: "0.0.0.0" });
});
