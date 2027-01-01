// The stack of compose.yaml after the commands of the README: who reaches it, and what /readyz says.
import assert from "node:assert/strict";
import { test } from "node:test";

import { ask, askUntil, outside, run } from "./trial-stack.mjs";

const compose = (args, settings) => run("docker", ["compose", ...args], settings);
const up = (settings) => compose(["up", "--no-build", "--pull", "never", "--wait"], settings);
const port = async () => (await compose(["port", "platform-api", "3000"])).printed;

async function closedToOthers() {
  assert.equal(await port(), "127.0.0.1:3000");
  assert.equal((await ask("/readyz")).status, 200);
  assert.equal((await ask("/readyz", outside)).status, "ECONNREFUSED", `the page answers at ${outside}`);
}

test("the page and the definitions answer, and no cache may keep the definitions", async () => {
  assert.equal((await ask("/")).status, 200);
  const definitions = await ask("/api/v1/definitions");
  assert.equal(definitions.status, 200);
  assert.match(String(definitions.cache), /no-store/u);
});

test("/readyz answers 200 without a body, to GET and to HEAD", async () => {
  for (const method of ["GET", "HEAD"]) {
    const { status, body } = await ask("/readyz", "127.0.0.1", method);
    assert.deepEqual({ method, status, body }, { method, status: 200, body: "" });
  }
});

test("the server takes everybody for its single user, and does not start without that word", async () => {
  const { person, isOperator, signIn } = JSON.parse((await ask("/api/v1/me")).body);
  assert.deepEqual({ person, isOperator, signIn }, { person: "demo-user", isOperator: true, signIn: { kind: "singleUser" } });
  const { status, text } = await run("timeout", ["60", "docker", "compose", "run", "--rm", "--no-deps", "--env", "PLATFORM_IDENTITY=", "platform-api"]);
  assert.equal(status, 1, text);
  assert.match(text, /PLATFORM_IDENTITY must be singleUser/u);
});

test("only this computer reaches the stack that was started without the variable", closedToOthers);

test("the same with BPMN_EVALUATION_ADDRESS set to 127.0.0.1 in the shell", async () => {
  assert.equal((await up({ BPMN_EVALUATION_ADDRESS: "127.0.0.1" })).status, 0);
  await closedToOthers();
});

// Without this one, a runner that never answers at its own address would make the two tests above green.
test("with 0.0.0.0 the other address answers, and a start without the variable closes it again", async () => {
  assert.equal((await up({ BPMN_EVALUATION_ADDRESS: "0.0.0.0" })).status, 0);
  assert.equal(await port(), "0.0.0.0:3000");
  assert.equal((await ask("/readyz", outside)).status, 200);
  assert.equal((await up()).status, 0);
  await closedToOthers();
});

test("without its database /readyz answers 503 without a body and says why in the log, the page still answers, and it is ready again afterwards", async () => {
  assert.equal((await compose(["stop", "postgresql"])).status, 0);
  try {
    const { status, body } = await askUntil(503, "/readyz");
    assert.deepEqual({ status, body }, { status: 503, body: "" });
    assert.equal((await ask("/")).status, 200);
    assert.match((await compose(["logs", "--no-color", "platform-api"])).text, /"family":"readiness"/u);
  } finally {
    assert.equal((await compose(["start", "postgresql"])).status, 0);
  }
  assert.equal((await askUntil(200, "/readyz")).status, 200);
  assert.equal((await up()).status, 0);
});
