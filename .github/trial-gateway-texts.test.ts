/**
 * For one trial alone: the guide's texts for nginx and Compose, run as they are printed, with the nginx and the Docker that the runner of
 * GitHub already has. The workflow puts the file beside the server's tests, and the printed text and its files where nginx looks for them.
 */
import assert from "node:assert/strict";
import { execFile } from "node:child_process";
import { readFile, writeFile } from "node:fs/promises";
import type { Server } from "node:http";
import { after, before, test } from "node:test";
import { promisify } from "node:util";

import { unexpectedInternalFailure } from "@bpmn-lean/platform-contracts/testing";
import { OperationsAuthorizationPolicy, RequestActors } from "@bpmn-lean/platform-identity-policy";
import { InstanceWaitingStepsHttpRoutes } from "@bpmn-lean/platform-operate";

import { printedBlocks } from "../../../../scripts/backup-guide-commands.ts";
import { guide, readPrintedCheck } from "../../../../scripts/sign-in-guide-check.ts";
import type { BrowserFetch } from "../../../../scripts/sign-in-guide-check.ts";

const { createPlatformHttpServerFromValidatedOrigin } = await import(new URL("../dist/http-adapter.js", import.meta.url).href) as typeof import("../src/http-adapter.ts");
const { validatePublicOrigin } = await import(new URL("../dist/public-origin.js", import.meta.url).href) as typeof import("../src/public-origin.ts");
const { readGatewaySettings } = await import(new URL("../dist/gateway-settings.js", import.meta.url).href) as typeof import("../src/gateway-settings.ts");
const { createGatewaySignIn } = await import(new URL("../dist/sign-in.js", import.meta.url).href) as typeof import("../src/sign-in.ts");
const { createMeRoute } = await import(new URL("../dist/me-route.js", import.meta.url).href) as typeof import("../src/me-route.ts");

const run = promisify(execFile);
const page = "https://process.example";
const password = "password-of-the-trial";
let server: Server;

before(async () => {
  const publicOrigin = validatePublicOrigin(page);
  const [actors, authorization] = [new RequestActors(), new OperationsAuthorizationPolicy("operators")];
  const signIn = createGatewaySignIn({
    settings: readGatewaySettings({ PLATFORM_GATEWAY_SECRET_FILE: process.env.TRIAL_SECRET_FILE, PLATFORM_GATEWAY_GROUPS_FORMAT: "," }),
    publicOrigin, reportRefused: () => undefined,
  });
  const waitingSteps = new InstanceWaitingStepsHttpRoutes({ actors, authorization, read: async () => null, reportInternalFailure: unexpectedInternalFailure });
  server = createPlatformHttpServerFromValidatedOrigin({
    publicOrigin, reportInternalFailure: unexpectedInternalFailure, reportUnreadable: () => undefined, answerLimitMs: 5_000, webBuild: "a-build",
    openRoutes: [async (request) => new URL(request.url).pathname === "/" ? new Response("the page") : null],
    personal: { signIn, actors, routes: [createMeRoute({ actors, authorization, signIn: signIn.told }), async (request) => await waitingSteps.handle(request)] },
  });
  await new Promise<void>((resolve) => { server.listen(3000, "127.0.0.1", resolve); });
});
after(async () => {
  server.closeAllConnections();
  await new Promise((resolve) => { server.close(resolve); });
});

const browserOf = (person: string): BrowserFetch => async (path, options = {}) => {
  const headers = new Headers(options.headers);
  headers.set("authorization", `Basic ${Buffer.from(`${person}:${password}`).toString("base64")}`);
  if (!["GET", "HEAD"].includes(options.method ?? "GET")) headers.set("origin", page);
  return await fetch(new URL(path, page), { ...options, headers, signal: AbortSignal.timeout(20_000) });
};

test("the text for nginx gets GOOD in every line for somebody without a group, and all but the line on groups for an operator", async () => {
  const check = await readPrintedCheck();
  const nora = await check(browserOf("nora"));
  for (const line of nora) console.log(`READING nora: ${line}`);
  const olga = await check(browserOf("olga"));
  for (const line of olga) console.log(`READING olga: ${line}`);
  assert.deepEqual([nora.length, nora.filter((line) => !line.startsWith("GOOD: "))], [8, []]);
  assert.deepEqual(olga.filter((line) => !line.startsWith("GOOD: ")).map((line) => line.replace(/:.*$/u, "")), ["NOT CHECKED"]);
  const me = async (person: string): Promise<unknown> => {
    const { person: told, groups, isOperator } = await (await browserOf(person)("/api/v1/me")).json() as Readonly<Record<string, unknown>>;
    return [told, groups, isOperator];
  };
  assert.deepEqual([await me("nora"), await me("anna"), await me("olga")], [["nora", [], false], ["anna", ["clerks"], false], ["olga", ["clerks", "operators"], true]]);
});

test("the commands for a terminal say that nobody gets in without a sign-in", async () => {
  const text = (await printedBlocks(guide, "From a terminal, without a sign-in")).join("\n");
  const { stdout } = await run("bash", ["-c", text], { timeout: 30_000 });
  for (const line of stdout.trim().split("\n")) console.log(`READING ${line}`);
  assert.deepEqual(stdout.trim().split("\n").map((line) => line.slice(-3)), ["401", "401", "401", "401"]);
});

test("a large change that is refused early keeps the platform's words behind nginx", async () => {
  const counts: Record<string, number> = {};
  for (let round = 0; round < 100; round += 1) {
    const answer = await browserOf("nora")("/api/v1/check-of-the-gateway", { method: "POST", body: new Uint8Array(1_146_880) });
    await answer.arrayBuffer();
    counts[answer.status] = (counts[answer.status] ?? 0) + 1;
  }
  console.log(`READING 100 large changes refused early, by status: ${JSON.stringify(counts)}`);
  if (process.env.TRIAL_COUNTS_ONLY !== "yes") assert.deepEqual(counts, { 409: 100 });
});

test("Compose joins its text with the project's file, without the groups of the one person", { skip: process.env.TRIAL_COUNTS_ONLY === "yes" }, async () => {
  const [text] = await printedBlocks(guide, "With Compose", "yaml");
  const override = `${process.env.RUNNER_TEMP!}/compose.sign-in.yaml`;
  await writeFile(override, text!);
  const { stdout } = await run("docker", ["compose", "-f", "compose.yaml", "-f", override, "config", "--format", "json"], {
    cwd: new URL("../../../../", import.meta.url), env: { ...process.env, BPMN_EVALUATION_ORIGIN: page }, timeout: 60_000, maxBuffer: 4_194_304,
  });
  const { environment, volumes } = JSON.parse(stdout).services["platform-api"];
  const told = Object.entries(environment).filter(([name]) => /^PLATFORM_(?:IDENTITY|FAKE|GATEWAY|OPERATIONS|PUBLIC)/u.test(name));
  console.log(`READING Compose: ${JSON.stringify([told, volumes])}`);
  assert.deepEqual(Object.fromEntries(told), {
    PLATFORM_IDENTITY: "gateway", PLATFORM_OPERATIONS_GROUP_ID: "operators", PLATFORM_GATEWAY_GROUPS_FORMAT: ",", PLATFORM_GATEWAY_SECRET_FILE: "/run/gateway-secret", PLATFORM_PUBLIC_ORIGIN: page,
  });
  assert.equal(volumes.length, 1);
});
