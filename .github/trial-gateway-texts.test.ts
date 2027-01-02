/**
 * For one trial alone: the guide's text for nginx, run as it is printed, with the nginx that the runner of GitHub already has, and how long a
 * refused upload waits for the end of its answer behind it. The workflow puts the file beside the server's tests, and the printed text and its files where nginx looks for them.
 */
import assert from "node:assert/strict";
import type { Server } from "node:http";
import { after, before, test } from "node:test";

import { unexpectedInternalFailure } from "@bpmn-lean/platform-contracts/testing";
import { OperationsAuthorizationPolicy, RequestActors } from "@bpmn-lean/platform-identity-policy";
import { InstanceWaitingStepsHttpRoutes } from "@bpmn-lean/platform-operate";

import { readPrintedCheck } from "../../../../scripts/sign-in-guide-check.ts";
import type { BrowserFetch } from "../../../../scripts/sign-in-guide-check.ts";

const { createPlatformHttpServerFromValidatedOrigin } = await import(new URL("../dist/http-adapter.js", import.meta.url).href) as typeof import("../src/http-adapter.ts");
const { validatePublicOrigin } = await import(new URL("../dist/public-origin.js", import.meta.url).href) as typeof import("../src/public-origin.ts");
const { readGatewaySettings } = await import(new URL("../dist/gateway-settings.js", import.meta.url).href) as typeof import("../src/gateway-settings.ts");
const { createGatewaySignIn } = await import(new URL("../dist/sign-in.js", import.meta.url).href) as typeof import("../src/sign-in.ts");
const { createMeRoute } = await import(new URL("../dist/me-route.js", import.meta.url).href) as typeof import("../src/me-route.ts");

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

const isCountOnly = process.env.TRIAL_COUNTS_ONLY === "yes";

test("the text for nginx gets GOOD in every line for somebody without a group, and all but the line on groups for an operator", { skip: isCountOnly }, async () => {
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

/** The same text of the guide on a port of its own, which takes 9,000,000 bytes: an installation with a larger `PLATFORM_MAX_SOURCE_BYTES`. */
const larger = "https://process.example:8443";

for (const [size, address] of [[1_146_880, page], [8_000_000, larger]] as const) {
  test(`a refused upload of ${String(size)} bytes has the end of its answer within five seconds behind nginx, which itself waits for 60`, { timeout: 200_000 }, async () => {
    const answers: string[] = [];
    const times: number[] = [];
    for (let batch = 0; batch < (isCountOnly ? 1 : 4); batch += 1) await Promise.all(Array.from({ length: 5 }, async () => {
      const began = performance.now();
      let answer = "";
      try {
        const response = await fetch(new URL("/api/v1/check-of-the-gateway", address), {
          method: "POST", body: new Uint8Array(size), signal: AbortSignal.timeout(90_000),
          headers: { authorization: `Basic ${Buffer.from(`nora:${password}`).toString("base64")}`, origin: page },
        });
        answer = `head ${String(response.status)}`;
        answer += `, ${(await response.json() as { error: { code: string } }).error.code}`;
      } catch (error) {
        answer += `, then ${String(error)}`;
      }
      answers.push(answer);
      times.push(Math.round(performance.now() - began));
    }));
    const counts = Object.entries(Object.groupBy(answers, (answer) => answer)).map(([answer, all]) => `${String(all!.length)} times ${answer}`);
    times.sort((left, right) => left - right);
    console.log(`READING ${process.env.TRIAL_VERSION!}, ${String(size)} bytes: ${counts.join("; ")}; whole answer after ${String(times[0])} to ${String(times.at(-1))} ms, middle ${String(times[times.length >> 1])} ms`);
    if (isCountOnly) return;
    assert.deepEqual(new Set(answers), new Set(["head 409, personChanged"]));
    assert.ok(times.at(-1)! < 5_000);
  });
}
