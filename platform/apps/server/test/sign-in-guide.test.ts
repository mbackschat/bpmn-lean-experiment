/** What the sign-in guide prints, run as it stands: its checks against gateways that lack one line each, and its example against what the server reads. */
import assert from "node:assert/strict";
import { execFile } from "node:child_process";
import { mkdtemp, readFile, rm, writeFile } from "node:fs/promises";
import type { Server } from "node:http";
import type { AddressInfo } from "node:net";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";
import type { TestContext } from "node:test";
import { promisify } from "node:util";

import { unexpectedInternalFailure } from "@bpmn-lean/platform-contracts/testing";
import { OperationsAuthorizationPolicy, RequestActors } from "@bpmn-lean/platform-identity-policy";
import { InstanceWaitingStepsHttpRoutes } from "@bpmn-lean/platform-operate";

import { printedBlocks } from "../../../../scripts/backup-guide-commands.ts";
import { browserOf, guide, readPrintedCheck } from "../../../../scripts/sign-in-guide-check.ts";
import { gatewayHeaders, startSignInGateway, toldOf } from "../../../../scripts/sign-in-gateway.ts";
import type { GatewayMistake, Passed } from "../../../../scripts/sign-in-gateway.ts";

const { createPlatformHttpServerFromValidatedOrigin } = await import(new URL("../dist/http-adapter.js", import.meta.url).href) as typeof import("../src/http-adapter.ts");
const { validatePublicOrigin } = await import(new URL("../dist/public-origin.js", import.meta.url).href) as typeof import("../src/public-origin.ts");
const { GatewayGroupsFormat, gatewaySecretHeader, readGatewaySettings } = await import(new URL("../dist/gateway-settings.js", import.meta.url).href) as typeof import("../src/gateway-settings.ts");
const { createGatewaySignIn, createSingleUserSignIn } = await import(new URL("../dist/sign-in.js", import.meta.url).href) as typeof import("../src/sign-in.ts");
const { createMeRoute } = await import(new URL("../dist/me-route.js", import.meta.url).href) as typeof import("../src/me-route.ts");

const secret = "first-secret-0123456789-abcdefghijk";
const people = { "Jürgen Müller": [], anna: ["clerks"], olga: ["operators"] } as const;
const check = await readPrintedCheck();
const run = promisify(execFile);

type Setting = Readonly<{ mistake?: GatewayMistake; isSingleUser?: boolean; origin?: string }>;

/** A platform behind a gateway with `mistake`, as far as the checks of the guide reach: its adapter, its sign-in and two of its routes. */
async function installed(t: TestContext, { mistake = {}, isSingleUser = false, origin }: Setting = {}): Promise<Readonly<{ page: string; server: string }>> {
  let server: Server | null = null;
  const address = (): string => `http://127.0.0.1:${String((server!.address() as AddressInfo).port)}`;
  const gateway = await startSignInGateway({ server: address, secret, people, mistake });
  const publicOrigin = validatePublicOrigin(origin ?? gateway.origin);
  const [actors, authorization] = [new RequestActors(), new OperationsAuthorizationPolicy("operators")];
  const signIn = isSingleUser ? createSingleUserSignIn({ id: "demo-user", groups: [] }) : createGatewaySignIn({
    settings: { secrets: [secret], groupsFormat: GatewayGroupsFormat.Json, personHeader: gatewayHeaders.person, groupsHeader: gatewayHeaders.groups, signOutUrl: null },
    publicOrigin, reportRefused: () => undefined,
  });
  const waitingSteps = new InstanceWaitingStepsHttpRoutes({ actors, authorization, read: async () => null, reportInternalFailure: unexpectedInternalFailure });
  server = createPlatformHttpServerFromValidatedOrigin({
    publicOrigin, reportInternalFailure: unexpectedInternalFailure, reportUnreadable: () => undefined, answerLimitMs: 5_000, webBuild: "a-build",
    openRoutes: [async (request) => new URL(request.url).pathname === "/" ? new Response("the page") : null],
    personal: { signIn, actors, routes: [createMeRoute({ actors, authorization, signIn: signIn.told }), async (request) => await waitingSteps.handle(request)] },
  });
  const listening = server;
  await new Promise<void>((resolve) => { listening.listen(0, "127.0.0.1", resolve); });
  t.after(async () => {
    await gateway.close();
    listening.closeAllConnections();
    await new Promise((resolve) => { listening.close(resolve); });
  });
  return { page: gateway.origin, server: address() };
}

const checkedAs = async (t: TestContext, person: string, setting?: Setting): Promise<readonly string[]> => {
  const { page } = await installed(t, setting);
  return await check(browserOf(page, person));
};

const good = [
  `GOOD: The gateway does not let a visitor's own ${gatewayHeaders.secret} through.`,
  `GOOD: The gateway does not let a visitor's own ${gatewayHeaders.person} through. This counts only if your server reads that name.`,
  `GOOD: The gateway does not let a visitor's own ${gatewayHeaders.groups} through. This counts only if your server reads that name.`,
  "GOOD: The gateway passes Bpmn-Person and Bpmn-Web-Build of an answer on.",
  "GOOD: The gateway leaves Cache-Control as it is.",
  "GOOD: The gateway passes Origin on, and the platform knows this address.",
  "GOOD: The gateway passes Bpmn-Page-Person and 1146880 bytes on.",
  "GOOD: The gateway passes an address with special characters on as it came.",
];

test("a gateway that does everything gets GOOD in every line, and nothing that it says tells who asked", async (t) => {
  const lines = await checkedAs(t, "Jürgen Müller");
  assert.deepEqual(lines, good);
  assert.doesNotMatch(lines.join("\n"), new RegExp(`Jürgen|${secret}|signed-in`, "u"));
});

test("whoever has a group is told that the case without one was not checked", async (t) => {
  for (const person of ["anna", "olga"]) {
    assert.deepEqual(await checkedAs(t, person), good.toSpliced(3, 0,
      `NOT CHECKED: Whether the gateway sets ${gatewayHeaders.groups} for a person without a group. You have one: do this again as somebody who has none.`));
  }
});

const without = (passed: Passed, name: string): void => { passed.headers = passed.headers.filter(([each]) => each.toLowerCase() !== name.toLowerCase()); };
const visitors = (came: Passed, name: string): Passed["headers"] => came.headers.filter(([each]) => each.toLowerCase() === name.toLowerCase());
/** Sets its own header only where the visitor sent none. */
const keeping = (name: string): GatewayMistake => ({ request: (passed, came) => {
  if (visitors(came, name).length === 0) return;
  without(passed, name);
  passed.headers.push(...visitors(came, name));
} });
const replaced = (line: number, text: string): readonly string[] => good.with(line, text);
const { secret: Secret, person: Person, groups: Groups } = gatewayHeaders;
const believed = (name: string) => `WRONG: The gateway lets a visitor's own ${name} through, and the platform believed it.`;
const refused = (name: string) => `WRONG: The gateway lets a visitor's own ${name} through. The platform refused this one and may believe another.`;
const notNamed = (what: string) => [`WRONG: The web server in front of this platform ${what}. If signing in does not help, tell whoever runs the platform. Nothing else was checked.`];
const changesCharacters = "WRONG: The gateway changes special characters in an address.";
const asItCame = "Whether the gateway passes an address with special characters on as it came";
const readdressing = (change: (path: string) => string): GatewayMistake => ({ request: (passed) => { passed.path = change(passed.path); } });
const unclear = (what: string, answer: string) => `NOT CHECKED: ${what}. The answer was ${answer}.`;

for (const [name, setting, lines] of [
  ["leaves the secret out", { mistake: { request: (passed) => { without(passed, Secret); } } }, [`WRONG: The gateway sends no ${Secret}, a wrong one or two. Nothing else was checked.`]],
  ["names nobody", { mistake: { request: (passed) => { without(passed, Person); } } }, notNamed("does not say who you are in a form that can be read")],
  ["sends no groups header for a person without a group", { mistake: { request: (passed) => { without(passed, Groups); } } }, notNamed("does not say in a form that can be read which groups you belong to")],
  ["sends the groups in another form than the server expects", { mistake: { request: (passed) => { without(passed, Groups); passed.headers.push([Groups, "clerks"]); } } }, notNamed("does not say in a form that can be read which groups you belong to")],
  ["keeps a visitor's own secret", { mistake: keeping(Secret) }, replaced(0, refused(Secret))],
  ["keeps a visitor's own name", { mistake: keeping(Person) }, replaced(1, believed(Person))],
  ["keeps a visitor's own groups", { mistake: keeping(Groups) }, replaced(2, refused(Groups))],
  ["adds its own name to a visitor's", { mistake: { request: (passed, came) => { passed.headers.push(...visitors(came, Person)); } } }, replaced(1, refused(Person))],
  ["refuses a request with one of its headers by itself", { mistake: { request: (passed, came) => { if (visitors(came, Person).length > 0) passed.path = "/gone"; }, ownPage: (status) => status === 404 ? "no" : null } },
    [good[0]!, unclear(`Whether the gateway lets a visitor's own ${Person} through`, "404 and not one of the platform"), ...good.slice(2, 6), unclear("Whether the gateway passes Bpmn-Page-Person and 1146880 bytes on", "404 and not one of the platform"), good[7]!]],
  ["takes the platform's own headers out of answers", { mistake: { answer: (passed) => { passed.headers = passed.headers.filter(([each]) => !each.toLowerCase().startsWith("bpmn-")); } } }, replaced(3, "WRONG: The gateway takes Bpmn-Person and Bpmn-Web-Build out of answers.")],
  ["lets answers be stored", { mistake: { answer: (passed) => { without(passed, "Cache-Control"); } } }, replaced(4, "WRONG: The gateway changes Cache-Control.")],
  ["takes Origin away", { mistake: { request: (passed) => { without(passed, "Origin"); } } },
    [...good.slice(0, 5), "WRONG: Nothing was done: the web server in front of this platform does not pass the header Origin on.", unclear("Whether the gateway passes Bpmn-Page-Person and 1146880 bytes on", "403 forbidden"), good[7]!]],
  ["takes away everything by which a browser is known", { mistake: { request: (passed) => { without(passed, "Origin"); without(passed, "Sec-Fetch-Site"); } } },
    replaced(5, "WRONG: The gateway takes Origin out of requests, and the platform cannot tell a browser from a program.")],
  ["takes Bpmn-Page-Person away", { mistake: { request: (passed) => { without(passed, "Bpmn-Page-Person"); } } }, replaced(6, "WRONG: The gateway takes Bpmn-Page-Person out of requests.")],
  ["takes no more than 1 MB, as nginx by itself", { mistake: { largestBody: 1_048_576 } }, replaced(6, "WRONG: The gateway does not take 1146880 bytes.")],
  ["decodes the address", { mistake: readdressing((path) => path.replaceAll("%2F", "/")) }, replaced(7, changesCharacters)],
  ["decodes all of the address but the slash, as Apache without nocanon", { mistake: readdressing((path) => path.replaceAll(/%(?:3A|26|40|2C|2B)/gu, decodeURIComponent)) }, replaced(7, changesCharacters)],
  ["makes the letters of such codes small", { mistake: readdressing((path) => path.replaceAll(/%../gu, (code) => code.toLowerCase())) }, replaced(7, changesCharacters)],
  ["encodes the address a second time", { mistake: readdressing((path) => path.replaceAll("%", "%25")) }, replaced(7, "WRONG: The gateway writes the sign % in an address as %25.")],
  ["refuses an address that is no text by itself", { mistake: { request: (passed) => { if (passed.path.includes("%FF")) passed.path = "/gone"; }, ownPage: (status) => status === 404 ? "no" : null } },
    [...good.slice(0, 6), unclear("Whether the gateway passes Bpmn-Page-Person and 1146880 bytes on", "404 and not one of the platform"), unclear(asItCame, "404 and not one of the platform")]],
  ["replaces error answers by its own pages", { mistake: { ownPage: (status) => status >= 400 ? "<h1>Sorry</h1>" : null } },
    [...good.slice(0, 5), "WRONG: The gateway puts a page of its own in the place of the platform's words.", unclear("Whether the gateway passes Bpmn-Page-Person and 1146880 bytes on", "404 and not one of the platform"), unclear(asItCame, "403 and not one of the platform")]],
  ["stands in front of a server with another address", { origin: "https://elsewhere.example" },
    [...good.slice(0, 5), "WRONG: Nothing was done: the request comes from another address than the one this platform is set up for.", unclear("Whether the gateway passes Bpmn-Page-Person and 1146880 bytes on", "403 forbidden"), good[7]!]],
  ["stands in front of a server for one person", { isSingleUser: true }, ["WRONG: The platform does not listen to a gateway: PLATFORM_IDENTITY is singleUser. Nothing else was checked."]],
] as const satisfies readonly (readonly [string, Setting, readonly string[]])[]) {
  test(`the check in the browser tells of a gateway that ${name}`, async (t) => { assert.deepEqual(await checkedAs(t, "Jürgen Müller", setting), lines); });
}

test("a gateway that only makes the letters of such codes large does no harm and is not blamed", async (t) => {
  assert.deepEqual(await checkedAs(t, "Jürgen Müller", { mistake: readdressing((path) => path.replaceAll(/%../gu, (code) => code.toUpperCase())) }), good);
});

test("whoever is not signed in is told that nothing was checked", async (t) => {
  assert.deepEqual(await checkedAs(t, "nobody"), [unclear("Nothing was checked. Are you signed in", "401 and not one of the platform")]);
});

const [terminal] = await printedBlocks(guide, "From a terminal, without a sign-in");

/** What the commands of the guide print for the two addresses of an installation. */
async function fromTerminal({ page, server }: Readonly<{ page: string; server: string }>): Promise<readonly string[]> {
  const commands = terminal!.replace("PAGE=https://process.example", `PAGE=${page}`).replace("SERVER=http://127.0.0.1:3000", `SERVER=${server}`);
  assert.doesNotMatch(commands, /process\.example|:3000/u, "both addresses are the installation's");
  return (await run("sh", ["-euc", commands], { timeout: 20_000 })).stdout.trim().split("\n").map((line) => line.replace(/^.*: /u, ""));
}

test("the commands for the terminal tell a closed installation from one that is open", async (t) => {
  assert.deepEqual(await fromTerminal(await installed(t)), ["302", "401", "401", "401"]);
  const open = await installed(t, { isSingleUser: true });
  assert.deepEqual(await fromTerminal({ page: open.server, server: open.server }), ["200", "200", "200", "200"]);
});

test("the secret that the guide makes is one that the server takes", async (t) => {
  const directory = await mkdtemp(join(tmpdir(), "bpmn-lean-sign-in-guide-"));
  t.after(async () => { await rm(directory, { recursive: true, force: true }); });
  const [make] = await printedBlocks(guide, "1. Set the platform up");
  await run("sh", ["-euc", make!], { cwd: directory, timeout: 20_000 });
  const file = join(directory, "gateway-secret");
  const settings = { PLATFORM_GATEWAY_SECRET_FILE: file, PLATFORM_GATEWAY_GROUPS_FORMAT: "," };
  const [made] = readGatewaySettings(settings).secrets;
  await writeFile(file, `${made!}\n${secret}\n`);
  assert.deepEqual(readGatewaySettings(settings).secrets, [made, secret]);
});

test("the example for nginx sets each header that the server reads, and takes the largest deployment", async () => {
  const [example] = await printedBlocks(guide, "An example for nginx", "nginx");
  for (const name of [gatewaySecretHeader, gatewayHeaders.person, gatewayHeaders.groups]) assert.match(example!, new RegExp(`proxy_set_header ${name} `, "u"));
  assert.match(example!, /client_max_body_size 1146880;/u);
  assert.match(example!, /proxy_pass http:\/\/[^/]+;/u, "a path behind the port would change each address");
  assert.match(example!, /default\s+",";/u, "nginx drops a header without a value");
  const names = [...example!.matchAll(/^ {4}(\S+)\s+"[a-z,]+";$/gmu)].map(([, name]) => name).filter((name) => name !== "default");
  assert.deepEqual(names, ['"~^anna$"', '"~^olga$"'], "nginx would take Olga for olga, and the platform has them as two people");
});

test("the guide names every setting of a gateway and the headers that the gateway of these tests sends", async () => {
  const { gatewaySettingNames } = await import(new URL("../dist/gateway-settings.js", import.meta.url).href) as typeof import("../src/gateway-settings.ts");
  const text = await readFile(guide, "utf8");
  for (const name of [...gatewaySettingNames, ...toldOf(secret, "anna", []).map(([each]) => each)]) assert.ok(text.includes(`\`${name}\``), name);
});
