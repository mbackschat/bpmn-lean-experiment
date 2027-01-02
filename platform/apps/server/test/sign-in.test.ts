/** What a server behind a gateway answers over HTTP: whom it believes, what stays open to everybody, and which changes it takes from a browser. */
import assert from "node:assert/strict";
import { request as sendNodeRequest } from "node:http";
import type { IncomingHttpHeaders, Server } from "node:http";
import { test } from "node:test";

import { FailureDiagnosis } from "@bpmn-lean/platform-contracts";
import { unexpectedInternalFailure } from "@bpmn-lean/platform-contracts/testing";
import { createFailureReporter } from "@bpmn-lean/platform-failure-log";
import { RequestActors } from "@bpmn-lean/platform-identity-policy";
import { ConnectionUse, connectionUse } from "@bpmn-lean/platform-postgresql-runtime";
import type { PlatformHttpRoute } from "@bpmn-lean/platform-server";

import type { SignIn } from "../src/sign-in.ts";

const { createPlatformHttpServerFromValidatedOrigin } = await import(new URL("../dist/http-adapter.js", import.meta.url).href) as typeof import("../src/http-adapter.ts");
const { validatePublicOrigin } = await import(new URL("../dist/public-origin.js", import.meta.url).href) as typeof import("../src/public-origin.ts");
const { GatewayGroupsFormat } = await import(new URL("../dist/gateway-settings.js", import.meta.url).href) as typeof import("../src/gateway-settings.ts");
const { createGatewaySignIn, createSingleUserSignIn } = await import(new URL("../dist/sign-in.js", import.meta.url).href) as typeof import("../src/sign-in.ts");

const origin = "https://process.example";
const secret = "first-secret-0123456789-abcdefghijk";

type Sent = Readonly<Record<string, string | readonly string[]>>;

/** The headers with which the gateway passes a request of `person` on. */
function from(person: string, ...groups: readonly string[]): Sent {
  return { "Bpmn-Gateway-Secret": secret, "Bpmn-Gateway-Person": Buffer.from(person, "utf8").toString("latin1"), "Bpmn-Gateway-Groups": JSON.stringify(groups) };
}

function gateway(report: ReturnType<typeof createFailureReporter> = () => undefined): SignIn {
  return createGatewaySignIn({
    settings: { secrets: [secret], groupsFormat: GatewayGroupsFormat.Json, personHeader: "Bpmn-Gateway-Person", groupsHeader: "Bpmn-Gateway-Groups", signOutUrl: null },
    publicOrigin: validatePublicOrigin(origin),
    reportRefused: (error) => { report("signIn", error); },
  });
}

/** A server whose closed routes are `route` alone, which is told who asks and when it is reached. */
async function serving(
  route: (actors: RequestActors, request: Request) => Promise<Response | null>,
  use: (ask: (path: string, options?: Readonly<{ method?: string; headers?: Sent; body?: string }>) => Promise<Answer>) => Promise<void>,
  { signIn = gateway(), openRoutes = [] }: Readonly<{ signIn?: SignIn; openRoutes?: readonly PlatformHttpRoute[] }> = {},
): Promise<void> {
  const actors = new RequestActors();
  const server = createPlatformHttpServerFromValidatedOrigin({
    publicOrigin: validatePublicOrigin(origin), reportInternalFailure: unexpectedInternalFailure, reportUnreadable: () => undefined, answerLimitMs: 5_000, webBuild: null, openRoutes,
    personal: { signIn, actors, routes: [async (request) => await route(actors, request)] },
  });
  await listening(server, async (port) => { await use(async (path, options = {}) => await ask(port, path, options)); });
}

type Answer = Readonly<{ status: number; headers: IncomingHttpHeaders; body: string }>;

const nobody = [401, { error: { code: "notSignedIn", message: "Nobody is signed in." } }];
const told = ({ status, body }: Answer): readonly unknown[] => [status, body === "" ? null : JSON.parse(body)];
const whoAsks = async (actors: RequestActors): Promise<Response> => Response.json(actors.resolveActor());

test("a route gets the person that the gateway names, the answer says whose it is, and no route sees the gateway's headers", async () => {
  let seen: readonly string[] = [];
  await serving(async (actors, request) => { seen = [...request.headers.keys()]; return await whoAsks(actors); }, async (ask) => {
    const answer = await ask("/api/v1/me", { headers: { ...from("Jürgen Müller", "reviewers"), "X-Kept": "yes" } });
    assert.deepEqual(told(answer), [200, { id: "Jürgen Müller", groups: ["reviewers"] }]);
    assert.equal(answer.headers["bpmn-person"], "J%C3%BCrgen%20M%C3%BCller");
    assert.equal(answer.headers["cache-control"], "no-store");
  });
  assert.ok(seen.includes("x-kept"));
  assert.deepEqual(seen.filter((name) => name.startsWith("bpmn-gateway")), []);
});

test("whatever somebody looks at takes the connections of looks, and what somebody does and the open addresses never wait for these", async () => {
  const route: PlatformHttpRoute = async (request) => new URL(request.url).pathname === "/open" ? new Response(connectionUse()) : null;
  await serving(async () => new Response(connectionUse()), async (ask) => {
    const headers = from("Ann", "reviewers");
    const uses = [await ask("/api/v1/tasks", { headers }), await ask("/api/v1/tasks", { headers, method: "POST", body: "{}" }), await ask("/open")];
    assert.deepEqual(uses.map(({ body }) => body), [ConnectionUse.Look, ConnectionUse.Action, ConnectionUse.Action]);
  }, { openRoutes: [route] });
});

test("without a believable person nothing is read or done, whatever the address and the method", async () => {
  let reached = 0;
  await serving(async () => { reached += 1; return new Response("done"); }, async (ask) => {
    const unnamed = (message: string) => [403, { error: { code: "personNotNamed", message } }];
    const who = unnamed("The web server in front of this platform does not say who you are in a form that can be read. If signing in does not help, tell whoever runs the platform.");
    const which = unnamed("The web server in front of this platform does not say in a form that can be read which groups you belong to. If signing in does not help, tell whoever runs the platform.");
    const twice = unnamed("The web server in front of this platform says twice who you are or which groups you belong to. If signing in does not help, tell whoever runs the platform.");
    const withoutGroups = Object.fromEntries(Object.entries(from("Anna")).filter(([name]) => name !== "Bpmn-Gateway-Groups"));
    const wrong: readonly (readonly [Sent, readonly unknown[]])[] = [
      [{}, nobody], [{ ...from("Anna"), "Bpmn-Gateway-Secret": "x".repeat(40) }, nobody], [{ ...from("Anna"), "Bpmn-Gateway-Secret": [secret, secret] }, nobody],
      [{ "Bpmn-Gateway-Person": ["Anna", "Bob"] }, nobody],
      [{ ...from("Anna"), "Bpmn-Gateway-Person": "demo-user" }, who], [{ ...from("Anna"), "Bpmn-Gateway-Groups": "operators" }, which], [withoutGroups, which],
      [{ ...from("Anna"), "Bpmn-Gateway-Person": ["Anna", "Bob"] }, twice],
    ];
    for (const [headers, refused] of wrong) for (const [method, path] of [["GET", "/api/v1/work/tasks"], ["GET", "/api/v1/unknown"], ["GET", "/%61pi/v1/me"], ["POST", "/"], ["PUT", "/api/v1/work/claims/a"]] as const) {
      const answer = await ask(path, { method, headers, ...(method === "GET" ? {} : { body: "{}" }) });
      assert.deepEqual(told(answer), refused, `${method} ${path} ${JSON.stringify(headers)}`);
      assert.deepEqual([answer.headers["cache-control"], answer.headers["bpmn-person"]], ["no-store", undefined]);
    }
    assert.equal((await ask("/api/v1/me", { method: "HEAD" })).status, 401);
  });
  assert.equal(reached, 0);
});

test("only the open routes answer everybody, and a signed-in person gets 'not found' where nothing is", async () => {
  const open: PlatformHttpRoute = async (request) => new URL(request.url).pathname === "/readyz" && request.method === "GET" ? new Response(null, { status: 200 }) : null;
  await serving(async () => null, async (ask) => {
    assert.equal((await ask("/readyz")).status, 200);
    assert.deepEqual(told(await ask("/readyz", { method: "POST", body: "" })), nobody);
    assert.deepEqual(told(await ask("/readyz/")), nobody);
    const answer = await ask("/api/v1/unknown", { headers: from("Anna") });
    assert.deepEqual([answer.status, answer.headers["bpmn-person"]], [404, "Anna"]);
  }, { openRoutes: [open] });
});

for (const [name, headers, answer] of [
  ["a browser on the page of the person", { Origin: origin, "Bpmn-Page-Person": "Anna%20B" }, "done"],
  ["a program, which sends neither", {}, "done"],
  ["a program that says for whom it works", { "Bpmn-Page-Person": "Anna%20B" }, "done"],
  ["a browser on a page of another address", { Origin: "https://elsewhere.example", "Bpmn-Page-Person": "Anna%20B" }, "forbidden"],
  ["a browser that hides its page's address", { Origin: "null", "Bpmn-Page-Person": "Anna%20B" }, "forbidden"],
  ["a browser with two addresses", { Origin: [origin, origin], "Bpmn-Page-Person": "Anna%20B" }, "forbidden"],
  ["a browser whose page's address the gateway took away", { "Sec-Fetch-Site": "same-origin", "Bpmn-Page-Person": "Anna%20B" }, "forbidden"],
  ["a browser without the name of its page's person", { Origin: origin }, "personChanged"],
  ["a browser on the page of somebody else", { Origin: origin, "Bpmn-Page-Person": "Bob" }, "personChanged"],
  ["a browser with two names of its page's person", { Origin: origin, "Bpmn-Page-Person": ["Anna%20B", "Anna%20B"] }, "personChanged"],
  ["a program for somebody else", { "Bpmn-Page-Person": "Bob" }, "personChanged"],
] as const) {
  test(`a change of ${name} is ${answer === "done" ? "done" : `refused as ${answer}`}, and every look is allowed`, async () => {
    let changes = 0;
    await serving(async (actors, request) => { if (request.method === "GET") return await whoAsks(actors); changes += 1; return new Response(null, { status: 204 }); }, async (ask) => {
      for (const method of ["POST", "PUT", "DELETE", "PATCH"]) {
        const changed = await ask("/api/v1/definitions", { method, headers: { ...from("Anna B"), ...headers }, body: "{}" });
        assert.equal(changed.headers["bpmn-person"], "Anna%20B");
        if (answer === "done") assert.equal(changed.status, 204);
        else assert.deepEqual([changed.status, (JSON.parse(changed.body) as { error: { code: string } }).error.code], [answer === "forbidden" ? 403 : 409, answer]);
      }
      assert.equal((await ask("/api/v1/definitions", { headers: { ...from("Anna B"), ...headers } })).status, 200);
    });
    assert.equal(changes, answer === "done" ? 4 : 0);
  });
}

test("two persons at once each get their own answer, also where one waits long, and what is left running acts as nobody", async () => {
  const [annaIsIn, annaMayGo, later] = [Promise.withResolvers<void>(), Promise.withResolvers<void>(), Promise.withResolvers<void>()];
  const late: Promise<unknown>[] = [];
  await serving(async (actors) => {
    const before = actors.resolveActor().id;
    late.push(later.promise.then(() => actors.resolveActor().id));
    if (before === "Anna") { annaIsIn.resolve(); await annaMayGo.promise; }
    return Response.json([before, actors.resolveActor().id]);
  }, async (ask) => {
    const anna = ask("/api/v1/me", { headers: from("Anna") });
    await annaIsIn.promise;
    const bob = await ask("/api/v1/me", { headers: from("Bob") });
    assert.deepEqual([JSON.parse(bob.body), bob.headers["bpmn-person"]], [["Bob", "Bob"], "Bob"]);
    annaMayGo.resolve();
    const { body, headers } = await anna;
    assert.deepEqual([JSON.parse(body), headers["bpmn-person"]], [["Anna", "Anna"], "Anna"]);
  });
  later.resolve();
  assert.deepEqual((await Promise.allSettled(late)).map((each) => each.status === "rejected" && (each.reason as Error).name), ["NoActorError", "NoActorError"]);
});

test("the log has one line in five minutes for each kind of refusal, with how many came since, and no value of a header", async () => {
  const lines: string[] = [];
  const clock = { now: 0 };
  const report = createFailureReporter("serviceFailure", { writeLine: (line) => { lines.push(line); }, now: () => clock.now });
  await serving(async () => assert.fail("nobody is believed"), async (ask) => {
    const marker = "PRIVATE204";
    const kinds: readonly Sent[] = [
      { ...from(marker), "Bpmn-Gateway-Secret": marker }, { ...from("x"), "Bpmn-Gateway-Person": `${marker}\u00fc` },
      { ...from(marker), "Bpmn-Gateway-Groups": marker }, { ...from(marker), "Bpmn-Gateway-Person": [marker, marker] },
    ];
    for (let round = 0; round < 3; round += 1) for (const headers of kinds) await ask(`/api/v1/work/tasks?find=${marker}`, { headers });
    const read = () => lines.splice(0).map((line) => { assert.ok(!line.includes(marker), line); return JSON.parse(line) as Readonly<{ family: string; repeated?: number; error: Readonly<{ message: string }> }>; });
    const expected = [FailureDiagnosis.SignInSecret, FailureDiagnosis.SignInPerson, FailureDiagnosis.SignInGroups, FailureDiagnosis.SignInTwice];
    assert.deepEqual(read().map(({ family, repeated, error }) => [family, repeated, error.message]), expected.map((message) => ["signIn", undefined, message]));
    clock.now = 5 * 60_000;
    for (const headers of kinds) await ask("/api/v1/work/tasks", { headers });
    assert.deepEqual(read().map(({ repeated }) => repeated), [2, 2, 2, 2]);
  }, { signIn: gateway(report) });
});

test("a server for one person takes whoever asks as that person, whatever the headers say", async () => {
  await serving(whoAsks, async (ask) => {
    for (const headers of [{}, from("Anna", "operators"), { Origin: "https://elsewhere.example" }]) for (const method of ["GET", "POST"]) {
      const answer = await ask("/api/v1/me", { method, headers });
      assert.deepEqual([told(answer), answer.headers["bpmn-person"]], [[200, { id: "demo-user", groups: ["reviewers"] }], "demo-user"]);
    }
  }, { signIn: createSingleUserSignIn({ id: "demo-user", groups: ["reviewers"] }) });
});

async function listening(server: Server, use: (port: number) => Promise<void>): Promise<void> {
  await new Promise<void>((resolve) => { server.listen(0, "127.0.0.1", resolve); });
  try {
    const address = server.address();
    assert.ok(address !== null && typeof address === "object");
    await use(address.port);
  } finally {
    server.closeAllConnections();
    await new Promise<void>((resolve) => { server.close(() => { resolve(); }); });
  }
}

/** Not `fetch`, which joins a header that is sent twice. */
async function ask(port: number, path: string, { method = "GET", headers = {}, body }: Readonly<{ method?: string; headers?: Sent; body?: string }>): Promise<Answer> {
  return await new Promise((resolve, reject) => {
    const sent = Object.fromEntries(Object.entries(headers).map(([name, value]) => [name, typeof value === "string" ? value : [...value]]));
    const request = sendNodeRequest({ host: "127.0.0.1", port, method, path, headers: { ...sent, Connection: "close", ...(body === undefined ? {} : { "Content-Length": Buffer.byteLength(body) }) }, signal: AbortSignal.timeout(5_000) }, (response) => {
      const parts: Buffer[] = [];
      response.on("data", (part: Buffer) => parts.push(part)).on("error", reject)
        .on("end", () => { resolve({ status: response.statusCode!, headers: response.headers, body: Buffer.concat(parts).toString("utf8") }); });
    });
    request.on("error", reject).end(body);
  });
}
