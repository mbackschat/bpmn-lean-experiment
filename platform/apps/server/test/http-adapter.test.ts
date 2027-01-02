import assert from "node:assert/strict";
import { once } from "node:events";
import { request as sendNodeRequest } from "node:http";
import type { Server } from "node:http";
import { connect } from "node:net";
import type { Socket } from "node:net";
import { test } from "node:test";
import { setTimeout as delay } from "node:timers/promises";

import {
  createPlatformHttpServer,
} from "@bpmn-lean/platform-server";
import {
  OperatorAuditExportHttpRoutes,
} from "@bpmn-lean/platform-operate";
import {
  OperationsAuthorizationDecision,
} from "@bpmn-lean/platform-identity-policy";
import { FailureDiagnosis, isRequestBrokenOff, reportInternalFailure } from "@bpmn-lean/platform-contracts";
import {
  recordingInternalFailures,
  unexpectedInternalFailure,
} from "@bpmn-lean/platform-contracts/testing";

test("uses configured public origin instead of an untrusted Host header", async () => {
  let routedUrl = "";
  const server = createPlatformHttpServer({
    publicOrigin: "https://public.example:8443",
    reportInternalFailure: unexpectedInternalFailure,
    routes: [async (request) => {
      routedUrl = request.url;
      return new Response("ok");
    }],
  });

  await withListeningServer(server, async (port) => {
    const response = await nodeRequest(port, {
      path: "/definitions?active=true",
      headers: { Host: "attacker.invalid:9999" },
    });
    assert.equal(response.status, 200);
  });

  assert.equal(
    routedUrl,
    "https://public.example:8443/definitions?active=true",
  );
});

test("preserves request method, headers, and streamed body", async () => {
  const body = "<definition>streamed</definition>";
  const server = createPlatformHttpServer({
    publicOrigin: "http://public.example",
    reportInternalFailure: unexpectedInternalFailure,
    routes: [async (request) => {
      assert.equal(request.method, "POST");
      assert.equal(request.headers.get("content-type"), "application/xml");
      assert.equal(request.headers.get("x-correlation-id"), "correlation-1");
      assert.equal(await request.text(), body);
      return new Response(null, { status: 204 });
    }],
  });

  await withListeningServer(server, async (port) => {
    const response = await nodeRequest(port, {
      method: "POST",
      path: "/api/v1/definitions",
      headers: {
        "Content-Type": "application/xml",
        "X-Correlation-Id": "correlation-1",
      },
      body,
    });
    assert.equal(response.status, 204);
    assert.equal(response.body, "");
  });
});

test("preserves transfer framing so a bodyless operator-audit GET rejects before protected work", async () => {
  let registrations = 0;
  let exports = 0;
  const operatorAudit = new OperatorAuditExportHttpRoutes({
    actors: {
      resolveActor: () => ({ id: "operator-1", groups: ["operators"] }),
    },
    authorization: {
      decide: () => OperationsAuthorizationDecision.Permitted,
    },
    registrations: {
      getConfirmed: async () => {
        registrations += 1;
        return null;
      },
    },
    exports: {
      create: async () => {
        exports += 1;
        return new Uint8Array();
      },
    },
    reportInternalFailure: unexpectedInternalFailure,
  });
  const server = createPlatformHttpServer({
    publicOrigin: "http://public.example",
    reportInternalFailure: unexpectedInternalFailure,
    routes: [(request) => operatorAudit.handle(request)],
  });

  await withListeningServer(server, async (port) => {
    const response = await nodeRequest(port, {
      path: "/api/v1/process-instances/Instance_1/operator-audit/export",
      headers: { "Transfer-Encoding": "chunked" },
      body: "x",
    });
    assert.equal(response.status, 400);
  });
  assert.equal(registrations, 0);
  assert.equal(exports, 0);
});

test("dispatches in declared order and stops after the first response", async () => {
  const visits: string[] = [];
  const server = createPlatformHttpServer({
    publicOrigin: "http://public.example",
    reportInternalFailure: unexpectedInternalFailure,
    routes: [
      async () => {
        visits.push("first");
        return new Response("handled", { status: 202 });
      },
      async () => {
        visits.push("second");
        throw new Error("must not run");
      },
    ],
  });

  await withListeningServer(server, async (port) => {
    const response = await nodeRequest(port, { path: "/handled" });
    assert.equal(response.status, 202);
    assert.equal(response.body, "handled");
  });
  assert.deepEqual(visits, ["first"]);
});

test("returns closed generic errors for unknown routes and route exceptions", async () => {
  const notFoundServer = createPlatformHttpServer({
    publicOrigin: "http://public.example",
    reportInternalFailure: unexpectedInternalFailure,
    routes: [async () => null],
  });
  await withListeningServer(notFoundServer, async (port) => {
    const response = await nodeRequest(port, { path: "/unknown" });
    assert.equal(response.status, 404);
    assert.equal(
      response.headers["content-type"],
      "application/json; charset=utf-8",
    );
    assert.deepEqual(JSON.parse(response.body), {
      error: { code: "notFound", message: "Resource not found." },
    });
  });

  const routeFailure = new Error("private database credentials");
  const recorded = recordingInternalFailures();
  const failingServer = createPlatformHttpServer({
    publicOrigin: "http://public.example",
    routes: [async () => {
      throw routeFailure;
    }],
    reportInternalFailure: recorded.reporter,
  });
  await withListeningServer(failingServer, async (port) => {
    const response = await nodeRequest(port, { path: "/failing?secret=1" });
    assert.equal(response.status, 500);
    assert.equal(
      response.headers["content-type"],
      "application/json; charset=utf-8",
    );
    assert.deepEqual(JSON.parse(response.body), {
      error: { code: "internalFailure", message: "Internal server error." },
    });
    assert.doesNotMatch(response.body, /credentials/u);
  });
  assert.deepEqual(recorded.reports, [{
    route: "PlatformHttpServer",
    method: "GET",
    path: "/failing",
    error: routeFailure,
  }]);
});

test("nobody may keep an answer whose route says nothing about it, a failure and an unknown address neither", async () => {
  const server = createPlatformHttpServer({
    publicOrigin: "http://public.example",
    reportInternalFailure: () => undefined,
    routes: [async (request) => {
      switch (new URL(request.url).pathname) {
        case "/told": return new Response("{}");
        case "/kept": return new Response("file", { headers: { "cache-control": "public, max-age=31536000, immutable" } });
        case "/failing": throw new Error("no database");
        default: return null;
      }
    }],
  });
  await withListeningServer(server, async (port) => {
    const answers = [];
    for (const [method, path] of [["GET", "/told"], ["HEAD", "/told"], ["POST", "/told"], ["GET", "/unknown"], ["GET", "/failing"], ["GET", "/kept"]] as const) {
      const { status, headers } = await nodeRequest(port, { method, path });
      answers.push([method, path, status, headers["cache-control"]]);
    }
    assert.deepEqual(answers, [
      ["GET", "/told", 200, "no-store"], ["HEAD", "/told", 200, "no-store"], ["POST", "/told", 200, "no-store"],
      ["GET", "/unknown", 404, "no-store"], ["GET", "/failing", 500, "no-store"],
      ["GET", "/kept", 200, "public, max-age=31536000, immutable"],
    ]);
  });
});

test("a request that cannot be read is refused as the sender's fault, and its address and method reach no log", async () => {
  const unreadable: unknown[] = [];
  const server = createPlatformHttpServer({
    publicOrigin: "http://public.example",
    routes: [async () => assert.fail("no route may see it")],
    reportInternalFailure: unexpectedInternalFailure,
    reportUnreadable: (error) => { unreadable.push(error.message); },
  });
  const marker = "PRIVATE204";
  await withListeningServer(server, async (port) => {
    for (const [method, path, status, code] of [
      ["PUT", `//${marker}/target?secret=1`, 400, "invalidRequest"], ["GET", `http://${marker}.example/`, 400, "invalidRequest"], ["OPTIONS", "*", 400, "invalidRequest"],
      ["GET", `/\\${marker}.example/`, 400, "invalidRequest"], ["GET", "/\\[", 400, "invalidRequest"], ["TRACE", `/${marker}`, 405, "methodNotAllowed"],
    ] as const) {
      const response = await nodeRequest(port, { method, path });
      assert.deepEqual([response.status, (JSON.parse(response.body) as { error: { code: string } }).error.code, response.headers["cache-control"]], [status, code, "no-store"], `${method} ${path}`);
      assert.equal(response.headers["allow"], status === 405 ? "GET, HEAD, POST, PUT, DELETE" : undefined);
    }
  });
  const { RequestAddressUnreadable, RequestMethodUnsupported } = FailureDiagnosis;
  assert.deepEqual(unreadable, [...Array.from({ length: 5 }, () => RequestAddressUnreadable), RequestMethodUnsupported]);
});

test("copies response status and headers while streaming its body", async () => {
  const server = createPlatformHttpServer({
    publicOrigin: "http://public.example",
    reportInternalFailure: unexpectedInternalFailure,
    routes: [async () => new Response("streamed response", {
      status: 206,
      headers: [
        ["content-type", "application/custom"],
        ["set-cookie", "first=1; Path=/"],
        ["set-cookie", "second=2; Path=/"],
        ["x-platform-result", "copied"],
      ],
    })],
  });

  await withListeningServer(server, async (port) => {
    const response = await nodeRequest(port, { path: "/stream" });
    assert.equal(response.status, 206);
    assert.equal(response.headers["content-type"], "application/custom");
    assert.equal(response.headers["x-platform-result"], "copied");
    assert.deepEqual(response.headers["set-cookie"], [
      "first=1; Path=/",
      "second=2; Path=/",
    ]);
    assert.equal(response.body, "streamed response");
  });
});

test("suppresses a routed response body for HEAD", async () => {
  const server = createPlatformHttpServer({
    publicOrigin: "http://public.example",
    reportInternalFailure: unexpectedInternalFailure,
    routes: [async () => new Response("must not be written", {
      status: 200,
      headers: { "x-head": "preserved" },
    })],
  });

  await withListeningServer(server, async (port) => {
    const response = await nodeRequest(port, {
      method: "HEAD",
      path: "/head",
    });
    assert.equal(response.status, 200);
    assert.equal(response.headers["x-head"], "preserved");
    assert.equal(response.body, "");
  });
});

test("validates the configured public origin once and snapshots route order", async () => {
  const invalidOrigins = [
    "relative.example",
    "ftp://public.example",
    "http://user:secret@public.example",
    "http://public.example/path",
    "http://public.example?query=1",
    "http://public.example#fragment",
  ];
  for (const publicOrigin of invalidOrigins) {
    assert.throws(
      () => createPlatformHttpServer({ publicOrigin, routes: [], reportInternalFailure: unexpectedInternalFailure }),
      /^PlatformConfigurationError: PLATFORM_PUBLIC_ORIGIN must /u,
    );
  }

  const visits: string[] = [];
  const routes = [async (): Promise<Response | null> => {
    visits.push("original");
    return new Response(null, { status: 204 });
  }];
  const server = createPlatformHttpServer({
    publicOrigin: "http://public.example",
    reportInternalFailure: unexpectedInternalFailure,
    routes,
  });
  routes.unshift(async () => {
    visits.push("late mutation");
    return null;
  });
  await withListeningServer(server, async (port) => {
    await nodeRequest(port, { path: "/snapshot" });
  });
  assert.deepEqual(visits, ["original"]);
});

type NodeResponse = Readonly<{
  status: number;
  headers: Readonly<Record<string, string | string[] | undefined>>;
  body: string;
}>;

type NodeRequestOptions = Readonly<{
  method?: string;
  path: string;
  headers?: Readonly<Record<string, string>>;
  body?: string;
}>;

async function withListeningServer(
  server: Server,
  run: (port: number) => Promise<void>,
): Promise<void> {
  await new Promise<void>((resolve, reject) => {
    server.once("error", reject);
    server.listen(0, "127.0.0.1", () => {
      server.off("error", reject);
      resolve();
    });
  });
  try {
    const address = server.address();
    if (address === null || typeof address === "string") {
      throw new Error("ephemeral listener did not expose a TCP address");
    }
    await run(address.port);
  } finally {
    await new Promise<void>((resolve, reject) => {
      server.close((error) => error === undefined ? resolve() : reject(error));
    });
  }
}

async function nodeRequest(
  port: number,
  options: NodeRequestOptions,
): Promise<NodeResponse> {
  return await new Promise((resolve, reject) => {
    const request = sendNodeRequest({
      host: "127.0.0.1",
      port,
      method: options.method ?? "GET",
      path: options.path,
      headers: options.headers,
    }, (response) => {
      response.setEncoding("utf8");
      let body = "";
      response.on("data", (chunk: string) => {
        body += chunk;
      });
      response.once("end", () => {
        resolve({
          status: response.statusCode ?? 0,
          headers: response.headers,
          body,
        });
      });
    });
    request.once("error", reject);
    request.end(options.body);
  });
}

test("a read learns that nobody waits for its answer and that the server stops, and a change learns neither", { timeout: 5_000 }, async () => {
  const signals = new Map<string, AbortSignal>();
  let answer!: () => void;
  const answered = new Promise<void>((resolve) => { answer = resolve; });
  const server = createPlatformHttpServer({
    publicOrigin: "http://public.example",
    reportInternalFailure: () => undefined,
    routes: [async (request) => {
      signals.set(new URL(request.url).pathname, request.signal);
      await answered;
      return new Response("answer");
    }],
  });
  const until = async (reached: () => boolean) => {
    for (let tries = 0; tries < 1_000 && !reached(); tries += 1) await new Promise((resolve) => setTimeout(resolve, 1));
  };
  const answers: Promise<NodeResponse>[] = [];
  let whileStopping: boolean[] = [];
  await withListeningServer(server, async (port) => {
    const leaving = sendNodeRequest({ host: "127.0.0.1", port, path: "/left" }).on("error", () => undefined);
    leaving.end();
    answers.push(nodeRequest(port, { path: "/read", headers: { Connection: "close" } }), nodeRequest(port, { method: "PUT", path: "/change", headers: { Connection: "close" }, body: "x" }));
    await until(() => signals.size === 3);
    assert.deepEqual([...signals.values()].map(({ aborted }) => aborted), [false, false, false]);
    leaving.destroy();
    await until(() => signals.get("/left")!.aborted);
    assert.deepEqual([signals.get("/left")!.aborted, signals.get("/read")!.aborted], [true, false]);
    setTimeout(() => {
      whileStopping = [signals.get("/read")!.aborted, signals.get("/change")!.aborted];
      answer();
    }, 20);
  });
  assert.deepEqual(whileStopping, [true, false]);
  assert.deepEqual((await Promise.all(answers)).map(({ status }) => status), [200, 200]);
});

test("an upload that breaks off is no failure of the server, wherever a route reads it, and what failed at the same time is one", { timeout: 10_000 }, async () => {
  const { reports, reporter } = recordingInternalFailures();
  const read: string[] = [];
  const begun = new Map(["/caught", "/wrapped", "/failed", "/uncaught"].map((path) => [path, Promise.withResolvers<void>()]));
  const server = createPlatformHttpServer({
    publicOrigin: "http://public.example",
    reportInternalFailure: reporter,
    routes: [async (request) => {
      const { pathname } = new URL(request.url);
      const reading = request.arrayBuffer().finally(() => { read.push(pathname); });
      begun.get(pathname)!.resolve();
      if (pathname === "/uncaught") await reading;
      try {
        await reading;
      } catch (error) {
        if (pathname === "/failed") reportInternalFailure(reporter, "ExampleHttpRoutes", request, new Error("store unavailable"));
        reportInternalFailure(reporter, "ExampleHttpRoutes", request, pathname === "/wrapped" ? new Error("no body", { cause: error }) : error);
      }
      return new Response("ok");
    }],
  });
  await withListeningServer(server, async (port) => {
    for (const [path, { promise: routeReads }] of begun) {
      const upload = sendNodeRequest({ host: "127.0.0.1", port, method: "POST", path, headers: { "content-length": "1000" } }).on("error", () => undefined);
      await new Promise((resolve) => { upload.write("the first part", resolve); });
      await routeReads;
      upload.destroy();
      while (!read.includes(path)) await new Promise((resolve) => { setTimeout(resolve, 5); });
    }
  });
  assert.deepEqual(read, [...begun.keys()]);
  assert.deepEqual(reports.map(({ path, error }) => [path, (error as Error).message]), [["/failed", "store unavailable"]]);
});

test("whatever a route read of a request before it answered, the next request on the same connection gets its answer", { timeout: 20_000 }, async () => {
  const read: number[] = [];
  const server = createPlatformHttpServer({
    publicOrigin: "http://public.example",
    reportInternalFailure: unexpectedInternalFailure,
    routes: [async (request) => {
      const { pathname } = new URL(request.url);
      if (pathname === "/next") return new Response("it is the next one");
      const reader = request.body!.getReader();
      if (pathname === "/begun") {
        read.push((await reader.read()).value!.byteLength);
        await reader.cancel();
      }
      if (pathname === "/whole") while (!(await reader.read()).done);
      return new Response("refused", { status: 403 });
    }],
  });
  await withListeningServer(server, async (port) => {
    for (const path of ["/untouched", "/begun", "/whole"]) for (const size of [1, 20_000, 300_000, 3_000_000]) for (const isLengthTold of [true, false]) {
      const connection = connect(port, "127.0.0.1").setEncoding("latin1").setTimeout(2_000, () => { connection.destroy(new Error(`no answer: ${JSON.stringify(received)}`)); });
      let received = "";
      const answer = async (body: string): Promise<void> => {
        while (!received.includes(body)) received += String((await once(connection, "data"))[0]);
      };
      const head = (method: string, target: string, framing: string) => `${method} ${target} HTTP/1.1\r\nhost: platform.test\r\n${framing}\r\n`;
      const body = "a".repeat(size);
      try {
        connection.write(head("POST", path, isLengthTold ? `content-length: ${String(size)}\r\n` : "transfer-encoding: chunked\r\n") + (isLengthTold ? body : `${size.toString(16)}\r\n${body}\r\n0\r\n\r\n`));
        await answer("refused");
        connection.write(head("GET", "/next", ""));
        await answer("it is the next one");
      } catch (error) {
        throw new Error(`${path}, ${String(size)} bytes, ${isLengthTold ? "length told" : "in chunks"}`, { cause: error });
      } finally {
        connection.destroy();
      }
    }
  });
  assert.equal(read.length, 8);
});

/** The whole answer in `received`, by the length that its head tells; `null` while some of it is missing. */
function wholeAnswer(received: string): string | null {
  const [head = "", body] = received.split("\r\n\r\n", 2);
  const length = /^content-length: (\d+)$/imu.exec(head)?.[1];
  return body !== undefined && length !== undefined && body.length === Number(length) ? body : null;
}

for (const begin of ["POST / HTTP/1.1\r\nhost: platform.test\r\nconnection: close", "POST / HTTP/1.0"]) {
  /** A change of 8 MB whose sender stops as soon as it has the head of an answer, as nginx does; `use` has its connection once the whole answer came. */
  const refusedEarly = async (use: (sender: Readonly<{ connection: Socket; hasEnded: () => boolean; server: Server }>) => Promise<void>): Promise<void> => {
    const server = createPlatformHttpServer({
      publicOrigin: "http://public.example",
      reportInternalFailure: unexpectedInternalFailure,
      routes: [async () => Response.json({ error: "refused" }, { status: 403 })],
    });
    await withListeningServer(server, async (port) => {
      const connection = connect(port, "127.0.0.1").setEncoding("latin1");
      let [received, hasEnded] = ["", false];
      connection.on("end", () => { hasEnded = true; }).on("data", (part) => { received += String(part); });
      try {
        connection.write(`${begin}\r\ncontent-length: 8000000\r\n\r\n${"a".repeat(1_000)}`);
        for (const endsAt = Date.now() + 1_000; wholeAnswer(received) === null; await delay(5)) assert.ok(Date.now() < endsAt, `no end within a second: ${JSON.stringify(received)}`);
        assert.equal(wholeAnswer(received), '{"error":"refused"}');
        await use({ connection, hasEnded: () => hasEnded, server });
      } finally {
        connection.destroy();
      }
    });
  };
  const kind = begin.startsWith("POST / HTTP/1.0") ? "of HTTP/1.0" : "that closes its connection";

  test(`a large change ${kind} has the end of its refusal within a second, and its connection until the whole of it was taken`, { timeout: 10_000 }, async () => {
    await refusedEarly(async ({ connection, hasEnded }) => {
      // A server that closed would have done it with its answer.
      await delay(100);
      assert.equal(hasEnded(), false);
      connection.end("a".repeat(7_999_000));
      await once(connection, "close");
      assert.equal(hasEnded(), true);
    });
  });

  test(`a server that stops does not wait for the rest of a refused change ${kind}`, { timeout: 10_000 }, async () => {
    await refusedEarly(async ({ server }) => {
      const stopped = new Promise<string>((resolve) => { server.once("close", () => { resolve("stopped"); }); });
      server.close();
      assert.equal(await Promise.race([stopped, delay(1_000, "still waiting")]), "stopped");
      server.listen(0, "127.0.0.1");
      await once(server, "listening");
    });
  });
}

test("a route that begins to read only after its request was answered finds a broken one and never a shorter one", { timeout: 10_000 }, async () => {
  const late = Promise.withResolvers<unknown>();
  const answered = Promise.withResolvers<void>();
  const server = createPlatformHttpServer({
    publicOrigin: "http://public.example",
    reportInternalFailure: () => undefined,
    answerLimitMs: 50,
    routes: [async (request) => {
      await answered.promise;
      await request.arrayBuffer().then(late.resolve, late.resolve);
      return new Response("late");
    }],
  });
  await withListeningServer(server, async (port) => {
    const sending = sendNodeRequest({ host: "127.0.0.1", port, method: "POST", path: "/", headers: { "content-length": 300_000 } });
    const response = Promise.withResolvers<number | undefined>();
    sending.on("error", response.reject).on("response", (answer) => { answer.resume().on("end", () => { response.resolve(answer.statusCode); }); });
    sending.end(Buffer.alloc(300_000));
    assert.equal(await response.promise, 500);
    answered.resolve();
    assert.ok(isRequestBrokenOff(await late.promise));
  });
});

test("a client that hangs up is no failure of the server, before its answer or within it, and an answer that breaks off is one", { timeout: 10_000 }, async () => {
  const { reports, reporter } = recordingInternalFailures();
  const { promise: left, resolve: leave } = Promise.withResolvers<void>();
  const { promise: routeWaits, resolve: routeIsThere } = Promise.withResolvers<void>();
  const answered: string[] = [];
  const server = createPlatformHttpServer({
    publicOrigin: "http://public.example",
    reportInternalFailure: reporter,
    routes: [async (request) => {
      const { pathname } = new URL(request.url);
      if (pathname === "/before") {
        request.signal.addEventListener("abort", () => { leave(); });
        routeIsThere();
        await left;
      }
      answered.push(pathname);
      if (pathname !== "/broken") return new Response("x".repeat(20_000_000));
      return new Response(new ReadableStream({ start: (controller) => { controller.error(new Error("the body broke off")); } }));
    }],
  });
  await withListeningServer(server, async (port) => {
    const before = sendNodeRequest({ host: "127.0.0.1", port, path: "/before" }).on("error", () => undefined);
    before.end();
    const within = sendNodeRequest({ host: "127.0.0.1", port, path: "/within" }, (response) => { response.once("data", () => { response.destroy(); }); }).on("error", () => undefined);
    within.end();
    await new Promise((resolve) => { within.once("close", resolve); });
    await routeWaits;
    before.destroy();
    // The route answers once the server knows that the client is gone.
    await left;
    const broken = sendNodeRequest({ host: "127.0.0.1", port, path: "/broken" }, (response) => { response.on("error", () => undefined).resume(); }).on("error", () => undefined);
    broken.end();
    await new Promise((resolve) => { broken.once("close", resolve); });
  });
  assert.deepEqual(answered.toSorted(), ["/before", "/broken", "/within"]);
  assert.deepEqual(reports.map(({ path, error }) => [path, (error as Error).message]), [["/broken", "the body broke off"]]);
});
