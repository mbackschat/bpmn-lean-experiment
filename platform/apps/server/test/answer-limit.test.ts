import assert from "node:assert/strict";
import { request as sendNodeRequest } from "node:http";
import type { Server } from "node:http";
import { test } from "node:test";

import { createPlatformHttpServer } from "@bpmn-lean/platform-server";
import { DiagnosedFailure, FailureDiagnosis } from "@bpmn-lean/platform-contracts";
import { recordingInternalFailures } from "@bpmn-lean/platform-contracts/testing";

const answerLimitMs = 60;

test("a request whose work gets no answer is answered in time, and its work goes on", async () => {
  const failures = recordingInternalFailures();
  let answerLate!: () => void;
  let recorded = false;
  const silent = new Promise<void>((resolve) => { answerLate = resolve; });
  const server = createPlatformHttpServer({
    publicOrigin: "http://public.example", reportInternalFailure: failures.reporter, answerLimitMs,
    routes: [async () => {
      await silent;
      recorded = true;
      return new Response("late");
    }],
  });
  await withListeningServer(server, async (port) => {
    const { status, body } = await send(port, "GET");
    assert.equal(status, 500);
    assert.deepEqual(JSON.parse(body), { error: { code: "internalFailure", message: "The request got no answer in time. It may still take effect." } });
    const [report] = failures.reports;
    assert.equal(report?.path, "/tasks");
    assert.ok(report?.error instanceof DiagnosedFailure);
    assert.equal(report.error.diagnosis, FailureDiagnosis.RequestUnanswered);
  });
  // The server closed although the work was still waiting; the late answer is recorded all the same.
  assert.equal(recorded, false);
  answerLate();
  await new Promise((resolve) => setImmediate(resolve));
  assert.equal(recorded, true);
  assert.equal(failures.reports.length, 1);
});

test("a request that has words of its own for it is told after four fifths of the limit, and every other one has all of it", async () => {
  const failures = recordingInternalFailures();
  const limitMs = 500;
  const server = createPlatformHttpServer({
    publicOrigin: "http://public.example", reportInternalFailure: failures.reporter, answerLimitMs: limitMs,
    unanswered: (request) => request.method === "PUT" ? new Response("open", { status: 503 }) : null,
    routes: [async () => {
      await new Promise((resolve) => setTimeout(resolve, limitMs * 0.9));
      return new Response("done");
    }],
  });
  await withListeningServer(server, async (port) => {
    const told = await Promise.all([send(port, "PUT", ["x"]), send(port, "GET")]);
    assert.deepEqual(told.map(({ status, body }) => [status, body]), [[503, "open"], [200, "done"]]);
  });
});

test("a failure that comes after the answer is reported", async () => {
  const failures = recordingInternalFailures();
  const late = new Error("late");
  const server = createPlatformHttpServer({
    publicOrigin: "http://public.example", reportInternalFailure: failures.reporter, answerLimitMs,
    routes: [async () => {
      await new Promise((resolve) => setTimeout(resolve, answerLimitMs * 2));
      throw late;
    }],
  });
  await withListeningServer(server, async (port) => {
    assert.equal((await send(port, "GET")).status, 500);
    await new Promise((resolve) => setTimeout(resolve, answerLimitMs * 2));
  });
  assert.deepEqual(failures.reports.map(({ error }) => error === late), [false, true]);
});

test("the time a client takes to send its request does not count", async () => {
  const failures = recordingInternalFailures();
  const server = createPlatformHttpServer({
    publicOrigin: "http://public.example", reportInternalFailure: failures.reporter, answerLimitMs,
    routes: [async (request) => new Response(await request.text())],
  });
  await withListeningServer(server, async (port) => {
    const { status, body } = await send(port, "PUT", ["first ", "second"], answerLimitMs * 3);
    assert.equal(status, 200);
    assert.equal(body, "first second");
  });
  assert.equal(failures.reports.length, 0);
});

test("a body that its route leaves unread does not hold the limit up", async () => {
  const failures = recordingInternalFailures();
  const server = createPlatformHttpServer({
    publicOrigin: "http://public.example", reportInternalFailure: failures.reporter, answerLimitMs,
    routes: [() => new Promise<never>(() => undefined)],
  });
  await withListeningServer(server, async (port) => {
    assert.equal((await send(port, "PUT", ["x".repeat(1_000_000)])).status, 500);
  });
});

test("a request that sends no body is answered in time whatever its method", async () => {
  const failures = recordingInternalFailures();
  const server = createPlatformHttpServer({
    publicOrigin: "http://public.example", reportInternalFailure: failures.reporter, answerLimitMs,
    routes: [() => new Promise<never>(() => undefined)],
  });
  await withListeningServer(server, async (port) => {
    assert.equal((await send(port, "DELETE")).status, 500);
  });
});

function send(port: number, method: string, parts: readonly string[] = [], pauseMs = 0): Promise<{ status: number | undefined; body: string }> {
  return new Promise((resolve, reject) => {
    const outgoing = sendNodeRequest({ host: "127.0.0.1", port, method, path: "/tasks", agent: false }, (incoming) => {
      let body = "";
      incoming.setEncoding("utf8").on("data", (part: string) => { body += part; });
      incoming.on("end", () => { resolve({ status: incoming.statusCode, body }); }).on("error", reject);
    }).on("error", reject);
    const next = (index: number): void => {
      const part = parts[index];
      if (part === undefined) {
        outgoing.end();
        return;
      }
      outgoing.write(part);
      setTimeout(() => { next(index + 1); }, pauseMs);
    };
    next(0);
  });
}

async function withListeningServer(server: Server, use: (port: number) => Promise<void>): Promise<void> {
  await new Promise<void>((resolve) => { server.listen(0, "127.0.0.1", resolve); });
  try {
    const address = server.address();
    assert.ok(address !== null && typeof address === "object");
    await use(address.port);
  } finally {
    await new Promise<void>((resolve, reject) => { server.close((error) => { if (error === undefined) resolve(); else reject(error); }); });
  }
}
