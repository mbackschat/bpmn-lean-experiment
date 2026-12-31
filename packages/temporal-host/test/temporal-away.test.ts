/**
 * How long the client goes on asking a Temporal that is away, over the SDK's own connection: one that nobody listens for, one that takes
 * the request and stays silent, and one that is only slow, which must not pass for the other two. The times are the real ones.
 */
import assert from "node:assert/strict";
import { createServer as createHttp2Server, type ServerHttp2Session, type ServerHttp2Stream } from "node:http2";
import { createServer as createTcpServer, type AddressInfo, type Server, type Socket } from "node:net";
import { describe, test } from "node:test";

import { Client, Connection } from "@temporalio/client";

const load = (module: string): Promise<unknown> => import(new URL(`../dist/${module}.js`, import.meta.url).href);
const { ProcessClient } = await load("client") as typeof import("../src/client.ts");
const { textPage } = await load("capacity") as typeof import("../src/capacity.ts");
const { recordingRetries } = await load("transmissions") as typeof import("../src/transmissions.ts");

/** By when a person is told, with what a loaded computer may add. */
const toldWithinMs = 5_800;

/** A length-delimited field of a protobuf message. */
function field(number: number, content: Uint8Array | string): Buffer {
  const bytes = Buffer.from(content as string);
  const length: number[] = [];
  for (let rest = bytes.length; length.length === 0 || rest > 0; rest = Math.floor(rest / 128)) length.push(rest % 128 + (rest >= 128 ? 128 : 0));
  return Buffer.concat([Buffer.of(number << 3 | 2, ...length), bytes]);
}

/** A `QueryWorkflowResponse` that answers `value`. */
const queryAnswer = (value: unknown): Buffer =>
  field(1, field(1, Buffer.concat([field(1, Buffer.concat([field(1, "encoding"), field(2, "json/plain")])), field(2, JSON.stringify(value))])));

/** Answers `message`, or fails with the gRPC status `code`. */
function reply(stream: ServerHttp2Stream, message: Buffer, code = 0): void {
  if (stream.destroyed) return;
  stream.respond({ ":status": 200, "content-type": "application/grpc" }, { waitForTrailers: true });
  stream.on("wantTrailers", () => { stream.sendTrailers({ "grpc-status": String(code) }); });
  const head = Buffer.alloc(5);
  head.writeUInt32BE(message.length, 1);
  stream.end(code === 0 ? Buffer.concat([head, message]) : undefined);
}

async function listening(server: Server): Promise<string> {
  await new Promise<void>((resolve) => { server.listen(0, "127.0.0.1", resolve); });
  return `127.0.0.1:${String((server.address() as AddressInfo).port)}`;
}

/** A server of gRPC that hands every request to `answer`, by the name of its method. */
async function temporal(answer: (method: string, stream: ServerHttp2Stream) => void) {
  const asked: string[] = [];
  const sessions = new Set<ServerHttp2Session>();
  const server = createHttp2Server();
  server.on("session", (session) => { sessions.add(session); });
  server.on("stream", (stream: ServerHttp2Stream, { ":path": path }) => {
    const method = path!.slice(path!.lastIndexOf("/") + 1);
    asked.push(method);
    stream.on("error", () => undefined);
    stream.resume();
    answer(method, stream);
  });
  return { address: await listening(server as unknown as Server), asked, close: () => { for (const session of sessions) session.destroy(); server.close(); } };
}

/** What `ask` came to with a client of `address`, and after how long. */
async function askedAt<T>(address: string, ask: (processes: InstanceType<typeof ProcessClient>) => Promise<T>): Promise<{ readonly answer?: T; readonly error?: unknown; readonly ms: number }> {
  const connection = Connection.lazy({ address, interceptors: [recordingRetries] });
  const processes = new ProcessClient(new Client({ connection, namespace: "default" }), "q");
  const from = Date.now();
  let timer: NodeJS.Timeout | undefined;
  const silent = new Promise<object>((resolve) => { timer = setTimeout(() => { resolve({}); }, 9_000); });
  const told = await Promise.race([ask(processes).then((answer) => ({ answer }), (error: unknown) => ({ error })), silent]);
  const ms = Date.now() - from;
  clearTimeout(timer);
  await connection.close();
  return { ...told, ms };
}

const questions: Readonly<Record<string, (processes: InstanceType<typeof ProcessClient>) => Promise<unknown>>> = {
  describe: (processes) => processes.describe("W"),
  publication: (processes) => processes.publication("W", 0),
  observation: (processes) => processes.observation("W"),
  taskObservation: (processes) => processes.taskObservation("W", { processInstanceId: "W", elementId: "T", activation: 0 }, []),
  hostView: (processes) => processes.hostView("W"),
  state: (processes) => processes.state("W"),
};

/** That every question about an instance fails at `address`, and in time. */
async function allToldAway(address: string): Promise<void> {
  const told = await Promise.all(Object.entries(questions).map(async ([name, ask]) => ({ name, ...await askedAt(address, ask) })));
  assert.deepEqual(told.filter(({ error, ms }) => !(error instanceof Error) || ms > toldWithinMs).map(({ name, ms, error }) => [name, ms, String(error)]), []);
}

describe("a Temporal that is away", { concurrency: true }, () => {
  test("nobody listens at its address", async () => {
    await allToldAway("127.0.0.1:1");
  });

  test("its address takes the connection and says nothing", async () => {
    const sockets = new Set<Socket>();
    const server = createTcpServer((socket) => { sockets.add(socket); socket.on("error", () => undefined); });
    try {
      await allToldAway(await listening(server));
    } finally {
      for (const socket of sockets) socket.destroy();
      server.close();
    }
  });

  test("it takes the request and says nothing", async () => {
    const server = await temporal(() => undefined);
    try {
      await allToldAway(server.address);
    } finally {
      server.close();
    }
  });

  test("it says itself that it cannot be reached, as a proxy does before a server that is gone", async () => {
    const server = await temporal((_method, stream) => { reply(stream, Buffer.alloc(0), 14); });
    try {
      await allToldAway(server.address);
    } finally {
      server.close();
    }
  });

  test("it falls silent in the middle of a reading", async () => {
    const whole = { revision: 7, text: "x".repeat(400_000) };
    let queries = 0;
    const server = await temporal((_method, stream) => {
      queries += 1;
      if (queries === 1) setTimeout(() => { reply(stream, queryAnswer(textPage(whole, 0))); }, 100);
    });
    try {
      const { error, ms } = await askedAt(server.address, questions["hostView"]!);
      assert.ok(error instanceof Error && queries > 1 && ms < toldWithinMs, `${String(error)} after ${String(ms)} ms`);
    } finally {
      server.close();
    }
  });
});

describe("a Temporal that is there", { concurrency: true }, () => {
  test("a Query that takes longer than a server that is away may is answered", async () => {
    const server = await temporal((method, stream) => {
      if (method === "QueryWorkflow") setTimeout(() => { reply(stream, queryAnswer(textPage({ revision: 7 }, 0))); }, 6_500);
      else reply(stream, Buffer.alloc(0));
    });
    try {
      const answers = await Promise.all([askedAt(server.address, questions["hostView"]!), askedAt(server.address, questions["observation"]!)]);
      assert.deepEqual(answers.map(({ answer }) => answer), [{ revision: 7 }, { revision: 7 }]);
      assert.ok(answers.every(({ ms }) => ms >= 6_400));
    } finally {
      server.close();
    }
  });

  test("a long reading of many Queries goes on, though it takes longer in all", async () => {
    const whole = { revision: 7, text: "x".repeat(700_000) };
    const pages: string[] = [];
    for (let read = 0; read < JSON.stringify(whole).length;) {
      const page = textPage(whole, read);
      read += page.text.length;
      pages.push(JSON.stringify(page));
    }
    assert.ok(pages.length > 3);
    let queries = 0;
    const server = await temporal((method, stream) => {
      if (method !== "QueryWorkflow") { reply(stream, Buffer.alloc(0)); return; }
      const page = JSON.parse(pages[queries]!) as unknown;
      queries += 1;
      setTimeout(() => { reply(stream, queryAnswer(page)); }, 6_500 / pages.length);
    });
    try {
      const { answer, error, ms } = await askedAt(server.address, questions["state"]!);
      assert.deepEqual([error, answer, queries], [undefined, whole, pages.length]);
      assert.ok(ms > 6_000);
    } finally {
      server.close();
    }
  });

  test("a server that refuses the look, or knows none, is there all the same", async () => {
    for (const code of [7, 12]) {
      const server = await temporal((method, stream) => {
        if (method === "QueryWorkflow") setTimeout(() => { reply(stream, queryAnswer(textPage({ revision: 7 }, 0))); }, 2_600);
        else reply(stream, Buffer.alloc(0), code);
      });
      try {
        assert.deepEqual((await askedAt(server.address, questions["hostView"]!)).answer, { revision: 7 });
        assert.ok(server.asked.length > 1, "it was looked for");
      } finally {
        server.close();
      }
    }
  });

  test("one that comes back within the time answers", async () => {
    let answers = false;
    const server = await temporal((_method, stream) => {
      if (answers) reply(stream, queryAnswer(textPage({ revision: 7 }, 0)));
      else reply(stream, Buffer.alloc(0), 14);
    });
    setTimeout(() => { answers = true; }, 1_000);
    try {
      assert.deepEqual((await askedAt(server.address, questions["hostView"]!)).answer, { revision: 7 });
    } finally {
      server.close();
    }
  });

  test("a hundred readings that wait at once look for it together", async () => {
    const server = await temporal((method, stream) => {
      if (method === "QueryWorkflow") setTimeout(() => { reply(stream, queryAnswer(textPage({ revision: 7 }, 0))); }, 2_600);
      else reply(stream, Buffer.alloc(0));
    });
    try {
      const { answer } = await askedAt(server.address, async (processes) => await Promise.all(Array.from({ length: 100 }, () => processes.hostView("W"))));
      assert.equal(answer?.length, 100);
      const looks = server.asked.filter((method) => method !== "QueryWorkflow").length;
      assert.ok(looks >= 1 && looks <= 5, String(looks));
    } finally {
      server.close();
    }
  });
});
