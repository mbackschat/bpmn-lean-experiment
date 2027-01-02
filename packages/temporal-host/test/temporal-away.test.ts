/**
 * How long the client goes on asking a Temporal that is away, over the SDK's own connection: one that nobody listens for, one that takes
 * the request and stays silent, one that comes back, and one that is only slow, which must not pass for the first two. Only the first
 * test takes the delivered times; the others shorten the watch's, while the SDK's pauses between two tries stay what they are.
 */
import assert from "node:assert/strict";
import { createServer as createTcpServer, type AddressInfo, type Socket } from "node:net";
import { describe, test, type TestContext } from "node:test";

import { Client, Connection, type WorkflowHandle } from "@temporalio/client";

import { grpcServer, queryAnswer, type GrpcRequest, type GrpcServer } from "./fixtures/grpc-server.ts";

const load = (module: string): Promise<unknown> => import(new URL(`../dist/${module}.js`, import.meta.url).href);
const { createHostClientRuntime } = await load("host-runtime") as typeof import("../src/host-runtime.ts");
const { textPage } = await load("capacity") as typeof import("../src/capacity.ts");
const { ServerWatch, TemporalAwayError } = await load("server-watch") as typeof import("../src/server-watch.ts");
const { recordingRetries } = await load("transmissions") as typeof import("../src/transmissions.ts");

type Processes = InstanceType<typeof import("../src/client.ts").ProcessClient>;
const unavailable = 14;
const nothing = Buffer.alloc(0);

/** A server for the time of the test. */
async function serving(context: TestContext, answer: (request: GrpcRequest) => void, port?: number): Promise<GrpcServer> {
  const server = await grpcServer(answer, port);
  context.after(() => { server.close(); });
  return server;
}

/** The address of a server that takes connections and says nothing. */
async function silentAddress(context: TestContext): Promise<string> {
  const sockets = new Set<Socket>();
  const server = createTcpServer((socket) => { sockets.add(socket); socket.on("error", () => undefined); });
  context.after(() => { for (const socket of sockets) socket.destroy(); server.close(); });
  await new Promise<void>((resolve) => { server.listen(0, "127.0.0.1", resolve); });
  return `127.0.0.1:${String((server.address() as AddressInfo).port)}`;
}

/** What `ask` came to, and after how long. */
async function told<T>(ask: () => Promise<T>): Promise<{ readonly answer?: T; readonly error?: unknown; readonly ms: number }> {
  const from = Date.now();
  const outcome = await ask().then((answer) => ({ answer }), (error: unknown) => ({ error }));
  return { ...outcome, ms: Date.now() - from };
}

/** By when a person is told, with what a loaded computer may add. */
const [toldFromMs, toldWithinMs] = [4_700, 5_800];

const hostView = (processes: Processes): Promise<unknown> => processes.hostView("W");
const questions: Readonly<Record<string, (processes: Processes) => Promise<unknown>>> = {
  describe: (processes) => processes.describe("W"),
  publication: (processes) => processes.publication("W", 0),
  observation: (processes) => processes.observation("W"),
  taskObservation: (processes) => processes.taskObservation("W", { processInstanceId: "W", elementId: "T", activation: 0 }, []),
  hostView,
  state: (processes) => processes.state("W"),
};

const times = { quietMs: 300, againMs: 100, awayMs: 1_500 };

/** Asks the server at `address` one Query as a reading under the shortened times; `ask` may ask others. */
async function reading<T = unknown>(context: TestContext, address: string,
  ask: (chain: WorkflowHandle) => Promise<T> = (chain) => chain.query<T>("any"), readings = 1, own: Partial<typeof times> = {}) {
  const connection = Connection.lazy({ address, interceptors: [recordingRetries], channelArgs: { "grpc.initial_reconnect_backoff_ms": 100, "grpc.max_reconnect_backoff_ms": 100 } });
  context.after(() => connection.close());
  const client = new Client({ connection, namespace: "default" });
  const watch = new ServerWatch(client, { ...times, ...own });
  const all = await Promise.all(Array.from({ length: readings }, () => told(() => watch.whileThere(() => ask(client.workflow.getHandle("W"))))));
  return all[0]!;
}

const inTime = ({ error, ms }: { readonly error?: unknown; readonly ms: number }, fromMs = 1_300): void => {
  assert.ok(error instanceof Error && ms >= fromMs && ms <= fromMs + 700, `${String(error)} after ${String(ms)} ms`);
};

describe("a question about an instance", { concurrency: true }, () => {
  test("every one tells within five seconds that Temporal is away, and bridges a restart of four", { timeout: 20_000 }, async (context) => {
    const runtimeOf = (address: string) => {
      const runtime = createHostClientRuntime({ address, namespace: "default", taskQueue: "q", tls: null, connectTimeoutMs: 5_000 });
      context.after(() => runtime.close());
      return runtime.processes as Processes;
    };
    const restarting = await grpcServer(() => undefined);
    restarting.close();
    const restart = setTimeout(() => {
      void serving(context, ({ reply }) => { reply(queryAnswer(textPage({ revision: 7 }, 0))); }, Number(restarting.address.split(":")[1]));
    }, 4_000);
    context.after(() => { clearTimeout(restart); });
    const away = [["nobody listens", "127.0.0.1:1"], ["silent", await silentAddress(context)]] as const;
    // Several, since how gRPC spreads its pauses decides by chance whether one connection would notice in time without the delivered ones.
    const [back, results] = await Promise.all([
      Promise.all(Array.from({ length: 8 }, () => told(() => hostView(runtimeOf(restarting.address))))),
      Promise.all(away.flatMap(([where, address]) => Object.entries(questions).map(async ([name, ask]) => ({ where, name, ...await told(() => ask(runtimeOf(address))) })))),
    ]);
    assert.deepEqual(results.filter(({ error, ms }) => !(error instanceof Error) || ms < toldFromMs || ms > toldWithinMs)
      .map(({ where, name, ms, error }) => [where, name, ms, String(error)]), []);
    assert.deepEqual(back.map(({ error, answer }) => [error, answer]), back.map(() => [undefined, { revision: 7 }]));
  });

  test("Temporal takes the request and says nothing, which the failure tells without a time", async (context) => {
    const outcome = await reading(context, (await serving(context, () => undefined)).address);
    inTime(outcome);
    assert.ok(outcome.error instanceof TemporalAwayError);
    assert.doesNotMatch(outcome.error.message, /\d/u);
  });

  test("Temporal is said to be out of reach, as by a proxy before a server that is gone", async (context) => {
    inTime(await reading(context, (await serving(context, ({ reply }) => { reply(nothing, unavailable); })).address));
  });

  test("Temporal falls silent in the middle of a reading", async (context) => {
    let queries = 0;
    const server = await serving(context, ({ reply }) => { if ((queries += 1) === 1) setTimeout(() => { reply(queryAnswer("first")); }, 200); });
    inTime(await reading(context, server.address, async (chain) => { await chain.query("any"); return await chain.query("any"); }), 1_500);
    assert.ok(queries > 1);
  });

  test("Temporal leaves for good while a Query runs that took longer than that", async (context) => {
    let isGone = false;
    const server = await serving(context, ({ method, reply, drop }) => {
      if (isGone) reply(nothing, unavailable);
      else if (method === "QueryWorkflow") setTimeout(() => { isGone = true; drop(); }, 1_800);
      else reply(nothing);
    });
    inTime(await reading(context, server.address), 1_800 + 1_300);
  });

  test("a restart is bridged that ends just before the time does", async (context) => {
    let isBack = false;
    const server = await serving(context, ({ reply }) => { if (isBack) reply(queryAnswer(7)); else reply(nothing, unavailable); });
    // The SDK by itself would try at 0.95 seconds, give or take a fifth, and then at 1.8.
    setTimeout(() => { isBack = true; }, 1_250);
    const { answer, error } = await reading(context, server.address);
    assert.deepEqual([error, answer], [undefined, 7]);
  });

  test("a Query that lost its connection is asked again, however long it had run", async (context) => {
    let queries = 0;
    const server = await serving(context, ({ method, reply, drop }) => {
      if (method !== "QueryWorkflow") reply(nothing);
      else if ((queries += 1) === 1) setTimeout(drop, 1_800);
      else reply(queryAnswer(7));
    });
    const { answer, error } = await reading(context, server.address);
    assert.deepEqual([error, answer, queries], [undefined, 7, 2]);
  });

  test("a restart in the middle of a Query is bridged from its beginning, not from the last look", async (context) => {
    let state: "there" | "away" | "back" = "there";
    const server = await serving(context, ({ method, reply, drop }) => {
      if (state === "away") reply(nothing, unavailable);
      else if (method !== "QueryWorkflow" || state === "back") reply(queryAnswer(7));
      else setTimeout(() => { state = "away"; drop(); setTimeout(() => { state = "back"; }, 1_250); }, 1_800);
    });
    const { answer, error } = await reading(context, server.address, undefined, 1, { quietMs: 1_000 });
    assert.deepEqual([error, answer], [undefined, 7]);
  });

  test("a Query is asked on as long as the server answers the look for it", async (context) => {
    let isBack = false;
    const server = await serving(context, ({ method, reply }) => {
      if (method !== "QueryWorkflow") reply(nothing);
      else if (isBack) reply(queryAnswer(7));
      else reply(nothing, unavailable);
    });
    setTimeout(() => { isBack = true; }, 2_400);
    const { answer, error, ms } = await reading(context, server.address);
    assert.deepEqual([error, answer], [undefined, 7]);
    assert.ok(ms >= 2_400);
  });

  test("a Query that takes longer than a server that is away may is answered", async (context) => {
    const server = await serving(context, ({ method, reply }) => {
      if (method === "QueryWorkflow") setTimeout(() => { reply(queryAnswer(7)); }, 2_200);
      else reply(nothing);
    });
    assert.equal((await reading(context, server.address)).answer, 7);
  });

  test("a long reading of many Queries goes on, though it takes longer in all", async (context) => {
    let queries = 0;
    const server = await serving(context, ({ method, reply }) => {
      if (method === "QueryWorkflow") setTimeout(() => { reply(queryAnswer(queries += 1)); }, 250);
      else reply(nothing);
    });
    const { answer, ms } = await reading(context, server.address, async (chain) => {
      let last = 0;
      while (last < 8) last = await chain.query<number>("any");
      return last;
    });
    assert.equal(answer, 8);
    assert.ok(ms > times.awayMs);
  });

  test("an answer that comes while a look stays without one counts, and the time runs from there", async (context) => {
    const twoQueries = async (chain: WorkflowHandle): Promise<unknown> => { await chain.query("any"); return await chain.query("any"); };
    /** Answers the first Query, the second one, and every look but the first `silentLooks`. */
    const answering = async (firstMs: number, secondMs: number, silentLooks: number) => {
      let [queries, looks] = [0, 0];
      return await serving(context, ({ method, reply }) => {
        if (method === "QueryWorkflow") {
          queries += 1;
          const query = queries;
          setTimeout(() => { reply(queryAnswer(query)); }, query === 1 ? firstMs : secondMs);
        } else if ((looks += 1) > silentLooks) {
          reply(nothing);
        }
      });
    };
    // The first look is over at 1.5 seconds. In the second case the last Query takes longer than a silent server may, so it is looked for again.
    const outcomes = await Promise.all([answering(1_000, 900, Infinity), answering(1_400, 1_800, 1)]
      .map(async (server) => await reading(context, (await server).address, twoQueries)));
    assert.deepEqual(outcomes.map(({ error, answer }) => [error, answer]), [[undefined, 2], [undefined, 2]]);
  });

  test("a server that refuses the look, or knows none, is there all the same", async (context) => {
    await Promise.all([7, 12].map(async (code) => {
      const server = await serving(context, ({ method, reply }) => {
        if (method === "QueryWorkflow") setTimeout(() => { reply(queryAnswer(7)); }, 1_800);
        else reply(nothing, code);
      });
      assert.equal((await reading(context, server.address)).answer, 7);
      assert.ok(server.asked.length > 1, "it was looked for");
    }));
  });

  test("a hundred readings that wait at once look for it together", async (context) => {
    const server = await serving(context, ({ method, reply }) => {
      if (method === "QueryWorkflow") setTimeout(() => { reply(queryAnswer(7)); }, 500);
      else reply(nothing);
    });
    assert.equal((await reading(context, server.address, undefined, 100)).answer, 7);
    const looks = server.asked.filter((method) => method !== "QueryWorkflow").length;
    assert.ok(looks >= 1 && looks <= 5, String(looks));
  });
});
