import assert from "node:assert/strict";
import { mkdtempSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { DatabaseSync } from "node:sqlite";
import { test } from "node:test";
import type { TestContext } from "node:test";

import type { FinalMessageResult, MessageResult, SendMessageRequest } from "@bpmn-lean/platform-contracts";
import { SentMessageRecovery, SentMessageService, SqliteSentMessageRepository, openAskedAtOnce } from "@bpmn-lean/platform-operate";
import type { MessageSender } from "@bpmn-lean/platform-operate";

const second = 1_000;
const hour = 3_600 * second;
const day = 24 * hour;
const waits: SendMessageRequest = { name: "paid", receivers: "waitingOrStart", businessKey: "4711", variables: [{ name: "iban", value: { kind: "string", value: "DE02 secret" } }] };
const starts: SendMessageRequest = { name: "order", receivers: "start" };
const delivered: FinalMessageResult = { kind: "delivered", instance: { processInstanceId: "waiting", hostingProcessInstanceId: "waiting" } };
const undecided: MessageResult = { kind: "undecided" };
const lost: FinalMessageResult = { kind: "mayHaveBeenDelivered", instance: null };

type Sent = Awaited<ReturnType<MessageSender["send"]>>;
const answered = (result: MessageResult): Sent => ({ kind: "answered", result });

/** One store in a file, which every server here opens anew, and an engine whose words a test sets. */
function platform(context: TestContext) {
  const directory = mkdtempSync(join(tmpdir(), "bpmn-lean-sent-messages-"));
  const databaseFile = join(directory, "operate.sqlite");
  const at = { now: 1_000 * day };
  const engine = {
    sent: [] as string[], asked: [] as string[],
    send: async (_commandId: string): Promise<Sent> => answered(delivered),
    settled: async (_commandId: string): Promise<FinalMessageResult | null> => null,
    retentionMs: 3 * day as number | null,
  };
  const reports: unknown[] = [];
  const opened: SqliteSentMessageRepository[] = [];
  context.after(() => {
    for (const repository of opened) repository.close();
    rmSync(directory, { recursive: true, force: true });
  });
  const server = (who = "operator", answerWithinMs = 5_000) => {
    const repository = new SqliteSentMessageRepository(databaseFile, () => at.now);
    opened.push(repository);
    const sender: MessageSender = {
      send: async (commandId) => { engine.sent.push(commandId); return await engine.send(commandId); },
      settled: async (commandId) => { engine.asked.push(commandId); return await engine.settled(commandId); },
    };
    const retention = { read: async () => ({ retentionMs: engine.retentionMs, failure: null }) };
    const service = new SentMessageService({
      repository, sender, retention,
      actors: { resolveActor: () => ({ id: who, groups: [] }) },
      mayOperate: ({ id }) => id.startsWith("operator"),
      answerWithinMs,
      reportFailure: (error) => { reports.push(error); },
    });
    const recovery = new SentMessageRecovery({ repository, sender, retention });
    return { service, repository, settle: async () => await recovery.step(Date.now() + 10_000) };
  };
  const result = async (sending: ReturnType<SentMessageService["send"]>) => {
    const answer = await sending;
    return answer.kind === "sent" ? answer.message.result : answer.kind;
  };
  const rows = () => {
    const database = new DatabaseSync(databaseFile, { readOnly: true });
    try { return database.prepare("SELECT * FROM sent_commands").all(); } finally { database.close(); }
  };
  const forget = () => {
    const database = new DatabaseSync(databaseFile);
    try { database.exec("DELETE FROM sent_commands"); } finally { database.close(); }
  };
  return { at, engine, reports, server, result, rows, forget };
}

test("a Message is sent once, and whoever sends it again gets its answer from any server, done or not", async (context) => {
  const { at, engine, server, result, rows } = platform(context);
  const first = await server().service.send("m1", waits);
  assert.deepEqual(first, { kind: "sent", message: { commandId: "m1", sentAt: new Date(at.now).toISOString(), name: "paid", receivers: "waitingOrStart", result: delivered } });
  engine.send = async () => answered({ kind: "noReceiver" });
  assert.deepEqual(await result(server().service.send("m2", waits)), { kind: "noReceiver" });
  engine.send = async () => answered(delivered);
  at.now += 40 * day;
  const later = server().service;
  assert.deepEqual(await later.send("m1", waits), first, "the first time is told");
  assert.deepEqual(await result(later.send("m2", waits)), { kind: "noReceiver" }, "an answer that it found nobody stands too");
  assert.deepEqual(engine.sent, ["m1", "m2"]);
  assert.doesNotMatch(JSON.stringify(rows()), /secret/u, "no value is kept");
  assert.match(JSON.stringify(rows()), /iban/u);
});

test("an identifier belongs to one content and one person", async (context) => {
  const { engine, server, result } = platform(context);
  engine.send = async () => answered(undecided);
  await server().service.send("m", waits);
  for (const [who, request] of [["operator", { ...waits, businessKey: "4712" }], ["operator", { name: "paid", receivers: "waitingOrStart" }], ["operator-2", waits]] as const) {
    assert.equal(await result(server(who).service.send("m", request)), "conflict");
  }
  assert.equal(engine.sent.length, 1);
});

test("whoever is no operator may start a process, reaches no instance that waits, and sees only what is their own", async (context) => {
  const { engine, server, result, rows } = platform(context);
  const clerk = server("clerk").service;
  for (const receivers of ["waiting", "waitingOrStart"] as const) assert.equal(await result(clerk.send("m", { ...waits, receivers })), "forbidden");
  assert.deepEqual([engine.sent, rows()], [[], []]);
  assert.deepEqual(await result(clerk.send("m", starts)), delivered);
  await server().service.send("o", waits);
  assert.deepEqual((await clerk.find("m"))?.result, delivered);
  assert.equal(await clerk.find("o"), null);
  assert.equal(await clerk.find("unknown"), null);
  assert.deepEqual((await server("operator-2").service.find("m"))?.result, delivered);
});

test("a request waits so long and is told that nobody knows yet, while its one sending goes on and stores its answer", async (context) => {
  const { engine, server, result, rows } = platform(context);
  let end: (sent: Sent) => void = () => undefined;
  engine.send = async () => await new Promise<Sent>((resolve) => { end = resolve; });
  const { service } = server("operator", 20);
  assert.deepEqual(await result(service.send("m", waits)), undecided);
  assert.deepEqual(await result(service.send("m", waits)), undecided);
  assert.deepEqual((await service.find("m"))?.result, undecided);
  assert.equal(engine.sent.length, 1, "asking again adds no sending");
  const joined = server("operator", 5_000).service;
  const other = joined.send("m", waits);
  while (engine.sent.length < 2) await new Promise((resolve) => setImmediate(resolve));
  end(answered(delivered));
  assert.deepEqual(await result(other), delivered, "another server sends it under the same identifier, which the engine acts on once");
  assert.equal(rows().length, 1);
  assert.deepEqual((await service.find("m"))?.result, delivered);
});

test("what is not decided is sent again under the same identifier, and is never stored", async (context) => {
  const { engine, server, result } = platform(context);
  for (const open of [undecided, { kind: "notTaken", code: "full" }, { kind: "operatorNeeded", code: "host.cutOffLoop" }] as const) {
    engine.send = async () => answered(open);
    assert.deepEqual(await result(server().service.send("m", waits)), open);
    assert.deepEqual((await server().service.find("m"))?.result, undecided);
  }
  engine.send = async () => answered(delivered);
  assert.deepEqual(await result(server().service.send("m", waits)), delivered);
  assert.equal(engine.sent.length, 4);
});

test("a server that ended before or after the sending loses nothing: the next one sends again, and the recovery stores what was settled", async (context) => {
  const { at, engine, reports, server, result } = platform(context);
  engine.send = async () => { throw new Error("the server ended"); };
  for (const id of ["before", "after"]) assert.deepEqual(await result(server().service.send(id, waits)), undecided, "nobody may be told that nothing was sent");
  assert.equal(reports.length, 2);
  const { service, settle } = server();
  assert.deepEqual([await settle(), engine.asked], [{ again: false, failure: null }, []], "not before half a minute");
  at.now += 31 * second;
  engine.settled = async (commandId) => commandId === "after" ? delivered : null;
  await settle();
  assert.deepEqual(engine.asked.sort(), ["after", "before"]);
  assert.deepEqual((await service.find("after"))?.result, delivered);
  engine.send = async () => answered({ kind: "started", instance: { processInstanceId: "new", hostingProcessInstanceId: "new" } });
  assert.equal((await service.find("before"))?.result.kind, "undecided");
  assert.deepEqual(await result(service.send("before", waits)), { kind: "started", instance: { processInstanceId: "new", hostingProcessInstanceId: "new" } });
  assert.deepEqual(await result(service.send("after", waits)), delivered);
  assert.deepEqual(engine.sent, ["before", "after", "before"]);
});

test("a Message whose answer Temporal may have forgotten is not sent again", async (context) => {
  const { at, engine, server, result } = platform(context);
  const { service, settle } = server();
  engine.send = async () => answered(undecided);
  for (const id of ["asked", "sent", "young"]) await service.send(id, waits);
  at.now += 3 * day - hour - 1;
  await service.send("young", waits);
  assert.equal(engine.sent.length, 4, "the last moment");
  engine.retentionMs = null;
  at.now += 1;
  assert.deepEqual(await result(service.send("sent", waits)), undecided, "nobody says how long it is kept");
  assert.equal(engine.sent.length, 4);
  engine.retentionMs = 3 * day;
  assert.deepEqual(await result(service.send("sent", waits)), lost);
  engine.settled = async (commandId) => commandId === "young" ? delivered : null;
  await settle();
  assert.deepEqual([(await service.find("asked"))?.result, (await service.find("young"))?.result], [lost, delivered], "the engine is asked a last time");
  engine.send = async () => answered(delivered);
  assert.deepEqual(await result(service.send("asked", waits)), lost);
  assert.equal(engine.sent.length, 4);
});

test("after a restored backup an identifier that the engine knows for another Message is no row of this one", async (context) => {
  const { engine, server, result, rows, forget } = platform(context);
  await server().service.send("m", waits);
  forget();
  engine.send = async () => ({ kind: "conflict" });
  assert.equal(await result(server().service.send("m", { ...waits, businessKey: "4712" })), "conflict");
  assert.deepEqual(rows(), []);
  engine.send = async () => answered(delivered);
  assert.deepEqual(await result(server().service.send("m", waits)), delivered, "the same Message gets its answer from the engine");
});

test("the engine's word is told although the platform cannot store it", async (context) => {
  const { engine, reports, server, result } = platform(context);
  const { service, repository } = server();
  engine.send = async () => { repository.close(); return answered(delivered); };
  assert.deepEqual(await result(service.send("m", waits)), delivered);
  assert.equal(reports.length, 1);
  assert.deepEqual((await server().service.find("m"))?.result, undecided);
});

test("one step of the recovery asks for so many at most, and while the engine does not answer for a few", async (context) => {
  const { at, engine, server } = platform(context);
  const { service, settle } = server();
  engine.send = async () => answered(undecided);
  for (let number = 0; number < openAskedAtOnce + 10; number += 1) await service.send(`m${String(number)}`, waits);
  at.now += 31 * second;
  assert.equal((await settle()).again, true);
  assert.equal(engine.asked.length, openAskedAtOnce);
  assert.equal((await settle()).again, false);
  assert.equal(engine.asked.length, openAskedAtOnce + 10, "the others come next, and none twice");
  at.now += hour;
  engine.asked.length = 0;
  const silence = new Error("Temporal does not answer");
  engine.settled = async () => { await new Promise((resolve) => setImmediate(resolve)); throw silence; };
  const { failure } = await settle();
  assert.equal(failure?.error, silence);
  assert.ok(engine.asked.length <= 5, String(engine.asked.length));
});
