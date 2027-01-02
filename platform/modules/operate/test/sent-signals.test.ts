import assert from "node:assert/strict";
import { mkdtempSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";
import type { TestContext } from "node:test";

import type { FinalMessageResult, FinalSignalResult, SendSignalRequest, SignalResult } from "@bpmn-lean/platform-contracts";
import {
  SentMessageRecovery, SentMessageService, SentSignalRecovery, SentSignalService, SqliteSentMessageRepository, SqliteSentSignalRepository, openAskedInOneStep, stepOfEveryKind,
} from "@bpmn-lean/platform-operate";
import type { MessageSender, SignalSender } from "@bpmn-lean/platform-operate";

const second = 1_000;
const day = 86_400 * second;
const prices: SendSignalRequest = { name: "price list changed", variables: [{ name: "iban", value: { kind: "string", value: "DE02 secret" } }] };
const reached: FinalSignalResult = { kind: "broadcast", delivered: 3, started: 1, noLongerWaiting: 0, failed: 0, failedReceivers: [], cutShort: false, startsNotAsked: 0 };
const delivered: FinalMessageResult = { kind: "delivered", instance: { processInstanceId: "waiting", hostingProcessInstanceId: "waiting" } };

/** Both kinds over one store in a file, each with an engine whose words a test sets. */
function platform(context: TestContext) {
  const directory = mkdtempSync(join(tmpdir(), "bpmn-lean-sent-signals-"));
  const databaseFile = join(directory, "operate.sqlite");
  const at = { now: 1_000 * day };
  const engine = {
    sent: [] as string[], asked: [] as string[],
    signal: async (_id: string): Promise<SignalResult> => reached,
    signalSettled: async (_id: string): Promise<FinalSignalResult | null> => null,
    messageSettled: async (_id: string): Promise<FinalMessageResult | null> => null,
  };
  const retention = { read: async () => ({ retentionMs: 3 * day, failure: null }) };
  const signals = new SqliteSentSignalRepository(databaseFile, () => at.now);
  const messages = new SqliteSentMessageRepository(databaseFile, () => at.now);
  context.after(() => { signals.close(); messages.close(); rmSync(directory, { recursive: true, force: true }); });
  const answered = <Result>(result: Result | null) => result === null ? null : { kind: "answered", result } as const;
  const signalSender: SignalSender = {
    send: async (id) => { engine.sent.push(id); return { kind: "answered", result: await engine.signal(id) }; },
    contentSha256: () => "12".repeat(32),
    settled: async (id) => { engine.asked.push(`signal ${id}`); return answered(await engine.signalSettled(id)); },
  };
  const messageSender: MessageSender = {
    send: async () => ({ kind: "answered", result: { kind: "undecided" } }),
    contentSha256: () => "34".repeat(32),
    settled: async (id) => { engine.asked.push(`message ${id}`); return answered(await engine.messageSettled(id)); },
  };
  const options = (who: string, isOperator = () => who.startsWith("operator")) => ({
    retention, actors: { resolveActor: () => ({ id: who, groups: [] }) }, mayOperate: isOperator, answerWithinMs: 5_000, reportFailure: assert.ifError,
  });
  const recoveries = [new SentMessageRecovery({ repository: messages, sender: messageSender, retention }), new SentSignalRecovery({ repository: signals, sender: signalSender, retention })];
  return {
    at, engine, signals,
    signalsOf: (who = "operator", isOperator?: () => boolean) => new SentSignalService({ ...options(who, isOperator), repository: signals, sender: signalSender }),
    messagesOf: (who = "operator") => new SentMessageService({ ...options(who), repository: messages, sender: messageSender }),
    step: async (withinMs = 10_000) => await stepOfEveryKind(recoveries, Date.now() + withinMs),
  };
}

/** What an operator is told of one. */
async function found(service: SentSignalService, commandId: string) {
  const signal = await service.find(commandId);
  return signal === "forbidden" ? assert.fail(signal) : signal;
}

test("a Signal is sent once, for the operations group alone, and its list tells what it reached", async (context) => {
  const { at, engine, signals, signalsOf } = platform(context);
  const sent = { commandId: "prices-2027-01", sentAt: new Date(at.now).toISOString(), name: "price list changed", result: reached };
  assert.deepEqual(await signalsOf("clerk").send("prices-2027-01", prices), { kind: "forbidden" });
  assert.equal(await signals.find("prices-2027-01"), null);
  for (let time = 0; time < 2; time += 1) assert.deepEqual(await signalsOf().send("prices-2027-01", prices), { kind: "sent", signal: sent });
  assert.deepEqual(engine.sent, ["prices-2027-01"]);
  for (const [who, request] of [["operator", { name: prices.name }], ["operator 2", prices]] as const) assert.deepEqual(await signalsOf(who).send("prices-2027-01", request), { kind: "conflict" });
  assert.deepEqual(await signalsOf("operator 2").find("prices-2027-01"), sent);
  assert.equal(await signalsOf("clerk").find("prices-2027-01"), "forbidden");
  assert.deepEqual(await signalsOf().list(null), { signals: [{ ...sent, sentBy: "operator" }], next: null });
  assert.equal(await signalsOf("clerk").list(null), null);
});

test("a sender who has left the operations group reads no Signal any more, not even the own one", async (context) => {
  const { signals, signalsOf } = platform(context);
  let isOperator = true;
  const sender = signalsOf("ann", () => isOperator);
  await sender.send("prices", prices);
  assert.deepEqual((await found(sender, "prices"))?.result, reached);
  isOperator = false;
  for (const id of ["prices", "unknown"]) assert.equal(await sender.find(id), "forbidden", "nobody is told whether there is one");
  assert.deepEqual([await sender.send("prices", prices), await sender.list(null)], [{ kind: "forbidden" }, null]);
  assert.deepEqual((await signals.find("prices"))?.result, reached);
});

test("whoever may see a Signal reads all who did not take it, also later and if somebody else sent it, and the list names the first", async (context) => {
  const { engine, signalsOf } = platform(context);
  const failedReceivers = Array.from({ length: 1_000 }, (_, number) => ({ instance: null, startEventId: `Start_${String(number)}`, refusal: { outcome: "rejected", code: "x" } }) as const);
  const result: SignalResult = { kind: "broadcast", delivered: 0, started: 0, noLongerWaiting: 0, failed: 1_200, failedReceivers, cutShort: false, startsNotAsked: 0 };
  engine.signal = async () => result;
  const told = await signalsOf().send("prices", prices);
  assert.deepEqual(told.kind === "sent" ? told.signal.result : told, result);
  assert.deepEqual((await found(signalsOf("operator 2"), "prices"))?.result, result);
  assert.deepEqual((await signalsOf("operator 2").list(null))?.signals.map((signal) => signal.result), [{ ...result, failedReceivers: failedReceivers.slice(0, 20) }]);
});

test("a Message and a Signal may have the same identifier, and neither hears of the other", async (context) => {
  const { engine, signalsOf, messagesOf, at, step } = platform(context);
  await messagesOf().send("4711", { name: "paid", receivers: "waiting" });
  assert.equal((await signalsOf().send("4711", prices)).kind, "sent");
  assert.deepEqual((await messagesOf().find("4711"))?.result, { kind: "undecided" });
  engine.signal = async () => ({ kind: "undecided" });
  await signalsOf().send("4712", prices);
  at.now += 31 * second;
  await step();
  assert.deepEqual(engine.asked.sort(), ["message 4711", "signal 4712"]);
  assert.deepEqual([(await messagesOf().list(null))?.messages.length, (await signalsOf().list(null))?.signals.length], [1, 2]);
});

test("a Signal that no answer tells of is asked for, and in the end nobody knows what it reached", async (context) => {
  const { at, engine, signalsOf, step } = platform(context);
  engine.signal = async () => ({ kind: "undecided" });
  for (const id of ["settled", "forgotten"]) await signalsOf().send(id, prices);
  engine.signalSettled = async (id) => id === "settled" ? reached : null;
  at.now += 31 * second;
  assert.deepEqual(await step(), { again: false, failure: null });
  assert.deepEqual([(await found(signalsOf(), "settled"))?.result, (await found(signalsOf(), "forgotten"))?.result], [reached, { kind: "undecided" }]);
  at.now += 3 * day;
  await step();
  assert.deepEqual((await found(signalsOf(), "forgotten"))?.result, { kind: "mayHaveBeenDelivered" });
  assert.deepEqual(engine.sent, ["settled", "forgotten"], "nobody sends it again");
});

test("questions for Signals that nobody answers hold back no Message, however many, nor those for Messages a Signal", { timeout: 20_000 }, async (context) => {
  const { at, engine, signalsOf, messagesOf, step } = platform(context);
  const many = openAskedInOneStep + 10;
  engine.signal = async () => ({ kind: "undecided" });
  for (let number = 0; number < many; number += 1) {
    await signalsOf().send(`s${String(number)}`, prices);
    await messagesOf().send(`m${String(number)}`, { name: "paid", receivers: "waiting" });
  }
  const openOf = async (find: (id: string) => Promise<Readonly<{ result: Readonly<{ kind: string }> }> | null>, letter: string) =>
    (await Promise.all(Array.from({ length: many }, async (_, number) => (await find(`${letter}${String(number)}`))?.result.kind))).filter((kind) => kind === "undecided").length;
  const open = async () => [await openOf(async (id) => await messagesOf().find(id), "m"), await openOf(async (id) => await found(signalsOf(), id), "s")];
  const silence = () => {
    let release: () => void = () => undefined;
    const answer = new Promise<null>((resolve) => { release = () => { resolve(null); }; });
    return { answer: async () => await answer, release };
  };
  const passes = async (left: readonly number[], release: () => void) => {
    at.now += 3_600 * second;
    const stepping = step();
    for (const deadline = Date.now() + 5_000; String(await open()) !== String(left) && Date.now() < deadline;) await new Promise((resolve) => setImmediate(resolve));
    const reachedMeanwhile = await open();
    release();
    await stepping;
    assert.deepEqual(reachedMeanwhile, left);
  };
  const signalsSilent = silence();
  engine.signalSettled = signalsSilent.answer;
  engine.messageSettled = async () => delivered;
  await passes([0, many], signalsSilent.release);

  const messagesSilent = silence();
  engine.messageSettled = messagesSilent.answer;
  engine.signalSettled = async () => reached;
  for (let number = 0; number < many; number += 1) await messagesOf().send(`later${String(number)}`, { name: "paid", receivers: "waiting" });
  await passes([0, 0], messagesSilent.release);
});
