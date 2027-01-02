import assert from "node:assert/strict";

import { SentMessageRecovery, openAskedInOneStep } from "@bpmn-lean/platform-operate";
import type { SentMessageRepository, SentMessageToStore, SentSignalRepository } from "@bpmn-lean/platform-operate";

export const second = 1_000;
export const hour = 3_600 * second;

/** One store, and what a test changes behind its back. Ages are of the store's own clock. */
export type SentMessageStore = Readonly<{
  repository: SentMessageRepository;
  /** Makes the Message that much older, its next turn with it. */
  age(commandId: string, ms: number): Promise<void>;
  /** In how many milliseconds its turn comes. */
  turnIn(commandId: string): Promise<number>;
  /** Every stored text, to look for a value that must not be there. */
  texts(): Promise<string>;
  damage(commandId: string): Promise<void>;
}>;

export const message = (commandId: string, over: Partial<SentMessageToStore> = {}): SentMessageToStore => ({
  commandId, actorId: "shop\u0000", contentSha256: "ab".repeat(32), engineSha256: "12".repeat(32), name: "payment received \u{1F4B6}", receivers: "waitingOrStart", businessKey: "", processInstanceId: null,
  valueNames: { match: ["order"], variables: ["amount"] }, ...over,
});

const delivered = { kind: "delivered", instance: { processInstanceId: "i\u00e9", hostingProcessInstanceId: null }, signalsUnderWay: true } as const;
const nobody = { kind: "noReceiver" } as const;
const near = (actual: number, expected: number) => { assert.ok(Math.abs(actual - expected) < 20 * second, `${String(actual)} is not about ${String(expected)}`); };

/** One identifier has one row with the Message that came first, and one answer, the first. */
export async function exerciseOneAnswerEach({ repository, texts }: SentMessageStore): Promise<void> {
  const id = "order 4711/\u00fc\u0000";
  assert.equal(await repository.find(id), null);
  const taken = await repository.take(message(id));
  assert.deepEqual({ ...taken, sentAtEpochMs: 0, ageMs: 0 }, {
    commandId: id, actorId: "shop\u0000", contentSha256: "ab".repeat(32), engineSha256: "12".repeat(32), name: "payment received \u{1F4B6}", receivers: "waitingOrStart", sentAtEpochMs: 0, ageMs: 0, result: null,
  });
  const other = await repository.take(message(id, { actorId: "another", contentSha256: "cd".repeat(32), engineSha256: "34".repeat(32), name: "other", receivers: "start" }));
  assert.deepEqual({ ...other, ageMs: 0 }, { ...taken, ageMs: 0 }, "the Message that came first stays");
  const both = await Promise.all([repository.take(message("twice", { actorId: "one" })), repository.take(message("twice", { actorId: "two" }))]);
  assert.equal(both[0].actorId, both[1].actorId, "two at once are one");

  assert.equal(await repository.answer(id, "cd".repeat(32), nobody), null, "the answer to another content");
  assert.equal(await repository.answer("unknown", "ab".repeat(32), nobody), null);
  assert.deepEqual(await repository.answer(id, "ab".repeat(32), delivered), delivered);
  assert.deepEqual(await repository.answer(id, "ab".repeat(32), nobody), delivered, "the first answer stands");
  assert.deepEqual((await repository.find(id))?.result, delivered);
  assert.deepEqual((await repository.take(message(id))).result, delivered);
  await repository.withdraw(id, "ab".repeat(32));
  assert.deepEqual((await repository.find(id))?.result, delivered, "what was answered is not withdrawn");

  await repository.withdraw("twice", "cd".repeat(32));
  assert.notEqual(await repository.find("twice"), null, "the row of another content");
  await repository.withdraw("twice", "ab".repeat(32));
  assert.equal(await repository.find("twice"), null);
  await repository.take(message("keyed", { businessKey: "4711", processInstanceId: "waits", receivers: "waiting", valueNames: {} }));
  assert.match(await texts(), /order.*amount/u);
}

/** The recovery gets only what has no answer and whose turn has come, the longest waiting first, and each again after as long as it is old. */
export async function exerciseTurns({ repository, age, turnIn }: SentMessageStore): Promise<void> {
  for (const id of ["new", "first", "second", "third", "old", "answered"]) await repository.take(message(id));
  assert.deepEqual(await repository.takeDue(10), []);
  near(await turnIn("new"), 30 * second);
  await repository.answer("answered", "ab".repeat(32), nobody);
  for (const [id, ms] of [["third", 50], ["first", 200], ["second", 100], ["answered", 300]] as const) await age(id, ms * second);
  const due = await repository.takeDue(2);
  assert.deepEqual(due.map(({ commandId }) => commandId).sort(), ["first", "second"]);
  for (const { contentSha256, engineSha256 } of due) assert.deepEqual([contentSha256, engineSha256], ["ab".repeat(32), "12".repeat(32)]);
  for (const { commandId, ageMs } of due) near(ageMs, commandId === "first" ? 200 * second : 100 * second);
  assert.deepEqual((await repository.takeDue(10)).map(({ commandId }) => commandId), ["third"], "whoever had its turn waits");
  near(await turnIn("first"), 200 * second);
  await age("old", 40 * hour);
  assert.deepEqual((await repository.takeDue(10)).map(({ commandId }) => commandId), ["old"]);
  near(await turnIn("old"), hour);
  near(await turnIn("new"), 30 * second);
}

/**
 * Each Message is asked for within three steps although the engine never answers for five of them and fails for five others, wherever in the order
 * those ten stand. All are so old that they have their turns an hour apart, at which a turn that was taken and not used would meet the same ten
 * before it again. A step ends early only once it has met five of the ten, so there are two such steps at most.
 */
export async function exerciseTurnsBesideBadOnes({ repository, age }: SentMessageStore): Promise<void> {
  const silent = Array.from({ length: 5 }, (_, number) => `silent ${String(number)}`);
  const failing = Array.from({ length: 5 }, (_, number) => `failing ${String(number)}`);
  for (const before of [0, 20]) {
    const good = Array.from({ length: openAskedInOneStep - 10 }, (_, number) => `good ${String(before)} ${String(number)}`);
    const ids = [...good.slice(0, before), ...silent, ...failing, ...good.slice(before)];
    for (const id of ids) await repository.take(message(id));
    for (const id of ids) await age(id, 2 * hour);
    const unasked = new Set(ids);
    let steps = 0;
    while (unasked.size > 0 && steps < 24) {
      const halfMs = 1_500;
      const begun = Date.now();
      await new SentMessageRecovery({
        repository,
        sender: { settled: async (id) => {
          unasked.delete(id);
          await new Promise((resolve) => { setTimeout(resolve, silent.includes(id) ? Math.max(0, begun + halfMs + 50 - Date.now()) : 0); });
          if (failing.includes(id)) throw new Error("the answer cannot be read");
          return silent.includes(id) ? null : { kind: "answered", result: nobody };
        } },
        retention: { read: async () => ({ retentionMs: 72 * hour, failure: null }) },
      }).step(begun + 2 * halfMs);
      steps += 1;
      for (const id of ids) await age(id, hour);
    }
    assert.deepEqual([[...unasked], steps <= 3], [[], true], `after ${String(steps)} steps, with ${String(before)} before the ten`);
    for (const id of ids) await repository.withdraw(id, "ab".repeat(32));
  }
}

/** The Messages sent last come first, in pages that neither repeat nor miss one while others are sent, and a row that cannot be read hides no other. */
export async function exerciseNewest({ repository, age, damage }: SentMessageStore): Promise<void> {
  assert.deepEqual(await repository.newest(2, null), { sent: [], next: null });
  const agesInSeconds = [["at once/\u{1F4B6}", 50], ["at once/a", 50], ["at once/b", 50], ["at once/c", 50], ["older", 100], ["oldest", 200]] as const;
  for (const [id, seconds] of agesInSeconds) {
    await repository.take(message(id, { businessKey: id === "older" ? null : "4711" }));
    await age(id, seconds * second);
  }
  await repository.answer("older", "ab".repeat(32), delivered);
  await repository.answer("at once/b", "ab".repeat(32), nobody);
  await damage("at once/b");
  const first = await repository.newest(4, null);
  // Those of one moment stand in the order of their identifiers, whatever the store; in PostgreSQL they were taken one after the other.
  assert.equal(first.sent.length, 4);
  assert.equal(first.sent.filter((each) => each === null).length, 1, "the damaged one is counted and not told");
  assert.deepEqual(first.sent.flatMap((each) => each === null ? [] : [each.commandId]).sort(), ["at once/a", "at once/c", "at once/\u{1F4B6}"]);
  await repository.take(message("sent while somebody reads"));
  const { sent, next } = await repository.newest(4, first.next);
  assert.deepEqual(sent.map((each) => each === null ? null : [each.commandId, each.actorId, each.name, each.receivers, each.businessKey, each.result]), [
    ["older", "shop\u0000", "payment received \u{1F4B6}", "waitingOrStart", null, delivered],
    ["oldest", "shop\u0000", "payment received \u{1F4B6}", "waitingOrStart", "4711", null],
  ]);
  assert.equal(next, null);
  assert.equal((await repository.newest(1, null)).sent[0]?.commandId, "sent while somebody reads");
  const single: string[] = [];
  for (let page = await repository.newest(1, null); ; page = await repository.newest(1, page.next)) {
    single.push(...page.sent.map((each) => each?.commandId ?? "damaged"));
    if (page.next === null) break;
  }
  assert.deepEqual([single.length, new Set(single).size], [7, 7], "each once, one page each");
}

/** What a request can carry at most is taken, and nothing longer, however it came there. */
export async function exerciseBounds({ repository }: SentMessageStore): Promise<void> {
  const longest = { name: "n".repeat(65_536), businessKey: "\u{1F4B6}".repeat(255), processInstanceId: "i".repeat(65_536) };
  assert.equal((await repository.take(message("\u{1F4B6}".repeat(255), longest))).name, longest.name);
  await repository.take(message("\u0000", { name: "\u0000" }));
  assert.equal((await repository.find("\u0000"))?.name, "\u0000");
  for (const [commandId, over] of [["\u{1F4B6}".repeat(256), {}], ["a", { name: `${longest.name}n` }], ["b", { name: "" }], ["c", { businessKey: `${longest.businessKey}k` }],
    ["d", { processInstanceId: `${longest.processInstanceId}i` }], ["e", { valueNames: { match: ["m".repeat(65_536)] } }], ["f", { engineSha256: "12" }]] as const) {
    await assert.rejects(repository.take(message(commandId, over)), `${commandId.slice(0, 2)} is taken`);
  }
}

/** A damaged row fails whoever asks for it, and nobody else. */
export async function exerciseDamage({ repository, damage }: SentMessageStore): Promise<void> {
  await repository.take(message("damaged"));
  await repository.answer("damaged", "ab".repeat(32), nobody);
  await repository.take(message("whole"));
  await damage("damaged");
  await assert.rejects(repository.find("damaged"));
  await assert.rejects(repository.take(message("damaged")));
  assert.equal((await repository.take(message("whole"))).result, null);
}

/** A Signal is kept in the same table and is none of the Messages, whichever statement asks. */
export async function exerciseKinds({ repository, age }: SentMessageStore, signals: SentSignalRepository): Promise<void> {
  const failedReceivers = Array.from({ length: 1_000 }, (_, number) => {
    const processInstanceId = `00000000-0000-4000-8000-${String(number).padStart(12, "0")}`;
    return { instance: { processInstanceId, hostingProcessInstanceId: processInstanceId }, startEventId: null, refusal: { outcome: "rolledBack", code: "host.capacity.stimulus" } } as const;
  });
  const reached = { kind: "broadcast", delivered: 2, started: 0, noLongerWaiting: 0, failed: 1_000, failedReceivers, cutShort: false, startsNotAsked: 1 } as const;
  const { businessKey, processInstanceId, receivers, ...both } = message("both", { valueNames: { variables: ["percent"] } });
  assert.deepEqual([businessKey, processInstanceId, receivers], ["", null, "waitingOrStart"]);
  const signal = { ...both, actorId: "prices", businessKey: null, processInstanceId: null, receivers: null };
  await repository.take(message("both"));
  assert.equal(await signals.find("both"), null);
  const taken = await signals.take(signal);
  assert.deepEqual([taken.actorId, taken.receivers, taken.result], ["prices", null, null]);
  await age("both", 100 * second);
  assert.deepEqual((await signals.takeDue(10)).map(({ commandId }) => commandId), ["both"]);
  assert.deepEqual((await repository.takeDue(10)).map(({ commandId }) => commandId), ["both"], "the Message keeps its own turn");
  assert.deepEqual(await signals.answer("both", "ab".repeat(32), reached), reached);
  assert.equal((await repository.find("both"))?.result, null);
  await signals.withdraw("both", "ab".repeat(32));
  await repository.withdraw("both", "ab".repeat(32));
  assert.deepEqual([await repository.find("both"), (await signals.find("both"))?.result], [null, reached]);
  await repository.take(message("a Message alone"));
  assert.deepEqual((await signals.newest(10, null)).sent.map((each) => each?.commandId), ["both"]);
  assert.deepEqual((await repository.newest(10, null)).sent.map((each) => each?.commandId), ["a Message alone"]);
}
