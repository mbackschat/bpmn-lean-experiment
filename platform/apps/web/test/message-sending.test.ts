/** One press sends one Message, whatever is pressed, repeated or reloaded afterwards. */
import assert from "node:assert/strict";
import { test } from "node:test";

import type { MessageResult, SendMessageRequest, SentMessage, SentSignal } from "@bpmn-lean/platform-contracts";

import { DefinitionApiError } from "../src/definitions-api.ts";
import { MessageNotSentError, openMessageRepeats, sendMessage } from "../src/message-sending.ts";
import { OpenRequestKind, OpenRequests, noVersion, openRequestsKey } from "../src/open-requests.ts";
import { NotAdmittedError } from "../src/page-person.ts";
import { sendOnce } from "../src/sending.ts";
import { MessageUnansweredError } from "../src/sent-messages-api.ts";
import { signalKind } from "../src/signal-sending.ts";

const request: SendMessageRequest = { name: "paid", receivers: "waiting", businessKey: "4711" };
const delivered: MessageResult = { kind: "delivered", instance: { processInstanceId: "i", hostingProcessInstanceId: "i" } };
const undecided: MessageResult = { kind: "undecided" };
const error = (status: number, code: ConstructorParameters<typeof DefinitionApiError>[1], message = "The platform's words.") => new DefinitionApiError(status, code, message);

/** A tab whose storage outlives a reload, and a platform that gives the next of `answers` to each sending. */
function tab() {
  const kept = new Map<string, string>();
  const storage = { getItem: (key: string) => kept.get(key) ?? null, setItem: (key: string, value: string) => { kept.set(key, value); } };
  const sent: string[] = [];
  const answers: (MessageResult | Error)[] = [];
  const waited: number[] = [];
  let [drawn, opened] = [0, 0];
  const reload = () => {
    const requests = new OpenRequests(storage, undefined, undefined, openRequestsKey.messages);
    requests.show(OpenRequestKind.SentMessage, {});
    return {
      send: (over: Partial<SendMessageRequest> = {}) => sendMessage({
        requests, request: { ...request, ...over }, createId: () => `id-${String(drawn += 1)}`, onOpen: () => { opened += 1; }, wait: async (seconds) => { waited.push(seconds); },
        api: { send: async (commandId, { name, receivers }): Promise<SentMessage> => {
          sent.push(commandId);
          const answer = answers.shift() ?? undecided;
          if (answer instanceof Error) throw answer;
          return { commandId, sentAt: "2027-01-01T10:00:00.000Z", name, receivers, result: answer };
        } },
      }),
      open: () => requests.open(OpenRequestKind.SentMessage, noVersion).map(({ id, taken }) => taken === true ? `${id} taken` : id),
    };
  };
  return { reload, sent, answers, waited, kept, opened: () => opened };
}

test("an open Message is asked after under its one identifier, by the page itself and by later presses, also after a reload", async () => {
  const { reload, sent, answers, waited, opened } = tab();
  const page = reload();
  assert.equal((await page.send()).result.kind, "undecided");
  assert.deepEqual(sent, Array.from({ length: openMessageRepeats + 1 }, () => "id-1"));
  assert.deepEqual([waited, opened()], [[5, 5, 5], 3]);
  assert.deepEqual(page.open(), ["id-1"]);

  answers.push({ kind: "notTaken", code: "full" }, delivered);
  const later = reload();
  assert.deepEqual(later.open(), ["id-1"], "a reload forgets nothing");
  assert.deepEqual((await later.send()).result, delivered);
  assert.deepEqual([sent.slice(4), later.open()], [["id-1", "id-1"], []]);

  answers.push({ kind: "noReceiver" }, delivered);
  await later.send();
  await later.send();
  assert.deepEqual(sent.slice(6), ["id-2", "id-3"], "an answer that stands belongs to its identifier, so the next press is a new Message");
});

test("other entries are another Message while the first one is open", async () => {
  const { reload, sent, answers } = tab();
  const page = reload();
  answers.push(new MessageUnansweredError("No answer came back."), delivered);
  await assert.rejects(page.send(), MessageNotSentError);
  await page.send({ businessKey: "4712" });
  assert.deepEqual([sent, page.open()], [["id-1", "id-2"], ["id-1"]]);
});

test("the engine that needs a person is not asked again by the page", async () => {
  const { reload, sent, answers, waited } = tab();
  const page = reload();
  answers.push({ kind: "operatorNeeded", code: "halted" });
  assert.equal((await page.send()).result.kind, "operatorNeeded");
  assert.deepEqual([sent, waited, page.open()], [["id-1"], [], ["id-1"]]);
});

test("only the first sending is told as one that sent nothing, and its identifier is not kept", async () => {
  const told = async (answers: readonly (MessageResult | Error)[]) => {
    const { reload, answers: given } = tab();
    const page = reload();
    given.push(...answers);
    const failure = await page.send().then(() => "", (cause: unknown) => cause instanceof MessageNotSentError ? cause.message : String(cause));
    return [failure, page.open()] as const;
  };
  for (const [cause, words] of [
    [error(403, "forbidden"), /^This try sent nothing\. Only members of the operations group.*Ask one of them to send it\.$/u],
    [error(400, "invalidRequest"), /^This try sent nothing\. The platform's words\.$/u],
    [new NotAdmittedError("This did nothing, because your sign-in has ended."), /^This did nothing, because your sign-in has ended\.$/u],
  ] as const) {
    const [first, open] = await told([cause]);
    assert.match(first, words);
    assert.deepEqual(open, []);
    const [repeat, still] = await told([undecided, cause]);
    // Whoever has left the group is refused the same entries too, and a colleague's sending would be a second Message.
    if (words.source.includes("operations group")) assert.equal(repeat, `This try sent nothing. Only members of the operations group can send a Message to an instance that waits. What became of the earlier sending of this Message is still open: choose “Ask what became of it” before anybody sends it anew, since from another person it is a second Message.`);
    else assert.match(repeat, /What became of the earlier sending of this Message is still open\. Send the same entries again here/u);
    assert.deepEqual(still, ["id-1"]);
  }
  for (const cause of [new MessageUnansweredError("No answer came back."), error(500, "internalFailure"), new TypeError("no JSON")]) {
    const [failure, open] = await told([cause]);
    assert.match(failure, /^It is not known whether the platform took the Message.*neither delivers the Message twice\.$/u);
    assert.deepEqual(open, ["id-1"]);
  }
  assert.deepEqual(await told([error(409, "conflict")]), ["This try sent nothing, because its identifier belongs to another Message already. Send the same again: it gets another identifier.", []]);
  const [conflict, open] = await told([undecided, error(409, "conflict")]);
  assert.match(conflict, /^This try sent nothing\. Its identifier id-1 belongs to a Message with other content or from another person\. Before you send it anew, look/u);
  assert.deepEqual(open, ["id-1 taken"]);
});

test("whoever leaves the operations group while their Signal is open is sent to a member, who sees it among those sent last", async () => {
  const answers: (SentSignal | Error)[] = [{ commandId: "id-1", result: { kind: "undecided" } } as SentSignal, error(403, "forbidden")];
  const send = async (): Promise<SentSignal> => {
    const answer = answers.shift();
    if (answer === undefined || answer instanceof Error) throw answer ?? new Error("no further answer");
    return answer;
  };
  const requests = new OpenRequests({ getItem: () => null, setItem: () => undefined });
  await assert.rejects(sendOnce({ kind: signalKind, api: { send }, requests, request: { name: "price list changed" }, onOpen: () => undefined, createId: () => "id-1", wait: async () => undefined }), {
    message: "This try sent nothing. Only members of the operations group can send a Signal. What became of the earlier sending of this Signal is still open: ask one of them to look for it among the Signals sent last before anybody sends it anew, since that is a second Signal, which reaches everybody who waits by then.",
  });
});

test("the Messages of Operations and the starts of Definitions overwrite nothing of each other", async () => {
  const { reload, kept } = tab();
  const storage = { getItem: (key: string) => kept.get(key) ?? null, setItem: (key: string, value: string) => { kept.set(key, value); } };
  const definitions = new OpenRequests(storage);
  const page = reload();
  await page.send();
  (await definitions.send({ kind: OpenRequestKind.Start, definition: { processId: "Order", version: 1 }, values: "" }, () => "start-1")).unanswered();
  assert.deepEqual(reload().open(), ["id-1"]);
  assert.deepEqual(new OpenRequests(storage).open(OpenRequestKind.Start, { processId: "Order", version: 1 }).map(({ id }) => id), ["start-1"]);
});
