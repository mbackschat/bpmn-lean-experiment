import { createHash } from "node:crypto";

import { isFinalMessageResult, serializeSendMessageRequest } from "@bpmn-lean/platform-contracts";
import type { FinalMessageResult, MessageReceivers, MessageResult, SendMessageRequest, SentMessage } from "@bpmn-lean/platform-contracts";
import type { ActorContext, ActorResolver } from "@bpmn-lean/platform-identity-policy";

import type { EngineRetention } from "./engine-retention.js";

/** A Message as it is kept: no value of it, only the names of those it gave, and the digest by which a repeat is told from another Message. */
export type SentMessageToStore = Readonly<{
  commandId: string;
  actorId: string;
  contentSha256: string;
  name: string;
  receivers: MessageReceivers;
  businessKey: string | null;
  processInstanceId: string | null;
  valueNames: Readonly<Partial<Record<"match" | "matchLocal" | "variables", readonly string[]>>>;
}>;

export type StoredSentMessage = Readonly<Pick<SentMessageToStore, "commandId" | "actorId" | "contentSha256" | "name" | "receivers">> & Readonly<{
  sentAtEpochMs: number;
  /** In the time of the store. */
  ageMs: number;
  /** `null` while nobody knows it. */
  result: FinalMessageResult | null;
}>;

export type OpenSentMessage = Readonly<{ commandId: string; ageMs: number }>;

/** Every sent Message has one row, written before it is sent and completed by its first answer, which no later one replaces. */
export interface SentMessageRepository {
  /** Keeps `message` where its identifier is free, and returns what is kept under it. */
  take(message: SentMessageToStore): Promise<StoredSentMessage>;
  find(commandId: string): Promise<StoredSentMessage | null>;
  /** Completes the row with that content where it has no answer yet, and returns the answer that stands, `null` without such a row. */
  answer(commandId: string, contentSha256: string | null, result: FinalMessageResult): Promise<FinalMessageResult | null>;
  /** Removes a row without an answer, whose Message the engine never took since its identifier belongs to another. */
  withdraw(commandId: string, contentSha256: string): Promise<void>;
  /**
   * Takes at most `limit` Messages without an answer whose turn has come, the longest waiting first. The next turn of each comes after as
   * long again as it is old, from `openAskedAfterMs` to `openAskedAtLeastEveryMs`, whatever becomes of this one.
   */
  takeDue(limit: number): Promise<readonly OpenSentMessage[]>;
}

/** From which age on a Message without an answer is asked for beside its own sending, and the longest pause between two questions. */
export const openAskedAfterMs = 30_000;
export const openAskedAtLeastEveryMs = 3_600_000;

/** How many Messages one step of the recovery asks for, and how many of them at once. */
export const openAskedAtOnce = 50;
const questionsAtOnce = 5;

/** How much sooner than Temporal forgets an answer the platform counts it as forgotten: the clocks differ, and a sending takes its time. */
const forgottenSoonerMs = 3_600_000;

/** No Temporal Namespace forgets an answer sooner, so for a younger Message nobody has to be asked for how long it does. */
const neverForgottenWithinMs = 3_600_000;

/** What the service needs of the engine (`BpmnMessageGateway`). */
export type MessageSender = Readonly<{
  send(commandId: string, request: SendMessageRequest, reportFailure: (error: unknown) => void): Promise<Readonly<{ kind: "answered"; result: MessageResult }> | Readonly<{ kind: "conflict" }>>;
  settled(commandId: string): Promise<FinalMessageResult | null>;
}>;

export type SendMessageAnswer =
  | Readonly<{ kind: "sent"; message: SentMessage }>
  /** The identifier belongs to another Message, or to another person's. Nothing was sent. */
  | Readonly<{ kind: "conflict" }>
  /** The person may start a process with a Message, and reach no instance that waits. Nothing was sent. */
  | Readonly<{ kind: "forbidden" }>;

export type SentMessageServiceOptions = Readonly<{
  repository: SentMessageRepository;
  sender: MessageSender;
  retention: Pick<EngineRetention, "read">;
  actors: ActorResolver;
  /** Whether the person may reach instances that wait, and see what others sent. */
  mayOperate: (actor: ActorContext) => boolean;
  /** How long a request waits for the engine. The sending goes on after it and stores its answer. */
  answerWithinMs: number;
  reportFailure: (error: unknown) => void;
}>;

/**
 * Sends Messages by their names, each identifier once. Whoever sends again under a known identifier gets its answer, from the row or, while
 * there is none, by the same sending to the engine, which acts once. A server that ends before or during a sending therefore loses nothing that
 * its sender asks for again, and the recovery stores what the engine settled meanwhile.
 */
export class SentMessageService {
  /** The sendings of this server whose answer is not stored, so that a sender who asks again and again adds none. */
  readonly #underWay = new Map<string, Promise<MessageResult | "conflict">>();

  constructor(private readonly options: SentMessageServiceOptions) {}

  async send(commandId: string, request: SendMessageRequest): Promise<SendMessageAnswer> {
    const actor = this.options.actors.resolveActor();
    if (request.receivers !== "start" && !this.options.mayOperate(actor)) return { kind: "forbidden" };
    const message = sentMessage(commandId, actor.id, request);
    const stored = await this.options.repository.take(message);
    if (stored.actorId !== message.actorId || stored.contentSha256 !== message.contentSha256) return { kind: "conflict" };
    if (stored.result !== null) return told(stored, stored.result);
    const { kept, failure } = await answerIsKept(this.options.retention, stored.ageMs);
    if (failure !== null) this.options.reportFailure(failure.error);
    if (kept === false) return told(stored, await closed(this.options.repository, commandId));
    // Unknown whether the engine could act a second time.
    if (kept === null) return told(stored, { kind: "undecided" });
    const result = await this.#withinLimit(this.#underWay.get(commandId) ?? this.#begin(message, request));
    return result === "conflict" ? { kind: "conflict" } : told(stored, result);
  }

  /** What became of a Message, `null` for one that is not known or that another person sent, whom only an operator may ask for. */
  async find(commandId: string): Promise<SentMessage | null> {
    const actor = this.options.actors.resolveActor();
    const stored = await this.options.repository.find(commandId);
    if (stored === null || (stored.actorId !== actor.id && !this.options.mayOperate(actor))) return null;
    return told(stored, stored.result ?? { kind: "undecided" }).message;
  }

  #begin(message: SentMessageToStore, request: SendMessageRequest): Promise<MessageResult | "conflict"> {
    const { commandId, contentSha256 } = message;
    const sending = this.#send(commandId, contentSha256, request).finally(() => { this.#underWay.delete(commandId); });
    this.#underWay.set(commandId, sending);
    return sending;
  }

  async #send(commandId: string, contentSha256: string, request: SendMessageRequest): Promise<MessageResult | "conflict"> {
    const { repository, sender, reportFailure } = this.options;
    let sent: Awaited<ReturnType<MessageSender["send"]>>;
    try {
      sent = await sender.send(commandId, request, reportFailure);
    } catch (error: unknown) {
      reportFailure(error);
      return { kind: "undecided" };
    }
    try {
      if (sent.kind === "conflict") {
        await repository.withdraw(commandId, contentSha256);
        return "conflict";
      }
      if (isFinalMessageResult(sent.result)) return await repository.answer(commandId, contentSha256, sent.result) ?? sent.result;
    } catch (error: unknown) {
      // The engine's word is told all the same, and the recovery asks for it again.
      reportFailure(error);
    }
    return sent.kind === "conflict" ? "conflict" : sent.result;
  }

  async #withinLimit(sending: Promise<MessageResult | "conflict">): Promise<MessageResult | "conflict"> {
    let timer: ReturnType<typeof setTimeout> | undefined;
    const limit = new Promise<MessageResult>((resolve) => { timer = setTimeout(() => { resolve({ kind: "undecided" }); }, this.options.answerWithinMs); });
    try {
      return await Promise.race([sending, limit]);
    } finally {
      clearTimeout(timer);
    }
  }
}

/**
 * Stores what the engine settled of the Messages whose sending told no answer, because its server ended or for its length. It sends nothing,
 * since no value is kept: whoever sent asks again, or learns here in the end that nobody knows.
 */
export class SentMessageRecovery {
  constructor(private readonly options: Readonly<{
    repository: Pick<SentMessageRepository, "takeDue" | "answer">;
    sender: Pick<MessageSender, "settled">;
    retention: Pick<EngineRetention, "read">;
  }>) {}

  /**
   * Asks for those whose turn has come until half of the time to `deadlineEpochMs` is over, or a question fails, which `failure` tells.
   * Whoever was not asked for then waits for its next turn. `again` where others may be waiting.
   */
  async step(deadlineEpochMs: number): Promise<Readonly<{ again: boolean; failure: Readonly<{ error: unknown }> | null }>> {
    const { repository, sender, retention } = this.options;
    const lastQuestionEpochMs = (Date.now() + deadlineEpochMs) / 2;
    const open = [...await repository.takeDue(openAskedAtOnce)];
    const again = open.length === openAskedAtOnce;
    let failure: Readonly<{ error: unknown }> | null = null;
    const ask = async (): Promise<void> => {
      for (let next = open.shift(); next !== undefined && failure === null && Date.now() < lastQuestionEpochMs; next = open.shift()) {
        const { commandId, ageMs } = next;
        try {
          const result = await sender.settled(commandId);
          if (result !== null) {
            await repository.answer(commandId, null, result);
            continue;
          }
          const told = await answerIsKept(retention, ageMs);
          if (told.kept === false) await closed(repository, commandId);
          failure ??= told.failure;
        } catch (error: unknown) {
          failure ??= { error };
        }
      }
    };
    await Promise.all(Array.from({ length: questionsAtOnce }, ask));
    return { again: again && failure === null, failure };
  }
}

/** Whether the engine still has what it answered to a Message of that age, so that it cannot act on it again, `null` where nobody says. */
async function answerIsKept(retention: Pick<EngineRetention, "read">, ageMs: number): Promise<Readonly<{ kept: boolean | null; failure: Readonly<{ error: unknown }> | null }>> {
  if (ageMs < neverForgottenWithinMs) return { kept: true, failure: null };
  const { retentionMs, failure } = await retention.read();
  return { kept: retentionMs === null ? null : ageMs < retentionMs - forgottenSoonerMs, failure };
}

/** Ends a Message that may have been delivered and is not sent again, unless it has an answer. */
async function closed(repository: Pick<SentMessageRepository, "answer">, commandId: string): Promise<FinalMessageResult> {
  const result: FinalMessageResult = { kind: "mayHaveBeenDelivered", instance: null };
  return await repository.answer(commandId, null, result) ?? result;
}

function sentMessage(commandId: string, actorId: string, request: SendMessageRequest): SentMessageToStore {
  const names = (bindings: SendMessageRequest["variables"]) => bindings?.map(({ name }) => name);
  const [match, matchLocal, variables] = [names(request.match), names(request.matchLocal), names(request.variables)];
  return {
    commandId, actorId, contentSha256: createHash("sha256").update(serializeSendMessageRequest(request)).digest("hex"), name: request.name, receivers: request.receivers,
    businessKey: request.businessKey ?? null, processInstanceId: request.processInstanceId ?? null,
    valueNames: { ...match === undefined ? {} : { match }, ...matchLocal === undefined ? {} : { matchLocal }, ...variables === undefined ? {} : { variables } },
  };
}

function told({ commandId, sentAtEpochMs, name, receivers }: StoredSentMessage, result: MessageResult): Extract<SendMessageAnswer, { kind: "sent" }> {
  return { kind: "sent", message: { commandId, sentAt: new Date(sentAtEpochMs).toISOString(), name, receivers, result } };
}
