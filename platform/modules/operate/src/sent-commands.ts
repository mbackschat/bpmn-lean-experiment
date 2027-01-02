import { createHash } from "node:crypto";

import { isFinalSendResult, listedNameLength, sentPageSize } from "@bpmn-lean/platform-contracts";
import type { MessageReceivers, OpenSendResult, SentPlace } from "@bpmn-lean/platform-contracts";
import type { ActorContext, ActorResolver } from "@bpmn-lean/platform-identity-policy";

import type { EngineRetention } from "./engine-retention.js";

/** Whom a command may reach, as far as its sender said: only the sender of a Message does. */
export type SentReceivers = MessageReceivers | null;

/** What became of a command for good. */
export type FinalSendResult = Readonly<{ kind: string }>;

/**
 * A command that somebody sent, as it is kept: no value of it, only the names of those it gave, `contentSha256`, by which a repeat is told from
 * another command, and `engineSha256`, by which the engine's answer to it is told from that to another one under its identifier.
 */
export type SentCommandToStore<Receivers extends SentReceivers> = Readonly<{
  commandId: string;
  actorId: string;
  contentSha256: string;
  engineSha256: string;
  name: string;
  receivers: Receivers;
  businessKey: string | null;
  processInstanceId: string | null;
  valueNames: Readonly<Partial<Record<"match" | "matchLocal" | "variables", readonly string[]>>>;
}>;

export type StoredSentCommand<Receivers extends SentReceivers, Final extends FinalSendResult> = Readonly<Pick<SentCommandToStore<Receivers>, "commandId" | "actorId" | "contentSha256" | "engineSha256" | "name" | "receivers">> & Readonly<{
  sentAtEpochMs: number;
  /** In the time of the store. */
  ageMs: number;
  /** `null` while nobody knows it. */
  result: Final | null;
}>;

export type OpenSentCommand = Pick<StoredSentCommand<SentReceivers, FinalSendResult>, "commandId" | "contentSha256" | "engineSha256" | "ageMs">;

export type ListedSentCommand<Receivers extends SentReceivers, Final extends FinalSendResult> = StoredSentCommand<Receivers, Final> & Pick<SentCommandToStore<Receivers>, "businessKey">;

export type StoredPlace = Pick<OpenSentCommand, "commandId"> & Readonly<{ sentAtEpochMs: number }>;

/** The commands of one kind. Every one has one row, written before it is sent and completed by its first answer, which no later one replaces. */
export interface SentCommandRepository<Receivers extends SentReceivers, Final extends FinalSendResult> {
  /** Keeps `command` where its identifier is free, and returns what is kept under it. */
  take(command: SentCommandToStore<Receivers>): Promise<StoredSentCommand<Receivers, Final>>;
  find(commandId: string): Promise<StoredSentCommand<Receivers, Final> | null>;
  /**
   * At most `limit` commands, the one sent last first, of which those of one moment stand in the order of their identifiers, and only those after
   * `before` where it is given. A row that cannot be read is `null`. `next` names the last one where others follow.
   */
  newest(limit: number, before: StoredPlace | null): Promise<Readonly<{ sent: readonly (ListedSentCommand<Receivers, Final> | null)[]; next: StoredPlace | null }>>;
  /** Completes the row with that content where it has no answer yet, and returns the answer that stands, `null` without such a row. */
  answer(commandId: string, contentSha256: string, result: Final): Promise<Final | null>;
  /** Removes a row without an answer, whose command the engine never took since its identifier belongs to another. */
  withdraw(commandId: string, contentSha256: string): Promise<void>;
  /**
   * Takes at most `limit` commands without an answer whose turn has come, the longest waiting first. The next turn of each comes after as
   * long again as it is old, from `openAskedAfterMs` to `openAskedAtLeastEveryMs`, whatever becomes of this one.
   */
  takeDue(limit: number): Promise<readonly OpenSentCommand[]>;
}

/** From which age on a command without an answer is asked for beside its own sending, and the longest pause between two questions. */
export const openAskedAfterMs = 30_000;
export const openAskedAtLeastEveryMs = 3_600_000;

/** How many commands one step of the recovery asks for, and how many of them at once. */
export const openAskedInOneStep = 50;
const questionsAtOnce = 5;

/** How much sooner than Temporal forgets an answer the platform counts it as forgotten: the clocks differ, and a sending takes its time. */
const forgottenSoonerMs = 3_600_000;

/** How much later than Temporal forgets an answer the platform counts it as gone for good, so that nobody can send the same command once more. */
export const forgottenAnswerLaterMs = 3_600_000;

/** No Temporal Namespace forgets an answer sooner, so for a younger command nobody has to be asked for how long it does. */
const neverForgottenWithinMs = 3_600_000;

/** What the service needs of the engine. */
export type CommandSender<Request, Final extends FinalSendResult> = Readonly<{
  send(commandId: string, request: Request, reportFailure: (error: unknown) => void): Promise<Readonly<{ kind: "answered"; result: Final | OpenSendResult }> | Readonly<{ kind: "conflict" }>>;
  contentSha256(commandId: string, request: Request): string;
  settled(commandId: string, contentSha256: string): Promise<Readonly<{ kind: "answered"; result: Final }> | Readonly<{ kind: "conflict" }> | null>;
}>;

/** What a sender and whoever asks later are told. */
export type SentCommand<Receivers extends SentReceivers, Final extends FinalSendResult> = Readonly<{
  commandId: string;
  sentAt: string;
  name: string;
  receivers: Receivers;
  result: Final | OpenSendResult;
}>;

export type SendRefusal =
  /** The identifier belongs to another command of its kind, or to another person's. Nothing was sent. */
  | Readonly<{ kind: "conflict" }>
  /** The person may not reach whom this would reach. Nothing was sent. */
  | Readonly<{ kind: "forbidden" }>;

/** What sets one kind of command apart from the others. */
export type SentCommandKind<Request, Receivers extends SentReceivers, Final extends FinalSendResult> = Readonly<{
  /** The one form of a request, by which a repeat is told from another command. */
  serialize(request: Request): Uint8Array;
  kept(request: Request): Pick<SentCommandToStore<Receivers>, "name" | "receivers" | "businessKey" | "processInstanceId" | "valueNames">;
  /** Whether only somebody who may reach instances that wait may send it. */
  isForOperators(request: Request): boolean;
  /** The result of one of which nobody will find out any more what became of it. */
  mayHaveReached: Final;
}>;

export type SentCommandServiceOptions<Request, Receivers extends SentReceivers, Final extends FinalSendResult> = Readonly<{
  repository: SentCommandRepository<Receivers, Final>;
  sender: CommandSender<Request, Final>;
  retention: Pick<EngineRetention, "read">;
  actors: ActorResolver;
  /** Whether the person may reach instances that wait, and see what others sent. */
  mayOperate: (actor: ActorContext) => boolean;
  /** How long a request waits for the engine. The sending goes on after it and stores its answer. */
  answerWithinMs: number;
  reportFailure: (error: unknown) => void;
}>;

/**
 * Sends the commands of one kind, each identifier once. Whoever sends again under a known identifier gets its answer, from the row or, while
 * there is none, by the same sending to the engine, which acts once. A server that ends before or during a sending therefore loses nothing that
 * its sender asks for again, and the recovery stores what the engine settled meanwhile.
 */
export class SentCommandService<Request, Receivers extends SentReceivers, Final extends FinalSendResult> {
  /** The sendings of this server whose answer is not stored, so that a sender who asks again and again adds none. */
  readonly #underWay = new Map<string, Promise<Final | OpenSendResult | "conflict">>();

  constructor(
    private readonly options: SentCommandServiceOptions<Request, Receivers, Final>,
    private readonly kind: SentCommandKind<Request, Receivers, Final>,
  ) {}

  async send(commandId: string, request: Request): Promise<Readonly<{ kind: "sent"; sent: SentCommand<Receivers, Final> }> | SendRefusal> {
    const actor = this.options.actors.resolveActor();
    if (this.kind.isForOperators(request) && !this.options.mayOperate(actor)) return { kind: "forbidden" };
    const contentSha256 = createHash("sha256").update(this.kind.serialize(request)).digest("hex");
    const stored = await this.options.repository.take({
      commandId, actorId: actor.id, contentSha256, engineSha256: this.options.sender.contentSha256(commandId, request), ...this.kind.kept(request),
    });
    if (stored.actorId !== actor.id || stored.contentSha256 !== contentSha256) return { kind: "conflict" };
    if (stored.result !== null) return { kind: "sent", sent: told(stored, stored.result) };
    const { kept, failure } = await answerIsKept(this.options.retention, stored.ageMs);
    if (failure !== null) this.options.reportFailure(failure.error);
    // Unknown whether the engine could act a second time.
    if (kept === null) return { kind: "sent", sent: told(stored, { kind: "undecided" }) };
    const result = await this.#withinLimit(this.#underWay.get(commandId) ?? this.#begin(commandId, kept ? this.#send(stored, request) : this.#settle(stored, true)));
    return result === "conflict" ? { kind: "conflict" } : { kind: "sent", sent: told(stored, result) };
  }

  /** Whether the person who asks may see what others sent. */
  isForOperator(): boolean {
    return this.options.mayOperate(this.options.actors.resolveActor());
  }

  /** What became of a command, `null` for one that is not known or that another person sent, whom only an operator may ask for. */
  async find(commandId: string): Promise<SentCommand<Receivers, Final> | null> {
    const actor = this.options.actors.resolveActor();
    const stored = await this.options.repository.find(commandId);
    if (stored === null || (stored.actorId !== actor.id && !this.options.mayOperate(actor))) return null;
    return told(stored, stored.result ?? { kind: "undecided" });
  }

  /** The commands sent last, or those before the place that a page named, `null` for a person who is no operator. */
  async list(before: SentPlace | null) {
    if (!this.isForOperator()) return null;
    const { sent, next } = await this.options.repository.newest(sentPageSize, before === null ? null : { sentAtEpochMs: Date.parse(before.sentAt), commandId: before.commandId });
    const named = sent.filter((command) => command !== null);
    const unnamed = sent.length - named.length;
    return {
      sent: named.map((command) => ({ ...told(command, command.result ?? { kind: "undecided" }), name: shortened(command.name), sentBy: command.actorId, businessKey: command.businessKey })),
      ...unnamed === 0 ? {} : { unnamed },
      next: next === null ? null : { sentAt: new Date(next.sentAtEpochMs).toISOString(), commandId: next.commandId },
    };
  }

  #begin(commandId: string, work: Promise<Final | OpenSendResult | "conflict">): Promise<Final | OpenSendResult | "conflict"> {
    const underWay = work.finally(() => { this.#underWay.delete(commandId); });
    this.#underWay.set(commandId, underWay);
    return underWay;
  }

  async #send(command: OpenSentCommand, request: Request): Promise<Final | OpenSendResult | "conflict"> {
    const { repository, sender, reportFailure } = this.options;
    let sent: Awaited<ReturnType<typeof sender.send>>;
    try {
      sent = await sender.send(command.commandId, request, reportFailure);
    } catch (error: unknown) {
      reportFailure(error);
      return { kind: "undecided" };
    }
    // The identifier belongs to another command, or to this very one, sent before an upgrade that hands it to the engine in another form.
    if (sent.kind === "conflict") return await this.#settle(command, false);
    if (!isFinalSendResult(sent.result)) return sent.result;
    try {
      return await repository.answer(command.commandId, command.contentSha256, sent.result) ?? sent.result;
    } catch (error: unknown) {
      // The engine's word is told all the same, and the recovery asks for it again.
      reportFailure(error);
      return sent.result;
    }
  }

  async #settle(command: OpenSentCommand, isLast: boolean): Promise<Final | OpenSendResult | "conflict"> {
    try {
      return await settleOpen(this.options, command, this.kind.mayHaveReached, async () => isLast) ?? { kind: "undecided" };
    } catch (error: unknown) {
      this.options.reportFailure(error);
      return { kind: "undecided" };
    }
  }

  async #withinLimit(sending: Promise<Final | OpenSendResult | "conflict">): Promise<Final | OpenSendResult | "conflict"> {
    let timer: ReturnType<typeof setTimeout> | undefined;
    const limit = new Promise<OpenSendResult>((resolve) => { timer = setTimeout(() => { resolve({ kind: "undecided" }); }, this.options.answerWithinMs); });
    try {
      return await Promise.race([sending, limit]);
    } finally {
      clearTimeout(timer);
    }
  }
}

export type RecoveryStep = Readonly<{ again: boolean; failure: Readonly<{ error: unknown }> | null }>;

/**
 * Stores what the engine settled of the commands of one kind whose sending told no answer, because its server ended or for its length. It sends nothing,
 * since no value is kept: whoever sent asks again, or learns here in the end that nobody knows.
 */
export class SentCommandRecovery<Receivers extends SentReceivers, Final extends FinalSendResult> {
  constructor(private readonly options: Readonly<{
    repository: Pick<SentCommandRepository<Receivers, Final>, "takeDue" | "answer" | "withdraw">;
    sender: Pick<CommandSender<never, Final>, "settled">;
    retention: Pick<EngineRetention, "read">;
  }>, private readonly mayHaveReached: Final) {}

  /**
   * Asks for those whose turn has come until half of the time to `deadlineEpochMs` is over, or so many questions in a row fail that the engine
   * seems silent. Each is taken only when it is asked for: one that nobody came to keeps its turn and so comes before every one that had its own,
   * or questions that always fail or hang would be the first of their batch each time and hold back the rest for good. `failure` is the first one,
   * and `again` where others may be waiting.
   */
  async step(deadlineEpochMs: number): Promise<RecoveryStep> {
    const { repository, sender, retention } = this.options;
    const lastQuestionEpochMs = (Date.now() + deadlineEpochMs) / 2;
    let asked = 0;
    let noneIsLeft = false;
    let failure: Readonly<{ error: unknown }> | null = null;
    let failedInARow = 0;
    let read: ReturnType<EngineRetention["read"]> | undefined;
    const readOnce = { read: () => read ??= retention.read() };
    const ask = async (): Promise<void> => {
      while (!noneIsLeft && asked < openAskedInOneStep && failedInARow < questionsAtOnce && Date.now() < lastQuestionEpochMs) {
        asked += 1;
        try {
          const [next] = await repository.takeDue(1);
          if (next === undefined) {
            noneIsLeft = true;
            return;
          }
          const { ageMs } = next;
          await settleOpen({ repository, sender }, next, this.mayHaveReached, async () => {
            const { kept, failure: unread } = await answerIsKept(readOnce, ageMs);
            failure ??= unread;
            return kept === false;
          });
          failedInARow = 0;
        } catch (error: unknown) {
          failure ??= { error };
          failedInARow += 1;
        }
      }
    };
    await Promise.all(Array.from({ length: questionsAtOnce }, ask));
    return { again: !noneIsLeft && failedInARow < questionsAtOnce, failure };
  }
}

/**
 * Takes the questions for every kind further at once. Each kind goes on with its next ones until half of the time is over, whether or not the
 * engine answers those for another, so that none waits behind another.
 */
export async function stepOfEveryKind(
  recoveries: readonly Readonly<{ step(deadlineEpochMs: number): Promise<RecoveryStep> }>[], deadlineEpochMs: number,
): Promise<RecoveryStep> {
  const lastBeginsEpochMs = (Date.now() + deadlineEpochMs) / 2;
  const steps = await Promise.allSettled(recoveries.map(async (recovery) => {
    let failure: RecoveryStep["failure"] = null;
    for (;;) {
      const step = await recovery.step(deadlineEpochMs);
      failure ??= step.failure;
      if (!step.again || Date.now() >= lastBeginsEpochMs) return { again: step.again, failure };
    }
  }));
  const ended = steps.map((step) => {
    if (step.status === "rejected") throw step.reason;
    return step.value;
  });
  return { again: ended.some(({ again }) => again), failure: ended.find(({ failure }) => failure !== null)?.failure ?? null };
}

/**
 * Asks the engine for a command that is not sent now and stores what is settled. `isLast` says whether the engine may act a second time from now
 * on: one that it does not know then ends as `mayHaveReached`. `null` while it stays open, and `conflict` where its identifier belongs to
 * another one, so that it reached nobody and its row goes.
 */
async function settleOpen<Receivers extends SentReceivers, Final extends FinalSendResult>(
  { repository, sender }: Readonly<{ repository: Pick<SentCommandRepository<Receivers, Final>, "answer" | "withdraw">; sender: Pick<CommandSender<never, Final>, "settled"> }>,
  { commandId, contentSha256, engineSha256 }: OpenSentCommand, mayHaveReached: Final, isLast: () => Promise<boolean>,
): Promise<Final | "conflict" | null> {
  const settled = await sender.settled(commandId, engineSha256);
  if (settled?.kind === "conflict") {
    await repository.withdraw(commandId, contentSha256);
    return "conflict";
  }
  if (settled === null && !await isLast()) return null;
  const result = settled?.result ?? mayHaveReached;
  return await repository.answer(commandId, contentSha256, result) ?? result;
}

/** Whether the engine still has what it answered to a command of that age, so that it cannot act on it again, `null` where nobody says. */
async function answerIsKept(retention: Pick<EngineRetention, "read">, ageMs: number): Promise<Readonly<{ kept: boolean | null; failure: Readonly<{ error: unknown }> | null }>> {
  if (ageMs < neverForgottenWithinMs) return { kept: true, failure: null };
  const { retentionMs, failure } = await retention.read();
  return { kept: retentionMs === null ? null : ageMs < retentionMs - forgottenSoonerMs, failure };
}

function told<Receivers extends SentReceivers, Final extends FinalSendResult>(
  { commandId, sentAtEpochMs, name, receivers }: StoredSentCommand<Receivers, Final>, result: Final | OpenSendResult,
): SentCommand<Receivers, Final> {
  return { commandId, sentAt: new Date(sentAtEpochMs).toISOString(), name, receivers, result };
}

function shortened(name: string): string {
  const characters = [...name];
  return characters.length <= listedNameLength ? name : `${characters.slice(0, listedNameLength).join("")}\u2026`;
}
