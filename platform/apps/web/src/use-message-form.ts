import { useEffect, useRef, useState } from "react";

import { PublicApiErrorCode, isFinalMessageResult } from "@bpmn-lean/platform-contracts";
import type { MessageResult, SentMessage } from "@bpmn-lean/platform-contracts";

import { DefinitionApiError } from "./definitions-api.ts";
import { messageOf, noEntries } from "./message-entries.ts";
import type { MessageEntries } from "./message-entries.ts";
import { sendMessage } from "./message-sending.ts";
import { OpenRequestKind, noVersion, rememberedRequests } from "./open-requests.ts";
import type { OpenRequests } from "./open-requests.ts";
import type { SentMessagesApi } from "./sent-messages-api.ts";
import { sha256 } from "./sha256.ts";
import type { OperatorRight } from "./signed-in-person.ts";
import { useSpentPress } from "./use-spent-press.ts";

/** What stands below the form: what became of a Message, or why nobody can say so. */
export type MessageTold = Readonly<{ message: SentMessage }> | Readonly<{ failure: string }>;

/** The results under which the Message did something, or may have, if only very rarely. A further press must not do that again unasked. */
const acting: readonly MessageResult["kind"][] = ["delivered", "started", "mayHaveBeenDelivered", "instanceFull", "instanceSilent"];
const mayHaveActed = ({ result: { kind } }: SentMessage): boolean => acting.includes(kind);

const isMeantForInstance = ({ receivers, processInstanceId, match }: MessageEntries): boolean =>
  receivers === null ? processInstanceId !== "" || match.length > 0 : receivers !== "start";

/**
 * The form that sends a Message by its name. One press sends one Message: while it is under way no other is taken, and once it did something the
 * same entries are sent anew only after `allowAgain`. `onAnswer` is told whenever something may stand in the list of Messages that did not before.
 */
export function useMessageForm({ api, requests, operator, sendTo, onSendToTaken, onAnswer, wait }: Readonly<{
  api: Pick<SentMessagesApi, "send" | "find">;
  requests: OpenRequests;
  operator: OperatorRight;
  /** The instance whose page led here, which the form takes over once. */
  sendTo: string | undefined;
  onSendToTaken: () => void;
  onAnswer: () => void;
  wait?: (seconds: number) => Promise<void>;
}>) {
  const [entered, setEntered] = useState<MessageEntries>(noEntries);
  const [busy, setBusy] = useState<"send" | "ask" | null>(null);
  const [isStillAsking, setStillAsking] = useState(false);
  const [told, setTold] = useState<MessageTold | null>(null);
  const isUnderWay = useRef(false);
  const sent = useSpentPress(rememberedRequests);
  /** This mounting of the panel, which stays the same while the panel is only hidden. */
  const [panel] = useState(() => ({}));
  useEffect(() => { requests.show(OpenRequestKind.SentMessage, panel); }, [requests, panel]);

  // Whoever is no operator can only begin a process, so there is nothing to choose. But what is meant for an instance that waits stays so, or it
  // would begin a process where the person was taken out of the group meanwhile.
  const isForOperators = operator.isOperator !== true && isMeantForInstance(entered);
  const entries: MessageEntries = operator.isOperator === true || isForOperators ? entered : { ...entered, receivers: "start" };

  const takeSendTo = useRef(onSendToTaken);
  takeSendTo.current = onSendToTaken;
  useEffect(() => {
    if (sendTo === undefined) return;
    setEntered((current) => ({ ...current, receivers: "waiting", processInstanceId: sendTo }));
    takeSendTo.current();
  }, [sendTo]);

  /** What a press would send, by which a further press on the same is told, `null` where something is missing. */
  function wanted(): string | null {
    try {
      return JSON.stringify(messageOf(entries));
    } catch {
      return null;
    }
  }

  /** Runs `work` unless something is under way, which a press can find before the buttons are drawn anew. */
  async function alone(kind: "send" | "ask", work: () => Promise<MessageTold>): Promise<void> {
    if (isUnderWay.current) return;
    isUnderWay.current = true;
    setBusy(kind);
    setTold(null);
    try {
      setTold(await work());
    } catch (cause: unknown) {
      const answer = cause instanceof Error && cause.cause !== undefined ? cause.cause : cause;
      if (answer instanceof DefinitionApiError && answer.code === PublicApiErrorCode.Forbidden) operator.askAgain();
      setTold({ failure: cause instanceof Error ? cause.message : "Unknown platform failure" });
    } finally {
      isUnderWay.current = false;
      setBusy(null);
      setStillAsking(false);
      onAnswer();
    }
  }

  /** `onDone` is told that the entries were sent and did something, so that nothing of them is lost with the page. */
  async function send(onDone: () => void): Promise<void> {
    if (isUnderWay.current || operator.isOperator === null) return;
    if (isForOperators) {
      setTold({ failure: "This try sent nothing. Only members of the operations group can send a Message to an instance that waits. Ask one of them to send it." });
      return;
    }
    const pressed = wanted();
    if (pressed !== null && sent.refuses(pressed)) return;
    await alone("send", async () => {
      const message = await sendMessage({ api, requests, request: messageOf(entries), onOpen: () => { setStillAsking(true); }, ...wait === undefined ? {} : { wait } });
      const { kind } = message.result;
      if (kind === "delivered" || kind === "started") onDone();
      if (pressed !== null && mayHaveActed(message)) sent.spend(pressed);
      return { message };
    });
  }

  /** Asks what became of a Message that this tab sent and has no answer for. */
  async function ask(commandId: string): Promise<void> {
    const shown = wanted();
    const digest = requests.open(OpenRequestKind.SentMessage, noVersion).find(({ id }) => id === commandId)?.digest;
    await alone("ask", async () => {
      const isStillShown = requests.stillShown(OpenRequestKind.SentMessage);
      const message = await api.find(commandId).catch((cause: unknown): never => {
        throw new Error(`What became of the Message could not be read${cause instanceof Error ? `: ${cause.message}` : "."} Ask again after a while.`, { cause });
      });
      if (message === null) {
        return { failure: `The platform has no Message under the identifier ${commandId} that you may see. Either it never arrived, or it is still on its way. Enter the same again and send it: should the first one still arrive, it is not delivered twice.` };
      }
      if (isFinalMessageResult(message.result) && isStillShown()) requests.drop(OpenRequestKind.SentMessage, noVersion, commandId);
      // The identifier goes with the answer, so the entries it stood for would be a new Message at the next press.
      if (shown !== null && mayHaveActed(message) && await sha256(new TextEncoder().encode(shown)) === digest) sent.spend(shown);
      return { message };
    });
  }

  const now = wanted();
  return {
    entries,
    change: (change: Partial<MessageEntries>): void => { setEntered((current) => ({ ...current, ...change })); },
    busy, isStillAsking, told, send, ask,
    /** Whether nobody has said yet whom the person may send to, so that **Send** takes no press. */
    isWaitingForRight: operator.isOperator === null,
    /** Whether what is entered is meant for an instance that waits, and the person is not known to be an operator. */
    isForOperators,
    /** Lets the same Message begin a process, which drops what only an instance that waits can have. */
    beginInstead: (): void => {
      setTold(null);
      setEntered((current) => ({ ...current, receivers: "start", processInstanceId: "", match: [] }));
    },
    /** Whether the same entries were sent just now, so that **Send** takes no press. */
    isSent: now !== null && sent.isSpentOn(now),
    allowAgain: (): void => { if (now !== null) sent.again(now); },
  };
}
