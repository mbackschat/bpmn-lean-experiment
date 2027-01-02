import { useEffect, useRef, useState } from "react";

import type { SentMessage } from "@bpmn-lean/platform-contracts";

import { messageOf, noEntries } from "./message-entries.ts";
import type { MessageEntries } from "./message-entries.ts";
import { messageKind } from "./message-sending.ts";
import { noVersion } from "./open-requests.ts";
import type { OpenRequests } from "./open-requests.ts";
import type { SentMessagesApi } from "./sent-messages-api.ts";
import type { OperatorRight } from "./signed-in-person.ts";
import { useSending } from "./use-sending.ts";

/** What stands below the form: what became of a Message, or why nobody can say so. */
export type MessageTold = Readonly<{ message: SentMessage }> | Readonly<{ failure: string }>;

const isMeantForInstance = ({ receivers, processInstanceId, match }: MessageEntries): boolean =>
  receivers === null ? processInstanceId !== "" || match.length > 0 : receivers !== "start";

/** The form that sends a Message by its name, in the one way of `useSending`. */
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

  // Whoever is no operator can only begin a process, so there is nothing to choose. But what is meant for an instance that waits stays so, or it
  // would begin a process where the person was taken out of the group meanwhile.
  const isForOperators = operator.isOperator !== true && isMeantForInstance(entered);
  const entries: MessageEntries = operator.isOperator === true || isForOperators ? entered : { ...entered, receivers: "start" };
  const { told, forgetTold, isReady, ...sending } = useSending({
    kind: messageKind, api, requests, operator, onAnswer, wait,
    requestOf: () => messageOf(entries),
    mayNot: isForOperators ? `This try sent nothing. ${requests.open(messageKind.openRequest, noVersion).length > 0 ? messageKind.openWithoutRight : messageKind.onlyOperators}` : null,
  });

  const takeSendTo = useRef(onSendToTaken);
  takeSendTo.current = onSendToTaken;
  useEffect(() => {
    if (sendTo === undefined) return;
    setEntered((current) => ({ ...current, receivers: "waiting", processInstanceId: sendTo }));
    takeSendTo.current();
  }, [sendTo]);

  return {
    ...sending,
    told: told === null || "failure" in told ? told : { message: told.sent } satisfies MessageTold,
    entries,
    change: (change: Partial<MessageEntries>): void => { setEntered((current) => ({ ...current, ...change })); },
    /** Whether what is entered is meant for an instance that waits, and the person is not known to be an operator. */
    isForOperators,
    /** Lets the same Message begin a process, which drops what only an instance that waits can have. */
    beginInstead: (): void => {
      forgetTold();
      setEntered((current) => ({ ...current, receivers: "start", processInstanceId: "", match: [] }));
    },
  };
}
