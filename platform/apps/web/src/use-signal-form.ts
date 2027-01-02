import { useRef, useState } from "react";

import type { OpenRequests } from "./open-requests.ts";
import type { SentSignalsApi } from "./sent-signals-api.ts";
import { signalKind, signalOf } from "./signal-sending.ts";
import type { SignalEntries } from "./signal-sending.ts";
import type { OperatorRight } from "./signed-in-person.ts";
import { useSending } from "./use-sending.ts";

/** The form that sends a Signal by its name, in the one way of `useSending`, but only after the person has confirmed that everybody receives it. */
export function useSignalForm({ api, requests, operator, onAnswer, wait }: Readonly<{
  api: Pick<SentSignalsApi, "send" | "find">;
  requests: OpenRequests;
  operator: OperatorRight;
  onAnswer: () => void;
  wait?: (seconds: number) => Promise<void>;
}>) {
  const [entries, setEntries] = useState<SignalEntries>({ name: "", variables: [] });
  const [isAsking, setAsking] = useState(false);
  // Set together with the state: a second press can arrive before React has taken the question away.
  const isOpen = useRef(false);
  const ask = (open: boolean): void => {
    isOpen.current = open;
    setAsking(open);
  };
  const { isReady, send, ask: askAfter, ...sending } = useSending({
    kind: signalKind, api, requests, operator, onAnswer, wait,
    requestOf: () => signalOf(entries),
    mayNot: operator.isOperator === false ? `This try sent nothing. ${signalKind.onlyOperators}` : null,
  });
  return {
    ...sending,
    ask: askAfter,
    entries,
    change: (change: Partial<SignalEntries>): void => { setEntries((current) => ({ ...current, ...change })); },
    /** Whether the person is asked now whether everybody is to receive the Signal. */
    isAsking,
    press: (): void => { if (isReady()) ask(true); },
    /** Leaves the question, and nothing is sent. */
    keep: (): void => { ask(false); },
    confirm: async (onDone: () => void): Promise<void> => {
      if (!isOpen.current) return;
      ask(false);
      await send(onDone);
    },
  };
}
