import { useEffect, useRef, useState } from "react";

import { PublicApiErrorCode } from "@bpmn-lean/platform-contracts";

import { DefinitionApiError } from "./definitions-api.ts";
import { noVersion, rememberedRequests } from "./open-requests.ts";
import type { OpenRequests } from "./open-requests.ts";
import type { SendKind, SentAnswer } from "./send-kind.ts";
import { sendOnce } from "./sending.ts";
import { sha256 } from "./sha256.ts";
import type { OperatorRight } from "./signed-in-person.ts";
import { useSpentPress } from "./use-spent-press.ts";

/** What stands below the form: what became of a sending, or why nobody can say so. */
export type SendingTold<Sent> = Readonly<{ sent: Sent }> | Readonly<{ failure: string }>;

const isForbidden = (cause: unknown): boolean => cause instanceof DefinitionApiError && cause.code === PublicApiErrorCode.Forbidden;

/**
 * One press sends once: while something is under way nothing else is taken, and once it did something the same entries are sent anew only
 * after `allowAgain`. `onAnswer` is told whenever something may stand in the list of those sent that did not before.
 */
export function useSending<Request, Sent extends SentAnswer>({ kind, api, requests, operator, requestOf, mayNot, onAnswer, wait }: Readonly<{
  kind: SendKind<Sent>;
  api: Readonly<{ send: (commandId: string, request: Request) => Promise<Sent>; find: (commandId: string) => Promise<Sent | null> }>;
  requests: OpenRequests;
  operator: OperatorRight;
  /** The entries as they stand now, as a request. What one lacks is thrown with a sentence for the person. */
  requestOf: () => Request;
  /** Why the person may not send these entries, `null` where nothing says so. */
  mayNot: string | null;
  onAnswer: () => void;
  wait?: ((seconds: number) => Promise<void>) | undefined;
}>) {
  const { noun, openRequest } = kind;
  const [busy, setBusy] = useState<"send" | "ask" | null>(null);
  const [isStillAsking, setStillAsking] = useState(false);
  const [told, setTold] = useState<SendingTold<Sent> | null>(null);
  const isUnderWay = useRef(false);
  const spent = useSpentPress(rememberedRequests);
  /** This mounting of the form, which stays the same while the form is only hidden. */
  const [panel] = useState(() => ({}));
  useEffect(() => { requests.show(openRequest, panel); }, [requests, openRequest, panel]);

  /** What a press would send, by which a further press on the same is told, `null` where something is missing. */
  function wanted(): string | null {
    try {
      return JSON.stringify(requestOf());
    } catch {
      return null;
    }
  }

  /** Runs `work` unless something is under way, which a press can find before the buttons are drawn anew. */
  async function alone(what: "send" | "ask", work: () => Promise<SendingTold<Sent>>): Promise<void> {
    if (isUnderWay.current) return;
    isUnderWay.current = true;
    setBusy(what);
    setTold(null);
    try {
      setTold(await work());
    } catch (cause: unknown) {
      const answer = cause instanceof Error && cause.cause !== undefined ? cause.cause : cause;
      if (isForbidden(answer)) operator.askAgain();
      setTold({ failure: cause instanceof Error ? cause.message : "Unknown platform failure" });
    } finally {
      isUnderWay.current = false;
      setBusy(null);
      setStillAsking(false);
      onAnswer();
    }
  }

  /** Whether a press would send the entries now. What the person has to change first is told. */
  function isReady(): boolean {
    if (isUnderWay.current || operator.isOperator === null) return false;
    setTold(null);
    try {
      if (mayNot !== null) throw new TypeError(mayNot);
      return !spent.refuses(JSON.stringify(requestOf()));
    } catch (cause: unknown) {
      setTold({ failure: cause instanceof Error ? cause.message : "Unknown platform failure" });
      return false;
    }
  }

  /** `onDone` is told that the entries were sent and did something, so that nothing of them is lost with the page. */
  async function send(onDone: () => void): Promise<void> {
    if (isUnderWay.current || operator.isOperator === null) return;
    if (mayNot !== null) {
      setTold({ failure: mayNot });
      return;
    }
    const pressed = wanted();
    if (pressed !== null && spent.refuses(pressed)) return;
    await alone("send", async () => {
      const sent = await sendOnce({ kind, api, requests, request: requestOf(), onOpen: () => { setStillAsking(true); }, ...wait === undefined ? {} : { wait } });
      if (kind.hasActed(sent.result)) onDone();
      if (pressed !== null && kind.mayHaveActed(sent.result)) spent.spend(pressed);
      return { sent };
    });
  }

  /** Asks what became of what this tab sent and has no answer for. */
  async function ask(commandId: string): Promise<void> {
    const shown = wanted();
    const digest = requests.open(openRequest, noVersion).find(({ id }) => id === commandId)?.digest;
    await alone("ask", async () => {
      const isStillShown = requests.stillShown(openRequest);
      const sent = await api.find(commandId).catch((cause: unknown): never => {
        if (isForbidden(cause)) throw cause;
        throw new Error(`What became of the ${noun} could not be read${cause instanceof Error ? `: ${cause.message}` : "."} Ask again after a while.`, { cause });
      });
      if (sent === null) {
        return { failure: `The platform has no ${noun} under the identifier ${commandId} that you may see. Either it never arrived, or it is still on its way. Enter the same again and send it: should the first one still arrive, it is not delivered twice.` };
      }
      if (kind.isFinal(sent.result) && isStillShown()) requests.drop(openRequest, noVersion, commandId);
      // The identifier goes with the answer, so the entries it stood for would be sent anew at the next press.
      if (shown !== null && kind.mayHaveActed(sent.result) && await sha256(new TextEncoder().encode(shown)) === digest) spent.spend(shown);
      return { sent };
    });
  }

  const now = wanted();
  return {
    busy, isStillAsking, told, isReady, send, ask,
    forgetTold: (): void => { setTold(null); },
    /** Whether nobody has said yet whom the person may send to, so that **Send** takes no press. */
    isWaitingForRight: operator.isOperator === null,
    /** Whether the same entries were sent just now, so that **Send** takes no press. */
    isSent: now !== null && spent.isSpentOn(now),
    allowAgain: (): void => { if (now !== null) spent.again(now); },
  };
}
