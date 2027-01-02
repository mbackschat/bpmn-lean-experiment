import type { OpenRequestKind } from "./open-requests.ts";

/** What the platform answers to a sending and to the question for it, whatever was sent. */
export type SentAnswer = Readonly<{ commandId: string; result: Readonly<{ kind: string }> }>;

/** What tells one kind that is sent by its name from another, for the page's one way to send (`use-sending.ts`). */
export type SendKind<Sent extends SentAnswer> = Readonly<{
  /** As the page calls it. */
  noun: string;
  openRequest: OpenRequestKind;
  /** Whether the result never changes any more. */
  isFinal: (result: Sent["result"]) => boolean;
  /** Whether the entries did what they were for, so that nothing of them is lost with the page. */
  hasActed: (result: Sent["result"]) => boolean;
  /** Whether it did something, or may have, if only very rarely. A further press must not do that again unasked. */
  mayHaveActed: (result: Sent["result"]) => boolean;
  /** Who can send it, for a person who cannot. */
  onlyOperators: string;
  /** The same for somebody who may not send any more while an earlier sending is open: the same entries are refused, and another person's are a second one. */
  openWithoutRight: string;
}>;
