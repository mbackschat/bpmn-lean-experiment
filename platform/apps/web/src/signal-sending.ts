import { decodeSendSignalRequest, isFinalSignalResult } from "@bpmn-lean/platform-contracts";
import type { SendSignalRequest, SentSignal, SignalResult } from "@bpmn-lean/platform-contracts";

import { OpenRequestKind } from "./open-requests.ts";
import type { SendKind } from "./send-kind.ts";
import { bindingsOf, takenRequest } from "./value-entries.ts";
import type { ValueEntry } from "./value-entries.ts";

/** That no name reaches a model of the other profile, said before a Signal is sent and where one reached nobody. */
export const notByName = "A model under the profile bpmn-2.0.2 takes no Signal by its name, and the platform has no other way to send it one.";

const hasReached = (result: SignalResult): boolean => result.kind === "broadcast" && result.delivered + result.started > 0;

export const signalKind: SendKind<SentSignal> = {
  noun: "Signal",
  openRequest: OpenRequestKind.SentSignal,
  isFinal: isFinalSignalResult,
  hasActed: hasReached,
  mayHaveActed: (result) => hasReached(result) || result.kind === "mayHaveBeenDelivered",
  onlyOperators: "Only members of the operations group can send a Signal. Ask one of them to send it.",
  openWithoutRight: "Only members of the operations group can send a Signal. What became of the earlier sending of this Signal is still open: ask one of them to look for it among the Signals sent last before anybody sends it anew, since that is a second Signal, which reaches everybody who waits by then.",
};

export type SignalEntries = Readonly<{ name: string; variables: readonly ValueEntry[] }>;

/** The entries as the Signal that is sent. What an entry lacks is told as a `TypeError` with a sentence for the person. */
export function signalOf({ name, variables }: SignalEntries): SendSignalRequest {
  if (name === "") throw new TypeError("Enter the name of the Signal as the process model has it.");
  return takenRequest({ name, ...variables.length > 0 ? { variables: bindingsOf(variables, "gets") } : {} }, "Signal", decodeSendSignalRequest);
}
