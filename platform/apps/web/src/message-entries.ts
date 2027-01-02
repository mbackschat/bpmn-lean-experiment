import { decodeSendMessageRequest } from "@bpmn-lean/platform-contracts";
import type { MessageReceivers, SendMessageRequest } from "@bpmn-lean/platform-contracts";

import { startedBusinessKey } from "./definition-start-input.ts";
import { bindingsOf, takenRequest } from "./value-entries.ts";
import type { ValueEntry } from "./value-entries.ts";

export type { ValueEntry } from "./value-entries.ts";

export type MessageEntries = Readonly<{
  name: string;
  receivers: MessageReceivers | null;
  businessKey: string;
  processInstanceId: string;
  match: readonly ValueEntry[];
  variables: readonly ValueEntry[];
}>;

export const noEntries: MessageEntries = { name: "", receivers: null, businessKey: "", processInstanceId: "", match: [], variables: [] };

/** The entries as the Message that is sent. What an entry lacks is told as a `TypeError` with a sentence for the person. What the chosen receivers do not take is left out, as the form says. */
export function messageOf({ name, receivers, businessKey, processInstanceId, match, variables }: MessageEntries): SendMessageRequest {
  if (name === "") throw new TypeError("Enter the name of the Message as the process model has it.");
  if (receivers === null) throw new TypeError("Choose who may receive the Message.");
  return takenRequest({
    name, receivers, ...startedBusinessKey(businessKey),
    ...receivers === "waiting" && processInstanceId.trim() !== "" ? { processInstanceId: processInstanceId.trim() } : {},
    ...receivers !== "start" && match.length > 0 ? { match: bindingsOf(match, "must have") } : {},
    ...variables.length > 0 ? { variables: bindingsOf(variables, "gets") } : {},
  }, "Message", decodeSendMessageRequest);
}
