import { UndecodableValueError, decodeMessageResult, isFinalMessageResult, messageReceivers, parseStoredJson } from "@bpmn-lean/platform-contracts";
import type { FinalMessageResult } from "@bpmn-lean/platform-contracts";

import { openAskedAfterMs, openAskedAtLeastEveryMs } from "./sent-messages.js";
import type { OpenSentMessage, StoredSentMessage } from "./sent-messages.js";

type Row = Readonly<Record<string, unknown>>;

/** The pause until a Message without an answer is asked for again, by the time `now` and the time `sent` of the store's words. */
export const askedAgainSql = (now: string, sent: string, least: string, most: string): string =>
  `${now} + ${least}(${String(openAskedAtLeastEveryMs)}, ${most}(${String(openAskedAfterMs)}, ${now} - ${sent}))`;

/** A row with its texts decoded, and the store's present time beside it. */
export function readSentMessage(row: Row): StoredSentMessage {
  const { command_id: commandId, actor_id: actorId, content_sha256: contentSha256, engine_sha256: engineSha256, name, result_json: result } = row;
  const receivers = messageReceivers.find((each) => each === row.receivers);
  if (!isText(commandId) || !isText(actorId) || !isText(contentSha256) || !isText(engineSha256) || !isText(name) || receivers === undefined) throw damaged();
  const sentAtEpochMs = whole(row.sent_at_epoch_ms);
  return { commandId, actorId, contentSha256, engineSha256, name, receivers, sentAtEpochMs, ageMs: Math.max(0, whole(row.now_epoch_ms) - sentAtEpochMs), result: result === null ? null : readResult(result) };
}

export function readOpenSentMessage({ command_id: commandId, content_sha256: contentSha256, engine_sha256: engineSha256, age_ms: ageMs }: Row): OpenSentMessage {
  if (!isText(commandId) || !isText(contentSha256) || !isText(engineSha256)) throw damaged();
  return { commandId, contentSha256, engineSha256, ageMs: whole(ageMs) };
}

export function readResult(encoded: unknown): FinalMessageResult {
  if (!isText(encoded)) throw damaged();
  const result = decodeMessageResult(parseStoredJson(encoded, "the stored answer to a Message"));
  if (!isFinalMessageResult(result)) throw damaged();
  return result;
}

/** PostgreSQL tells a bigint as text. */
function whole(value: unknown): number {
  const number = typeof value === "string" ? Number(value) : value;
  if (typeof number !== "number" || !Number.isSafeInteger(number)) throw damaged();
  return number;
}

function isText(value: unknown): value is string {
  return typeof value === "string" && value.length > 0;
}

function damaged(): UndecodableValueError {
  return new UndecodableValueError("a stored Message has a value that is none of its kind");
}
