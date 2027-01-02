import { UndecodableValueError, decodeMessageResult, decodeSignalResult, isFinalMessageResult, isFinalSignalResult, messageReceivers, parseStoredJson } from "@bpmn-lean/platform-contracts";
import type { FinalMessageResult, FinalSignalResult, MessageReceivers } from "@bpmn-lean/platform-contracts";

import { openAskedAfterMs, openAskedAtLeastEveryMs } from "./sent-commands.js";
import type { FinalSendResult, ListedSentCommand, OpenSentCommand, SentCommandRepository, SentReceivers, StoredSentCommand } from "./sent-commands.js";

/** How the commands of one kind are kept beside those of the others in one table. */
export type StoredKind<Receivers extends SentReceivers, Final extends FinalSendResult> = Readonly<{
  /** The value of the column `kind`, as it stands in a statement. */
  kind: "message" | "signal";
  noun: string;
  /** `undefined` for a value that no command of this kind has. */
  receivers(value: unknown): Receivers | undefined;
  /** `null` for a result that is not one for good. */
  result(value: unknown): Final | null;
}>;

export const storedMessages: StoredKind<MessageReceivers, FinalMessageResult> = {
  kind: "message",
  noun: "Message",
  receivers: (value) => messageReceivers.find((each) => each === value),
  result(value) {
    const result = decodeMessageResult(value);
    return isFinalMessageResult(result) ? result : null;
  },
};

type Row = Readonly<Record<string, unknown>>;

export const storedSignals: StoredKind<null, FinalSignalResult> = {
  kind: "signal",
  noun: "Signal",
  receivers: (value) => value === null ? null : undefined,
  result(value) {
    const result = decodeSignalResult(value);
    return isFinalSignalResult(result) ? result : null;
  },
};

/** The pause until a command without an answer is asked for again, by the time `now` and the time `sent` of the store's words. */
export const askedAgainSql = (now: string, sent: string, least: string, most: string): string =>
  `${now} + ${least}(${String(openAskedAtLeastEveryMs)}, ${most}(${String(openAskedAfterMs)}, ${now} - ${sent}))`;

/** A row with its texts decoded, and the store's present time beside it. */
export function readSentCommand<Receivers extends SentReceivers, Final extends FinalSendResult>(stored: StoredKind<Receivers, Final>, row: Row): StoredSentCommand<Receivers, Final> {
  const { command_id: commandId, actor_id: actorId, content_sha256: contentSha256, engine_sha256: engineSha256, name, result_json: result } = row;
  const receivers = stored.receivers(row.receivers);
  if (!isText(commandId) || !isText(actorId) || !isText(contentSha256) || !isText(engineSha256) || !isText(name) || receivers === undefined) throw damaged(stored.noun);
  const sentAtEpochMs = whole(row.sent_at_epoch_ms, stored.noun);
  return { commandId, actorId, contentSha256, engineSha256, name, receivers, sentAtEpochMs, ageMs: Math.max(0, whole(row.now_epoch_ms, stored.noun) - sentAtEpochMs), result: result === null ? null : readResult(stored, result) };
}

/** The page of a list from `rows`, of which one more than `limit` was asked for to know whether others follow. `withTexts` decodes the texts of one. */
export function readNewest<Receivers extends SentReceivers, Final extends FinalSendResult>(
  stored: StoredKind<Receivers, Final>, rows: readonly Row[], limit: number, withTexts: (row: Row) => Row = (row) => row,
): Awaited<ReturnType<SentCommandRepository<Receivers, Final>["newest"]>> {
  const shown = rows.slice(0, limit);
  const last = rows.length > limit ? shown.at(-1) : undefined;
  return {
    sent: shown.map((row) => readListed(stored, row, withTexts)),
    next: last === undefined ? null : { sentAtEpochMs: whole(last.sent_at_epoch_ms, stored.noun), commandId: textOf(withTexts(last).command_id, stored.noun) },
  };
}

/** `null` whatever it is that cannot be read, since nothing but the row is asked here. */
function readListed<Receivers extends SentReceivers, Final extends FinalSendResult>(
  stored: StoredKind<Receivers, Final>, row: Row, withTexts: (row: Row) => Row,
): ListedSentCommand<Receivers, Final> | null {
  try {
    const texts = withTexts(row);
    const { business_key: businessKey } = texts;
    if (businessKey !== null && typeof businessKey !== "string") throw damaged(stored.noun);
    return { ...readSentCommand(stored, texts), businessKey };
  } catch {
    return null;
  }
}

function textOf(value: unknown, noun: string): string {
  if (!isText(value)) throw damaged(noun);
  return value;
}

export function readOpenSentCommand(noun: string, { command_id: commandId, content_sha256: contentSha256, engine_sha256: engineSha256, age_ms: ageMs }: Row): OpenSentCommand {
  if (!isText(commandId) || !isText(contentSha256) || !isText(engineSha256)) throw damaged(noun);
  return { commandId, contentSha256, engineSha256, ageMs: whole(ageMs, noun) };
}

export function readResult<Final extends FinalSendResult>({ noun, result }: StoredKind<SentReceivers, Final>, encoded: unknown): Final {
  const read = result(parseStoredJson(textOf(encoded, noun), `the stored answer to a ${noun}`));
  if (read === null) throw damaged(noun);
  return read;
}

/** PostgreSQL tells a bigint as text. */
function whole(value: unknown, noun: string): number {
  const number = typeof value === "string" ? Number(value) : value;
  if (typeof number !== "number" || !Number.isSafeInteger(number)) throw damaged(noun);
  return number;
}

function isText(value: unknown): value is string {
  return typeof value === "string" && value.length > 0;
}

function damaged(noun: string): UndecodableValueError {
  return new UndecodableValueError(`a stored ${noun} has a value that is none of its kind`);
}
