/**
 * Which Messages the ingress refused because an instance did not answer (`receiverUnansweredCode`), pure: while one is silent,
 * every Message of its name to its version is, those for other instances included, and neither the Message nor the instance
 * tells of the other. The ingress keeps this in the memory of its Run and carries nothing of it, so each Run counts anew.
 */
import { canonicalJson } from "./canonical-json.js";
import type { CommandView } from "./port.js";

/** A Message as an operator may be told of it. */
export interface ToldMessage {
  /** The version it was sent to, `null` for one sent to every current version. */
  readonly deploymentId: number | null;
  /** The model's ID of the Message, `null` for one sent by its name, which an expression can make of an instance's data (CIB-INT-0024). */
  readonly messageId: string | null;
}

/** A Message that the ingress looks for; `look` tells all that ask the same instances, stays in the Run and is told to nobody. */
export interface SoughtMessage {
  readonly told: ToldMessage;
  readonly look: string;
}

/** How often a Message was refused because `workflowId` did not answer. */
export interface UnansweredMessage extends ToldMessage {
  readonly workflowId: string;
  readonly refused: number;
  readonly firstMs: number;
  readonly lastMs: number;
  /** When the ingress got past the instance, `null` while it did not since the last refusal. */
  readonly answeredMs: number | null;
}

/** Such a line as the Run keeps it. */
export type UnansweredLine = UnansweredMessage & Pick<SoughtMessage, "look">;

/** What the ingress tells of them: since when its Run counts, `null` for one that counts nothing, and the newest last. */
export interface UnansweredMessages {
  readonly sinceMs: number | null;
  readonly messages: readonly UnansweredMessage[];
}

export const noUnanswered = { sinceMs: null, messages: [] } as const satisfies UnansweredMessages;

/** How many lines a Run keeps, the newest: each costs whoever asks a question to the server. */
export const unansweredKept = 16;

/** The Message of the publication `view` to the version `deploymentId`. */
export function soughtMessage({ channel, name }: Pick<Extract<CommandView, { kind: "publish" }>, "channel" | "name">, deploymentId: number | null): SoughtMessage {
  const messageId = channel !== null && typeof channel === "object" && !Array.isArray(channel) ? (channel as Readonly<Record<string, unknown>>)["messageId"] : null;
  return { told: { deploymentId, messageId: typeof messageId === "string" ? messageId : null }, look: canonicalJson([deploymentId, channel, name]) };
}

/** `lines` once `sought` was refused at `atMs` for `workflowId`. Its last time never falls behind an earlier one, although the clock may. */
export function withRefused(lines: readonly UnansweredLine[], { told, look }: SoughtMessage, workflowId: string, atMs: number): readonly UnansweredLine[] {
  const known = lines.find((line) => line.workflowId === workflowId && line.look === look);
  return [...lines.filter((line) => line !== known),
    { ...told, look, workflowId, refused: (known?.refused ?? 0) + 1, firstMs: known?.firstMs ?? atMs, lastMs: Math.max(atMs, known?.lastMs ?? atMs), answeredMs: null }].slice(-unansweredKept);
}

const past = (lines: readonly UnansweredLine[], atMs: number, isPast: (line: UnansweredLine) => boolean): readonly UnansweredLine[] =>
  lines.map((line) => line.answeredMs === null && isPast(line) ? { ...line, answeredMs: Math.max(atMs, line.lastMs) } : line);

/** `lines` once `workflowId` answered. */
export const withAnswered = (lines: readonly UnansweredLine[], workflowId: string, atMs: number): readonly UnansweredLine[] =>
  past(lines, atMs, (line) => line.workflowId === workflowId);

/** `lines` once a look for `sought` ended with nobody silent: an instance that it does not ask any more, as one that ended, holds it up no more either. */
export const withLookedThrough = (lines: readonly UnansweredLine[], { look }: SoughtMessage, atMs: number): readonly UnansweredLine[] =>
  past(lines, atMs, (line) => line.look === look);

export const toldOf = (lines: readonly UnansweredLine[]): readonly UnansweredMessage[] => lines.map(({ look: _look, ...line }) => line);
