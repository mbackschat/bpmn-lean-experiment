/**
 * A population command's first answer and where it is kept ([population ingress](../../../docs/kernel/ARCHITECTURE-SPEC.md#population-ingress)).
 * Before the ingress settles a command it has the first answer written into a small Workflow of the command's own, whose
 * memo holds it for the Namespace's retention period; before it begins a command its ledger does not hold, it looks
 * there. The ledger may therefore forget any entry.
 *
 * The invariant: an answer is in the ledger or with a caller only if the record of its identifier exists, and a command
 * begins only if none does. The ingress runs one item at a time, so nothing comes between looking and writing. Two types
 * enforce it, which only this module makes: a ledger entry (`SettledCommand`), from an answer whose record was written or
 * from what an identifier already answered, and the evidence that a command may begin (`Unrecorded`).
 *
 * An identifier belongs to the first command settled under it: the same content gets that answer again, and other content
 * is refused. Such a refusal is recorded nowhere, so it never answers for the identifier.
 */
import type { Answer, IngressState, Queued } from "./population.js";
import type { JsonValue, PopulationPort } from "./port.js";

/**
 * A command's answer: its arrival ordinal, the ingress time it was taken at and its rendered resolution; `chain` is the
 * Workflow ID of the chain a Message delivery reached, which the resolution names only by occurrence.
 */
export interface CommandAnswer {
  readonly commandId: string;
  readonly ordinal: number;
  readonly atMs: number;
  readonly resolution: JsonValue;
  readonly chain: string | null;
}

/** The first answer of an identifier, which `answer` names, and the digest of the content that got it. */
export interface CommandRecord {
  readonly digest: string;
  readonly answer: CommandAnswer;
}

declare const settledHere: unique symbol;
declare const lookedUp: unique symbol;

/** A command's entry in the ledger. */
export interface SettledCommand extends CommandRecord {
  readonly [settledHere]: never;
  readonly kind: "command";
  readonly commandId: string;
}

/** That no record exists for the identifier of the command in flight. */
export interface Unrecorded {
  readonly [lookedUp]: never;
}

type CommandItem = Extract<Queued, { readonly kind: "command" }>;

/** The code of a command whose identifier belongs to another content. */
const contentMismatchCode = "command-content-mismatch";

const entry = ({ digest, answer }: CommandRecord): SettledCommand =>
  ({ kind: "command", commandId: answer.commandId, digest, answer }) as SettledCommand;

/** The ledger entry of a first answer, once its record was `written`. */
export function firstSettled(record: CommandRecord, _written: Extract<Answer, { readonly kind: "recorded" }>): SettledCommand {
  return entry(record);
}

/**
 * The ledger entry of `item`, whose identifier `first` already answered: the same content gets the first resolution under
 * its own ordinal and time, other content is refused. Neither changes anything (population contract §7).
 */
export function repeated<P, S, M>(port: PopulationPort<P, S, M>, first: CommandRecord, item: CommandItem, ordinal: number, atMs: number): SettledCommand {
  const { digest } = item;
  return entry({ digest, answer: first.digest === digest ? { ...first.answer, ordinal, atMs }
    : { commandId: first.answer.commandId, ordinal, atMs, resolution: port.renderResolution({ kind: "rejected", code: contentMismatchCode }), chain: null } });
}

/** The record the look found, or the evidence that there is none. */
export function lookedUpRecord(found: Extract<Answer, { readonly kind: "record" }>): CommandRecord | { readonly unrecorded: Unrecorded } {
  return found.record ?? { unrecorded: {} as Unrecorded };
}

/** Whether `held` only refused its content because the identifier belongs to another. */
function refusesContent(held: SettledCommand): boolean {
  const { kind, code } = held.answer.resolution as { readonly kind?: JsonValue; readonly code?: JsonValue };
  return kind === "rejected" && code === contentMismatchCode;
}

/**
 * The first entry the ingress still holds, in the ledger or among the answers no Update returned, that answers for
 * `commandId`: a refusal of other content does so for that content only, `digest`.
 */
export function firstHeld<M>(state: IngressState<M>, commandId: string, digest: string | null): SettledCommand | null {
  return firstRecorded(state, (held) => held.commandId === commandId && (held.digest === digest || !refusesContent(held)));
}

function firstRecorded<M>(state: IngressState<M>, meant: (held: SettledCommand) => boolean): SettledCommand | null {
  return [...state.answers.map(([, held]) => held), ...state.ledger].reduce<SettledCommand | null>((first, held) =>
    held.kind === "command" && meant(held) && (first === null || held.answer.ordinal < first.answer.ordinal) ? held : first, null);
}

/** The answer of `ticket` once settled, and the state without it. */
export function takeAnswer<M>(state: IngressState<M>, ticket: number): readonly [IngressState<M>, JsonValue] | null {
  const found = state.answers.find(([held]) => held === ticket);
  if (found === undefined) return null;
  return [{ ...state, answers: state.answers.filter(([held]) => held !== ticket) }, found[1].answer as unknown as JsonValue];
}

/**
 * The answer the ingress still holds for a command, `pending` while it is queued or in flight, `unknown` otherwise, when
 * its record may still hold it. With `digest` only the command of that content is meant: a repeat of its identifier with
 * other content is another command, whose answer is its own rejection; without, the one the identifier belongs to.
 */
export function populationResult<M>(state: IngressState<M>, commandId: string, digest: string | null = null): JsonValue {
  const settled = digest === null ? firstHeld(state, commandId, null)
    : firstRecorded(state, (held) => held.commandId === commandId && held.digest === digest);
  if (settled !== null) return { kind: "settled", answer: settled.answer as unknown as JsonValue };
  const waiting = [...state.queue, ...(state.current === null ? [] : [state.current.item])];
  return waiting.some((item) => item.kind === "command" && item.commandId === commandId && (digest === null || item.digest === digest))
    ? { kind: "pending" } : { kind: "unknown" };
}
