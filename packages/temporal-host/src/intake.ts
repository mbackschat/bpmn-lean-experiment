/**
 * PROBE, never merged: what the parts, the key and the command Workflows of the scalable intake (version 5) exchange, and the way from a
 * name to the part that holds its waits. Rule numbers are those of the design. Workflow code and Activities both use this module.
 */
import { defineQuery, defineSignal } from "@temporalio/workflow";

import type { JsonValue, WaitEntryView, Wire } from "./port.js";
import { shardOf } from "./shard-spread.js";

/** Rule 17. */
export const partsOfPopulation = 1_024;

const hash32 = (text: string): number => shardOf(text, 2 ** 32);

/** One open wait as its instance tells it. */
export type WaitEntry = WaitEntryView;

/** An entry as a part holds it. `revision` is the number of the instance's commit that last changed it. */
export interface HeldEntry extends WaitEntry {
  readonly instance: string;
  readonly revision: number;
}
/** It carries the entry's key, by which a signpost knows the child that holds the entry. */
export type Removal = Omit<HeldEntry, "vars">;

/** `from` hears the `id` of each put once the part that holds it has stored it (rule 20); a signpost passes both on unchanged. */
export interface EntriesMessage {
  readonly from: string;
  readonly puts: readonly { readonly id: number; readonly entry: HeldEntry }[];
  readonly removals: readonly Removal[];
}

/** Rule 19, as the Workers of one trial set it. */
export interface PartLimits {
  readonly most: number;
  readonly rest: number;
  readonly perSecond: number;
  /** Only to prove that the measurement sees a passage that all share: the pause before each word that an entry is stored, one after the other. */
  readonly brakeMs?: number;
  /** A new Run at so many Events of the part's own, 0 or absent where it waits until Temporal suggests it. */
  readonly runEvents?: number;
  /** Rule 3, second wording: the next Run says the words that nobody may have heard, instead of this one waiting until all are stored. */
  readonly carries?: boolean;
}

/** What a Run still has to send as it ends, in the order of each line. */
export interface Owed {
  /** Words that an entry is stored, those included that were under way: each says the same however often it comes. */
  readonly words: readonly (readonly [to: string, ids: readonly number[]])[];
  /** What a signpost has not passed on yet. None of it was ever sent, since an entry that came again behind its removal would stay. */
  readonly passes: readonly (readonly [to: string, messages: readonly EntriesMessage[]])[];
}

/** Where a signpost points: an entry whose bit number `bit` is 0 went to the first child, one with 1 to the second. */
export interface Children { readonly bit: number; readonly ids: readonly [string, string] }

export interface PartArgs {
  readonly limits: PartLimits;
  /** The bit by which the parent divided, -1 for a part that no other one opened. */
  readonly bit: number;
  readonly entries: readonly HeldEntry[];
  readonly children: Children | null;
  readonly nextId: number;
  /** How often this part divided or dropped what had ended, for the measurement. */
  readonly cleared: number;
  /** What the Run before had counted for rule 19, or a busy part that changes its Run more than once a minute would never divide. */
  readonly counted?: { readonly since: number; readonly count: number };
  readonly owed?: Owed;
}

/** What excludes an entry. `key` is absent where the command names none. */
export interface Look {
  readonly name: string;
  readonly key?: string;
  readonly vars: readonly (readonly [name: string, fingerprint: number])[];
}
export type LookAnswer = { readonly children: Children } | { readonly entries: readonly HeldEntry[] };

export const partNumber = (name: string): number => shardOf(`message ${name}`, partsOfPopulation);
export const partId = (population: string, name: string): string => `intake-part:${population}:${String(partNumber(name))}`;
export const childIds = (id: string, bit: number): readonly [string, string] => [`${id}.${String(bit)}-0`, `${id}.${String(bit)}-1`];
export const keyWorkflowId = (population: string, key: string): string => `intake-key:${population}:${key}`;
export const commandWorkflowId = (population: string, commandId: string): string => `intake-command:${population}:${commandId}`;

const noKey = "no key";
const ofKey = (key: string | null): number => hash32(key === null ? noKey : `key ${key}`);
/** Bit number `bit` of the key's hash followed by the instance's (rule 19). */
export const bitOf = ({ key, instance }: Pick<HeldEntry, "key" | "instance">, bit: number): 0 | 1 =>
  (((bit < 32 ? ofKey(key) : hash32(instance)) >>> (31 - bit % 32)) & 1) as 0 | 1;
/** The children that a look has to ask: one where the key decides, else both. */
export const sidesOf = ({ bit, ids }: Children, key: string | undefined): readonly string[] =>
  key === undefined || bit >= 32 ? ids : [ids[bitOf({ key, instance: "" }, bit)]];

/** The first bit behind `after` in which two of `entries` differ, the next one where none do, `null` where no bit is left. */
export function dividingBit(entries: readonly HeldEntry[], after: number): number | null {
  for (let bit = after + 1; bit < 64; bit += 1) {
    const [first] = entries;
    if (first !== undefined && entries.some((entry) => bitOf(entry, bit) !== bitOf(first, bit))) return bit;
  }
  return after + 1 < 64 ? after + 1 : null;
}

export const entryKey = ({ instance, wait, name }: Pick<HeldEntry, "instance" | "wait" | "name">): string => `${instance} ${wait} ${name}`;
/** Whether `entry` may match; only what its name, key or fingerprints exclude does not (rule 18). */
export const mayMatch = (entry: WaitEntry, { name, key, vars }: Look): boolean => entry.name === name && (key === undefined || entry.key === key) &&
  (entry.vars === null || vars.every(([asked, value]) => entry.vars?.some(([held, own]) => held === asked && own === value) === true));

/** One Message to an instance, whose answer goes to `command` and is the same however often this comes (rule 16). */
export interface DeliverMessage { readonly command: string; readonly deliveryId: string; readonly delivery: Wire }
export type DeliveryAnswer = { readonly kind: string; readonly code?: string };

/** What an instance says of its waits for one name (rule 7); `again` while an entry of its last commit is not stored (rule 15). */
export type AskAnswer =
  | { readonly kind: "again" }
  | { readonly kind: "ended" }
  | { readonly kind: "refused"; readonly code: string }
  | { readonly kind: "waits"; readonly waits: readonly (readonly [wait: string, revision: number])[]; readonly accepts: readonly (readonly [wait: string, target: Wire, channel: Wire])[] };

export interface CommandArgs {
  readonly population: string;
  /** The Message as the kernel's port reads it. */
  readonly command: Wire;
  readonly look: Look;
  /** The key whose turn the command needs (rule 6), `null` where it names none. */
  readonly turn: string | null;
  /** The Task Queue of the searches where they follow the rules for a busy part, absent where they go as in the first trial. */
  readonly search?: string;
}

/** What the command did to find its receivers, for the measurement. */
export interface Effort { readonly looks: number; readonly parts: number; readonly questions: number; readonly again: number; readonly rounds: number; readonly unanswered: number;
  /** Questions that Temporal refused, searches given up, and the looks that went with each of the questions to a part, its own included. */
  readonly refused: number; readonly givenUp: number; readonly together: number;
  /** The commands that went in one question to an instance, and how often one met an instance that counts as silent and did not ask. */
  readonly beside: number; readonly metSilent: number }
export const noEffort: Effort = { looks: 0, parts: 0, questions: 0, again: 0, rounds: 0, unanswered: 0, refused: 0, givenUp: 0, together: 0, beside: 0, metSilent: 0 };
export interface CommandOutcome { readonly kind: string; readonly code: string | null; readonly effort: Effort; readonly turnMs: number; readonly findMs: number; readonly deliverMs: number }

export type Found =
  | { readonly kind: "one"; readonly instance: string; readonly delivery: Wire; readonly effort: Effort }
  | { readonly kind: "none" | "several" | "later"; readonly effort: Effort }
  | { readonly kind: "refused"; readonly code: string; readonly effort: Effort };

export interface KeyArgs { readonly waiting: readonly string[] }

export const entriesSignal = defineSignal<[EntriesMessage]>("intakeEntries");
export const looksSignal = defineSignal<[count: number]>("intakeLooks");
export const storedSignal = defineSignal<[ids: readonly number[]]>("intakeStored");
export const wantSignal = defineSignal<[command: string]>("intakeWant");
export const turnSignal = defineSignal<[]>("intakeTurn");
export const doneSignal = defineSignal<[command: string]>("intakeDone");
export const deliverSignal = defineSignal<[DeliverMessage]>("intakeDeliver");
export const answerSignal = defineSignal<[DeliveryAnswer]>("intakeAnswer");
export const lookQuery = defineQuery<LookAnswer, [Look]>("intakeLook");
/** Several looks in one question, each with an answer of its own. */
export const looksQuery = defineQuery<{ readonly children: Children } | { readonly entries: readonly (readonly HeldEntry[])[] }, [looks: readonly Look[]]>("intakeLookTogether");
export const wayQuery = defineQuery<Children | null>("intakeWay");
export const askQuery = defineQuery<AskAnswer, [name: string, publication: Wire]>("intakeAsk");
/** The same for several commands, each answer in the place of its question. */
export const asksQuery = defineQuery<readonly AskAnswer[], [asks: readonly (readonly [name: string, publication: Wire])[]]>("intakeAskTogether");
/** For the measurement: `taken` counts the entries of this Run, `isBusy` tells that some receiver has not heard yet that its entry is stored. */
export const standingQuery = defineQuery<Readonly<{ entries: number; children: Children | null; cleared: number; taken: number; isBusy: boolean }>>("intakeStanding");
export const trialNumberSignal = defineSignal<[number: number]>("trialNumber");
export const trialGoSignal = defineSignal<[]>("trialGo");
export const trialSeenQuery = defineQuery<readonly number[]>("trialSeen");

export interface IntakeActivities {
  /** Opens a part with its first entries in one request, which refuses the name of a closed one (rule 17). */
  readonly openPart: (id: string, bit: number, message: EntriesMessage) => Promise<void>;
  /** Opens the key's Workflow and asks it for the turn in one request (rule 13). */
  readonly askForTurn: (population: string, key: string, command: string) => Promise<void>;
  readonly findReceivers: (args: CommandArgs) => Promise<Found>;
  /** Those of `workflowIds` whose chain Temporal calls ended (rules 2 and 19). */
  readonly endedOf: (workflowIds: readonly string[]) => Promise<readonly string[]>;
}
/** Runs in the Worker that holds the instance: where each entry goes, as far as this process knows the way (rule 20). */
export interface IntakeLocalActivities {
  readonly wayTo: (population: string, entries: readonly Pick<HeldEntry, "name" | "key" | "instance">[]) => Promise<readonly string[]>;
}
