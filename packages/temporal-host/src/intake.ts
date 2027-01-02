/**
 * PROBE, never merged: what the parts, the key and the command Workflows of the scalable intake (version 5) exchange, and the way from a
 * name to the part that holds its waits. Rule numbers are those of the design. Workflow code and Activities both use this module.
 */
import { defineQuery, defineSignal } from "@temporalio/workflow";

import { canonicalBytes } from "./capacity.js";
import type { JsonValue, WaitEntryView, Wire } from "./port.js";
import { shardOf } from "./shard-spread.js";

/** Rule 17. */
export const partsOfPopulation = 1_024;

const hash32 = (text: string): number => shardOf(text, 2 ** 32);

/** When something was true of an instance: `life` is when its first Run began, so that one begun again under an old name has a later one. */
export interface Moment { readonly life: number; readonly revision: number }
export const isLater = (one: Moment, other: Moment): boolean => one.life > other.life || (one.life === other.life && one.revision > other.revision);

/** One open wait as its instance tells it. */
export type WaitEntry = WaitEntryView;

/** An entry as a part holds it. `revision` is the number of the instance's commit that last changed it. */
export interface HeldEntry extends WaitEntry, Moment { readonly instance: string }
/** A number of a part's own, or an instance's, which names its life too, so that no word for an earlier one counts for it. */
export type PutId = number | string;
/** It carries the entry's key, by which a signpost knows the child that holds the entry. */
export type Removal = Omit<HeldEntry, "vars">;

/** `from` hears the `id` of each put once the part that holds it has stored it (rule 20); a signpost passes both on unchanged. */
export interface EntriesMessage {
  readonly from: string;
  readonly puts: readonly { readonly id: PutId; readonly entry: HeldEntry }[];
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
  /** Rule 3, third part: one Event more for so many bytes that a Run begins with, so that its history stays larger than what each new Run stores again. */
  readonly bytesAnEvent?: number;
  /** So long a Run that must end lets what it sent be stored before: Temporal refuses an end in whose Task such a confirmation comes. */
  readonly settleMs?: number;
}

/** What a Run still has to send as it ends, in the order of each line. */
export interface Owed {
  /** Words that an entry is stored, those included that were under way: each says the same however often it comes. */
  readonly words: readonly (readonly [to: string, ids: readonly PutId[]])[];
  /** What a signpost or a dividing part does not know to be passed on, that under way included: an entry that comes again behind its removal costs one question (rule 21). */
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
  /** The entries that came to the Runs before, for a look that asks two parts (rule 8). */
  readonly puts?: number;
  /** How often this part divided or dropped what had ended, for the measurement. */
  readonly cleared: number;
  /** What the Run before had counted for rule 19, or a busy part that changes its Run more than once a minute would never divide. */
  readonly counted?: { readonly since: number; readonly count: number };
  readonly owed?: Owed;
  /** A division under way as the Run before ended: the next one goes on with it. */
  readonly dividing?: { readonly children: Children; readonly opened: readonly string[]; readonly owed: readonly (readonly [id: PutId, entry: string])[] };
}

/** Rules 3, 19 and 30, in bytes: Temporal ends a Workflow that sends a Signal or begins a Run with more than 2 MiB. */
export const partBytes = { signal: 200_000, most: 300_000, rest: 200_000, held: 350_000, words: 100_000, passes: 200_000, run: 448 * 1_024 - 4_000 } as const;
/** A key's Run ends at so many Events of its own (rule 13), since a refused end has a Worker read all of them again. */
export const keyRunEvents = 250;
/** The words that one Run hands on to the next (rule 3); who misses another one asks again. */
export const wordsHandedOn = 1_000;

/** `message` in Signals of at most `partBytes.signal`. */
export function inPieces({ from, puts, removals }: EntriesMessage): readonly EntriesMessage[] {
  const pieces: { from: string; puts: EntriesMessage["puts"][number][]; removals: Removal[] }[] = [];
  let bytes = Infinity;
  const room = (more: number): { puts: EntriesMessage["puts"][number][]; removals: Removal[] } => {
    if (bytes + more > partBytes.signal) { pieces.push({ from, puts: [], removals: [] }); bytes = canonicalBytes({ from, puts: [], removals: [] }) + 2; }
    bytes += more;
    return pieces.at(-1)!;
  };
  for (const put of puts) room(canonicalBytes(put) + 1).puts.push(put);
  for (const removal of removals) room(canonicalBytes(removal) + 1).removals.push(removal);
  return pieces.length === 0 ? [{ from, puts, removals }] : pieces;
}

/** What excludes an entry. `key` is absent where the command names none. */
export interface Look {
  readonly name: string;
  readonly key?: string;
  readonly vars: readonly (readonly [name: string, fingerprint: number])[];
}
/** `puts` counts all entries that ever came to the part: where it is the same in two answers, nobody began to wait there in between. */
export type LookAnswer = { readonly children: Children } | { readonly entries: readonly HeldEntry[]; readonly puts: number };

export const partNumber = (name: string): number => shardOf(`message ${name}`, partsOfPopulation);
export const partId = (population: string, name: string): string => `intake-part:${population}:${String(partNumber(name))}`;
export const childIds = (id: string, bit: number): readonly [string, string] => [`${id}.${String(bit)}-0`, `${id}.${String(bit)}-1`];
export const keyWorkflowId = (population: string, key: string): string => `intake-key:${population}:${key}`;
export const roomWorkflowId = (population: string, instance: string): string => `intake-room:${population}:${instance}`;
export const commandWorkflowId = (population: string, commandId: string): string => `intake-command:${population}:${commandId}`;

const noKey = "no key";
const ofKey = (key: string | null): number => hash32(key === null ? noKey : `key ${key}`);
/** Bit number `bit` of the key's hash followed by the instance's (rule 19). */
export const bitOf = ({ key, instance }: Pick<HeldEntry, "key" | "instance">, bit: number): 0 | 1 =>
  (((bit < 32 ? ofKey(key) : hash32(instance)) >>> (31 - bit % 32)) & 1) as 0 | 1;
/** The children that a look has to ask: one where the key decides, else both. */
export const sidesOf = ({ bit, ids }: Children, key: string | undefined): readonly string[] =>
  key === undefined || bit >= 32 ? ids : [ids[bitOf({ key, instance: "" }, bit)]];

/** The name of a child in the place of one that was ended from outside before its parent became a signpost. */
export const childAfter = (id: string): string => { const [, name, count] = /^(.*?)(?:r(\d+))?$/u.exec(id)!; return `${name ?? id}r${String(Number(count ?? 0) + 1)}`; };

/** The first bit behind `after` in which two of `entries` differ, `null` where none do: then a division would not help. */
export function dividingBit(entries: readonly Pick<HeldEntry, "key" | "instance">[], after: number): number | null {
  for (let bit = after + 1; bit < 64; bit += 1) {
    const [first] = entries;
    if (first !== undefined && entries.some((entry) => bitOf(entry, bit) !== bitOf(first, bit))) return bit;
  }
  return null;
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
  /** The moment is that of the answer: an entry of this or an earlier one that `waits` does not name is gone for good (rule 8). */
  | { readonly kind: "waits" } & Moment & { readonly waits: readonly (readonly [wait: string, revision: number])[]; readonly accepts: readonly (readonly [wait: string, target: Wire, channel: Wire])[] };

/**
 * How a command learns what an instance says. `places` is the design of version 8: a question with a time limit in one of few places, which gives way and comes
 * again. `summons`: one question, and then one stored word of the room that the instance answers as soon as it can, after which the command asks anew. `question`:
 * one question, and then the same one as a stored word. `listen`: the same, but the question is listened to for as long as the server keeps it. `listenFree`: that without places. `word`: the Message itself as a stored word where one entry alone may match, else as `listen`.
 */
export const AsksBy = { Places: "places", Summons: "summons", Question: "question", Listen: "listen", ListenFree: "listenFree", Word: "word" } as const;
export type AsksBy = (typeof AsksBy)[keyof typeof AsksBy];
/** What a command leaves at an instance: a question, or with `take` the Message itself, which changes something only if its waits for the name are still those and if it is taken before `untilMs`. */
export interface WordMessage { readonly from: string; readonly id: string; readonly name: string; readonly publication: Wire; readonly take?: { readonly waits: readonly (readonly [wait: string, revision: number])[]; readonly untilMs: number } }
/** `late` came after its time and `taken` was the only one to change something. */
export type WordAnswer = AskAnswer | { readonly kind: "late" } | { readonly kind: "taken"; readonly answer: DeliveryAnswer };
type Heard = readonly (readonly [instance: string, answer: AskAnswer])[];
/** An instance at which a word is to be left. `isTroubled`: Temporal shows a Task of it that nobody has done for five seconds, so one more word would help nobody. */
export interface Target { readonly instance: string; readonly isTroubled: boolean }

/** A look that a part did not answer as a question, left there as a stored word; its answer comes in pieces that one Signal can carry. */
export interface LookMessage { readonly from: string; readonly id: string; readonly look: Look }
export interface LookedMessage { readonly id: string; readonly at: number; readonly of: number; readonly answer: LookAnswer }
/** What parts answered to a command's stored looks, `null` for one that is not there; each counts for one look. `before` are the counts of its last look (rule 8). */
export interface Looked { readonly answers: readonly (readonly [part: string, answer: LookAnswer | null])[]; readonly before: readonly (readonly [part: string, puts: number])[] }

export interface CommandArgs {
  readonly asks?: AsksBy;
  /** A look is listened to for as long as the server keeps it, never gives way and is left at its part where no answer came. */
  readonly leavesLooks?: boolean;
  readonly looked?: Looked;
  /** What instances answered to stored words. */
  readonly heard?: Heard;
  readonly population: string;
  /** The Message as the kernel's port reads it. */
  readonly command: Wire;
  readonly look: Look;
  /** The key whose turn the command needs (rule 6), `null` where it names none. */
  readonly turn: string | null;
  /** The Task Queue of the searches where they follow the rules for a busy part, absent where they go as in the first trial. */
  readonly search?: string;
  readonly patience?: Patience;
  /** The instance of which a room just said that it answers again. */
  readonly back?: string;
  /** The parts and instances that had to give their place up to others, or that a room sent it back to: they get their whole time now, whichever process asks. */
  readonly slow?: readonly string[];
}

/** Rule 11, which a trial shortens: so long somebody must have asked and heard nothing, and so long one waits for an instance that only waits to be rebuilt. */
export interface Patience { readonly silenceMs: number; readonly waitsMs: number }
/** The same as today's engine has (`population-silent.ts`, `awaitedLimitMs`). */
export const patience: Patience = { silenceMs: 600_000, waitsMs: 1_800_000 };

/** What the command did to find its receivers, for the measurement. */
export interface Effort { readonly looks: number; readonly parts: number; readonly questions: number; readonly again: number; readonly rounds: number; readonly unanswered: number;
  /** Questions that Temporal refused, searches given up, and the looks that went with each of the questions to a part, its own included. */
  readonly refused: number; readonly givenUp: number; readonly together: number;
  /** The commands that went in one question to an instance, and how often one met an instance that counts as silent and did not ask. */
  readonly beside: number; readonly metSilent: number }
export const noEffort: Effort = { looks: 0, parts: 0, questions: 0, again: 0, rounds: 0, unanswered: 0, refused: 0, givenUp: 0, together: 0, beside: 0, metSilent: 0 };
/** In the memo of a command that is not delivered yet and is still being tried, so that lists show it without a Worker: since when. */
export const stillTriedMember = "stillTried";
/** After so long a person or a program hears that, whatever holds the command up; the command goes on. */
export const stillTriedMs = 120_000;

export interface CommandOutcome { readonly kind: string; readonly code: string | null; /** The instance that did not answer. */ readonly silent?: string; readonly effort: Effort; readonly turnMs: number; readonly findMs: number; readonly deliverMs: number }

export type Found =
  | { readonly kind: "one"; readonly instance: string; readonly delivery: Wire; readonly waits: readonly (readonly [wait: string, revision: number])[]; readonly target: Target; readonly effort: Effort }
  /** These parts did not answer a look, so it is left there. */
  | { readonly kind: "look"; readonly parts: readonly string[]; readonly heard: Heard; readonly looked: Looked; readonly effort: Effort }
  | { readonly kind: "none" | "several"; readonly effort: Effort }
  /** One entry alone may match, and every part said so of one moment: the Message itself may go. */
  | { readonly kind: "only"; readonly target: Target; readonly waits: readonly (readonly [wait: string, revision: number])[]; readonly heard: Heard; readonly effort: Effort }
  /** These did not answer a question, so it is left there. */
  | { readonly kind: "leave"; readonly targets: readonly Target[]; readonly heard: Heard; readonly effort: Effort }
  /** `silent` did not answer, so the command waits in its room (rule 32); without it a part did not, and the command comes back by itself. */
  | { readonly kind: "later"; readonly effort: Effort; readonly silent?: string; /** It got no place to ask, which says nothing of whom it wanted to ask. */ readonly unasked?: true; /** It had to give its place up. */ readonly slow?: string }
  | { readonly kind: "refused"; readonly code: string; readonly effort: Effort };

export interface KeyArgs {
  readonly waiting: readonly string[];
  /** The instance at which the delivery of the one that has the turn hangs (rule 11). */
  readonly stuck?: string;
}

/** What a question to an instance that had not answered brings: an answer or its end, silence, its turn to be rebuilt still to come, or that no Worker runs that could answer. */
export const Asked = { Back: "back", Silent: "silent", Waits: "waits", Away: "away",
  /** This Worker had no place for the question, so nobody was asked. */
  Unasked: "unasked" } as const;
export type Asked = (typeof Asked)[keyof typeof Asked];
/** A command that waits for an instance, and how long it has waited in other rooms. One that `delivers` waits for its answer and asks no question of its own. */
export interface RoomMessage { readonly command: string; readonly waitedMs: number; readonly delivers?: true; readonly asks?: AsksBy }
/** `over` ends the command's wait, `full` that the room takes no more for now; `waitedMs` is all that it waited by the count of the rooms. Of the one that is `first` the room wants to hear that its question was answered. */
export interface RoomWord { readonly kind: "back" | "over" | "full"; readonly waitedMs: number; readonly first?: true }
export interface RoomArgs {
  readonly instance: string;
  readonly asks?: AsksBy;
  /** Its one stored word stands at the instance and was not answered yet. */
  readonly isSummoned?: boolean;
  readonly patience?: Patience;
  /** Each command with the count at which it would have begun to wait here, and whether it waits for the answer to its delivery. */
  readonly waiting: readonly (readonly [command: string, sinceMs: number, delivers: boolean])[];
  /** Those whom the Run before was telling, and what. */
  readonly telling?: { readonly kind: "back" | "over"; readonly commands: readonly string[]; /** Whoever comes meanwhile hears the same. */ readonly isForAll: boolean };
  /** The Task Queue of its questions. */
  readonly asksOn?: string;
  /** The time in which the instance was silent and somebody could ask it, and the time in which it only waited to be rebuilt. */
  readonly silentMs: number;
  readonly waitsMs: number;
  /** The last question that counts, `null` before the first and after a time without a Worker; moved by the time in which later ones waited for their place. */
  readonly askedMs: number | null;
  readonly pauseMs: number;
  /** So many questions in a row brought silence. */
  readonly misses?: number;
}

export const entriesSignal = defineSignal<[EntriesMessage]>("intakeEntries");
export const leftLookSignal = defineSignal<[LookMessage]>("intakeLeftLook");
export const lookedSignal = defineSignal<[LookedMessage]>("intakeLooked");
export const looksSignal = defineSignal<[count: number]>("intakeLooks");
export const storedSignal = defineSignal<[ids: readonly PutId[]]>("intakeStored");
export const wantSignal = defineSignal<[command: string]>("intakeWant");
export const turnSignal = defineSignal<[]>("intakeTurn");
/** To a command that waits for its turn: the one before it hangs at this instance. */
export const noTurnSignal = defineSignal<[silent: string]>("intakeNoTurn");
export const stuckSignal = defineSignal<[command: string, silent: string]>("intakeStuck");
export const enterSignal = defineSignal<[RoomMessage]>("intakeEnter");
export const roomSignal = defineSignal<[RoomWord]>("intakeRoom");
/** To the room, from the command that went first: the instance answered its question. */
export const provedSignal = defineSignal<[command: string]>("intakeProved");
export const doneSignal = defineSignal<[command: string]>("intakeDone");
/** To an instance of which a part holds an entry that is later than what it knows itself: its Run was reset in Temporal (rule 18). */
export const renewSignal = defineSignal<[Moment]>("intakeRenew");
export const deliverSignal = defineSignal<[DeliverMessage]>("intakeDeliver");
export const answerSignal = defineSignal<[DeliveryAnswer]>("intakeAnswer");
export const wordSignal = defineSignal<[WordMessage]>("intakeWord");
export const wordAnswerSignal = defineSignal<[id: string, answer: WordAnswer]>("intakeWordAnswer");
/** From a room to its instance: say when you can answer; and that answer. */
export const summonSignal = defineSignal<[room: string]>("intakeSummon");
export const canAnswerSignal = defineSignal<[]>("intakeCanAnswer");
export const lookQuery = defineQuery<LookAnswer, [Look]>("intakeLook");
/** Several looks in one question, each with an answer of its own. */
export const looksQuery = defineQuery<{ readonly children: Children } | { readonly entries: readonly (readonly HeldEntry[])[]; readonly puts: number }, [looks: readonly Look[]]>("intakeLookTogether");
export const wayQuery = defineQuery<Children | null>("intakeWay");
export const askQuery = defineQuery<AskAnswer, [name: string, publication: Wire]>("intakeAsk");
/** The same for several commands, each answer in the place of its question. */
export const asksQuery = defineQuery<readonly AskAnswer[], [asks: readonly (readonly [name: string, publication: Wire])[]]>("intakeAskTogether");
/** For the measurement: `taken` counts the entries of this Run, `isBusy` tells that some receiver has not heard yet that its entry is stored. */
export const standingQuery = defineQuery<Readonly<{ entries: number; children: Children | null; cleared: number; taken: number; isBusy: boolean }>>("intakeStanding");
export const trialNumberSignal = defineSignal<[number: number]>("trialNumber");
export const trialTextSignal = defineSignal<[text: string]>("trialText");
export const trialGoSignal = defineSignal<[]>("trialGo");
export const trialSeenQuery = defineQuery<readonly number[]>("trialSeen");

export interface IntakeActivities {
  /** Opens a part with its first entries in one request, `false` where the name is that of a closed one (rule 17). */
  readonly openPart: (id: string, bit: number, message: EntriesMessage) => Promise<boolean>;
  /** Opens the key's Workflow and asks it for the turn in one request (rule 13). */
  readonly askForTurn: (population: string, key: string, command: string) => Promise<void>;
  readonly findReceivers: (args: CommandArgs) => Promise<Found>;
  /** Opens the room of a silent instance and has the command wait there, in one request (rule 32). */
  readonly enterRoom: (population: string, instance: string, message: RoomMessage) => Promise<void>;
  /** One question of a room, a short one where `isShort`; `askedForMs` is the time in which the instance could answer, and the rest the question waited for its place. */
  readonly askSilent: (instance: string, isShort: boolean) => Promise<{ readonly what: Asked; readonly askedForMs: number }>;
  /** What Temporal itself shows of an instance with a stored word: no question and no place, so it says it also of a thousand at once. */
  readonly seeSilent: (instance: string) => Promise<Asked>;
  /** Whether the instance may have read the word of this identifier, as its history tells; `null` while a step that began by `beganByMs` is under way, which may still end with it. */
  readonly hasRead: (instance: string, word: string, beganByMs?: number) => Promise<boolean | null>;
  /** Those of `workflowIds` whose chain Temporal calls ended for good (rules 2 and 19). */
  readonly endedOf: (workflowIds: readonly string[]) => Promise<readonly string[]>;
}
/** Runs in the Worker that holds the instance: where each entry goes, as far as this process knows the way (rule 20). */
/** Runs in the Worker that holds the room. */
export interface RoomLocalActivities {
  /** In how many ms the room may tell the next `count` of `left`, so that all rooms of the process together leave the healthy ones their Worker. */
  readonly mayTell: (room: string, left: number, count: number) => Promise<number>;
}
export interface IntakeLocalActivities {
  readonly wayTo: (population: string, entries: readonly Pick<HeldEntry, "name" | "key" | "instance">[]) => Promise<readonly string[]>;
}
