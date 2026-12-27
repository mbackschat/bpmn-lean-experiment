/**
 * Two facts about every committed input a scenario makes, counted over the corpus, through the host's own kernel port:
 *
 * 1. whether an input can change what the observation says while its published journal is empty, so that the
 *    publication revision (`appendJournal`) stays where it was;
 * 2. which members of the observation, and of the host view, a committed state loses when it travels through a
 *    Continue-As-New (`encodeState`, `decodeState`).
 *
 * `broadcasts` is left out of the first comparison: it reports the last input only and is no part of a stable state.
 */
import assert from "node:assert/strict";
import path from "node:path";

// guard-exception(16): harness: reads committed states of the built kernel and asserts no semantic answer.
import type { Program, State } from "@bpmn-lean/kernel";

import { projectRoot } from "./pipeline-target-support.ts";

type Json = Readonly<Record<string, unknown>>;
type Port = Readonly<{
  hostView: (program: Program, state: State) => Json & Readonly<{ journal: readonly unknown[] }>;
  observation: (program: Program, state: State) => Json;
  encodeState: (state: State) => unknown;
  decodeState: (program: Program, wire: unknown) => State;
}>;

const { kernelPort: port } = await import(path.join(projectRoot, "packages/temporal-host/dist/kernel-port.js")) as { kernelPort: Port };

const perInput = new Set(["broadcasts"]);
const text = (value: unknown): string => JSON.stringify(value) ?? "absent";

/** The members whose values differ, a member only one side has included. */
function differing(left: Json, right: Json): string[] {
  return [...new Set([...Object.keys(left), ...Object.keys(right)])].sort()
    .filter((member) => text(left[member]) !== text(right[member]));
}

/** The stable members an input changed although it published nothing. */
export function unseenChange(before: Json | null, after: Json, journalLength: number): string[] {
  return journalLength > 0 ? [] : differing(before ?? {}, after).filter((member) => !perInput.has(member));
}

export class Census {
  inputs = 0;
  emptyJournals = 0;
  shortestJournal = Number.POSITIVE_INFINITY;
  /** Inputs that changed a stable member, by member: the first check judges nothing where this stays empty. */
  readonly changed = new Map<string, number>();
  readonly lostFromObservation = new Map<string, number>();
  readonly lostFromView = new Map<string, number>();
  readonly unseen: string[] = [];

  /** One committed input, which led from `before`, `null` for a start, to `after`. */
  committed(label: string, program: Program, before: State | null, after: State): void {
    this.inputs += 1;
    const view = port.hostView(program, after);
    const observed = port.observation(program, after);
    const earlier = before === null ? null : port.observation(program, before);
    const { length } = view.journal;
    if (length === 0) this.emptyJournals += 1;
    this.shortestJournal = Math.min(this.shortestJournal, length);
    for (const member of differing(earlier ?? {}, observed)) count(this.changed, member);
    const unseen = unseenChange(earlier, observed, length);
    if (unseen.length > 0) this.unseen.push(`${label}: ${unseen.join(", ")}`);
    const carried = port.decodeState(program, JSON.parse(JSON.stringify(port.encodeState(after))));
    for (const member of differing(observed, port.observation(program, carried))) count(this.lostFromObservation, member);
    for (const member of differing(view, port.hostView(program, carried))) count(this.lostFromView, member);
  }

  report(name: string): void {
    console.log(`lost-history-census ${name}: ${JSON.stringify({
      inputs: this.inputs, emptyJournals: this.emptyJournals, shortestJournal: this.shortestJournal,
      changed: Object.fromEntries(this.changed), lostFromObservation: Object.fromEntries(this.lostFromObservation),
      lostFromView: Object.fromEntries(this.lostFromView), unseen: this.unseen.length, firstUnseen: this.unseen.slice(0, 20),
    })}`);
    assert.ok(this.inputs > 0, "no committed input reached the census");
    assert.deepEqual(this.unseen.slice(0, 20), [], "an input changed a stable member and published nothing");
    assert.deepEqual([...this.lostFromObservation.keys()].filter((member) => !perInput.has(member)), [], "a rollover loses a stable member");
  }
}

function count(counts: Map<string, number>, member: string): void {
  counts.set(member, (counts.get(member) ?? 0) + 1);
}
