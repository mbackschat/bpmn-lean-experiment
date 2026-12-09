/**
 * The schedule oracle's gate policy, as data: what an admission verdict and an oracle verdict together mean for the
 * lane. An admitted model whose orders differ in data or in the journal multiset fails the lane: admission claims the
 * order is immaterial. A refused model whose orders never differ is reported, unless it matches an allowlist entry: a
 * named over-refusal class with its citation, stated as a structural predicate over the model (or, for the order cap, over
 * the verdict), never as a list of seeds. A race only in list order is the disclosed hazard of issue #216 and fails
 * nothing.
 */
import { namesRead, RaceTier, type ModelVerdict } from "./schedule-oracle.ts";

type Json = Record<string, unknown>;

/** What the lane does with one model. */
export const Action = Object.freeze({
  /** Admission and the oracle agree. */
  Agree: "agree",
  /** An admitted model whose orders commit different results: the lane fails. */
  Fail: "fail",
  /** A refused model the oracle found no race in, matching no allowlist entry: reported. */
  Report: "report",
  /** A refused model the oracle found no race in, matching an allowlist entry. */
  Allowlisted: "allowlisted",
  /** Orders that differ only in list order: issue #216's class, never a failure. */
  ListOrder: "listOrder",
});
export type Action = typeof Action[keyof typeof Action];

/**
 * The policy table: an admitted or refused model against the verdict's race tier. A refused model's `Report` becomes
 * `Allowlisted` when an allowlist entry matches.
 */
export const policy: Readonly<Record<"admitted" | "refused", Readonly<Record<RaceTier, Action>>>> = {
  admitted: { [RaceTier.None]: Action.Agree, [RaceTier.ListOrder]: Action.ListOrder, [RaceTier.Journal]: Action.Fail, [RaceTier.Data]: Action.Fail },
  refused: { [RaceTier.None]: Action.Report, [RaceTier.ListOrder]: Action.ListOrder, [RaceTier.Journal]: Action.Agree, [RaceTier.Data]: Action.Agree },
};

/** The refusal codes whose claim the oracle checks; any other refusal is outside the lane. */
export const checkedCodes: readonly string[] = ["flow.concurrentWrite", "flow.concurrentInterference"];

// Structural facts of a model's wire form.

type Element = Readonly<{ tag: string; id: string; payload: Json }>;

/**
 * A Conditional subscription: a catch Event's (`at` is the catch), an Event Sub-Process start's (`at` is the start,
 * `anchor` its Event Sub-Process), or a boundary's (`at` is the boundary, `anchor` its host).
 */
type Conditional = Readonly<{ at: string; anchor: string; boundary: boolean; interrupting: boolean; names: readonly string[]; presenceOnly: boolean }>;

/** The facts the allowlist predicates read. */
export type Facts = Readonly<{
  elements: readonly Element[];
  /** Sequence Flows as source and target, a boundary's flows from the boundary's id. */
  flows: ReadonlyArray<readonly [string, string]>;
  /** Each boundary's id and its host's id. */
  hosts: ReadonlyMap<string, string>;
  conditionals: readonly Conditional[];
  /** Each element with output mappings, its envelope's or a Call's, and the names they write. */
  writers: ReadonlyMap<string, readonly string[]>;
  /** The Activities with a Data Input Association, which hold while a source is unset. */
  heldReaders: ReadonlySet<string>;
  /** The Multi-Instance elements whose body holds while the variable their count or collection reads is unset. */
  heldBodies: readonly string[];
  /** The converging Parallel Gateways: two or more incoming flows. */
  joins: readonly string[];
  /** The Signal catch Events, Event Sub-Process starts and boundaries: a catch's or a start's own id, a boundary's id. */
  signalCatches: readonly string[];
}>;

/** The id of the Scope `id` lies in, or `null` at a process level. */
const parentOf = (json: Json, id: string): string | null => {
  const found = (json.elements as Json[]).map((element) => Object.values(element)[0] as Json).find((body) => (body.header as Json).id === id);
  return ((found?.header as Json | undefined)?.parent as string | null | undefined) ?? null;
};

const elementOf = (json: Json): Element => {
  const [tag, body] = Object.entries(json)[0] as [string, Json];
  return { tag, id: (body.header as Json).id as string, payload: body.payload as Json };
};

/** The condition of a Conditional trigger, or `undefined` for another trigger. */
const conditionOf = (subscription: Json | null | undefined): Json | undefined =>
  ((subscription?.trigger as Json | undefined)?.condition as Json | undefined)?.payload as Json | undefined;
/** Whether a subscription waits for a Signal. */
const catchesSignal = (subscription: Json | null | undefined): boolean => (subscription?.trigger as Json | undefined)?.signal !== undefined;
/** A condition no value separates: it tests presence alone, so every write of its names makes it true alike. */
const presenceOnly = (condition: Json): boolean => !JSON.stringify(condition).includes("\"stringEquals\"");

export function factsOf(json: Json): Facts {
  const elements = (json.elements as Json[]).map(elementOf);
  const flows = (json.flows as Json[]).map((entry) => [entry.source as string, entry.target as string] as const);
  const holds = ((json.options as Json | undefined)?.multiInstanceInputFailure) === "hold";
  const hosts = new Map<string, string>();
  const conditionals: Conditional[] = [];
  const writers = new Map<string, readonly string[]>();
  const heldReaders = new Set<string>();
  const heldBodies: string[] = [];
  const signalCatches: string[] = [];
  for (const element of elements) {
    const envelope = element.payload.envelope as Json | undefined;
    // A catch Event's subscription, or an Event Sub-Process start's, whose anchor is its Event Sub-Process.
    const own = (((element.payload.role as Json | undefined)?.catch as Json | undefined)?.subscription ?? element.payload.subscription) as Json | null | undefined;
    const handler = element.tag === "start" ? ((elements.find((entry) => entry.id === parentOf(json, element.id))?.payload.kind as Json | undefined)
      ?.eventSubProcess as Json | undefined) : undefined;
    const anchor = handler === undefined ? element.id : parentOf(json, element.id)!;
    const caught = conditionOf(own);
    if (catchesSignal(own)) signalCatches.push(element.id);
    if (caught !== undefined) {
      conditionals.push({
        at: element.id, anchor, boundary: false, interrupting: handler === undefined ? true : handler.interrupting as boolean,
        names: namesRead(caught), presenceOnly: presenceOnly(caught),
      });
    }
    // A Call's outputs are copies, each wrapping its mapping.
    const called = (((element.payload.work as Json | undefined)?.call as Json | undefined)?.payload as Json | undefined)?.outputs as Json[] | undefined;
    const copied = (called ?? []).flatMap((entry) => {
      const target = ((entry.copy as Json | undefined)?.mapping as Json | undefined)?.target;
      return typeof target === "string" ? [target] : [];
    });
    if (copied.length > 0) writers.set(element.id, copied);
    if (envelope === undefined) continue;
    for (const attached of (envelope.boundaries as Json[] | undefined) ?? []) {
      hosts.set(attached.id as string, element.id);
      if (catchesSignal(attached.subscription as Json)) signalCatches.push(attached.id as string);
      const condition = conditionOf(attached.subscription as Json);
      if (condition === undefined) continue;
      conditionals.push({
        at: attached.id as string, anchor: element.id, boundary: true, interrupting: attached.interrupting as boolean,
        names: namesRead(condition), presenceOnly: presenceOnly(condition),
      });
    }
    const outputs = ((envelope.outputs as Json[] | undefined) ?? []).map((entry) => entry.target as string);
    if (outputs.length > 0) writers.set(element.id, [...(writers.get(element.id) ?? []), ...outputs]);
    if (JSON.stringify(envelope.inputs ?? []).includes("\"dataAssociation\"")) heldReaders.add(element.id);
    const loop = envelope.multiInstance as Json | null | undefined;
    if (holds && loop != null && namesRead(loop.count).length > 0) heldBodies.push(element.id);
  }
  const joins = elements.filter((element) => element.tag === "gateway" && element.payload.kind === "parallel"
    && flows.filter(([, target]) => target === element.id).length > 1).map((element) => element.id);
  return { elements, flows, hosts, conditionals, writers, heldReaders, heldBodies, joins, signalCatches };
}

/** The elements a token leaving `from` may reach along Sequence Flows, through boundaries to their flows. */
function downstream(facts: Facts, from: string): Set<string> {
  const seen = new Set<string>();
  const stack = [from];
  while (stack.length > 0) {
    const at = stack.pop()!;
    const leaving = [at, ...[...facts.hosts].filter(([, host]) => host === at).map(([attached]) => attached)];
    for (const [source, target] of facts.flows) {
      if (!leaving.includes(source) || seen.has(target)) continue;
      seen.add(target);
      stack.push(target);
    }
  }
  return seen;
}

/** The elements whose begin or completion a write may wake: a Conditional's anchor, or an Activity holding on its inputs. */
const wakeAnchors = (facts: Facts): string[] => [...new Set([...facts.conditionals.map((entry) => entry.anchor), ...facts.heldReaders])];

/** Whether Sequence Flows order `a` and `b`: either reaches the other. */
const ordered = (facts: Facts, a: string, b: string): boolean => downstream(facts, a).has(b) || downstream(facts, b).has(a);

const isEnd = (facts: Facts, id: string): boolean => {
  const element = facts.elements.find((entry) => entry.id === id);
  return element?.tag === "event" && element.payload.placement === "finish";
};

// The allowlist.

export type AllowlistEntry = Readonly<{
  name: string;
  citation: string;
  matches: (facts: Facts, verdict: ModelVerdict) => boolean;
}>;

/**
 * The named over-refusal classes. Each predicate is structural and errs broad: it names the shape a documented
 * conservative reading of admission refuses, never the refused models one seed happened to draw, so a model it matches
 * may also be refused for a reason no entry names; the fixed rows of `schedule-oracle.test.ts` pin the classes' witnesses.
 */
export const allowlist: readonly AllowlistEntry[] = [
  {
    name: "work after a join",
    citation: "#162 (admitting it is #163): every unit runs to its next wait through every Parallel join, so the work after a join two units reach races itself (FLOW-SEMANTICS-SPEC, `flow.concurrentWrite`)",
    matches: (facts) => facts.joins.some((join) => [...downstream(facts, join)].some((id) => !isEnd(facts, id))),
  },
  {
    name: "value-blind Conditional",
    citation: "FLOW-SEMANTICS-SPEC `flow.concurrentWrite` row and restriction: a Conditional counts as made true by any write of a name it reads, whatever the values, though a presence condition fires alike in every order",
    matches: (facts) => facts.conditionals.some((entry) => entry.presenceOnly
      && entry.names.some((name) => [...facts.writers.values()].some((names) => names.includes(name)))),
  },
  {
    name: "name-blind Conditional arming",
    citation: "FLOW-SEMANTICS-SPEC `flow.concurrentWrite` restriction and `writeFanOut`: every walk arms every Conditional once its unit writes, so two writing units beside a writing Conditional path conflict, whatever names they write",
    matches: (facts) => facts.conditionals.some((entry) => {
      const path = downstream(facts, entry.at);
      return [...path].some((id) => facts.writers.has(id)) && [...facts.writers.keys()].some((id) => !path.has(id));
    }),
  },
  {
    name: "Signal subscription as a resumption",
    citation: "FLOW-SEMANTICS-SPEC `orderInvariant` restriction: admission counts every Signal subscription as a resumption whatever a closure throws, so a Signal catch whose path writes conflicts with every other unit",
    matches: (facts) => facts.signalCatches.some((at) => [...downstream(facts, at)].some((id) => facts.writers.has(id))),
  },
  {
    name: "held body release",
    citation: "PLAN:A5b: admission pairs a held Multi-Instance body's release, which A5 defers, so the body stays held and no order releases it",
    matches: (facts) => facts.heldBodies.length > 0,
  },
  {
    name: "R1: a non-interrupting Conditional boundary's host held or in sequence with another wake",
    citation: "PLAN:A5b: `pendingApart`'s solitary-level premise fails where a host leaves a token on its non-interrupting boundary's path",
    matches: (facts) => facts.conditionals.some((entry) => entry.boundary && !entry.interrupting && (facts.heldReaders.has(entry.anchor)
      || wakeAnchors(facts).some((other) => other !== entry.anchor && ordered(facts, entry.anchor, other)))),
  },
  {
    name: "R2: two wake anchors ordered through a Parallel join",
    citation: "PLAN:A5b: `pendingApart` closes no anchor at a join, so two anchors a join orders are held together",
    matches: (facts) => facts.joins.some((join) => {
      const after = downstream(facts, join);
      const anchors = wakeAnchors(facts);
      return anchors.some((anchor) => after.has(anchor)) && anchors.some((anchor) => !after.has(anchor) && downstream(facts, anchor).has(join));
    }),
  },
  {
    name: "truncated by the order bounds",
    citation: "the oracle's order bounds and deadline: orders past them are unseen, so finding no race is no evidence",
    matches: (_facts, verdict) => verdict.truncated,
  },
];

export type Classified = Readonly<{ action: Action; allowlisted: readonly string[] }>;

/** The lane's reading of one model: `code` is admission's refusal or `null`, `verdict` the oracle's. */
export function classify(json: Json, code: string | null, verdict: ModelVerdict): Classified {
  const action = policy[code === null ? "admitted" : "refused"][verdict.tier];
  if (action !== Action.Report) return { action, allowlisted: [] };
  const facts = factsOf(json);
  const matched = allowlist.filter((entry) => entry.matches(facts, verdict)).map((entry) => entry.name);
  return { action: matched.length > 0 ? Action.Allowlisted : Action.Report, allowlisted: matched };
}
