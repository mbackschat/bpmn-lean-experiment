/**
 * The schedule oracle's gate policy, as data: what an admission verdict and an oracle verdict together mean for the
 * lane. An admitted model whose orders differ in data or in the journal multiset fails the lane: admission claims the
 * order is immaterial. A refused model whose orders never differ is reported, unless allowlist entries explain each of
 * its located refusals: an entry is a named over-refusal class with its citation, stated as a structural predicate over
 * the model and the refusal's site (or, for the order bounds, over the verdict), never as a list of seeds. A race only in
 * list order is the disclosed hazard of issue #216 and fails nothing. A model of either kind for which the kernel's own
 * order commits what no order of the relation does fails the lane: the orders it was judged by leave out the one a host runs. So does
 * one of either kind a state of which breaks the rule every excuse of the check rests on (`schedule-oracle-places.ts`).
 */
import type { Program } from "@bpmn-lean/kernel";
import type { AdmissionRefusal } from "@bpmn-lean/kernel/admission";

import { admitAll } from "../../kernel/test/lean-paired.ts";
import { namesRead, RaceTier, type ModelVerdict } from "./schedule-oracle.ts";

type Json = Record<string, unknown>;

/** What the lane does with one model. */
export const Action = Object.freeze({
  /** Admission and the oracle agree. */
  Agree: "agree",
  /** An admitted model whose orders commit different results, or any whose own order commits what no order does or in which something stands where the rule does not put it: the lane fails. */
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

/**
 * Admission's verdict as the lane reads it: `code`, the first refusal's, which decides whether the oracle checks the
 * model, and `refusals`, every refusal with a checked code, each located at the element or flow whose check refused
 * (`admitAll`), which the allowlist explains one by one.
 */
export type Admission = Readonly<{ code: string | null; refusals: readonly AdmissionRefusal[] }>;

export function admissionOf(program: Program): Admission {
  const { refusals } = admitAll(program);
  return { code: refusals[0]?.code ?? null, refusals: refusals.filter((refusal) => checkedCodes.includes(refusal.code)) };
}

// Structural facts of a model's wire form.

type Element = Readonly<{ tag: string; id: string; payload: Json }>;

/**
 * A Conditional subscription: a catch Event's (`at` is the catch), an Event Sub-Process start's (`at` is the start,
 * `anchor` its Event Sub-Process), or a boundary's (`at` is the boundary, `anchor` its host).
 */
type Conditional = Readonly<{
  at: string; anchor: string; boundary: boolean; interrupting: boolean; names: readonly string[]; presenceOnly: boolean;
  /** Each name an equality of the condition compares, with the literal it compares it with. */
  compared: ReadonlyArray<readonly [string, string]>;
}>;

/** The facts the allowlist predicates read. */
export type Facts = Readonly<{
  elements: readonly Element[];
  /** Sequence Flows as source and target, a boundary's flows from the boundary's id. */
  flows: ReadonlyArray<readonly [string, string]>;
  /** Each Sequence Flow's source and target by its id. */
  flowsById: ReadonlyMap<string, readonly [string, string]>;
  /** The elements with an outgoing Sequence Flow that carries a condition. */
  conditionedFlowSources: ReadonlySet<string>;
  /** Each boundary's id and its host's id. */
  hosts: ReadonlyMap<string, string>;
  conditionals: readonly Conditional[];
  /** Each element with output mappings, its envelope's or a Call's, and the names they write. */
  writers: ReadonlyMap<string, readonly string[]>;
  /** The Activities with a Data Input Association, which hold while a source is unset. */
  heldReaders: ReadonlySet<string>;
  /** The Multi-Instance elements whose body holds while a variable their count or collection reads is unset, with those names. */
  heldBodies: ReadonlyArray<Readonly<{ id: string; names: readonly string[] }>>;
  /** The converging Parallel Gateways: two or more incoming flows. */
  joins: readonly string[];
  /** The converging Inclusive Gateways. */
  inclusiveJoins: readonly string[];
  /** Each name a writer writes, with the literals written into it, `null` for a value no literal states. */
  writtenValues: ReadonlyMap<string, ReadonlySet<string | null>>;
  /** The Call Activities whose called process waits: it holds a User Task or a catch Event. */
  waitingCalls: ReadonlySet<string>;
  /** Each element's enclosing Scope, `null` at a process level. */
  parents: ReadonlyMap<string, string | null>;
  /** The Signal catch Events, Event Sub-Process starts and boundaries: a catch's or a start's own id, a boundary's id. */
  signalCatches: readonly string[];
}>;

/** The equalities of a condition: each name it compares and the literal it compares it with. */
function comparedIn(condition: Json): Array<readonly [string, string]> {
  const found: Array<readonly [string, string]> = [];
  const walk = (value: unknown): void => {
    if (Array.isArray(value)) { for (const item of value) walk(item); return; }
    if (value === null || typeof value !== "object") return;
    for (const [field, inner] of Object.entries(value as Json)) {
      const object = inner !== null && typeof inner === "object" ? inner as Json : null;
      if (field === "stringEquals" && typeof object?.name === "string" && typeof object.value === "string") found.push([object.name, object.value]);
      walk(inner);
    }
  };
  walk(condition);
  return found;
}

/** The string literal an output mapping writes, or `null` for any other source. */
const literalOf = (mapping: Json): string | null => {
  const literal = ((((mapping.source as Json | undefined)?.expression as Json | undefined)?.body as Json | undefined)?.literal as Json | undefined)?.value as Json | undefined;
  return literal?.kind === "string" && typeof literal.value === "string" ? literal.value : null;
};

/** Whether a Call's `work` calls a process of `json` that holds a User Task or a catch Event. */
function calledWaits(json: Json, work: Json): boolean {
  const called = (((work.call as Json).payload as Json).calledElement as Json | undefined)?.literal as Json | undefined;
  const process = ((json.processes as Json[] | undefined) ?? []).find((entry) => (entry.definition as Json).key === called?.value);
  const children = new Set((process?.children as string[] | undefined) ?? []);
  return (json.elements as Json[]).map(elementOf).some((element) => children.has(element.id)
    && ((element.payload.work as Json | undefined)?.user !== undefined || (element.payload.role as Json | undefined)?.catch !== undefined));
}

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
  const flowsById = new Map((json.flows as Json[]).map((entry) => [entry.id as string, [entry.source as string, entry.target as string] as const]));
  const conditionedFlowSources = new Set((json.flows as Json[]).filter((entry) => entry.condition != null).map((entry) => entry.source as string));
  const holds = ((json.options as Json | undefined)?.multiInstanceInputFailure) === "hold";
  const hosts = new Map<string, string>();
  const conditionals: Conditional[] = [];
  const writers = new Map<string, readonly string[]>();
  const heldReaders = new Set<string>();
  const heldBodies: Array<Readonly<{ id: string; names: readonly string[] }>> = [];
  const signalCatches: string[] = [];
  const writtenValues = new Map<string, Set<string | null>>();
  const waitingCalls = new Set<string>();
  const wrote = (mapping: Json): void => {
    const name = mapping.target as string;
    const values = writtenValues.get(name) ?? new Set<string | null>();
    values.add(literalOf(mapping));
    writtenValues.set(name, values);
  };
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
        names: namesRead(caught), presenceOnly: presenceOnly(caught), compared: comparedIn(caught),
      });
    }
    // A Call's outputs are copies, each wrapping its mapping.
    const called = (((element.payload.work as Json | undefined)?.call as Json | undefined)?.payload as Json | undefined)?.outputs as Json[] | undefined;
    const copiedMappings = (called ?? []).flatMap((entry) => {
      const mapping = (entry.copy as Json | undefined)?.mapping as Json | undefined;
      return typeof mapping?.target === "string" ? [mapping] : [];
    });
    if (copiedMappings.length > 0) writers.set(element.id, copiedMappings.map((mapping) => mapping.target as string));
    for (const mapping of copiedMappings) wrote(mapping);
    if (called !== undefined && calledWaits(json, element.payload.work as Json)) waitingCalls.add(element.id);
    if (envelope === undefined) continue;
    for (const attached of (envelope.boundaries as Json[] | undefined) ?? []) {
      hosts.set(attached.id as string, element.id);
      if (catchesSignal(attached.subscription as Json)) signalCatches.push(attached.id as string);
      const condition = conditionOf(attached.subscription as Json);
      if (condition === undefined) continue;
      conditionals.push({
        at: attached.id as string, anchor: element.id, boundary: true, interrupting: attached.interrupting as boolean,
        names: namesRead(condition), presenceOnly: presenceOnly(condition), compared: comparedIn(condition),
      });
    }
    const outputs = ((envelope.outputs as Json[] | undefined) ?? []).map((entry) => entry.target as string);
    if (outputs.length > 0) writers.set(element.id, [...(writers.get(element.id) ?? []), ...outputs]);
    for (const mapping of (envelope.outputs as Json[] | undefined) ?? []) wrote(mapping);
    if (JSON.stringify(envelope.inputs ?? []).includes("\"dataAssociation\"")) heldReaders.add(element.id);
    const loop = envelope.multiInstance as Json | null | undefined;
    if (holds && loop != null && namesRead(loop.count).length > 0) heldBodies.push({ id: element.id, names: namesRead(loop.count) });
  }
  const converging = (kind: (payload: Json) => boolean): string[] => elements.filter((element) => element.tag === "gateway" && kind(element.payload)
    && flows.filter(([, target]) => target === element.id).length > 1).map((element) => element.id);
  const joins = converging((payload) => payload.kind === "parallel");
  const inclusiveJoins = converging((payload) => (payload.kind as Json | undefined)?.inclusive !== undefined);
  return {
    elements, flows, flowsById, conditionedFlowSources, hosts, conditionals, writers, heldReaders, heldBodies, joins, inclusiveJoins, writtenValues,
    waitingCalls, signalCatches, parents: new Map(elements.map((element) => [element.id, parentOf(json, element.id)])),
  };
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

/**
 * Whether the element `id` does nothing a unit's footprint counts: an End throwing nothing, a User Task with no
 * boundary, mapping or loop, or a gateway whose outgoing flows carry no condition.
 */
const inert = (facts: Facts, id: string): boolean => {
  const element = facts.elements.find((entry) => entry.id === id);
  if (element === undefined) return false;
  if (element.tag === "event") return element.payload.placement === "finish" && ((element.payload.role as Json).throw as Json | undefined)?.record === "none";
  if (element.tag === "gateway") return !facts.conditionedFlowSources.has(id);
  const envelope = element.payload.envelope as Json | undefined;
  return element.tag === "activity" && ((element.payload.work as Json | undefined)?.user !== undefined) && envelope !== undefined
    && ((envelope.boundaries as Json[] | undefined) ?? []).length === 0 && ((envelope.inputs as Json[] | undefined) ?? []).length === 0
    && ((envelope.outputs as Json[] | undefined) ?? []).length === 0 && envelope.multiInstance == null;
};

/** The element a refusal's units start from: a refused flow's source, the split; else the refused element. */
const locusOf = (facts: Facts, refusal: AdmissionRefusal): string | null =>
  refusal.element === null ? null : facts.flowsById.get(refusal.element)?.[0] ?? refusal.element;

/** Whether `id` lies on the branch the flow `flowId` begins: its target or downstream of it. */
const onBranch = (facts: Facts, flowId: string, id: string): boolean => {
  const target = facts.flowsById.get(flowId)?.[1];
  return target !== undefined && (target === id || downstream(facts, target).has(id));
};

/**
 * Whether `refusal` is located at a site of the held body `body`: the body itself; a writer of a name its count reads,
 * whose write would release it beside the writer's continuation; a flow of a split whose flow into the body's branch is
 * refused too, since a split's refusal names only one branch of a conflicting pair; or a join the body reaches.
 */
function heldBodySite(facts: Facts, body: Facts["heldBodies"][number], refusal: AdmissionRefusal, refusals: readonly AdmissionRefusal[]): boolean {
  const at = refusal.element;
  if (at === null) return false;
  if (at === body.id || facts.joins.includes(at) && downstream(facts, body.id).has(at)) return true;
  if ((facts.writers.get(at) ?? []).some((name) => body.names.includes(name))) return true;
  const split = facts.flowsById.get(at)?.[0];
  return split !== undefined && refusals.some((other) =>
    other.element !== null && facts.flowsById.get(other.element)?.[0] === split && onBranch(facts, other.element, body.id));
}

// The allowlist.

export type AllowlistEntry = Readonly<{
  name: string;
  citation: string;
  /** Whether the class explains `refusal`, one of the model's located refusals `refusals`. */
  matches: (facts: Facts, verdict: ModelVerdict, refusal: AdmissionRefusal, refusals: readonly AdmissionRefusal[]) => boolean;
}>;

/**
 * The named over-refusal classes. A refused model no order races is allowlisted only when every one of its located
 * refusals matches an entry, so a refusal no entry explains is reported even beside one an entry does. "work after a
 * join", "Call output while the called instance waits" and "held body release" match only a refusal located at their
 * construct's site; the other predicates are
 * structural over the whole model and err broad: each names the shape a documented conservative reading of admission
 * refuses, never the refused models one seed happened to draw, so a model one matches may also be refused for a reason
 * no entry names. A split's refusal names one branch of its conflicting pair, so a site there is the split and cannot
 * tell two pairs of one split apart. The fixed rows of `schedule-oracle.test.ts` pin the classes' witnesses.
 */
export const allowlist: readonly AllowlistEntry[] = [
  {
    name: "work after a join",
    citation: "#162 (admitting it is #163): every unit runs to its next wait through every Parallel and Inclusive join, so the work after a join two units reach races itself, after the join of an Inclusive split's branches too (FLOW-SEMANTICS-SPEC `orderInvariant` restriction)",
    // The refusal's units start where the join lies ahead of them, or the join itself refused.
    matches: (facts, _verdict, refusal) => {
      const locus = locusOf(facts, refusal);
      return locus !== null && [...facts.joins, ...facts.inclusiveJoins].some((join) => (locus === join || downstream(facts, locus).has(join))
        && [...downstream(facts, join)].some((id) => !inert(facts, id)));
    },
  },
  {
    name: "value-blind Conditional",
    citation: "FLOW-SEMANTICS-SPEC `flow.concurrentWrite` row and restriction: a Conditional counts as made true by any write of a name it reads, whatever the values, though a presence condition whose firings begin no element twice fires alike in every order and an equality no modeled writer's literal meets fires on no modeled write",
    // A modeled writer of a name the condition reads, which fires one presence condition alike in every order, or writes
    // only literals other than every one the condition compares that name with.
    matches: (facts) => facts.conditionals.some((entry) => entry.names.some((name) => {
      const written = facts.writtenValues.get(name);
      return written !== undefined && (entry.presenceOnly || [...written].every((value) => value !== null
        && entry.compared.every(([compared, literal]) => compared !== name || literal !== value)));
    })),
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
    name: "Call output while the called instance waits",
    citation: "FLOW-SEMANTICS-SPEC `orderInvariant` restriction: admission counts a Call's output mappings as written in the closure that begins the Call even when the called instance waits",
    // A unit's token that ends its Scope goes on through the Scope's completion, so it reaches what follows the Scope.
    matches: (facts, _verdict, refusal) => {
      const locus = locusOf(facts, refusal);
      const starts: string[] = [];
      for (let at = locus; at !== null; at = facts.parents.get(at) ?? null) starts.push(at);
      return [...facts.waitingCalls].some((call) => starts.some((from) => from === call || downstream(facts, from).has(call)));
    },
  },
  {
    name: "held body release",
    citation: "PLAN:A5b: admission pairs a held Multi-Instance body's release, which A5 defers, so the body stays held and no order releases it",
    matches: (facts, _verdict, refusal, refusals) => facts.heldBodies.some((body) => heldBodySite(facts, body, refusal, refusals)),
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

/** What a verdict the lane fails on shows, the breach of a rule of where work stands (`firstMisplaced`) beside the race or the own order's result. */
export function failureOf({ apart, misplaced, racing, tier }: ModelVerdict): string {
  const differs = apart !== null ? `the own order commits what no other does on ${apart}` : tier === RaceTier.None ? null : `${tier} race on ${racing ?? ""}`;
  return [misplaced === null ? null : `misplaced on ${misplaced}`, differs].filter((told) => told !== null).join("; ");
}

/** The lane's reading of one model: `admission` is admission's verdict (`admissionOf`), `verdict` the oracle's. */
export function classify(json: Json, admission: Admission, verdict: ModelVerdict): Classified {
  const action = verdict.apart === null && verdict.misplaced === null ? policy[admission.code === null ? "admitted" : "refused"][verdict.tier] : Action.Fail;
  if (action !== Action.Report) return { action, allowlisted: [] };
  const facts = factsOf(json);
  const explaining = admission.refusals.map((refusal) =>
    allowlist.filter((entry) => entry.matches(facts, verdict, refusal, admission.refusals)).map((entry) => entry.name));
  const matched = allowlist.map((entry) => entry.name).filter((name) => explaining.some((names) => names.includes(name)));
  const explained = admission.refusals.length > 0 && explaining.every((names) => names.length > 0);
  return { action: explained ? Action.Allowlisted : Action.Report, allowlisted: explained ? matched : [] };
}
