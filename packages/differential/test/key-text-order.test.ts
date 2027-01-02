/**
 * The built kernel's key comparisons read key texts in place (`packages/kernel/src/state/key.ts`); this test holds them to
 * the order they transcribe from `Kernel/State/Key.lean`. The oracle is the reading they replaced, kept here only:
 * parse each key into its segments, then compare those as Lean's orders do. Keys come from a seeded generator that
 * shares ancestors, mixes committed and fresh issues (whose issuers name every unit root kind, some through committed
 * keys) and uses elements written with the text's own delimiters, digits and surrogates. Every pair is compared, and
 * the same pairs again in the opposite-key-order build (`opposite-key-order.ts`), in a child process.
 */
import assert from "node:assert/strict";
import { test } from "node:test";
import { fileURLToPath } from "node:url";
import path from "node:path";

import { pipelineTestTimeoutMs } from "../../../scripts/pipeline-budget.ts";
import { runCommand } from "../../../scripts/run-command.ts";
import { projectRoot } from "./pipeline-target-support.ts";

type Module = Readonly<Record<string, any>>;

// guard-exception(16): lean-law Kernel.ScopeOccurrenceId.outerOrder: the key orders of Kernel/State/Key.lean, whose
// in-place text reading is TypeScript's own; multi-instance-sub-process/parallel-two-bodies-reversed orders such keys end to end.
const key = await import(path.join(projectRoot, "packages/kernel/dist/state/key.js")) as Module;
// guard-exception(16): lean-law Kernel.UnitRoot.rootRank: the rank of a unit root kind, which the oracle's unit order reads.
const { rootRank } = await import(path.join(projectRoot, "packages/kernel/dist/state/root.js")) as Module;
const { UnitRootTag } = key;
const reversed: boolean = key.orientKeyOrder(1) < 0;

type Issue = number | Readonly<{ issuer: string; index: number }>;
type Segment = Readonly<{ element: string; ordinal: Issue }>;
type Root = Readonly<{ tag: string; scope?: string; occurrence?: string; round?: number; element?: string; ordinal?: number; trigger?: string | null }>;

// The oracle: the replaced readers, as they stood at e78780156.

function oldCompareStrings(left: string, right: string): number {
  if (left === right) return 0;
  const width = (scalar: number): number => (scalar > 0xffff ? 2 : 1);
  const count = (text: string, from: number): number => {
    let n = 0;
    for (let at = from; at < text.length; at += width(text.codePointAt(at) ?? 0)) n += 1;
    return n;
  };
  let [at, rightAt] = [0, 0];
  while (at < left.length && rightAt < right.length) {
    const scalar = left.codePointAt(at) ?? 0;
    const rightScalar = right.codePointAt(rightAt) ?? 0;
    if (scalar !== rightScalar) return scalar - rightScalar;
    at += width(scalar);
    rightAt += width(rightScalar);
  }
  return count(left, at) - count(right, rightAt);
}

function readIssue(text: string, at: number): readonly [Issue, number] {
  if (text.charCodeAt(at) !== 0x7e) {
    let end = at;
    while (end < text.length && text.charCodeAt(end) >= 0x30 && text.charCodeAt(end) <= 0x39) end += 1;
    return [Number(text.slice(at, end)), end];
  }
  const dot = text.indexOf(".", at);
  const colon = text.indexOf(":", dot);
  const end = colon + 1 + Number(text.slice(dot + 1, colon));
  return [{ index: Number(text.slice(at + 1, dot)), issuer: text.slice(colon + 1, end) }, end];
}

function scopeHead(scope: string): readonly [Segment, string] | null {
  if (scope === "") return null;
  const colon = scope.indexOf(":");
  const start = colon + 1;
  const length = Number(scope.slice(0, colon));
  const [ordinal, end] = readIssue(scope, start + length + 1);
  return [{ element: scope.slice(start, start + length), ordinal }, scope.slice(end + 1)];
}

function scopeSegments(scope: string): Segment[] {
  const segments: Segment[] = [];
  for (let head = scopeHead(scope); head !== null; head = scopeHead(head[1])) segments.push(head[0]);
  return segments;
}

function occurrenceParts(id: string): Readonly<{ scope: string; element: string; ordinal: Issue }> {
  const colon = id.indexOf(":");
  const start = colon + 1;
  const length = Number(id.slice(0, colon));
  const [ordinal, end] = readIssue(id, start + length + 1);
  return { scope: id.slice(end + 1), element: id.slice(start, start + length), ordinal };
}

function oldCompareIssue(left: Issue, right: Issue): number {
  if (typeof left === "number" || typeof right === "number") {
    const number = (issue: Issue): number => (typeof issue === "number" ? issue : issue.index);
    return (typeof left === "number" ? 0 : 1) - (typeof right === "number" ? 0 : 1) || number(left) - number(right);
  }
  return left.index - right.index || oldCompareIssuer(left.issuer, right.issuer);
}

const oldCompareSegment = (left: Segment, right: Segment): number =>
  oldCompareStrings(left.element, right.element) || oldCompareIssue(left.ordinal, right.ordinal);

function oldCompareScope(left: string, right: string): number {
  if (left === right) return 0;
  const [a, b] = [scopeSegments(left), scopeSegments(right)];
  for (let index = 1; index <= Math.min(a.length, b.length); index += 1) {
    const order = oldCompareSegment(a[a.length - index] as Segment, b[b.length - index] as Segment);
    if (order !== 0) return key.orientKeyOrder(order);
  }
  return key.orientKeyOrder(a.length - b.length);
}

function oldCompareOccurrence(left: string, right: string): number {
  if (left === right) return 0;
  const [a, b] = [occurrenceParts(left), occurrenceParts(right)];
  return oldCompareScope(a.scope, b.scope) ||
    key.orientKeyOrder(oldCompareStrings(a.element, b.element) || oldCompareIssue(a.ordinal, b.ordinal));
}

function oldCompareCommittedPath(left: string, right: string): number {
  if (left === right) return 0;
  const [a, b] = [scopeSegments(left), scopeSegments(right)];
  for (let index = 0; index < Math.min(a.length, b.length); index += 1) {
    const order = oldCompareSegment(a[index] as Segment, b[index] as Segment);
    if (order !== 0) return order;
  }
  return a.length - b.length;
}

function oldCompareCommittedOccurrence(left: string, right: string): number {
  const [a, b] = [occurrenceParts(left), occurrenceParts(right)];
  return oldCompareCommittedPath(a.scope, b.scope) || oldCompareStrings(a.element, b.element) || oldCompareIssue(a.ordinal, b.ordinal);
}

function oldCompareRoot(left: Root, right: Root): number {
  if (left.tag !== right.tag) return rootRank(left) - rootRank(right);
  const trigger = (a: string | null | undefined, b: string | null | undefined): number =>
    a == null || b == null ? (a == null ? 0 : 1) - (b == null ? 0 : 1) : oldCompareCommittedOccurrence(a, b);
  switch (left.tag) {
    case UnitRootTag.Idle:
      return oldCompareCommittedPath(left.scope!, right.scope!);
    case UnitRootTag.Offer:
      return oldCompareCommittedOccurrence(left.occurrence!, right.occurrence!) || left.round! - right.round!;
    case UnitRootTag.Finish:
      return oldCompareCommittedPath(left.scope!, right.scope!) || oldCompareStrings(left.element!, right.element!) || left.ordinal! - right.ordinal!;
    case UnitRootTag.Ready:
      return oldCompareCommittedPath(left.scope!, right.scope!) || trigger(left.trigger, right.trigger) || left.ordinal! - right.ordinal!;
    default:
      return 0;
  }
}

function oldRootOfText(text: string): Root {
  const kind = text.charAt(0);
  if (kind === "S") return { tag: UnitRootTag.Seed };
  if (kind === "I") return { tag: UnitRootTag.Input };
  if (kind === "D") return { tag: UnitRootTag.Idle, scope: text.slice(text.indexOf(":") + 1) };
  const comma = text.indexOf(",");
  if (kind === "F") {
    const colon = text.indexOf(":", comma);
    const end = colon + 1 + Number(text.slice(comma + 1, colon));
    return { tag: UnitRootTag.Finish, ordinal: Number(text.slice(1, comma)), element: text.slice(colon + 1, end), scope: text.slice(end) };
  }
  if (kind === "R") {
    const colon = text.indexOf(":", comma);
    const length = text.slice(comma + 1, colon);
    const end = colon + 1 + (length === "" ? 0 : Number(length));
    return { tag: UnitRootTag.Ready, ordinal: Number(text.slice(1, comma)), scope: text.slice(end), trigger: length === "" ? null : text.slice(colon + 1, end) };
  }
  return { tag: UnitRootTag.Offer, round: Number(text.slice(1, comma)), occurrence: text.slice(text.indexOf(":", comma) + 1) };
}

function oldCompareIssuer(left: string, right: string): number {
  if (left === right) return 0;
  const fields = (text: string): readonly [number, string, number, string] => {
    const depthEnd = text.indexOf(".");
    const runEnd = text.indexOf(".", depthEnd + 18);
    return [Number(text.slice(0, depthEnd)), text.slice(depthEnd + 1, depthEnd + 17), Number(text.slice(depthEnd + 18, runEnd)), text.slice(runEnd + 1)];
  };
  const [a, b] = [fields(left), fields(right)];
  if (a[0] !== b[0]) return a[0] - b[0];
  if (a[1] !== b[1]) return a[1] < b[1] ? -1 : 1;
  return oldCompareRoot(oldRootOfText(a[3]), oldRootOfText(b[3])) || a[2] - b[2];
}

function oldEncloses(outer: string, inner: string): boolean {
  for (let current: string | null = inner; current !== null && current.length >= outer.length; current = scopeHead(current)?.[1] ?? null) {
    if (current === outer) return true;
  }
  return false;
}

// The generator.

/** Mulberry32: a fixed seed gives every run the same keys. */
function random(seed: number): (bound: number) => number {
  let state = seed >>> 0;
  return (bound) => {
    state = (state + 0x6d2b79f5) >>> 0;
    let t = state;
    t = Math.imul(t ^ (t >>> 15), t | 1);
    t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
    return Math.floor((((t ^ (t >>> 14)) >>> 0) / 4294967296) * bound);
  };
}

/** Elements that share prefixes, sort apart only beyond the BMP, or are written with the key text's delimiters and digits. */
const elements = ["a", "b", "ab", "A", "Sub", "Task", "1", "10", "x#0/1:y", "z#0/1:a", "~0.1:", ":", "/", "@", "é", "\u{1F600}", "\u{1F600}a", "￿", "\ud83d", "\ude00x"];

type Keys = Readonly<{ scopes: string[]; committedScopes: string[]; occurrences: string[]; committedOccurrences: string[]; roots: Root[] }>;

function generate(seed: number): Keys {
  const pick = random(seed);
  const choose = <T>(items: readonly T[]): T => items[pick(items.length)] as T;
  // A key whose text ends with another key's text at no segment boundary: `7:z#0/1:a#0/` against `1:a#0/`.
  const committedScopes = [key.rootScope as string, key.childScope(key.rootScope, "a", 0), key.childScope(key.rootScope, "z#0/1:a", 0)];
  for (let n = 0; n < 60; n += 1) committedScopes.push(key.childScope(choose(committedScopes), choose(elements), choose([0, 1, 2, 9, 10, 11, 100])));
  const committedOccurrences = Array.from({ length: 30 }, () => key.occurrenceId(choose(committedScopes), choose(elements), choose([0, 1, 10])) as string);
  const roots: Root[] = [
    { tag: UnitRootTag.Seed }, { tag: UnitRootTag.Input },
    ...Array.from({ length: 8 }, () => ({ tag: UnitRootTag.Idle, scope: choose(committedScopes) })),
    ...Array.from({ length: 8 }, () => ({ tag: UnitRootTag.Offer, occurrence: choose(committedOccurrences), round: pick(3) })),
    ...Array.from({ length: 8 }, () => ({ tag: UnitRootTag.Finish, scope: choose(committedScopes), element: choose(elements), ordinal: pick(3) })),
    ...Array.from({ length: 8 }, () => ({
      tag: UnitRootTag.Ready, scope: choose(committedScopes), trigger: pick(3) === 0 ? null : choose(committedOccurrences), ordinal: pick(3),
    })),
  ];
  const unit = (): unknown => {
    let current = key.unitRoot(choose(roots));
    for (let depth = pick(3); depth > 0; depth -= 1) current = (pick(2) === 0 ? key.tokenUnit : key.signalUnit)(current, pick(2));
    return current;
  };
  const issuers = Array.from({ length: 24 }, () => key.issuerText(unit(), pick(3)) as string);
  const issue = (): Issue => pick(3) === 0 ? { index: choose([0, 1, 10]), issuer: choose(issuers) } : choose([0, 1, 2, 10, 11]);
  const scopes = [...committedScopes];
  for (let n = 0; n < 200; n += 1) scopes.push(key.childScope(choose(scopes), choose(elements), issue()));
  const occurrences = [...committedOccurrences];
  for (let n = 0; n < 200; n += 1) occurrences.push(key.occurrenceId(choose(scopes), choose(elements), issue()));
  // Equal texts held as distinct strings, so no comparison is decided by identity alone.
  const copy = (text: string): string => text.split("").join("");
  return { scopes: [...scopes, ...scopes.slice(0, 20).map(copy)], committedScopes, occurrences: [...occurrences, ...occurrences.slice(0, 20).map(copy)], committedOccurrences, roots };
}

const keys = generate(0x13f);
const sign = (order: number): number => Math.sign(order);

/** The first pair of `items` on which `actual` and `expected` disagree in sign, `null` when none does. */
function firstDisagreement<T>(items: readonly T[], actual: (a: T, b: T) => unknown, expected: (a: T, b: T) => unknown): string | null {
  for (const left of items) {
    for (const right of items) {
      const [got, want] = [actual(left, right), expected(left, right)];
      if ((typeof want === "number" ? sign(want) : want) !== (typeof got === "number" ? sign(got as number) : got)) {
        return JSON.stringify({ left, right, got, want });
      }
    }
  }
  return null;
}

test(`scope keys compare as their parsed segments do (${reversed ? "opposite" : "normal"} key order)`, () => {
  assert.equal(firstDisagreement(keys.scopes, key.compareScopeOccurrenceId, oldCompareScope), null);
  assert.ok(keys.scopes.some((scope) => scope.includes("~")), "the generator issued fresh keys");
});

test(`occurrence keys compare as their parsed parts do (${reversed ? "opposite" : "normal"} key order)`, () => {
  assert.equal(firstDisagreement(keys.occurrences, key.compareOccurrenceId, oldCompareOccurrence), null);
});

test(`scope slots compare by parent, then element (${reversed ? "opposite" : "normal"} key order)`, () => {
  const pick = random(7);
  const slots = Array.from({ length: 200 }, () => ({ parent: keys.scopes[pick(keys.scopes.length)], element: elements[pick(elements.length)] }));
  assert.equal(firstDisagreement(slots, key.compareScopeSlot, (a, b) =>
    oldCompareScope(a.parent!, b.parent!) || key.orientKeyOrder(oldCompareStrings(a.element!, b.element!))), null);
});

test("unit roots compare their committed keys innermost first, and fresh issues their issuers", () => {
  assert.equal(firstDisagreement(keys.roots, (a, b) => key.compareUnitKey(key.unitRoot(a), key.unitRoot(b)), oldCompareRoot), null);
  // The kernel's own reader builds the fresh issues, with the leading fields it compares them by.
  const fresh = keys.scopes.map((scope) => key.scopeHead(scope) as readonly [Segment, string] | null)
    .flatMap((head) => (head === null || typeof head[0].ordinal === "number" ? [] : [head[0].ordinal]));
  assert.ok(fresh.length > 20, "the generator issued fresh issues");
  assert.equal(firstDisagreement(fresh, key.compareIssue, oldCompareIssue), null);
});

test("a scope key's parent and enclosing keys are those its segments give", () => {
  for (const scope of keys.scopes) assert.equal(key.scopeParent(scope), scopeHead(scope)?.[1] ?? null);
  assert.equal(firstDisagreement(keys.scopes, key.scopeEncloses, oldEncloses), null);
});

test("the key comparisons agree with the oracle in the opposite-key-order build too", { skip: reversed, timeout: pipelineTestTimeoutMs() }, async () => {
  const here = fileURLToPath(import.meta.url);
  const opposite = fileURLToPath(new URL("./opposite-key-order.ts", import.meta.url));
  // Without the runner's context variable the child reports as a test file run alone, not to this runner.
  const { NODE_TEST_CONTEXT: _context, ...env } = process.env;
  const { stdout } = await runCommand(process.execPath, ["--import", opposite, "--test-reporter=tap", here], {
    cwd: projectRoot, env, timeoutMs: pipelineTestTimeoutMs(),
  });
  assert.match(stdout, /opposite key order/u, "the opposite-key-order build did not take");
  assert.match(stdout, /^# fail 0$/mu);
});
