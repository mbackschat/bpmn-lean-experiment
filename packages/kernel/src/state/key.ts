/**
 * Scope occurrence keys, transcribed from `Kernel/State/Key.lean`: a scope occurrence's structural identity (KD1), the
 * key of the scope occurrence it was entered in, the element it was entered for and its issue (`Issue`), once committed
 * an ordinal counted per (parent, element) by `State.scopeOrdinals`. Inside a closure every identity is issued as the
 * running unit's key and its index among the unit's issues, and the commit renames it to its committed ordinal (DC12,
 * `step/commit.ts#compact`; the committed forms and the issue slots are `state/issue.ts`'s). A key is held as its
 * canonical text, so keys compare by value, never by object reference, and serve as set members and map keys as they
 * are. Modules that read keys import it; `state.ts` re-exports only the key type.
 */
import { assertNever, compareStrings, type ElementId, utf8ByteSize } from "../il/types.js";
import { keyOrderOpposite } from "./key-order.js";
import { UnitRootTag, UnitStepTag, compareUnitStep, rootRank, unitStepCode, type UnitStep } from "./root.js";

export { UnitRootTag, UnitStepTag, type UnitStep };

declare const issuerBrand: unique symbol;

/**
 * The text a fresh issue names its unit by (`issuerText`): the unit key's depth, its fingerprint as 16 hexadecimal digits,
 * the unit's run ordinal in its closure and its root's text, `<depth>.<fingerprint>.<run>.<root>`. Lean's fresh issue
 * holds the unit key itself, whose full path a text would repeat at every issue: as a key's text it made a deep closure's
 * keys quadratic in its depth (the differential suite ran out of its 4 GiB heap, 2026-11-20). A closure runs a unit once
 * (`microStep`), so the run ordinal tells its units apart exactly; the depth, fingerprint and root are Lean's order's
 * leading fields, and the ordinal decides only between two distinct units of one closure that agree on all three.
 */
export type IssuerText = string & { readonly [issuerBrand]: true };

/**
 * An issuer's text with its fields as small integers, which every fresh issue it names carries (`FreshIssue`): the depth,
 * the fingerprint's 16 hexadecimal digits as three integers of 6, 5 and 5 digits, below 2^24, which order as the digits
 * do, and the run ordinal, which tells the closure's units apart.
 */
export type IssuerLead = Readonly<{ issuer: IssuerText; depth: number; high: number; middle: number; low: number; run: number }>;

/**
 * A fresh issue (Lean's `Issue.fresh`): the `index`th issue of the unit `issuer` names, in the closure in progress, beside
 * its issuer's leading fields (`IssuerLead`), so issues compare without reading the issuers' texts: every insert into the
 * issue table compares issues, and comparing the texts there took a fifth of a long closure's micro-steps
 * (`automatic-loop-tail-at-closure-bound`, 2026-11-30). Built only by `freshIssueOf`.
 */
export type FreshIssue = Readonly<{
  issuer: IssuerText; index: number; depth: number; high: number; middle: number; low: number; run: number;
}>;

/** The fresh issue `index` of the issuer `lead` names. */
export function freshIssueOf(lead: IssuerLead, index: number): FreshIssue {
  return { issuer: lead.issuer, index, depth: lead.depth, high: lead.high, middle: lead.middle, low: lead.low, run: lead.run };
}

/** The value of the `count` hexadecimal digits that start at `at` in `text`. */
function hexAt(text: string, at: number, count: number): number {
  let value = 0;
  for (let end = at + count; at < end; at += 1) {
    const code = text.charCodeAt(at);
    value = value * 16 + (code <= 0x39 ? code - 0x30 : code - 0x57);
  }
  return value;
}

/** The leading fields of the issuer's text `issuer`, read from the text (`issueText`'s reader). */
function leadOfText(issuer: IssuerText): IssuerLead {
  const dot = issuer.indexOf(".");
  return {
    issuer, depth: decimalAt(issuer, 0), high: hexAt(issuer, dot + 1, 6), middle: hexAt(issuer, dot + 7, 5), low: hexAt(issuer, dot + 12, 5),
    run: decimalAt(issuer, dot + 18),
  };
}

/**
 * Lean's `Issue` (DC12): committed, its slot's ordinal itself, as Lean reads a numeral as a committed issue, so a
 * committed state holds every key part as it did before DC12; or fresh. As key text a committed issue is its ordinal's
 * digits and a fresh one `~<index>.<length>:<issuer>`, self-delimiting wherever it stands.
 */
export type Issue = number | FreshIssue;

/** The fresh issue `issue` is, `null` for a committed one: with `committedOrdinal`, the one reading of an issue's form. */
export function freshIssue(issue: Issue): FreshIssue | null {
  return typeof issue === "number" ? null : issue;
}

/** The ordinal of the committed issue `issue` is, `null` for a fresh one. */
export function committedOrdinal(issue: Issue): number | null {
  return typeof issue === "number" ? issue : null;
}

/** An issue's key text. */
export function issueText(issue: Issue): string {
  const fresh = freshIssue(issue);
  return fresh === null ? String(issue) : `~${fresh.index}.${fresh.issuer.length}:${fresh.issuer}`;
}

/** The issue whose text starts at `at` in `text`, and where its text ends. */
function readIssue(text: string, at: number): readonly [Issue, number] {
  if (text.charCodeAt(at) !== 0x7e) {
    let end = at;
    while (end < text.length && text.charCodeAt(end) >= 0x30 && text.charCodeAt(end) <= 0x39) end += 1;
    return [Number(text.slice(at, end)), end];
  }
  const dot = text.indexOf(".", at);
  const colon = text.indexOf(":", dot);
  const end = colon + 1 + Number(text.slice(dot + 1, colon));
  return [freshIssueOf(leadOfText(text.slice(colon + 1, end) as IssuerText), Number(text.slice(at + 1, dot))), end];
}

/*
 * The readers below compare key texts in place, without parsing them into segment objects, and compare equal stretches
 * natively: parsing both keys at every comparison was most of a long closure's time, since every scope-keyed map
 * operation compares keys (`pmi-call` at N=800: 56% of the TypeScript kernel's self time, 2026-11-29). Each reads a
 * segment, an occurrence key's head or an issue whose text starts at `at`, and leans on the text's form: every length
 * is the decimal digits before a colon.
 */

/** The number whose decimal digits start at `at` in `text`, read up to the first other character. */
function decimalAt(text: string, at: number): number {
  let value = 0;
  for (let code = text.charCodeAt(at); code >= 0x30 && code <= 0x39; code = text.charCodeAt(at)) {
    value = value * 10 + code - 0x30;
    at += 1;
  }
  return value;
}

/** Where the issue whose text starts at `at` ends (`issueText`). */
function issueEnd(text: string, at: number): number {
  if (text.charCodeAt(at) !== 0x7e) {
    for (let code = text.charCodeAt(at); code >= 0x30 && code <= 0x39; code = text.charCodeAt(at)) at += 1;
    return at;
  }
  return text.indexOf(":", at) + 1 + decimalAt(text, text.indexOf(".", at) + 1);
}

/** Where the element of the head `<length>:<element>#<issue>` whose text starts at `at` ends. */
const elementEnd = (text: string, at: number): number => text.indexOf(":", at) + 1 + decimalAt(text, at);

/** Where the head `<length>:<element>#<issue>` (a scope segment or an occurrence key's head) whose text starts at `at` ends. */
const headEnd = (text: string, at: number): number => issueEnd(text, elementEnd(text, at) + 1);

/** `compareIssue` over the issues whose texts start at `leftAt` in `left` and at `rightAt` in `right`. */
function compareIssueAt(left: string, leftAt: number, right: string, rightAt: number): number {
  const fresh = left.charCodeAt(leftAt) === 0x7e;
  const rightFresh = right.charCodeAt(rightAt) === 0x7e;
  if (!fresh || !rightFresh) return (fresh ? 1 : 0) - (rightFresh ? 1 : 0) || decimalAt(left, leftAt) - decimalAt(right, rightAt);
  // Two fresh issues of one index are rare outside a unit's own keys, so only they slice their issuers out.
  return decimalAt(left, leftAt + 1) - decimalAt(right, rightAt + 1) ||
    compareIssuer(issuerAt(left, leftAt), issuerAt(right, rightAt));
}

/** The issuer of the fresh issue whose text starts at `at`. */
function issuerAt(text: string, at: number): IssuerText {
  const start = text.indexOf(":", at) + 1;
  return text.slice(start, start + decimalAt(text, text.indexOf(".", at) + 1)) as IssuerText;
}

/** Lean's `Ord ScopeSegment` over the heads whose texts start at `leftAt` and `rightAt`: the element, then the issue. */
function compareHeadAt(left: string, leftAt: number, right: string, rightAt: number): number {
  const start = left.indexOf(":", leftAt) + 1;
  const end = start + decimalAt(left, leftAt);
  const rightStart = right.indexOf(":", rightAt) + 1;
  const rightEnd = rightStart + decimalAt(right, rightAt);
  // Keys that part in their innermost segment mostly share its element, which `compareStrings` then finds equal natively
  // (`sameRest`).
  return compareStrings(left.slice(start, end), right.slice(rightStart, rightEnd)) || compareIssueAt(left, end + 1, right, rightEnd + 1);
}

/**
 * The unoriented order of Lean's `Ord ScopeOccurrenceId` over the scope keys whose texts are `left` from `leftAt` and
 * `right` from `rightAt` on: the segments outermost first, lexicographically. A key's text ends with its ancestors'
 * texts, so two keys' deepest common ancestor is the longest suffix both texts share that starts a segment in each.
 * Most comparisons are of keys that part in their innermost segments, so the walk steps, segment by segment from the
 * front, whichever key has the longer rest, and at the first two points where both rests are one length asks whether
 * the rests are one text, natively; past those it reads the shared suffix instead (`compareScopeTextByScan`), so a
 * comparison stays linear in the keys' length. A caller passes whole texts (both at 0) only once it knows them to differ.
 */
function compareScopeText(left: string, leftAt: number, right: string, rightAt: number): number {
  let at = leftAt;
  let otherAt = rightAt;
  let segment = -1;
  let rightSegment = -1;
  let checks = 0;
  for (let differ = at === 0 && otherAt === 0; ; differ = false) {
    const rest = left.length - at;
    const rightRest = right.length - otherAt;
    if (rest === rightRest && !differ) {
      if (rest === 0) break;
      if (checks === 2) return compareScopeTextByScan(left, leftAt, right, rightAt);
      checks += 1;
      if (sameRest(left, at, right, otherAt)) break;
    }
    if (rest >= rightRest) {
      segment = at;
      at = headEnd(left, at) + 1;
    } else {
      rightSegment = otherAt;
      otherAt = headEnd(right, otherAt) + 1;
    }
  }
  if (segment < 0 || rightSegment < 0) return (segment < 0 ? 0 : 1) - (rightSegment < 0 ? 0 : 1);
  return compareHeadAt(left, segment, right, rightSegment);
}

/**
 * Whether `left` from `at` on and `right` from `otherAt` on, of one length, are one text, compared natively: two slices
 * and `===` took a quarter of `endsWith`'s time and a seventh of a scan from the end on `pmi-call`-shaped keys (K13f
 * microbenchmark, Node 26.10.0, 2026-11-29).
 */
const sameRest = (left: string, at: number, right: string, otherAt: number): boolean => left.slice(at) === right.slice(otherAt);

/**
 * `compareScopeText` for keys that part above their parents: the suffix both texts share is read once from the end,
 * then the walk steps as `compareScopeText`'s does until both rests are one length within it.
 */
function compareScopeTextByScan(left: string, leftAt: number, right: string, rightAt: number): number {
  let end = left.length;
  let rightEnd = right.length;
  while (end > leftAt && rightEnd > rightAt && left.charCodeAt(end - 1) === right.charCodeAt(rightEnd - 1)) {
    end -= 1;
    rightEnd -= 1;
  }
  const shared = left.length - end;
  let at = leftAt;
  let otherAt = rightAt;
  let segment = -1;
  let rightSegment = -1;
  for (;;) {
    const rest = left.length - at;
    const rightRest = right.length - otherAt;
    if (rest === rightRest && rest <= shared) break;
    if (rest >= rightRest) {
      segment = at;
      at = headEnd(left, at) + 1;
    } else {
      rightSegment = otherAt;
      otherAt = headEnd(right, otherAt) + 1;
    }
  }
  if (segment < 0 || rightSegment < 0) return (segment < 0 ? 0 : 1) - (rightSegment < 0 ? 0 : 1);
  return compareHeadAt(left, segment, right, rightSegment);
}

/** Lean's `Issue.number`: a committed issue's ordinal, a fresh one's index in its unit. */
export function issueNumber(issue: Issue): number {
  return committedOrdinal(issue) ?? (issue as FreshIssue).index;
}

/**
 * Lean's `Ord Issue`: committed issues first, by ordinal; fresh ones by index, then unit (`compareIssuer`), so two
 * issues of one unit compare without reading its key.
 */
export function compareIssue(left: Issue, right: Issue): number {
  const [a, b] = [freshIssue(left), freshIssue(right)];
  if (a === null || b === null) return (a === null ? 0 : 1) - (b === null ? 0 : 1) || issueNumber(left) - issueNumber(right);
  return a.index - b.index || a.depth - b.depth || a.high - b.high || a.middle - b.middle || a.low - b.low ||
    compareIssuer(a.issuer, b.issuer);
}

/** One step down the scope tree: an element and its issue among that element's entries in the same parent. */
export interface ScopeSegment { readonly element: ElementId; readonly ordinal: Issue; }

declare const scopeKeyBrand: unique symbol;

/**
 * Lean's `ScopeOccurrenceId` as canonical text: its segments innermost first, each `<length>:<element>#<issue>/`,
 * the element's length in UTF-16 code units and `<issue>` its issue's text (`issueText`), so the text of a key's parent
 * is its text after the first segment. The text never leaves the kernel.
 */
export type ScopeOccurrenceId = string & { readonly [scopeKeyBrand]: true };

/** The process instance's root scope occurrence: no segment. */
export const rootScope = "" as ScopeOccurrenceId;

/** The key of the scope occurrence of `element` entered in `parent` as the issue `ordinal`. */
export function childScope(parent: ScopeOccurrenceId, element: ElementId, ordinal: Issue): ScopeOccurrenceId {
  return `${element.length}:${element}#${issueText(ordinal)}/${parent}` as ScopeOccurrenceId;
}

/** The first segment of `scope` and the key of its parent, `null` for the root. */
export function scopeHead(scope: ScopeOccurrenceId): readonly [ScopeSegment, ScopeOccurrenceId] | null {
  if (scope === "") return null;
  const colon = scope.indexOf(":");
  const start = colon + 1;
  const length = Number(scope.slice(0, colon));
  const element = scope.slice(start, start + length);
  const [ordinal, end] = readIssue(scope, start + length + 1);
  return [{ element, ordinal }, scope.slice(end + 1) as ScopeOccurrenceId];
}

/** The key of the scope occurrence `scope` was entered in, `null` for the root (Lean's `parent?`). */
export function scopeParent(scope: ScopeOccurrenceId): ScopeOccurrenceId | null {
  return scope === "" ? null : scope.slice(headEnd(scope, 0) + 1) as ScopeOccurrenceId;
}

/** The segments of `scope`, innermost first. */
export function scopeSegments(scope: ScopeOccurrenceId): readonly ScopeSegment[] {
  const segments: ScopeSegment[] = [];
  for (let head = scopeHead(scope); head !== null; head = scopeHead(head[1])) segments.push(head[0]);
  return segments;
}

/**
 * Lean's `orientKeyOrder`: `order` as the scope-led key orders give it, or its opposite in the opposite-key-order test
 * build (`key-order.ts`). Every scope-led key's order reads its scope-led head through an oriented order and orients the
 * rest of its comparison, so that build reverses the whole order of every map keyed by such a key.
 */
export function orientKeyOrder(order: number): number {
  return keyOrderOpposite && order !== 0 ? -order : order;
}

/**
 * The order of Lean's `Ord ScopeOccurrenceId`: the segments outermost first, lexicographically, so an ancestor comes
 * before its descendants and a subtree is one range of keys; oriented (`orientKeyOrder`).
 */
export function compareScopeOccurrenceId(left: ScopeOccurrenceId, right: ScopeOccurrenceId): number {
  return left === right ? 0 : orientKeyOrder(compareScopeText(left, 0, right, 0));
}

/**
 * Lean's order of a committed path, `List CommittedSegment`'s, over the scope keys whose texts are `left` from `leftAt`
 * and `right` from `rightAt` on: the segments innermost first, lexicographically, a prefix first. A unit root names a
 * committed scope occurrence by it (`UnitRoot.idle`, `UnitRoot.offer`).
 */
function compareCommittedPath(left: string, leftAt: number, right: string, rightAt: number): number {
  let at = leftAt;
  let otherAt = rightAt;
  while (at < left.length && otherAt < right.length) {
    const order = compareHeadAt(left, at, right, otherAt);
    if (order !== 0) return order;
    at = headEnd(left, at) + 1;
    otherAt = headEnd(right, otherAt) + 1;
  }
  return (at < left.length ? 1 : 0) - (otherAt < right.length ? 1 : 0);
}

/** What an ordinal counter of `State.scopeOrdinals` counts: the scope occurrences of `element` entered in `parent`. */
export interface ScopeSlot { readonly parent: ScopeOccurrenceId; readonly element: ElementId; }

/** The order of Lean's `Ord ScopeSlot`: the parent's key, then the element, oriented (`orientKeyOrder`). */
export function compareScopeSlot(left: ScopeSlot, right: ScopeSlot): number {
  return compareScopeOccurrenceId(left.parent, right.parent) || orientKeyOrder(compareStrings(left.element, right.element));
}

declare const occurrenceKeyBrand: unique symbol;

/**
 * Lean's `OccurrenceId` as canonical text: an occurrence's structural key (KD1), the scope occurrence it was issued in,
 * its element and its issue, once committed an ordinal counted per (scope occurrence, element) by
 * `State.occurrenceOrdinals`, written `<length>:<element>#<issue>@<scope>`, the element's length in UTF-16 code units,
 * `<issue>` its issue's text and `<scope>` the scope key's text. Keys compare by value, never by object reference. The
 * text never leaves the kernel.
 */
export type OccurrenceId = string & { readonly [occurrenceKeyBrand]: true };

/** The key of the occurrence of `element` issued in `scope` as the issue `ordinal`. */
export function occurrenceId(scope: ScopeOccurrenceId, element: ElementId, ordinal: Issue): OccurrenceId {
  return `${element.length}:${element}#${issueText(ordinal)}@${scope}` as OccurrenceId;
}

/**
 * Lean's `OccurrenceId.anchor`: the key that anchors the occurrence keys of `scope`, which lead with it, where a key range
 * read or cut of them starts (DC21).
 */
export function occurrenceAnchor(scope: ScopeOccurrenceId): OccurrenceId {
  return occurrenceId(scope, "", 0);
}

/** The scope occurrence, element and issue of `id`. */
export function occurrenceIdParts(id: OccurrenceId): Readonly<{ scope: ScopeOccurrenceId; element: ElementId; ordinal: Issue }> {
  const colon = id.indexOf(":");
  const start = colon + 1;
  const length = Number(id.slice(0, colon));
  const element = id.slice(start, start + length);
  const [ordinal, end] = readIssue(id, start + length + 1);
  return { scope: id.slice(end + 1) as ScopeOccurrenceId, element, ordinal };
}

/**
 * The scope occurrence `id` leads with: `occurrenceIdParts(id).scope`, read past the element and the issue's text without
 * decoding the issue, as `readIssue` steps over it.
 */
export function occurrenceIdScope(id: OccurrenceId): ScopeOccurrenceId {
  const colon = id.indexOf(":");
  let at = colon + 1 + Number(id.slice(0, colon)) + 1;
  if (id.charCodeAt(at) !== 0x7e) {
    while (at < id.length && id.charCodeAt(at) >= 0x30 && id.charCodeAt(at) <= 0x39) at += 1;
    return id.slice(at + 1) as ScopeOccurrenceId;
  }
  const dot = id.indexOf(".", at);
  const length = id.indexOf(":", dot);
  return id.slice(length + 1 + Number(id.slice(dot + 1, length)) + 1) as ScopeOccurrenceId;
}

/** Whether the scope occurrence `outer` is `inner` or encloses it: Lean's test that `outer`'s segments end `inner`'s. */
export function scopeEncloses(outer: ScopeOccurrenceId, inner: ScopeOccurrenceId): boolean {
  if (!inner.endsWith(outer)) return false;
  // `inner`'s text ends with `outer`'s; it is an ancestor's exactly when a segment of `inner` starts there.
  let at = 0;
  while (inner.length - at > outer.length) at = headEnd(inner, at) + 1;
  return inner.length - at === outer.length;
}

/**
 * The order of Lean's `Ord OccurrenceId`: the scope occurrence's key, then the element, then the issue, oriented
 * (`orientKeyOrder`).
 */
export function compareOccurrenceId(left: OccurrenceId, right: OccurrenceId): number {
  if (left === right) return 0;
  return orientKeyOrder(compareScopeText(left, headEnd(left, 0) + 1, right, headEnd(right, 0) + 1) || compareHeadAt(left, 0, right, 0));
}

/** Lean's `UnitRoot` (`root.ts`), whose committed identities are held as their key text. */
export type UnitRoot =
  | Readonly<{ tag: UnitRootTag.Seed }>
  | Readonly<{ tag: UnitRootTag.Input }>
  | Readonly<{ tag: UnitRootTag.Idle; scope: ScopeOccurrenceId }>
  | Readonly<{ tag: UnitRootTag.Offer; occurrence: OccurrenceId; round: number }>
  | Readonly<{ tag: UnitRootTag.Finish; scope: ScopeOccurrenceId; element: ElementId; ordinal: number }>
  | Readonly<{ tag: UnitRootTag.Ready; scope: ScopeOccurrenceId; trigger: OccurrenceId | null; ordinal: number }>;

/** Lean's `Ord CommittedOccurrence`: the committed path of its scope occurrence, then the element, then the ordinal. */
function compareCommittedOccurrence(left: OccurrenceId, right: OccurrenceId): number {
  return compareCommittedPath(left, headEnd(left, 0) + 1, right, headEnd(right, 0) + 1) || compareHeadAt(left, 0, right, 0);
}

/**
 * Lean's `Ord UnitRoot`: the seed, the input, then idle completions by their committed path, offers by their committed
 * occurrence and round, finishes by their committed path, element and ordinal, and readinesses by their committed path,
 * trigger occurrence (none first, as Lean's `Option` order) and ordinal.
 */
function compareUnitRoot(left: UnitRoot, right: UnitRoot): number {
  if (left.tag !== right.tag) return rootRank(left) - rootRank(right);
  switch (left.tag) {
    case UnitRootTag.Seed:
    case UnitRootTag.Input:
      return 0;
    case UnitRootTag.Idle:
      return right.tag === UnitRootTag.Idle ? compareCommittedPath(left.scope, 0, right.scope, 0) : 0;
    case UnitRootTag.Offer:
      return right.tag === UnitRootTag.Offer ? compareCommittedOccurrence(left.occurrence, right.occurrence) || left.round - right.round : 0;
    case UnitRootTag.Finish:
      return right.tag === UnitRootTag.Finish
        ? compareCommittedPath(left.scope, 0, right.scope, 0) || compareStrings(left.element, right.element) || left.ordinal - right.ordinal
        : 0;
    case UnitRootTag.Ready:
      return right.tag === UnitRootTag.Ready
        ? compareCommittedPath(left.scope, 0, right.scope, 0) || compareOptionalOccurrence(left.trigger, right.trigger) ||
          left.ordinal - right.ordinal
        : 0;
  }
  return assertNever(left);
}

/** Lean's `Ord (Option CommittedOccurrence)`: none first. */
function compareOptionalOccurrence(left: OccurrenceId | null, right: OccurrenceId | null): number {
  if (left === null || right === null) return (left === null ? 0 : 1) - (right === null ? 0 : 1);
  return compareCommittedOccurrence(left, right);
}

/** A root's text in an issuer's text (`issuerText`): a letter, and a committed key behind its length. */
function rootText(root: UnitRoot): string {
  switch (root.tag) {
    case UnitRootTag.Seed:
      return "S";
    case UnitRootTag.Input:
      return "I";
    case UnitRootTag.Idle:
      return `D${root.scope.length}:${root.scope}`;
    case UnitRootTag.Offer:
      return `O${root.round},${root.occurrence.length}:${root.occurrence}`;
    case UnitRootTag.Finish:
      return `F${root.ordinal},${root.element.length}:${root.element}${root.scope}`;
    case UnitRootTag.Ready:
      return `R${root.ordinal},${root.trigger === null ? "" : root.trigger.length}:${root.trigger ?? ""}${root.scope}`;
  }
  return assertNever(root);
}

/**
 * Lean's `UnitKey` (DC4, DC20): a unit of a closure's work as one immutable node of its spine, holding its root, its
 * own step (`null` at the root), the unit that queued it, its depth, its 64-bit fingerprint, bit for bit Lean's, a
 * skew-binary jump pointer to an ancestor (Myers 1983), so two keys meet in O(log depth). Built only by `unitRoot` and
 * `pushUnit`; compared only by `compareUnitKey`, `sameUnitKey` and `breadthUnitKey`, never by `===` on structure, since
 * two equal keys need not be one object. Never a wire value the host reads: a unit key never outlives its closure, and a
 * listener request's key carries its opaque encoding (`listenerKey`), valid only with its input.
 */
export interface UnitKey {
  readonly root: UnitRoot;
  readonly step: UnitStep | null;
  readonly parent: UnitKey | null;
  readonly jump: UnitKey | null;
  readonly depth: number;
  readonly fingerprint: bigint;
}

/** Lean's `UnitKey.ofRoot`: the key of a root unit. */
export function unitRoot(root: UnitRoot): UnitKey {
  return { root, step: null, parent: null, jump: null, depth: 0, fingerprint: 0n };
}

/** Lean's `Spine.jump`, with the root its own jump as Lean's `.root` is. */
const jumpOf = (key: UnitKey): UnitKey => key.jump ?? key;

/** Lean's `Spine.fingerprintStep` over `SpineStep UnitStep`'s code (`unitStepCode` mod 2^64): xor, then the odd factor mod 2^64. */
function fingerprintStep(fingerprint: bigint, step: UnitStep): bigint {
  return BigInt.asUintN(64, (fingerprint ^ BigInt.asUintN(64, unitStepCode(step))) * 0x9E3779B97F4A7C15n);
}

/** Lean's `UnitKey.push` (`Spine.push`): the key of the unit `step` names below `parent`, its jump chosen by depth alone. */
export function pushUnit(parent: UnitKey, step: UnitStep): UnitKey {
  const jump = parent.step === null ? parent
    : parent.depth - jumpOf(parent).depth === jumpOf(parent).depth - jumpOf(jumpOf(parent)).depth ? jumpOf(jumpOf(parent)) : parent;
  return { root: parent.root, step, parent, jump, depth: parent.depth + 1, fingerprint: fingerprintStep(parent.fingerprint, step) };
}

/** Lean's `UnitKey.signal`. */
export const signalUnit = (parent: UnitKey, index: number): UnitKey => pushUnit(parent, { tag: UnitStepTag.Signal, index });

/** Lean's `UnitKey.token`. */
export const tokenUnit = (parent: UnitKey, index: number): UnitKey => pushUnit(parent, { tag: UnitStepTag.Token, index });

/** The text a fresh issue of the unit `unit`, the `run`th unit its closure ran, names it by (`IssuerText`). */
export function issuerText(unit: UnitKey, run: number): IssuerText {
  return `${unit.depth}.${unit.fingerprint.toString(16).padStart(16, "0")}.${run}.${rootText(unit.root)}` as IssuerText;
}

/** The issuer's text of the unit `unit`, the `run`th unit its closure ran, with its leading fields read off the unit (`IssuerLead`). */
export function issuerLead(unit: UnitKey, run: number): IssuerLead {
  const fingerprint = unit.fingerprint;
  return {
    issuer: issuerText(unit, run), depth: unit.depth, high: Number(fingerprint >> 40n), middle: Number((fingerprint >> 20n) & 0xFFFFFn),
    low: Number(fingerprint & 0xFFFFFn), run,
  };
}

/** The root whose text (`rootText`) is `text`. */
function rootOfText(text: string): UnitRoot {
  const kind = text.charAt(0);
  if (kind === "S") return { tag: UnitRootTag.Seed };
  if (kind === "I") return { tag: UnitRootTag.Input };
  if (kind === "D") return { tag: UnitRootTag.Idle, scope: text.slice(text.indexOf(":") + 1) as ScopeOccurrenceId };
  const comma = text.indexOf(",");
  if (kind === "F") {
    const colon = text.indexOf(":", comma);
    const end = colon + 1 + Number(text.slice(comma + 1, colon));
    return { tag: UnitRootTag.Finish, ordinal: Number(text.slice(1, comma)), element: text.slice(colon + 1, end), scope: text.slice(end) as ScopeOccurrenceId };
  }
  if (kind === "R") {
    const colon = text.indexOf(":", comma);
    const length = text.slice(comma + 1, colon);
    const end = colon + 1 + (length === "" ? 0 : Number(length));
    return {
      tag: UnitRootTag.Ready, ordinal: Number(text.slice(1, comma)), scope: text.slice(end) as ScopeOccurrenceId,
      trigger: length === "" ? null : text.slice(colon + 1, end) as OccurrenceId,
    };
  }
  return { tag: UnitRootTag.Offer, round: Number(text.slice(1, comma)), occurrence: text.slice(text.indexOf(":", comma) + 1) as OccurrenceId };
}


/** The order of two paths of one depth, innermost step first (Lean's `List` order), a shared tail at once. */
function comparePath(left: UnitKey, right: UnitKey): number {
  for (let a: UnitKey | null = left, b: UnitKey | null = right; a !== b && a !== null && b !== null; a = a.parent, b = b.parent) {
    const order = a.step === null || b.step === null ? 0 : compareUnitStep(a.step, b.step);
    if (order !== 0) return order;
  }
  return 0;
}

/**
 * Lean's `Ord UnitKey` (DC20): depth, fingerprint, root, then the full path, so a map operation compares the fixed-size
 * cached fields first and the path decides last.
 */
export function compareUnitKey(left: UnitKey, right: UnitKey): number {
  if (left.depth !== right.depth) return left.depth - right.depth;
  if (left.fingerprint !== right.fingerprint) return left.fingerprint < right.fingerprint ? -1 : 1;
  return compareUnitRoot(left.root, right.root) || comparePath(left, right);
}

/**
 * `compareUnitKey` over two issuers' texts (`IssuerText`): the depth, the fingerprint and the root, then, between two
 * distinct units of one closure that agree on all three, the order they ran in.
 */
function compareIssuer(left: IssuerText, right: IssuerText): number {
  if (left === right) return 0;
  // The depth's digits (no leading zero) and the fingerprint's 16 lowercase hexadecimal digits compare as text exactly as
  // their numbers do, the shorter depth first, so the leading fields compare without slicing; every map operation on the
  // issue table compares issues, and slicing here made the commit's issue order most of a long closure's time
  // (`automatic-loop-tail-at-closure-bound`, 2026-11-24).
  const [leftDot, rightDot] = [left.indexOf("."), right.indexOf(".")];
  if (leftDot !== rightDot) return leftDot - rightDot;
  for (let at = 0; at < leftDot + 17; at += 1) {
    const order = left.charCodeAt(at) - right.charCodeAt(at);
    if (order !== 0) return order;
  }
  const fields = (text: IssuerText): readonly [number, string, number, string] => {
    const depthEnd = text.indexOf(".");
    const runEnd = text.indexOf(".", depthEnd + 18);
    return [Number(text.slice(0, depthEnd)), text.slice(depthEnd + 1, depthEnd + 17), Number(text.slice(depthEnd + 18, runEnd)), text.slice(runEnd + 1)];
  };
  const [a, b] = [fields(left), fields(right)];
  if (a[0] !== b[0]) return a[0] - b[0];
  if (a[1] !== b[1]) return a[1] < b[1] ? -1 : 1;
  return compareUnitRoot(rootOfText(a[3]), rootOfText(b[3])) || a[2] - b[2];
}

/** Whether two units agree on the fields an issuer's text names them by before its run ordinal (`IssuerText`): depth, fingerprint and root. */
export function sameIssuerFields(left: UnitKey, right: UnitKey): boolean {
  return left.depth === right.depth && left.fingerprint === right.fingerprint && compareUnitRoot(left.root, right.root) === 0;
}

/** Lean's `DecidableEq UnitKey`: depth and fingerprint reject at once, then the root, then the path, a shared one at once. */
export function sameUnitKey(left: UnitKey, right: UnitKey): boolean {
  return left === right || compareUnitKey(left, right) === 0;
}

/** Lean's `Spine.sameNode` on two keys of one root: depth and fingerprint first, then the path. */
function sameNode(left: UnitKey, right: UnitKey): boolean {
  return left.depth === right.depth && left.fingerprint === right.fingerprint && comparePath(left, right) === 0;
}

/**
 * Lean's `Spine.meet`: the two nodes just below the meeting point of two distinct nodes of one depth and one root,
 * climbing in lockstep by jump where the jumps differ, else by parent, until the parents are one.
 */
function meet(left: UnitKey, right: UnitKey): readonly [UnitKey, UnitKey] {
  let [a, b] = [left, right];
  while (a.parent !== null && b.parent !== null && !sameNode(a.parent, b.parent)) {
    const [ja, jb] = [jumpOf(a), jumpOf(b)];
    [a, b] = ja.depth === jb.depth && !sameNode(ja, jb) ? [ja, jb] : [a.parent, b.parent];
  }
  return [a, b];
}

/**
 * Lean's `UnitKey.breadth` (DC4): breadth-first order, the order the closure runs queued signals in: fewer steps first,
 * then the root, then the path read outermost first, decided where the two keys meet in O(log depth).
 */
export function breadthUnitKey(left: UnitKey, right: UnitKey): number {
  if (left.depth !== right.depth) return left.depth - right.depth;
  const roots = compareUnitRoot(left.root, right.root);
  if (roots !== 0 || sameNode(left, right)) return roots;
  const [a, b] = meet(left, right);
  return a.step === null || b.step === null ? 0 : compareUnitStep(a.step, b.step);
}

/**
 * Which counter numbers an occurrence: a Multi-Instance body and its instances number apart, as CIB gives the body an
 * activity id of its own (`BpmnParse:185`). An asynchronous continuation's job is numbered on a third counter of its
 * element (`Job`): its anchor is a reservation that holds the job's item and owns no scope; its job's run completes it,
 * which journals facts the published journal drops (`publicJournal`), so a job never shares an identity with an
 * occurrence of its element. The trigger of a compensation run an Error exit starts is issued on a fourth counter
(`ErrorExit`, R-22), a name no occurrence takes.
 */
export enum ActivationRole { Element = "element", MultiInstanceBody = "multiInstanceBody", Job = "job", ErrorExit = "errorExit" }

/**
 * Lean's `ActivationRole.roleRank`: the roles' order, which an activation slot and an occurrence's name compare them in: the
 * element's own counter first, so a name order that ignored the role is kept among names of one role.
 */
export function roleRank(role: ActivationRole): number {
  switch (role) {
    case ActivationRole.Element:
      return 0;
    case ActivationRole.MultiInstanceBody:
      return 1;
    case ActivationRole.Job:
      return 2;
    case ActivationRole.ErrorExit:
      return 3;
  }
  return assertNever(role);
}

/**
 * Lean's `ActivationRole.isBody`: whether the role is a Multi-Instance body's counter. A guarded type's owner function:
 * no module outside the role's owners compares or matches a role.
 */
export function activationRoleIsBody(role: ActivationRole): boolean {
  switch (role) {
    case ActivationRole.Element:
    case ActivationRole.Job:
    case ActivationRole.ErrorExit:
      return false;
    case ActivationRole.MultiInstanceBody:
      return true;
  }
  return assertNever(role);
}

/** Lean's `ActivationRole.isElement`: whether the role is the element's own counter. */
export function activationRoleIsElement(role: ActivationRole): boolean {
  switch (role) {
    case ActivationRole.Element:
      return true;
    case ActivationRole.MultiInstanceBody:
    case ActivationRole.Job:
    case ActivationRole.ErrorExit:
      return false;
  }
  return assertNever(role);
}

/** Lean's `ActivationRole.isJob`: whether the role is a job's counter, whose occurrence is a job's anchor. */
export function activationRoleIsJob(role: ActivationRole): boolean {
  switch (role) {
    case ActivationRole.Element:
    case ActivationRole.MultiInstanceBody:
    case ActivationRole.ErrorExit:
      return false;
    case ActivationRole.Job:
      return true;
  }
  return assertNever(role);
}

/**
 * Lean's `ActivationRole.isFlowNode`: whether the role numbers flow-node occurrences: the element's own counter and a
 * body's, not a job's, whose anchor is the kernel's record of its job, nor an Error exit's, which numbers only a
 * compensation run's trigger.
 */
export function activationRoleIsFlowNode(role: ActivationRole): boolean {
  switch (role) {
    case ActivationRole.Element:
    case ActivationRole.MultiInstanceBody:
      return true;
    case ActivationRole.Job:
    case ActivationRole.ErrorExit:
      return false;
  }
  return assertNever(role);
}

/**
 * Lean's `ActivationRole.published`: whether publication carries the facts of an occurrence numbered on the role: a flow
 * node's (`publicFact` in `host.ts`). The publication schema's role enum lists exactly these roles, which its contract
 * test reads from here.
 */
export function activationRolePublished(role: ActivationRole): boolean {
  return activationRoleIsFlowNode(role);
}

/** Lean's `ActivationRole.sharesCounter`: whether two roles are one counter. */
export function activationRoleSharesCounter(left: ActivationRole, right: ActivationRole): boolean {
  return roleRank(left) === roleRank(right);
}

/** Lean's `ActivationRole.spelled?`: the name a reference spells the role by, null for the element's own counter. */
export function activationRoleSpelled(role: ActivationRole): string | null {
  const member = roleMember(role).role;
  return member === undefined ? null : member;
}

/**
 * The roles a reference or name spells: Lean's field is required, but here `Element` is the absent member, as on the
 * wire, because the Temporal host stores committed state in this form and an always-present member breaks the ratified
 * state-byte bound (PC-QUALIFY-10). Read it only through `spelledRole`, so every match stays exhaustive.
 */
export type NamedRole = Exclude<ActivationRole, ActivationRole.Element>;

/** The full role a reference or name carries: absent is the element's own counter. */
export function spelledRole(named: { readonly role?: NamedRole }): ActivationRole {
  return named.role ?? ActivationRole.Element;
}

/** The `role` member that spells `role` on a reference or name: none for the element's own counter. */
export function roleMember(role: ActivationRole): { readonly role?: NamedRole } {
  switch (role) {
    case ActivationRole.Element:
      return {};
    case ActivationRole.MultiInstanceBody:
    case ActivationRole.Job:
    case ActivationRole.ErrorExit:
      return { role };
  }
  return assertNever(role);
}

/**
 * Lean's `State.calledInstanceId`: the identifier of the process instance a Call Activity's `activation` calls from the
 * instance `caller`, each part prefixed by its UTF-8 byte length, so that nested identifiers never collide.
 */
export function calledInstanceId(caller: string, call: ElementId, activation: number): string {
  return `call:${utf8ByteSize(caller)}:${caller}:${utf8ByteSize(call)}:${call}:${activation}`;
}

/**
 * Lean's `InstanceName`: a process instance's name. Committed, it is the instance's identifier, a string (`named`); a
 * called instance entered in the closure in progress by a Call whose activation is still pending is named by its
 * caller's name, the Call's public element and that activation (`called`) until the commit resolves it
 * (`renameInstanceName`). Every called name is built by `calledBy`, so a name is a string exactly when it holds no
 * pending activation, and an instance has one name.
 */
export type InstanceName = string | CalledName;

/** Lean's `InstanceName.called`. */
export interface CalledName {
  readonly caller: InstanceName;
  readonly call: ElementId;
  readonly activation: Issue;
}

/** Lean's `InstanceName.textWith`: the identifier the name denotes with each pending activation numbered by `number`. */
export function instanceTextWith(name: InstanceName, number: (issue: Issue) => number): string {
  return typeof name === "string" ? name : calledInstanceId(instanceTextWith(name.caller, number), name.call, number(name.activation));
}

/** Lean's `InstanceName.text`: the identifier, a committed name's own, which every reader of a committed state takes. */
export function instanceText(name: InstanceName): string {
  return instanceTextWith(name, issueNumber);
}

/** Lean's `InstanceName.calledBy`: the name of the instance the Call `call`'s `activation` calls from `caller`. */
export function calledBy(caller: InstanceName, call: ElementId, activation: Issue): InstanceName {
  return typeof caller === "string" && typeof activation === "number"
    ? calledInstanceId(caller, call, activation) : { caller, call, activation };
}

/** Lean's `InstanceName.unresolved`: whether the name holds a pending activation, as every called name `calledBy` builds does. */
function instanceUnresolved(name: InstanceName): boolean {
  return typeof name !== "string" && (freshIssue(name.activation) !== null || instanceUnresolved(name.caller));
}

/**
 * Lean's `InstanceName.rename`: the name with its pending activations renamed by `rename`, as the commit renames them,
 * and resolved where they all are committed (`calledBy`); a name without a pending activation is kept as it is.
 */
export function renameInstanceName(name: InstanceName, rename: (issue: Issue) => Issue): InstanceName {
  return typeof name === "string" || !instanceUnresolved(name) ? name
    : calledBy(renameInstanceName(name.caller, rename), name.call, rename(name.activation));
}

/** Lean's `InstanceName.base`: the committed identifier a name starts from. */
function instanceBase(name: InstanceName): string {
  return typeof name === "string" ? name : instanceBase(name.caller);
}

/** Lean's `Ord InstanceName`: by the base identifier, then by the Calls, innermost first; committed names by string. */
export function compareInstanceName(left: InstanceName, right: InstanceName): number {
  const base = compareStrings(instanceBase(left), instanceBase(right));
  if (base !== 0) return base;
  let [a, b] = [left, right];
  for (;;) {
    if (typeof a === "string" || typeof b === "string") return (typeof a === "string" ? 0 : 1) - (typeof b === "string" ? 0 : 1);
    const step = compareStrings(a.call, b.call) || compareIssue(a.activation, b.activation);
    if (step !== 0) return step;
    [a, b] = [a.caller, b.caller];
  }
}

/** Lean's derived equality on `InstanceName`. */
export function sameInstanceName(left: InstanceName, right: InstanceName): boolean {
  return compareInstanceName(left, right) === 0;
}

/**
 * An occurrence's public key, which the journal and the observation publish, unlike its structural `OccurrenceId`: its
 * process instance, element, activation and the counter that numbered it.
 */
export interface OccurrenceKey {
  readonly processInstanceId: InstanceName;
  readonly element: ElementId;
  readonly activation: Issue;
  readonly role: ActivationRole;
}

/**
 * Lean's `OccurrenceName`: the occurrence a stored record names (a compensation run's trigger, an instance failure's
 * occurrences, a broadcast's origin) with the counter that numbered it, which the commit renames with the state and a
 * reader of a committed state publishes as its `OccurrenceRef` (`nameRef`). Its fields' committed forms are a public
 * reference's, so a committed state's wire form is unchanged.
 */
export interface OccurrenceName {
  readonly processInstanceId: InstanceName;
  readonly element: ElementId;
  readonly activation: Issue;
  /** Absent for the element's own counter (`NamedRole`). */
  readonly role?: NamedRole;
}

/** Lean's `Ord OccurrenceName`: by process instance, element and activation, then role (`roleRank`). */
export function compareOccurrenceName(left: OccurrenceName, right: OccurrenceName): number {
  return compareInstanceName(left.processInstanceId, right.processInstanceId) || compareStrings(left.element, right.element) ||
    compareIssue(left.activation, right.activation) || roleRank(spelledRole(left)) - roleRank(spelledRole(right));
}
