/**
 * The shape of an in-closure identity (DC12) as a kernel unit test and a differential test both read it: an identity
 * issued inside a closure is keyed by its issuing unit until the commit compacts it, so a published tree that holds a
 * pending issue, a unit key or the text of a key naming a pending issue was read before the commit.
 *
 * No predicate over these is exported at the package boundary (`freshIssue`, `occurrenceFresh` and `scopeFresh` of
 * `packages/kernel/src/state/key.ts` and `state/issue.ts` sit behind the package entry) and guard 16 keeps a kernel unit
 * test from reaching the kernel, so the shape is read off the published JSON from the forms `key.ts` documents: a fresh
 * issue (a pending activation, ordinal or order position) is an object of `FreshIssue`'s fields, a unit key (the spine of
 * a unit's ancestors) one of `UnitKey`'s with a bigint fingerprint no JSON holds, and the text of a key that names a fresh
 * issue holds `~<index>.<length>:<issuer>` with the issuer's `<depth>.<16 hexadecimal digits>.<run>.` lead (`issueText`,
 * `issuerText`). The samples below are built from those forms, so `flow-witness-mutations.test.ts` checks them against an
 * identity it captures mid-closure from the real kernel, which keeps predicate and samples from drifting together.
 *
 * This module imports no kernel, so it is no way past guard 16.
 */
import assert from "node:assert/strict";

type Json = Record<string, any>;

export const freshIssueFields = ["depth", "high", "index", "issuer", "low", "middle", "run"];
export const unitKeyFields = ["depth", "fingerprint", "jump", "parent", "root", "step"];
export const pendingKeyText = /~\d+\.\d+:\d+\.[0-9a-f]{16}\.\d+\./u;

const hasFields = (value: object, fields: readonly string[]): boolean => fields.every((field) => Object.hasOwn(value, field));

/** Every in-closure identity `value` publishes, with its path, and every `activation` that is no committed number. */
export function inClosureLeaks(value: unknown, where = "$"): string[] {
  if (typeof value === "bigint") return [`${where}: a bigint, the form of a unit key's fingerprint`];
  if (typeof value === "string") return pendingKeyText.test(value) ? [`${where}: the text of a key naming a pending issue`] : [];
  if (value === null || typeof value !== "object") return [];
  if (Array.isArray(value)) return value.flatMap((entry, index) => inClosureLeaks(entry, `${where}[${String(index)}]`));
  const found: string[] = [];
  if (hasFields(value, freshIssueFields)) found.push(`${where}: a pending issue (activation, ordinal or position)`);
  if (hasFields(value, unitKeyFields)) found.push(`${where}: a unit key, a spine node`);
  for (const [name, entry] of Object.entries(value)) {
    if (name === "activation" && !(Number.isInteger(entry) && (entry as number) >= 1)) found.push(`${where}.${name}: no committed activation number`);
    found.push(...inClosureLeaks(entry, `${where}.${name}`));
  }
  return found;
}

/** How many `activation` fields `value` publishes: the walk has reached what it checks. */
export function activations(value: unknown): number {
  if (value === null || typeof value !== "object") return 0;
  if (Array.isArray(value)) return value.reduce<number>((sum, entry) => sum + activations(entry), 0);
  return Object.entries(value).reduce((sum, [name, entry]) => sum + (name === "activation" ? 1 : 0) + activations(entry), 0);
}

/** The assertion: the run publishes no in-closure identity, after it has reached the activations the walk checks. */
export function assertPublishesNoInClosureIdentity(run: Json): void {
  assert.ok(activations(run) > 0, "the walk reaches the activations it checks");
  assert.deepEqual(inClosureLeaks(run), []);
}

/** An issuer's text up to its root (`IssuerLead`): the depth, the fingerprint as three integers in 16 hexadecimal digits, the run. */
export function issuerLeadText(lead: Readonly<{ depth: number; high: number; middle: number; low: number; run: number }>): string {
  const hex = (digits: number, value: number): string => value.toString(16).padStart(digits, "0");
  return `${String(lead.depth)}.${hex(6, lead.high)}${hex(5, lead.middle)}${hex(5, lead.low)}.${String(lead.run)}.`;
}

/** `key.ts`'s `FreshIssue`. */
export type FreshIssueSample = Readonly<{ issuer: string; index: number; depth: number; high: number; middle: number; low: number; run: number }>;

/** A fresh issue as `key.ts` forms it (`freshIssueOf`), the `index`th of a unit whose root text is `I`, the input's. */
export function sampleFreshIssue(index: number): FreshIssueSample {
  const lead = { depth: 1, high: 0x001122, middle: 0x33445, low: 0x566ff, run: 0 };
  return { issuer: `${issuerLeadText(lead)}I`, index, ...lead };
}

/** A fresh issue's text inside a key's text (`issueText`). */
export const issueKeyText = (issue: Readonly<{ index: number; issuer: string }>): string =>
  `~${String(issue.index)}.${String(issue.issuer.length)}:${issue.issuer}`;

/** A unit key as `key.ts` holds one (`pushUnit`): its root, its step, its ancestors' pointers, its depth, a bigint fingerprint. */
export const sampleUnitKey: Json = {
  root: { tag: "input" }, step: { tag: "token", index: 0 }, parent: null, jump: null, depth: 1, fingerprint: 0x1122334455n,
};
