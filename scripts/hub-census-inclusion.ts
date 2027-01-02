/**
 * Which section variables a declaration takes as arguments, read from its text.
 *
 * Lean's rule (toolchain v4.34.1, `Lean/Elab/MutualDef.lean`, `withHeaderSecVars`, applied to a `theorem` unless the
 * deprecated option `deprecated.oldSectionVars` is set, which this tree never sets): a theorem takes the section
 * variables its statement (its header, binders included) mentions, those an `include` names, those the variables so
 * taken mention in their types, and every instance-implicit variable not `omit`ted whose type mentions only variables so
 * taken, tried in declaration order. The proof body takes none, so a variable the body alone names is an error there.
 * Any other declaration (`def`, `abbrev`, `instance`, `example`, `structure`) takes the variables its header and body
 * use, with those their types mention, and ignores `include` and `omit`.
 *
 * The text reading departs from that in five ways. Toward taking fewer: a name bound inside the header (a binder, `∀`,
 * `∃`, `fun`) is never a use of a variable of that name, wherever in the header it stands; a mention is a bare
 * identifier, so a variable a tactic or an elaborated term reaches without its name being written is missed; an
 * instance-implicit variable a non-theorem's body needs only through instance resolution is missed. Toward taking more:
 * a non-theorem's body-local binder that reuses a variable's name counts as a use of the variable. Toward a different
 * match: an `omit [T]` pattern matches an instance variable by its type with dotted names cut to their last component,
 * not by definitional equality.
 */
import { headerOf, type Decl } from "./hub-census-lean.ts";
import { omits, variableKey, type SectionVariable } from "./hub-census-variables.ts";

const identifierRun = /(?<![\p{L}\p{N}_'.])[\p{L}\p{N}_']+/gu;
const names = String.raw`[\p{L}_][\p{L}\p{N}_']*(?:\s+[\p{L}_][\p{L}\p{N}_']*)*`;
const bracketBinder = new RegExp(String.raw`[(\{⦃\[]\s*(${names})\s*:(?!=)`, "gu");
const quantified = new RegExp(String.raw`(?:∀|∃|fun|λ|Σ|Π)\s+(${names})\s*(?::|,|=>|↦)`, "gu");

/** The bare identifiers of a text, which are the only mentions of a variable the census sees. */
export const mentions = (text: string): Set<string> => new Set([...text.matchAll(identifierRun)].map((hit) => hit[0]));

/** The names a header binds itself: its binders and the variables of its quantifiers and lambdas. */
function boundIn(header: string): Set<string> {
  const bound = new Set<string>();
  for (const pattern of [bracketBinder, quantified]) {
    for (const hit of header.matchAll(pattern)) for (const name of (hit[1] as string).split(/\s+/u)) bound.add(name);
  }
  return bound;
}

const cache = new WeakMap<Decl, ReadonlyArray<SectionVariable>>();

/** The section variables `d` takes as arguments, in the order they were declared. */
export function includedVariables(d: Decl): ReadonlyArray<SectionVariable> {
  const cached = cache.get(d);
  if (cached !== undefined) return cached;
  const { variables, included, omitted } = d.scope;
  const theorem = d.kind === "theorem" || d.kind === "lemma";
  const taken = new Set<string>();
  if (variables.length > 0) {
    const header = headerOf(d);
    const shadowed = boundIn(header);
    const written = mentions(theorem ? header : d.text);
    for (const v of variables) if (v.name !== "" && written.has(v.name) && !shadowed.has(v.name)) taken.add(v.name);
    if (theorem) {
      for (const v of variables) if (v.name !== "" && included.includes(v.name) && !omitted.some((key) => omits(key, v))) taken.add(v.name);
    }
    const known = new Set(variables.map((v) => v.name).filter((name) => name !== ""));
    const dependsOn = (v: SectionVariable): string[] => [...mentions(v.type)].filter((name) => known.has(name));
    for (let grew = true; grew;) {
      grew = false;
      for (const v of variables) {
        if (!taken.has(v.name)) continue;
        for (const name of dependsOn(v)) if (!taken.has(name)) { taken.add(name); grew = true; }
      }
    }
    if (theorem) {
      for (const v of variables) {
        if (v.open !== "[" || taken.has(variableKey(v)) || omitted.some((key) => omits(key, v))) continue;
        if (dependsOn(v).every((name) => taken.has(name))) taken.add(variableKey(v));
      }
    }
  }
  const result = variables.filter((v) => taken.has(variableKey(v)));
  cache.set(d, result);
  return result;
}
