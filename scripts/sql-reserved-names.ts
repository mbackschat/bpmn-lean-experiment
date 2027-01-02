/** The words that PostgreSQL 18 takes as the name of no table, as its table of key words marks them "reserved", some of them for a function or a type only. */
const reserved = `
  all analyse analyze and any array as asc asymmetric both case cast check collate column constraint create current_catalog current_date current_role current_time
  current_timestamp current_user default deferrable desc distinct do else end except false fetch for foreign from grant group having in initially intersect into lateral
  leading limit localtime localtimestamp not null offset on only or order placing primary references returning select session_user some symmetric system_user table then
  to trailing true union unique user using variadic when where window with
  authorization binary collation concurrently cross current_schema freeze full ilike inner is isnull join left like natural notnull outer overlaps right similar tablesample verbose
`.trim().split(/\s+/u).join("|");

/**
 * Finds the reserved words that a statement uses as a name: after `AS`, in the list of columns behind such a name, and for a part of `WITH` or `WINDOW`.
 * PostgreSQL refuses each, and nothing without a database notices it. It allows one as the name of a column that is given out, which is refused here too,
 * as no text tells the two apart.
 *
 * Names are written small here and key words in capitals. A name that is put together, or that stands without `AS`, is not seen.
 */
export function reservedNames(path: string, source: string): string[] {
  const columns = String.raw`\([^()]*\)`;
  const name = new RegExp(String.raw`\bAS\s+(?:${reserved})\b|\bAS\s+\w+\s*\((?:[^()]*,)?\s*(?:${reserved})\s*[,)]|\b(?:${reserved})(?:\s*${columns})?\s+AS\s+(?:(?:NOT\s+)?MATERIALIZED\s*)?\(`, "gu");
  return [...source.matchAll(name)].map(({ 0: found, index }) => `${path}:${String(source.slice(0, index).split("\n").length)}: ${found.replaceAll(/\s+/gu, " ")}`);
}
