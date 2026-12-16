/**
 * What a type is made of, as text, so the census's delta can show a change that moves no consumer count.
 *
 * A type's shape is its header and, by kind, its constructors, its fields with their types, or its definition body, each
 * with whitespace collapsed and comments already blanked. Shapes are compared by the text the type is written in: a
 * change that a `def` unfolds to shows only where it is written.
 */
import { fieldTypes, headerOf, rx, type Decl, type Model } from "./hub-census-lean.ts";

const squash = (text: string): string => text.replace(/\s+/gu, " ").trim();

/** A type's shape: its parts by name in declaration order, and its whole text. */
export type TypeShape = Readonly<{ parts: ReadonlyMap<string, string>; whole: string }>;

const constructorStartRe = rx(String.raw`^\s*\|\s*([A-Za-z_][\w']*)`);
const attributeLineRe = rx(String.raw`^\s*@\[.*\]\s*$`);

/** A declaration's text without the attribute lines that precede the next declaration. */
function ownText(d: Decl): string {
  const lines = d.text.split("\n");
  while (lines.length > 0 && ((lines[lines.length - 1] as string).trim() === "" || attributeLineRe.test(lines[lines.length - 1] as string))) lines.pop();
  return lines.join("\n");
}

/** The constructors of an inductive with each one's text, which runs to the next constructor or `deriving`. */
function constructorParts(text: string): Array<[string, string]> {
  const out: Array<[string, string]> = [];
  for (const line of text.split("\n").slice(1)) {
    const start = constructorStartRe.exec(line);
    if (start !== null) out.push([`ctor ${start[1]}`, line]);
    else if (line.trim().startsWith("deriving")) out.push(["deriving", line]);
    else if (out.length > 0 && line.trim() !== "") (out[out.length - 1] as [string, string])[1] += `\n${line}`;
  }
  return out;
}

function shapeOf(d: Decl, kind: string): TypeShape {
  const text = ownText(d);
  const header = headerOf(d);
  const parts: Array<[string, string]> = [["head", header]];
  if (kind === "inductive") parts.push(...constructorParts(text));
  else if (kind === "structure" || kind === "class") {
    parts.push(...fieldTypes(d).map(([field, type]) => [`field ${field}`, type] as [string, string]));
    const deriving = /^\s*deriving\b.*$/mu.exec(text)?.[0];
    if (deriving !== undefined) parts.push(["deriving", deriving]);
  } else parts.push(["body", text.slice(header.length)]);
  return { parts: new Map(parts.map(([name, value]) => [name, squash(value)])), whole: squash(text) };
}

/** The shape of every kernel type, by full name. */
export function typeShapes(m: Model): Map<string, TypeShape> {
  const out = new Map<string, TypeShape>();
  for (const [full, t] of m.types) out.set(full, shapeOf(t.decl, t.kind));
  return out;
}

const partKinds = ["ctor", "field"] as const;
const kindOf = (name: string): string => name.slice(0, name.indexOf(" "));

/**
 * How a type's shape changed, as groups joined by `;`: `+ctor a,b` and `+field c` for added parts, `-` for removed ones,
 * `~` for a part whose text changed (a field's type, a constructor's arguments), then `head`, `body` or `deriving`. A
 * change none of these names (a reordering, a layout the parts miss) is `reordered` or `changed`. Empty when unchanged.
 */
export function shapeChange(before: TypeShape, after: TypeShape): string {
  if (before.whole === after.whole) return "";
  const named = (shape: TypeShape, kind: string): string[] => [...shape.parts.keys()].filter((name) => name.startsWith(`${kind} `));
  const groups: string[] = [];
  const marked = (mark: string, kind: string, names: string[]): void => {
    if (names.length > 0) groups.push(`${mark}${kind} ${names.map((name) => name.slice(kind.length + 1)).join(",")}`);
  };
  for (const kind of partKinds) marked("+", kind, named(after, kind).filter((name) => !before.parts.has(name)));
  for (const kind of partKinds) marked("-", kind, named(before, kind).filter((name) => !after.parts.has(name)));
  for (const kind of partKinds) marked("~", kind, named(after, kind).filter((name) => before.parts.has(name) && before.parts.get(name) !== after.parts.get(name)));
  for (const name of ["head", "body", "deriving"]) if (before.parts.get(name) !== after.parts.get(name)) groups.push(name);
  if (groups.length > 0) return groups.join(";");
  const order = (shape: TypeShape): string => [...shape.parts.keys()].join(",");
  return order(before) !== order(after) ? "reordered" : "changed";
}
