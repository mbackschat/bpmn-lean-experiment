/**
 * A small Java lexer, declaration parser and project index over the pinned CIB Seven engine source, which the shape
 * ledger's extractors (`shape-ledger-extract.ts`) read to list their denominators. It is not a Java parser: it keeps
 * what the extractors select by (type declarations with their supertypes, fields with their initializer ranges, methods
 * with their parameter lists and body ranges, imports) and the token stream, whose indexes the records point into.
 * Brackets are paired once per lex, so a range skip never rescans.
 */
import { readFileSync, readdirSync } from "node:fs";
import path from "node:path";

export type TokenKind = "id" | "str" | "chr" | "num" | "p" | "eof";
export type Tok = Readonly<{ k: TokenKind; v: string; line: number }>;
export type Lexed = Readonly<{ toks: readonly Tok[]; pair: Int32Array }>;

export type TypeRef = { name: string; simple: string; args: TypeRef[]; dims: number; bound?: TypeRef };
export type Param = { type: string; name: string };
export type Field = {
  name: string; line: number; type: string; mods: ReadonlySet<string>; initStart: number; initEnd: number; rec: TypeDecl;
};
export type Method = {
  name: string; line: number; nameIdx: number; mods: ReadonlySet<string>; ret: string; params: Param[];
  bodyStart: number; bodyEnd: number; rec: TypeDecl; iface: boolean;
};
export type TypeDecl = {
  name: string; qname: string; kind: string; mods: ReadonlySet<string>; line: number; file: string; unit: Unit;
  outer: TypeDecl | null; typeParams: string[]; ext: TypeRef[]; impl: TypeRef[]; fields: Field[]; methods: Method[];
  types: TypeDecl[]; bodyStart: number; bodyEnd: number;
};
export type Unit = {
  file: string; package: string; imports: Map<string, string>; staticImports: { cls: string; name: string }[];
  types: TypeDecl[];
};
export type Project = Readonly<{ units: Unit[]; types: TypeDecl[]; bySimple: Map<string, TypeDecl[]> }>;

export const cmp = (a: string, b: string): number => (a < b ? -1 : a > b ? 1 : 0);

/** Every file under `dir` that `pred` accepts, directories and files in name order. */
export function walk(dir: string, pred: (file: string) => boolean, out: string[] = []): string[] {
  for (const e of readdirSync(dir, { withFileTypes: true }).sort((a, b) => cmp(a.name, b.name))) {
    const p = path.join(dir, e.name);
    if (e.isDirectory()) walk(p, pred, out);
    else if (pred(p)) out.push(p);
  }
  return out;
}

const EOF: Tok = { k: "eof", v: "", line: 0 };
const ESC: Readonly<Record<string, string>> = {
  n: "\n", t: "\t", r: "\r", b: "\b", f: "\f", s: " ", "0": "\0", '"': '"', "'": "'", "\\": "\\",
};
const isIdStart = (c: string): boolean => /[\p{L}_$]/u.test(c);
const isIdPart = (c: string): boolean => /[\p{L}\p{N}_$]/u.test(c);

/** Tokens with strings unescaped and comments dropped; `pair[i]` is the matching bracket of an opening or closing one. */
export function lex(src: string): Lexed {
  const toks: Tok[] = [];
  const n = src.length;
  const at = (i: number): string => src[i] ?? "";
  let i = 0;
  let line = 1;
  while (i < n) {
    const c = at(i);
    if (c === "\n") { line++; i++; continue; }
    if (c === " " || c === "\t" || c === "\r" || c === "\f") { i++; continue; }
    if (c === "/" && at(i + 1) === "/") { while (i < n && at(i) !== "\n") i++; continue; }
    if (c === "/" && at(i + 1) === "*") {
      i += 2;
      while (i < n && !(at(i) === "*" && at(i + 1) === "/")) { if (at(i) === "\n") line++; i++; }
      i += 2;
      continue;
    }
    if (c === '"') {
      const l0 = line;
      let s = "";
      if (src.startsWith('"""', i)) {
        i += 3;
        while (i < n && !src.startsWith('"""', i)) {
          if (at(i) === "\\") { s += at(i + 1); if (at(i + 1) === "\n") line++; i += 2; continue; }
          if (at(i) === "\n") line++;
          s += at(i++);
        }
        i += 3;
      } else {
        i++;
        while (i < n && at(i) !== '"') {
          if (at(i) === "\\") {
            const e = at(i + 1);
            if (e === "u") { s += String.fromCharCode(parseInt(src.slice(i + 2, i + 6), 16)); i += 6; continue; }
            s += ESC[e] ?? e;
            i += 2;
            continue;
          }
          if (at(i) === "\n") break;
          s += at(i++);
        }
        i++;
      }
      toks.push({ k: "str", v: s, line: l0 });
      continue;
    }
    if (c === "'") {
      let s = "";
      i++;
      while (i < n && at(i) !== "'") {
        if (at(i) === "\\") { const e = at(i + 1); s += e === "u" ? "?" : (ESC[e] ?? e); i += e === "u" ? 6 : 2; continue; }
        s += at(i++);
      }
      i++;
      toks.push({ k: "chr", v: s, line });
      continue;
    }
    if (isIdStart(c)) {
      let j = i + 1;
      while (j < n && isIdPart(at(j))) j++;
      toks.push({ k: "id", v: src.slice(i, j), line });
      i = j;
      continue;
    }
    if (c >= "0" && c <= "9") {
      let j = i + 1;
      while (j < n && /[0-9A-Za-z_.]/u.test(at(j))) j++;
      toks.push({ k: "num", v: src.slice(i, j), line });
      i = j;
      continue;
    }
    toks.push({ k: "p", v: c, line });
    i++;
  }
  toks.push({ k: "eof", v: "", line });
  const pair = new Int32Array(toks.length).fill(-1);
  const stack: number[] = [];
  toks.forEach((tk, t) => {
    if (tk.k !== "p") return;
    if (tk.v === "(" || tk.v === "{" || tk.v === "[") stack.push(t);
    else if (tk.v === ")" || tk.v === "}" || tk.v === "]") {
      const open = stack.pop();
      if (open !== undefined) { pair[open] = t; pair[t] = open; }
    }
  });
  return { toks, pair };
}

/** The token at `i`, the end-of-file token past either end. */
export const tokAt = (toks: readonly Tok[], i: number): Tok => toks[i] ?? EOF;
/** The bracket paired with `i`, or -1. */
export const pairAt = (pair: Int32Array, i: number): number => pair[i] ?? -1;
export const isP = (t: Tok | undefined, v: string): boolean => t !== undefined && t.k === "p" && t.v === v;
export const isId = (t: Tok | undefined, v?: string): boolean => t !== undefined && t.k === "id" && (v === undefined || t.v === v);

/** Source text of tokens [a, b), spaced only where two words or a comma meet. */
export function joinToks(toks: readonly Tok[], a: number, b: number): string {
  let s = "";
  let prev: Tok | undefined;
  for (let i = a; i < b; i++) {
    const t = tokAt(toks, i);
    const text = t.k === "str" ? JSON.stringify(t.v) : t.k === "chr" ? `'${t.v}'` : t.v;
    const word = (x: Tok): boolean => x.k === "id" || x.k === "num" || x.k === "str";
    if (prev && word(prev) && word(t)) s += " ";
    else if (prev && isP(prev, ",")) s += " ";
    s += text;
    prev = t;
  }
  return s;
}

const MODS = new Set(["public", "protected", "private", "static", "final", "abstract", "native", "synchronized",
  "transient", "volatile", "strictfp", "default", "sealed"]);
const TYPE_KW = new Set(["class", "interface", "enum"]);

function parseTypeRef(toks: readonly Tok[], i: number): [TypeRef, number] {
  const t = (k: number): Tok => tokAt(toks, k);
  if (isP(t(i), "?")) {
    i++;
    if (isId(t(i), "extends") || isId(t(i), "super")) {
      const [bound, j] = parseTypeRef(toks, i + 1);
      return [{ name: "?", simple: "?", args: [], dims: 0, bound }, j];
    }
    return [{ name: "?", simple: "?", args: [], dims: 0 }, i];
  }
  if (t(i).k !== "id") return [{ name: "", simple: "", args: [], dims: 0 }, i + 1];
  let name = t(i).v;
  i++;
  while (isP(t(i), ".") && t(i + 1).k === "id") { name += "." + t(i + 1).v; i += 2; }
  const args: TypeRef[] = [];
  if (isP(t(i), "<")) {
    i++;
    while (i < toks.length && !isP(t(i), ">") && t(i).k !== "eof") {
      const [a, j] = parseTypeRef(toks, i);
      args.push(a);
      i = j;
      if (isP(t(i), ",")) i++;
    }
    i++;
    while (isP(t(i), ".") && t(i + 1).k === "id") {
      name += "." + t(i + 1).v;
      i += 2;
      if (isP(t(i), "<")) {
        let d = 0;
        do { if (isP(t(i), "<")) d++; else if (isP(t(i), ">")) d--; i++; } while (d > 0 && t(i).k !== "eof");
      }
    }
  }
  let dims = 0;
  while (isP(t(i), "[") && isP(t(i + 1), "]")) { dims++; i += 2; }
  return [{ name, simple: name.slice(name.lastIndexOf(".") + 1), args, dims }, i];
}

export function typeText(r: TypeRef | undefined): string {
  if (!r) return "";
  const b = r.bound ? ` extends ${typeText(r.bound)}` : "";
  return r.name + b + (r.args.length ? `<${r.args.map(typeText).join(", ")}>` : "") + "[]".repeat(r.dims);
}

/** A compilation unit's nested type records; member bodies keep token index ranges into the same lex. */
export function parseUnit(file: string, src: string): Unit {
  const { toks, pair } = lex(src);
  const t = (k: number): Tok => tokAt(toks, k);
  const pr = (k: number): number => pairAt(pair, k);
  const unit: Unit = { file, package: "", imports: new Map(), staticImports: [], types: [] };
  let i = 0;
  const skipAnno = (j: number): number => {
    j++;
    while (t(j).k === "id") { j++; if (isP(t(j), ".") && t(j + 1).k === "id") j++; else break; }
    if (isP(t(j), "(")) j = pr(j) + 1;
    return j;
  };
  if (isId(t(i), "package")) {
    let j = i + 1;
    let s = "";
    while (!isP(t(j), ";") && t(j).k !== "eof") { s += t(j).v; j++; }
    unit.package = s;
    i = j + 1;
  }
  while (isId(t(i), "import")) {
    let j = i + 1;
    let s = "";
    while (!isP(t(j), ";") && t(j).k !== "eof") { s += t(j).v; j++; }
    if (s.startsWith("static")) {
      const parts = s.slice(6).split(".");
      const name = parts.pop() ?? "";
      unit.staticImports.push({ cls: parts.pop() ?? "", name });
    } else if (!s.endsWith("*")) unit.imports.set(s.slice(s.lastIndexOf(".") + 1), s);
    i = j + 1;
  }

  const parseParams = (a: number, b: number): Param[] => {
    const out: Param[] = [];
    let j = a;
    while (j < b) {
      let k = j;
      let angle = 0;
      while (k < b && !(angle === 0 && isP(t(k), ","))) {
        if (isP(t(k), "<")) angle++; else if (isP(t(k), ">")) angle--;
        else if (isP(t(k), "(") || isP(t(k), "[") || isP(t(k), "{")) k = pr(k);
        k++;
      }
      let s = j;
      while (s < k) {
        if (isP(t(s), "@")) { s = skipAnno(s); continue; }
        if (isId(t(s), "final")) { s++; continue; }
        break;
      }
      if (k > s) {
        let nameIdx = k - 1;
        while (nameIdx > s && (isP(t(nameIdx), "]") || isP(t(nameIdx), "["))) nameIdx--;
        out.push({ type: joinToks(toks, s, nameIdx) + joinToks(toks, nameIdx + 1, k), name: t(nameIdx).v });
      }
      j = k + 1;
    }
    return out;
  };

  const readMods = (j: number): [Set<string>, number] => {
    const mods = new Set<string>();
    for (;;) {
      if (isP(t(j), "@") && !isId(t(j + 1), "interface")) { j = skipAnno(j); continue; }
      if (t(j).k === "id" && MODS.has(t(j).v)) { mods.add(t(j).v); j++; continue; }
      if (isId(t(j), "non") && isP(t(j + 1), "-") && isId(t(j + 2), "sealed")) { j += 3; continue; }
      return [mods, j];
    }
  };

  const parseBody = (rec: TypeDecl, a: number, b: number): void => {
    let j = a;
    const isIface = rec.kind === "interface" || rec.kind === "annotation";
    if (rec.kind === "enum") {
      while (j < b && !isP(t(j), ";")) {
        while (isP(t(j), "@")) j = skipAnno(j);
        if (t(j).k === "id") {
          j++;
          if (isP(t(j), "(")) j = pr(j) + 1;
          if (isP(t(j), "{")) j = pr(j) + 1;
        }
        if (isP(t(j), ",")) j++; else break;
      }
      if (isP(t(j), ";")) j++;
    }
    while (j < b) {
      if (isP(t(j), ";")) { j++; continue; }
      const [mods, mj] = readMods(j);
      j = mj;
      if (j >= b) break;
      const x = t(j);
      if ((x.k === "id" && TYPE_KW.has(x.v)) || (isP(x, "@") && isId(t(j + 1), "interface")) ||
        (isId(x, "record") && t(j + 1).k === "id" && (isP(t(j + 2), "(") || isP(t(j + 2), "<")))) {
        const [sub, nj] = parseTypeDecl(j, mods, rec);
        rec.types.push(sub);
        j = nj;
        continue;
      }
      if (isP(x, "{")) { j = pr(j) + 1; continue; }
      if (isP(x, "<")) { let d = 0; do { if (isP(t(j), "<")) d++; else if (isP(t(j), ">")) d--; j++; } while (d > 0 && j < b); }
      const s = j;
      let angle = 0;
      let k = j;
      while (k < b) {
        const y = t(k);
        if (y.k === "p") {
          if (y.v === "<") angle++;
          else if (y.v === ">") angle--;
          else if (angle <= 0) {
            if (y.v === "[" && isP(t(k + 1), "]")) { k += 2; continue; }
            if (y.v === "(" || y.v === "=" || y.v === ";" || y.v === "," || y.v === "{") break;
          }
        }
        k++;
      }
      if (k >= b || k >= toks.length) { j = b; break; }
      const term = t(k);
      if (isP(term, "(")) {
        const nameTok = t(k - 1);
        const closeP = pr(k);
        let m = closeP + 1;
        while (m < b && !isP(t(m), "{") && !isP(t(m), ";")) m++;
        const method: Method = {
          name: nameTok.v, line: nameTok.line, nameIdx: k - 1, mods, ret: joinToks(toks, s, k - 1),
          params: parseParams(k + 1, closeP), bodyStart: -1, bodyEnd: -1, rec, iface: isIface && !mods.has("private"),
        };
        if (isP(t(m), "{")) { method.bodyStart = m + 1; method.bodyEnd = pr(m); j = pr(m) + 1; } else j = m + 1;
        rec.methods.push(method);
        continue;
      }
      if (isP(term, "{")) { j = pr(k) + 1; continue; }
      // Fields: Type name [= init] {, name [= init]} ;
      let nameIdx = k - 1;
      while (nameIdx > s && (isP(t(nameIdx), "]") || isP(t(nameIdx), "["))) nameIdx--;
      const typeStr = joinToks(toks, s, nameIdx);
      const fmods = new Set(mods);
      if (isIface) { fmods.add("static"); fmods.add("final"); }
      type Decl = { name: string; line: number; dims: string; initStart: number; initEnd: number };
      let cur: Decl = { name: t(nameIdx).v, line: t(nameIdx).line, dims: joinToks(toks, nameIdx + 1, k), initStart: -1, initEnd: -1 };
      const decls: Decl[] = [cur];
      let m = k;
      let genAngle = 0;
      while (m < b && !isP(t(m), ";")) {
        const y = t(m);
        if (y.k === "p" && (y.v === "(" || y.v === "{" || y.v === "[")) { m = pr(m) + 1; continue; }
        if (isP(y, "=") && cur.initStart < 0) cur.initStart = m + 1;
        else if (isP(y, "<") && t(m - 1).k === "id" && /^[A-Z]/u.test(t(m - 1).v) && cur.initStart >= 0) genAngle++;
        else if (isP(y, ">") && genAngle > 0) genAngle--;
        else if (isP(y, ",") && genAngle === 0) {
          if (cur.initStart >= 0) cur.initEnd = m;
          if (t(m + 1).k === "id") {
            cur = { name: t(m + 1).v, line: t(m + 1).line, dims: "", initStart: -1, initEnd: -1 };
            decls.push(cur);
          }
        }
        m++;
      }
      if (cur.initStart >= 0 && cur.initEnd < 0) cur.initEnd = m;
      for (const d of decls) {
        rec.fields.push({ name: d.name, line: d.line, type: typeStr + (d.dims.startsWith("=") ? "" : d.dims), mods: fmods,
          initStart: d.initStart, initEnd: d.initEnd, rec });
      }
      j = m + 1;
    }
  };

  function parseTypeDecl(j: number, mods: ReadonlySet<string>, outer: TypeDecl | null): [TypeDecl, number] {
    let kind = t(j).v;
    if (isP(t(j), "@")) { kind = "annotation"; j += 2; } else j++;
    const nameTok = t(j);
    const rec: TypeDecl = {
      name: nameTok.v, qname: outer ? `${outer.qname}.${nameTok.v}` : nameTok.v, kind, mods, line: nameTok.line, file,
      unit, outer, typeParams: [], ext: [], impl: [], fields: [], methods: [], types: [], bodyStart: -1, bodyEnd: -1,
    };
    j++;
    if (isP(t(j), "<")) {
      let d = 0;
      do {
        if (isP(t(j), "<")) d++;
        else if (isP(t(j), ">")) d--;
        else if (d === 1 && t(j).k === "id" && (isP(t(j - 1), "<") || isP(t(j - 1), ","))) rec.typeParams.push(t(j).v);
        j++;
      } while (d > 0 && t(j).k !== "eof");
    }
    if (kind === "record" && isP(t(j), "(")) j = pr(j) + 1;
    while (j < toks.length && !isP(t(j), "{") && t(j).k !== "eof") {
      const kw = t(j).v;
      if (kw === "extends" || kw === "implements" || kw === "permits") {
        j++;
        for (;;) {
          const [r, k] = parseTypeRef(toks, j);
          j = k;
          if (kw === "extends") rec.ext.push(r); else if (kw === "implements") rec.impl.push(r);
          if (isP(t(j), ",")) j++; else break;
        }
      } else j++;
    }
    rec.bodyStart = j + 1;
    rec.bodyEnd = pr(j);
    parseBody(rec, rec.bodyStart, rec.bodyEnd);
    return [rec, rec.bodyEnd + 1];
  }

  while (i < toks.length && t(i).k !== "eof") {
    if (isP(t(i), ";")) { i++; continue; }
    const [mods, mi] = readMods(i);
    i = mi;
    const x = t(i);
    if ((x.k === "id" && TYPE_KW.has(x.v)) || (isP(x, "@") && isId(t(i + 1), "interface")) || (isId(x, "record") && t(i + 1).k === "id")) {
      const [rec, ni] = parseTypeDecl(i, mods, null);
      unit.types.push(rec);
      i = ni;
    } else i++;
  }
  return unit;
}

const tokCache = new Map<string, Lexed>();
/** A file's lex, cached for the few files an extractor revisits; the records' token indexes refer to this exact lex. */
export function tokensOf(file: string): Lexed {
  let e = tokCache.get(file);
  if (!e) {
    const oldest = tokCache.keys().next();
    if (tokCache.size > 12 && !oldest.done) tokCache.delete(oldest.value);
    e = lex(readFileSync(file, "utf8"));
    tokCache.set(file, e);
  }
  return e;
}

export function flattenTypes(types: readonly TypeDecl[], out: TypeDecl[] = []): TypeDecl[] {
  for (const t of types) { out.push(t); flattenTypes(t.types, out); }
  return out;
}

export function loadProject(files: readonly string[]): Project {
  const units: Unit[] = [];
  const types: TypeDecl[] = [];
  const bySimple = new Map<string, TypeDecl[]>();
  for (const file of files) {
    const unit = parseUnit(file, readFileSync(file, "utf8"));
    units.push(unit);
    for (const t of flattenTypes(unit.types)) {
      types.push(t);
      const list = bySimple.get(t.name) ?? [];
      list.push(t);
      bySimple.set(t.name, list);
    }
  }
  return { units, types, bySimple };
}

/** A type by (possibly qualified) name as written in `from`: nested-in-scope, same file, import, same package, else the unique match. */
export function resolveType(project: Project, refName: string, from: TypeDecl | null): TypeDecl | null {
  const parts = refName.split(".");
  let cands = project.bySimple.get(parts[parts.length - 1] ?? "") ?? [];
  if (cands.length === 0) return null;
  if (parts.length > 1) {
    const suffix = parts.slice(-2).join(".");
    const q = cands.filter((c) => c.qname.endsWith(suffix));
    if (q.length) cands = q;
  }
  if (cands.length === 1) return cands[0] ?? null;
  if (from) {
    for (let o: TypeDecl | null = from; o; o = o.outer) {
      const hit = cands.find((c) => c.outer === o);
      if (hit) return hit;
    }
    const sameFile = cands.filter((c) => c.file === from.file);
    if (sameFile.length === 1) return sameFile[0] ?? null;
    const imp = from.unit.imports.get(parts[parts.length - 1] ?? "");
    if (imp) {
      const hit = cands.filter((c) => `${c.unit.package}.${c.qname}` === imp);
      if (hit.length === 1) return hit[0] ?? null;
    }
    const pkg = cands.filter((c) => c.unit.package === from.unit.package);
    if (pkg.length === 1) return pkg[0] ?? null;
  }
  return null;
}

export type Super = Readonly<{ ref: TypeRef; type: TypeDecl | null }>;
export type Ancestor = Readonly<{ ref: TypeRef; type: TypeDecl | null; from: TypeDecl }>;

/** Direct supertypes, each resolved when its declaration is indexed. */
export function supersOf(project: Project, t: TypeDecl): Super[] {
  return [...t.ext, ...t.impl].map((ref) => ({ ref, type: resolveType(project, ref.name, t) }));
}

/** Ancestors breadth first; a name whose declaration is outside the index keeps type null. */
export function ancestors(project: Project, t: TypeDecl): Ancestor[] {
  const out: Ancestor[] = [];
  const seen = new Set<string>();
  const queue: TypeDecl[] = [t];
  for (let cur = queue.shift(); cur !== undefined; cur = queue.shift()) {
    for (const s of supersOf(project, cur)) {
      const key = s.type ? `${s.type.file}#${s.type.qname}` : `?${s.ref.name}`;
      if (seen.has(key)) continue;
      seen.add(key);
      out.push({ ...s, from: cur });
      if (s.type) queue.push(s.type);
    }
  }
  return out;
}

export const hasAncestor = (project: Project, t: TypeDecl, simpleName: string): Ancestor | undefined =>
  ancestors(project, t).find((a) => a.ref.simple === simpleName);

/** Token ranges of `[a, b)` split at top-level commas (brackets skipped, generic angles tracked after a capitalised id). */
export function splitArgs(toks: readonly Tok[], pair: Int32Array, a: number, b: number): [number, number][] {
  const out: [number, number][] = [];
  let s = a;
  let angle = 0;
  for (let k = a; k < b; k++) {
    const x = tokAt(toks, k);
    if (x.k !== "p") continue;
    if (x.v === "(" || x.v === "{" || x.v === "[") { k = pairAt(pair, k); continue; }
    if (x.v === "<" && tokAt(toks, k - 1).k === "id" && /^[A-Z]/u.test(tokAt(toks, k - 1).v)) angle++;
    else if (x.v === ">" && angle > 0) angle--;
    else if (x.v === "," && angle === 0) { out.push([s, k]); s = k + 1; }
  }
  if (b > s || out.length) out.push([s, b]);
  return out;
}

/** The innermost method of `rec` (or its nested types) whose body contains token index `idx`, or null. */
export function enclosingMethod(rec: TypeDecl, idx: number): Method | null {
  let best: Method | null = null;
  const visit = (r: TypeDecl): void => {
    for (const m of r.methods) {
      if (m.bodyStart >= 0 && idx >= m.bodyStart && idx <= m.bodyEnd && (!best || m.bodyStart > best.bodyStart)) best = m;
    }
    for (const sub of r.types) visit(sub);
  };
  visit(rec);
  return best;
}

/** A constant's value: a string, or the URIs of a `new Namespace(..)`. */
export type ConstValue = Readonly<{ s: string }> | Readonly<{ ns: string[] }>;
export const stringOf = (v: ConstValue | null): string | null => (v !== null && "s" in v ? v.s : null);

export type Constants = Readonly<{
  table: Map<string, Field[]>;
  lookup: (ref: string, ctx: TypeDecl | null) => ConstValue | null;
  evalRange: (toks: readonly Tok[], pair: Int32Array, a: number, b: number, ctx: TypeDecl | null) => ConstValue | null;
}>;

/** Constant evaluation: a string literal, `A + B`, a reference to another constant, or `new Namespace(a[, b])`. */
export function makeConstants(project: Project): Constants {
  const table = new Map<string, Field[]>();
  for (const t of project.types) {
    for (const f of t.fields) {
      if (f.mods.has("static") && f.mods.has("final") && f.initStart >= 0) {
        const key = `${t.name}.${f.name}`;
        table.set(key, [...(table.get(key) ?? []), f]);
      }
    }
  }
  const memo = new Map<Field, ConstValue | null>();
  const evalField = (f: Field, depth: number): ConstValue | null => {
    if (memo.has(f)) return memo.get(f) ?? null;
    memo.set(f, null);
    const { toks, pair } = tokensOf(f.rec.file);
    const v = evalRange(toks, pair, f.initStart, f.initEnd, f.rec, depth + 1);
    memo.set(f, v);
    return v;
  };
  const lookup = (refText: string, ctx: TypeDecl | null, depth: number): ConstValue | null => {
    if (depth > 8) return null;
    const parts = refText.split(".");
    const name = parts[parts.length - 1] ?? "";
    if (parts.length >= 2) {
      const cands = table.get(`${parts[parts.length - 2] ?? ""}.${name}`);
      if (!cands) return null;
      const vals = cands.map((f) => evalField(f, depth));
      return vals.every((x) => JSON.stringify(x) === JSON.stringify(vals[0])) ? (vals[0] ?? null) : null;
    }
    const seen = new Set<TypeDecl>();
    const search = (t: TypeDecl | null): ConstValue | null => {
      if (!t || seen.has(t)) return null;
      seen.add(t);
      const f = t.fields.find((x) => x.name === name && x.mods.has("static") && x.initStart >= 0);
      if (f) return evalField(f, depth);
      for (const s of supersOf(project, t)) { const r = search(s.type); if (r) return r; }
      return search(t.outer);
    };
    const hit = search(ctx);
    if (hit || !ctx) return hit;
    for (const si of ctx.unit.staticImports) {
      if (si.name !== name && si.name !== "*") continue;
      const cands = table.get(`${si.cls}.${name}`);
      const only = cands?.length === 1 ? cands[0] : undefined;
      if (only) return evalField(only, depth);
    }
    return null;
  };
  function evalRange(toks: readonly Tok[], pair: Int32Array, a: number, b: number, ctx: TypeDecl | null, depth = 0): ConstValue | null {
    const t = (k: number): Tok => tokAt(toks, k);
    if (b - a === 1 && t(a).k === "str") return { s: t(a).v };
    if (isId(t(a), "new") && isId(t(a + 1), "Namespace") && isP(t(a + 2), "(") && pairAt(pair, a + 2) === b - 1) {
      const vals = splitArgs(toks, pair, a + 3, b - 1).map(([x, y]) => stringOf(evalRange(toks, pair, x, y, ctx, depth + 1)));
      if (vals.some((v) => v === null)) return null;
      return { ns: vals.map((v) => v ?? "") };
    }
    let k = a;
    let ref = "";
    while (k < b && (t(k).k === "id" || isP(t(k), "."))) { ref += t(k).v; k++; }
    if (k === b && ref && t(a).k === "id") return lookup(ref, ctx, depth);
    const parts: [number, number][] = [];
    let s = a;
    for (let q = a; q <= b; q++) {
      if (q === b || isP(t(q), "+")) { parts.push([s, q]); s = q + 1; } else if (isP(t(q), "(")) q = pairAt(pair, q);
    }
    if (parts.length > 1) {
      let acc = "";
      for (const [x, y] of parts) {
        const v = stringOf(evalRange(toks, pair, x, y, ctx, depth + 1));
        if (v === null) return null;
        acc += v;
      }
      return { s: acc };
    }
    return null;
  }
  return { table, lookup: (ref, ctx) => lookup(ref, ctx, 0), evalRange: (toks, pair, a, b, ctx) => evalRange(toks, pair, a, b, ctx) };
}
