/**
 * The shape ledger's extractors: each lists one denominator's items, keyed as `docs/shape-ledger/README.md` states,
 * from the pinned CIB Seven engine source (d1 to d4s) or the OMG `Semantic.xsd` (d5). An item's `source` is where it
 * was found, for a finding's message only. `scripts/shape-ledger.test.ts` compares the keys with the ledger's.
 */
import { readFileSync } from "node:fs";
import path from "node:path";

import {
  cmp, enclosingMethod, flattenTypes, hasAncestor, isId, isP, joinToks, loadProject, makeConstants, pairAt, resolveType,
  splitArgs, stringOf, tokAt, tokensOf, typeText, walk, type Lexed, type Method, type Project, type Tok, type TypeDecl,
  type Unit,
} from "./shape-ledger-java.ts";
import { parseXmlElements, type XmlElement } from "./minimal-xml-tree.ts";

export type Item = Readonly<{ key: string; source: string }>;

const engineJava = (cibRoot: string): string => path.join(cibRoot, "engine/src/main/java");
const apiRoot = (cibRoot: string): string => path.join(engineJava(cibRoot), "org/cibseven/bpm/engine");
const implRoot = (cibRoot: string): string => path.join(apiRoot(cibRoot), "impl");
const relTo = (cibRoot: string) => (file: string): string => path.relative(cibRoot, file).split(path.sep).join("/");
const javaFiles = (dir: string, skip?: string): string[] =>
  walk(dir, (p) => p.endsWith(".java") && (skip === undefined || !p.startsWith(skip + path.sep)));

const NAMESPACE_PREFIX: Readonly<Record<string, string>> = {
  "http://www.omg.org/spec/BPMN/20100524/DI": "bpmndi", "http://www.omg.org/spec/DD/20100524/DC": "dc",
  "http://www.omg.org/spec/DD/20100524/DI": "di", "http://www.w3.org/2001/XMLSchema-instance": "xsi",
};
/** The key's namespace prefix: `const` for a constant, the reading's `(none)`/`(any)`, else the namespace's prefix. */
function namespacePrefix(ns: string): string {
  if (ns === "") return "const";
  if (ns === "(none)" || ns === "(any)") return ns;
  if (ns === "http://www.camunda.com/fox") return "fox";
  if (ns.includes("camunda.org")) return "camunda";
  const prefix = NAMESPACE_PREFIX[ns];
  if (prefix === undefined) throw new Error(`d1: no key prefix for namespace ${ns}`);
  return prefix;
}

/**
 * d1: the names of XML attributes and elements the engine's BPMN parser reads, and the String constants of its
 * parsing sources. Scope: sources under impl/bpmn whose file name contains `Pars`, sources under impl/util/xml, and
 * every source importing `impl.util.xml.Element`. A name passed through a helper's parameter resolves at the helper's
 * call sites, a local variable to its assigned literals; an unresolved name keys as `?<expression>`.
 */
export function extractParse(cibRoot: string): Item[] {
  const rel = relTo(cibRoot);
  const impl = implRoot(cibRoot);
  const project = loadProject(javaFiles(engineJava(cibRoot)));
  const constants = makeConstants(project);
  const inScope = (u: Unit): boolean =>
    (u.file.startsWith(path.join(impl, "bpmn") + path.sep) && /Pars/u.test(path.basename(u.file))) ||
    u.file.startsWith(path.join(impl, "util/xml") + path.sep) ||
    [...u.imports.values()].includes("org.cibseven.bpm.engine.impl.util.xml.Element");
  const scope = project.units.filter(inScope).sort((a, b) => cmp(a.file, b.file));
  const lexed = new Map<Unit, Lexed>(scope.map((u) => [u, tokensOf(u.file)]));
  const lexOf = (u: Unit): Lexed => {
    const l = lexed.get(u);
    if (l === undefined) throw new Error(`d1: ${u.file} not lexed`);
    return l;
  };
  type Where = Readonly<{ t: TypeDecl | null; m: Method | null; enclosing: string }>;
  const whereOf = (u: Unit, idx: number): Where => {
    const t = flattenTypes(u.types).filter((x) => idx >= x.bodyStart && idx <= x.bodyEnd)
      .sort((a, b) => b.bodyStart - a.bodyStart)[0];
    if (!t) return { t: null, m: null, enclosing: "<outside type>" };
    const m = enclosingMethod(t, idx);
    return { t, m, enclosing: `${t.qname}.${m ? m.name : "<field-init>"}` };
  };
  type Call = Readonly<{ u: Unit; i: number; args: [number, number][] }>;
  const calls = new Map<string, Call[]>();
  for (const u of scope) {
    const { toks, pair } = lexOf(u);
    const declared = new Set(flattenTypes(u.types).flatMap((t) => t.methods.map((m) => m.nameIdx)));
    for (let i = 1; i < toks.length - 1; i++) {
      const x = tokAt(toks, i);
      if (x.k !== "id" || !isP(tokAt(toks, i + 1), "(") || declared.has(i)) continue;
      calls.set(x.v, [...(calls.get(x.v) ?? []), { u, i, args: splitArgs(toks, pair, i + 2, pairAt(pair, i + 1)) }]);
    }
  }
  type Name = { value: string; site?: { u: Unit; line: number }; callerEnclosing?: string };
  const resolveNames = (u: Unit, a: number, b: number, w: Where, depth = 0): Name[] => {
    const { toks, pair } = lexOf(u);
    const t = (k: number): Tok => tokAt(toks, k);
    const v = stringOf(constants.evalRange(toks, pair, a, b, w.t));
    if (v !== null) return [{ value: v }];
    const m = w.m;
    if (depth < 6 && b - a === 1 && t(a).k === "id" && m) {
      const pIdx = m.params.findIndex((p) => p.name === t(a).v);
      if (pIdx >= 0) {
        const all = (calls.get(m.name) ?? []).filter((c) => c.args.length === m.params.length);
        const same = all.filter((c) => c.u === u);
        const out: Name[] = [];
        for (const c of same.length ? same : all) {
          const [x, y] = c.args[pIdx] ?? [0, 0];
          const cw = whereOf(c.u, c.i);
          const ctoks = lexOf(c.u).toks;
          for (const r of resolveNames(c.u, x, y, cw, depth + 1)) {
            out.push({ value: r.value, site: r.site ?? { u: c.u, line: tokAt(ctoks, c.i).line }, callerEnclosing: cw.enclosing });
          }
        }
        if (out.length) return out;
      }
    }
    if (b - a === 1 && t(a).k === "id" && m && m.bodyStart >= 0) {
      const out: Name[] = [];
      const local = t(a).v;
      for (let j = m.bodyStart; j < m.bodyEnd; j++) {
        if (!(isId(t(j), local) && isP(t(j + 1), "=") && !isP(t(j + 2), "=") && !isP(t(j - 1), "."))) continue;
        let e = j + 2;
        while (e < m.bodyEnd && !isP(t(e), ";")) { if (isP(t(e), "(") || isP(t(e), "{") || isP(t(e), "[")) e = pairAt(pair, e); e++; }
        const lit = stringOf(constants.evalRange(toks, pair, j + 2, e, w.t));
        if (lit !== null) out.push({ value: lit, site: { u, line: t(j).line }, callerEnclosing: w.enclosing });
      }
      if (out.length) return out;
    }
    return [{ value: `?${joinToks(toks, a, b)}` }];
  };

  type Read = Readonly<{ name: string; ns: string; how: string; source: string; enclosing: string }>;
  const reads: Read[] = [];
  const elementApi = path.join(impl, "util/xml/Element.java");
  const camundaNs = ((): string => {
    const v = constants.lookup("BpmnParse.CAMUNDA_BPMN_EXTENSIONS_NS", null);
    return v !== null && "ns" in v ? v.ns.join(" | ") : "?camunda";
  })();
  const READERS = new Set(["attribute", "attributeNS", "element", "elements", "elementNS", "elementsNS", "findCamundaExtensionElement"]);
  const CMP = new Set(["equals", "equalsIgnoreCase", "contains", "startsWith", "endsWith", "matches"]);
  const PASS = new Set(["toLowerCase", "toUpperCase", "trim"]);
  for (const u of scope) {
    const { toks, pair } = lexOf(u);
    const t = (k: number): Tok => tokAt(toks, k);
    const src = (line: number, uu: Unit = u): string => `${rel(uu.file)}:${line}`;
    const nsOf = (a: number, b: number, ctx: TypeDecl | null): string => {
      const v = constants.evalRange(toks, pair, a, b, ctx);
      return v !== null && "ns" in v ? v.ns.join(" | ") : v !== null ? v.s : `?${joinToks(toks, a, b)}`;
    };
    const push = (a: number, b: number, w: Where, ns: string, how: string, line: number): void => {
      for (const r of resolveNames(u, a, b, w)) {
        reads.push(r.site
          ? { name: r.value, ns, how, source: src(r.site.line, r.site.u), enclosing: `${w.enclosing} <- ${r.callerEnclosing ?? ""}` }
          : { name: r.value, ns, how, source: src(line), enclosing: w.enclosing });
      }
    };
    for (const type of flattenTypes(u.types)) {
      for (const f of type.fields) {
        if (!(f.mods.has("static") && f.mods.has("final") && f.initStart >= 0 && /^(?:java\.lang\.)?String$/u.test(f.type))) continue;
        const v = stringOf(constants.evalRange(toks, pair, f.initStart, f.initEnd, type));
        if (v !== null) reads.push({ name: v, ns: "", how: `constant:${f.name}`, source: src(f.line), enclosing: type.qname });
      }
    }
    for (let i = 0; i < toks.length; i++) {
      const x = t(i);
      // Element.java is the matching API itself, not a reader of document names.
      if (x.k !== "id" || u.file === elementApi) continue;
      const isCall = isP(t(i + 1), "(") && (isP(t(i - 1), ".") ||
        (x.v === "findCamundaExtensionElement" && !(t(i - 1).k === "id" && t(i - 1).v !== "return")));
      if (READERS.has(x.v) && isCall) {
        const open = i + 1;
        const args = splitArgs(toks, pair, open + 1, pairAt(pair, open));
        if (args.length === 0) continue;
        const w = whereOf(u, i);
        let arg: [number, number] | undefined;
        let ns: string;
        if (x.v === "attribute") { arg = args[0]; ns = "(none)"; }
        else if (x.v === "element" || x.v === "elements") { arg = args[0]; ns = "(any)"; }
        else if (x.v === "findCamundaExtensionElement") { arg = args[1]; ns = camundaNs; }
        else { const nsArg = args[0]; arg = args[1]; ns = nsArg ? nsOf(nsArg[0], nsArg[1], w.t) : ""; }
        if (arg === undefined) continue;
        push(arg[0], arg[1], w, ns, x.v, x.line);
        continue;
      }
      if (x.v === "getTagName" && isP(t(i + 1), "(") && isP(t(i + 2), ")") && isP(t(i - 1), ".")) {
        const w = whereOf(u, i);
        const emit = (a: number, b: number, how: string, line: number): void => push(a, b, w, "(any)", `getTagName.${how}`, line);
        let used = false;
        if (isP(t(i + 3), ".") && t(i + 4).k === "id" && CMP.has(t(i + 4).v) && isP(t(i + 5), "(")) {
          for (const [a, b] of splitArgs(toks, pair, i + 6, pairAt(pair, i + 5))) emit(a, b, t(i + 4).v, t(i + 4).line);
          used = true;
        }
        let open = i - 1;
        while (open > 0 && !(isP(t(open), "(") && pairAt(pair, open) > i)) open--;
        if (!used && isP(t(open), "(") && pairAt(pair, open) === i + 3 && isId(t(open - 1)) && CMP.has(t(open - 1).v) && isP(t(open - 2), ".")) {
          const how = t(open - 1).v;
          let a = open - 3;
          if (isP(t(a), ")")) {
            for (const [p, q] of splitArgs(toks, pair, pairAt(pair, a) + 1, a)) emit(p, q, how, t(open - 1).line);
          } else if (t(a).k === "str") emit(a, a + 1, how, t(a).line);
          else {
            const end = a + 1;
            while (a > 0 && (t(a - 1).k === "id" || isP(t(a - 1), "."))) a--;
            emit(a, end, how, t(a).line);
          }
          used = true;
        }
        if (!used) {
          let k = i - 2;
          while (k > 0 && t(k).k === "id" && isP(t(k - 1), ".")) k -= 2;
          const m = w.m;
          if (isP(t(k - 1), "=") && t(k - 2).k === "id" && m && m.bodyStart >= 0) {
            const local = t(k - 2).v;
            for (let j = m.bodyStart; j < m.bodyEnd; j++) {
              if (!(isId(t(j), local) && isP(t(j + 1), "."))) continue;
              let c = j + 2;
              if (t(c).k === "id" && PASS.has(t(c).v) && isP(t(c + 1), "(") && isP(t(c + 2), ")") && isP(t(c + 3), ".")) c += 4;
              if (t(c).k === "id" && CMP.has(t(c).v) && isP(t(c + 1), "(")) {
                for (const [a, b] of splitArgs(toks, pair, c + 2, pairAt(pair, c + 1))) emit(a, b, `${t(c).v}[via ${local}]`, t(c).line);
              }
            }
          }
        }
      }
    }
  }
  // A key that several reads share is told apart by its source line.
  const base = reads.map((r) => `${namespacePrefix(r.ns)}:${r.name}@${r.how}#${r.enclosing.replaceAll(" <- ", "<-")}`);
  const count = new Map<string, number>();
  for (const k of base) count.set(k, (count.get(k) ?? 0) + 1);
  return reads.map((r, i) => {
    const k = base[i] ?? "";
    return { key: (count.get(k) ?? 0) > 1 ? `${k}:${r.source.split(":").at(-1) ?? ""}` : k, source: r.source };
  });
}

/**
 * d2: the persisted state of the runtime entities: the declared non-static fields, the `getPersistentState` keys and
 * the superclass of the named entities, of every persistence entity class declaring `getPersistentState`, of their
 * superclasses, and of every `JobHandlerConfiguration`.
 */
export function extractState(cibRoot: string): Item[] {
  const rel = relTo(cibRoot);
  const ENTITY_PKG = "org.cibseven.bpm.engine.impl.persistence.entity";
  const CORE = new Set(["ExecutionEntity", "JobEntity", "AcquirableJobEntity", "MessageEntity", "TimerEntity", "EverLivingJobEntity",
    "IncidentEntity", "EventSubscriptionEntity", "TaskEntity", "ExternalTaskEntity", "VariableInstanceEntity", "JobDefinitionEntity"]);
  const project = loadProject(javaFiles(engineJava(cibRoot)));
  const targets = new Map<TypeDecl, boolean>();
  for (const t of project.types) {
    if (t.unit.package === ENTITY_PKG && !t.outer && t.kind === "class") {
      if (CORE.has(t.name)) targets.set(t, true);
      else if (t.methods.some((m) => m.name === "getPersistentState")) targets.set(t, false);
    }
  }
  for (const [t, core] of [...targets]) {
    if (!core) continue;
    for (let cur = t; ;) {
      const ext = cur.ext[0];
      const sup = cur.kind === "class" && ext ? resolveType(project, ext.name, cur) : null;
      if (!sup || sup.kind !== "class") break;
      if (!targets.has(sup)) targets.set(sup, false);
      cur = sup;
    }
  }
  for (const t of project.types) {
    if (t.name !== "JobHandlerConfiguration" && hasAncestor(project, t, "JobHandlerConfiguration")) targets.set(t, false);
  }
  const items: Item[] = [];
  for (const t of targets.keys()) {
    const at = (line: number): string => `${rel(t.file)}:${line}`;
    if (t.ext[0] && t.kind === "class") items.push({ key: `${t.qname}.<extends>#extends`, source: at(t.line) });
    for (const f of t.fields) if (!f.mods.has("static")) items.push({ key: `${t.qname}.${f.name}`, source: at(f.line) });
    for (const m of t.methods.filter((x) => x.name === "getPersistentState" && x.bodyStart >= 0)) {
      const { toks, pair } = tokensOf(t.file);
      const k = (i: number): Tok => tokAt(toks, i);
      let depth = 0;
      for (let i = m.bodyStart; i < m.bodyEnd; i++) {
        const x = k(i);
        if (isP(x, "{")) depth++;
        else if (isP(x, "}")) depth--;
        else if (isId(x, "super") && isP(k(i + 1), ".") && isId(k(i + 2), "getPersistentState")) {
          items.push({ key: `${t.qname}.<super.getPersistentState>#state-super`, source: at(x.line) });
        } else if (x.k === "id" && isP(k(i + 1), ".") && isId(k(i + 2), "put") && isP(k(i + 3), "(") && k(i + 4).k === "str" && isP(k(i + 5), ",")) {
          const prev = k(i - 1);
          const conditional = depth > 0 || (isP(prev, ")") && isId(k(pairAt(pair, i - 1) - 1), "if")) || isId(prev, "else");
          items.push({ key: `${t.qname}.${k(i + 4).v}#${conditional ? "state-key-conditional" : "state-key"}`, source: at(x.line) });
        }
      }
    }
  }
  return items;
}

/**
 * d3: the job handlers by TYPE, the PVM atomic operations (constants, classes, the deprecated aliases and every
 * referenced name), the event and incident handlers by the type they return, the job failure path, the job and
 * subscription declarations with their fields, and the CMMN operations.
 */
export function extractJobs(cibRoot: string): Item[] {
  const rel = relTo(cibRoot);
  const impl = implRoot(cibRoot);
  const files = javaFiles(engineJava(cibRoot));
  const project = loadProject(files);
  const constants = makeConstants(project);
  const items: Item[] = [];
  const add = (kind: string, name: string, t: TypeDecl, line: number): void => {
    items.push({ key: `${kind}:${name || t.qname}`, source: `${rel(t.file)}:${line}` });
  };
  const find = (name: string, pkgSuffix: string): TypeDecl => {
    const t = project.types.find((x) => x.name === name && x.unit.package.endsWith(pkgSuffix));
    if (!t) throw new Error(`d3: ${name} not found`);
    return t;
  };
  const superclassOf = (t: TypeDecl): TypeDecl | null => {
    const ext = t.ext[0];
    return t.kind === "class" && ext ? resolveType(project, ext.name, t) : null;
  };
  const returnExpr = (t: TypeDecl, getter: string): { c: TypeDecl; a: number; b: number } | null => {
    for (let c: TypeDecl | null = t; c; c = superclassOf(c)) {
      const m = c.methods.find((x) => x.name === getter && x.params.length === 0 && x.bodyStart >= 0);
      if (!m) continue;
      const { toks } = tokensOf(c.file);
      for (let i = m.bodyStart; i < m.bodyEnd; i++) {
        if (!isId(tokAt(toks, i), "return")) continue;
        let e = i + 1;
        while (!isP(tokAt(toks, e), ";")) e++;
        return { c, a: i + 1, b: e };
      }
    }
    return null;
  };
  const pvm = find("PvmAtomicOperation", "pvm.runtime.operation");
  const legacy = find("AtomicOperation", "pvm.runtime");
  const pvmNames = new Set(pvm.fields.filter((f) => f.initStart >= 0).map((f) => f.name));
  const inheritFiles = new Set(project.types.filter((t) => t !== pvm && t !== legacy &&
    (hasAncestor(project, t, "PvmAtomicOperation") || hasAncestor(project, t, "AtomicOperation"))).map((t) => t.file));
  const defFiles = new Set([path.join(impl, "pvm/runtime/AtomicOperation.java"), path.join(impl, "pvm/runtime/operation/PvmAtomicOperation.java")]);

  type Site = Readonly<{ file: string; line: number; idx: number }>;
  const instantiated = new Map<string, Site[]>();
  const usage = new Map<string, { qualifier: string; name: string; first: Site }>();
  for (const file of files) {
    const { toks } = tokensOf(file);
    const t = (k: number): Tok => tokAt(toks, k);
    for (let i = 0; i < toks.length; i++) {
      const x = t(i);
      if (x.k !== "id") continue;
      if (x.v === "new") {
        let j = i + 1;
        let name = "";
        while (t(j).k === "id") { name = t(j).v; j++; if (isP(t(j), ".")) j++; else break; }
        if (name) instantiated.set(name, [...(instantiated.get(name) ?? []), { file, line: x.line, idx: i }]);
      } else {
        let qualifier: string | null = null;
        let name = "";
        if ((x.v === "PvmAtomicOperation" || x.v === "AtomicOperation") && isP(t(i + 1), ".") && t(i + 2).k === "id" &&
          /^[A-Z][A-Z0-9_]*$/u.test(t(i + 2).v) && !defFiles.has(file)) { qualifier = x.v; name = t(i + 2).v; }
        else if (inheritFiles.has(file) && pvmNames.has(x.v) && !isP(t(i - 1), ".") && !isP(t(i + 1), "=")) {
          qualifier = "PvmAtomicOperation"; name = x.v;
        }
        if (qualifier !== null && !usage.has(`${qualifier}.${name}`)) usage.set(`${qualifier}.${name}`, { qualifier, name, first: { file, line: x.line, idx: i } });
      }
    }
  }

  // Job handlers by the TYPE their getType() returns.
  for (const t of project.types) {
    if (t.name === "JobHandler" || !hasAncestor(project, t, "JobHandler")) continue;
    const abstract = t.kind !== "class" || t.mods.has("abstract");
    let value = "";
    if (!abstract) {
      const chain: TypeDecl[] = [t];
      for (let cur = t; cur.ext[0] && cur.kind === "class";) {
        const s = resolveType(project, cur.ext[0].name, cur);
        if (!s || chain.includes(s)) break;
        chain.push(s);
        cur = s;
      }
      for (const c of chain) {
        const m = c.methods.find((x) => x.name === "getType" && x.params.length === 0 && x.bodyStart >= 0);
        if (!m) continue;
        const { toks, pair } = tokensOf(c.file);
        let found = false;
        for (let i = m.bodyStart; i < m.bodyEnd && !found; i++) {
          if (!isId(tokAt(toks, i), "return")) continue;
          let e = i + 1;
          while (!isP(tokAt(toks, e), ";")) e++;
          value = stringOf(constants.evalRange(toks, pair, i + 1, e, c)) ?? "";
          found = true;
        }
        if (found) break;
      }
    }
    add("JobHandler", value, t, t.line);
  }

  // PVM atomic operations.
  const canonicalNameOf = (t: TypeDecl): string => {
    const r = returnExpr(t, "getCanonicalName");
    if (!r) return "";
    const { toks, pair } = tokensOf(r.c.file);
    return stringOf(constants.evalRange(toks, pair, r.a, r.b, r.c)) ?? "";
  };
  {
    const { toks } = tokensOf(pvm.file);
    for (const f of pvm.fields) {
      if (f.initStart < 0 || !isId(tokAt(toks, f.initStart), "new")) continue;
      pvmNames.add(f.name);
      add("PvmAtomicOperation.constant", f.name, pvm, f.line);
    }
  }
  for (const t of project.types) {
    if (t === pvm || t === legacy || !hasAncestor(project, t, "PvmAtomicOperation")) continue;
    items.push({ key: `PvmAtomicOperation.class:${t.qname}`, source: `${rel(t.file)}:${t.line}` });
  }
  for (const f of legacy.fields) if (f.initStart >= 0) add("AtomicOperation.alias", f.name, legacy, f.line);
  for (const u of usage.values()) items.push({ key: `AtomicOperation.usage:${u.name}`, source: `${rel(u.first.file)}:${u.first.line}` });

  // Event and incident handlers by the type their getter returns: a constant, or the constructor-fed field it returns.
  const typeAt = (file: string, idx: number): TypeDecl | null => {
    let best: TypeDecl | null = null;
    for (const t of project.types) if (t.file === file && idx >= t.bodyStart && idx <= t.bodyEnd && (!best || t.bodyStart > best.bodyStart)) best = t;
    return best;
  };
  const ctorsOf = (t: TypeDecl): Method[] => t.methods.filter((m) => m.name === t.name && m.ret === "" && m.bodyStart >= 0);
  const objectName = (ref: string): string | null => {
    const parts = ref.split(".");
    if (parts.length < 2) return null;
    const cands = constants.table.get(`${parts[parts.length - 2] ?? ""}.${parts[parts.length - 1] ?? ""}`);
    const f = cands?.length === 1 ? cands[0] : undefined;
    if (!f) return null;
    const { toks, pair } = tokensOf(f.rec.file);
    if (!isId(tokAt(toks, f.initStart), "new") || !isP(tokAt(toks, f.initStart + 2), "(")) return null;
    const first = splitArgs(toks, pair, f.initStart + 3, pairAt(pair, f.initStart + 2))[0];
    return first ? stringOf(constants.evalRange(toks, pair, first[0], first[1], f.rec)) : null;
  };
  type Bind = ReadonlyMap<string, string | null> | null;
  const strValue = (toks: readonly Tok[], pair: Int32Array, a: number, b: number, ctx: TypeDecl | null, bind: Bind): string | null => {
    const t = (k: number): Tok => tokAt(toks, k);
    if (b - a === 1 && t(a).k === "id" && bind && bind.has(t(a).v)) return bind.get(t(a).v) ?? null;
    let e = b;
    if (b - a >= 5 && isP(t(b - 1), ")") && isP(t(b - 2), "(") && isId(t(b - 3), "name") && isP(t(b - 4), ".")) e = b - 4;
    if (e <= a) return null;
    const v = stringOf(constants.evalRange(toks, pair, a, e, ctx));
    if (v !== null) return v;
    let ref = "";
    for (let k = a; k < e; k++) { if (t(k).k === "id" || isP(t(k), ".")) ref += t(k).v; else return null; }
    return objectName(ref);
  };
  /** `field`'s value when `cls` is built from `argVals`, undefined when no constructor of the chain assigns it. */
  const ctorEval = (cls: TypeDecl | null, argVals: readonly (string | null)[], field: string, depth = 0): string | null | undefined => {
    if (!cls || depth > 8) return undefined;
    const ctors = ctorsOf(cls);
    const parent = superclassOf(cls);
    const ctor = ctors.find((m) => m.params.length === argVals.length);
    if (!ctor) return ctors.length ? null : (parent ? ctorEval(parent, [], field, depth + 1) : undefined);
    const bind = new Map(ctor.params.map((p, i) => [p.name, argVals[i] ?? null]));
    const { toks, pair } = tokensOf(cls.file);
    const t = (k: number): Tok => tokAt(toks, k);
    let result: string | null | undefined;
    let sawSuper = false;
    for (let i = ctor.bodyStart; i < ctor.bodyEnd; i++) {
      if (isId(t(i), "super") && isP(t(i + 1), "(")) {
        sawSuper = true;
        const vals = splitArgs(toks, pair, i + 2, pairAt(pair, i + 1)).map(([x, y]) => strValue(toks, pair, x, y, cls, bind));
        const r = ctorEval(parent, vals, field, depth + 1);
        if (r !== undefined) result = r;
        i = pairAt(pair, i + 1);
      } else if ((isId(t(i), "this") && isP(t(i + 1), ".") && isId(t(i + 2), field) && isP(t(i + 3), "=")) ||
        (isId(t(i), field) && isP(t(i + 1), "=") && !isP(t(i - 1), "."))) {
        const a = isId(t(i), "this") ? i + 4 : i + 2;
        let e = a;
        while (!isP(t(e), ";")) e++;
        result = strValue(toks, pair, a, e, cls, bind);
        i = e;
      }
    }
    if (!sawSuper && parent) { const r = ctorEval(parent, [], field, depth + 1); if (r !== undefined && result === undefined) result = r; }
    return result;
  };
  type NewSite = Site & Readonly<{ toks: readonly Tok[]; pair: Int32Array; holder: TypeDecl | null; args: [number, number][] }>;
  const sitesOf = (t: TypeDecl): NewSite[] => {
    const out: NewSite[] = [];
    for (const s of instantiated.get(t.name) ?? []) {
      const { toks, pair } = tokensOf(s.file);
      const k = (i: number): Tok => tokAt(toks, i);
      let j = s.idx + 1;
      while (k(j).k === "id") { j++; if (isP(k(j), ".")) j++; else break; }
      if (isP(k(j), "<")) { let d = 0; do { if (isP(k(j), "<")) d++; else if (isP(k(j), ">")) d--; j++; } while (d > 0 && k(j).k !== "eof"); }
      if (!isP(k(j), "(") || isP(k(pairAt(pair, j) + 1), "{")) continue;
      const holder = typeAt(s.file, s.idx);
      if ((project.bySimple.get(t.name) ?? []).length > 1 && resolveType(project, t.name, holder) !== t) continue;
      out.push({ ...s, toks, pair, holder, args: splitArgs(toks, pair, j + 1, pairAt(pair, j)) });
    }
    return out.sort((a, b) => cmp(a.file, b.file) || a.line - b.line);
  };
  const viaCallers = (site: NewSite, x: number, y: number): string[] | null => {
    const { toks, pair } = site;
    const k = (i: number): Tok => tokAt(toks, i);
    if (y - x !== 1 || k(x).k !== "id" || !site.holder) return null;
    const m = enclosingMethod(site.holder, site.idx);
    const p = m ? m.params.findIndex((q) => q.name === k(x).v) : -1;
    if (!m || p < 0) return null;
    const vals = new Set<string>();
    for (let i = 0; i < toks.length; i++) {
      if (!isId(k(i), m.name) || !isP(k(i + 1), "(") || i === m.nameIdx || isP(k(i - 1), ".") || isId(k(i - 1), "new")) continue;
      const args = splitArgs(toks, pair, i + 2, pairAt(pair, i + 1));
      const arg = args[p];
      if (args.length !== m.params.length || !arg) continue;
      const v = strValue(toks, pair, arg[0], arg[1], typeAt(site.file, i), null);
      if (typeof v !== "string") return null;
      vals.add(v);
    }
    return vals.size ? [...vals] : null;
  };
  const ctorValues = (t: TypeDecl, field: string): string[] => {
    const values = new Set<string>();
    const sites = sitesOf(t);
    for (const s of sites) {
      const alts = s.args.map(([x, y]) => {
        const v = strValue(s.toks, s.pair, x, y, s.holder, null);
        return v !== null ? [v] : (viaCallers(s, x, y) ?? [null]);
      });
      let combos: (string | null)[][] = [[]];
      for (const a of alts) combos = combos.flatMap((c) => a.map((v) => [...c, v]));
      for (const c of combos) { const r = ctorEval(t, c, field); if (typeof r === "string") values.add(r); }
    }
    if (sites.length === 0) {
      for (const c of ctorsOf(t)) { const r = ctorEval(t, c.params.map(() => null), field); if (typeof r === "string") values.add(r); }
    }
    return [...values].sort();
  };
  const getterValues = (t: TypeDecl, getter: string): string[] => {
    const r = returnExpr(t, getter);
    if (!r) return [];
    const { toks, pair } = tokensOf(r.c.file);
    const v = strValue(toks, pair, r.a, r.b, r.c, null);
    if (typeof v === "string") return [v];
    const fm = /^(?:this\.)?([A-Za-z_$][\w$]*)(?:\.name\(\))?$/u.exec(joinToks(toks, r.a, r.b));
    return fm?.[1] ? ctorValues(t, fm[1]) : [];
  };
  for (const [kind, getter] of [["EventHandler", "getEventHandlerType"], ["IncidentHandler", "getIncidentHandlerType"]] as const) {
    for (const t of project.types) {
      if (!hasAncestor(project, t, kind)) continue;
      const abstract = t.kind !== "class" || t.mods.has("abstract");
      add(kind, abstract ? "" : getterValues(t, getter).join("|"), t, t.line);
    }
  }

  // The job failure and retry path.
  const FAIL_NAME = /^(FailedJob|DefaultJobRetry|JobFailure|RepeatingFailedJob|JobRetry|FoxJobRetry|.*JobRetryCmd$|.*FailedJob.*)/u;
  const FAIL_IFACES = ["FailedJobCommandFactory", "CommandContextListener", "TransactionListener"];
  for (const t of project.types) {
    if (FAIL_NAME.test(t.name) || (rel(t.file).includes("/impl/jobexecutor/") && FAIL_IFACES.some((i) => hasAncestor(project, t, i)))) {
      add("FailurePath", "", t, t.line);
    }
  }

  // Job and event-subscription declarations, with their declared fields.
  for (const [kind, base] of [["JobDeclaration", "JobDeclaration"], ["SubscriptionDeclaration", "EventSubscriptionDeclaration"]] as const) {
    for (const t of project.types) {
      if (!(t.name === base && t.kind === "class") && !hasAncestor(project, t, base)) continue;
      add(kind, "", t, t.line);
      for (const f of t.fields) items.push({ key: `JobDeclaration.field:${t.qname}.${f.name}`, source: `${rel(t.file)}:${f.line}` });
    }
  }

  // CMMN operations, listed so that their exclusion is visible.
  const cmmn = find("CmmnAtomicOperation", "cmmn.operation");
  for (const t of project.types) {
    if (!rel(t.file).includes("/impl/cmmn/operation/")) continue;
    const op = t === cmmn || hasAncestor(project, t, "CmmnAtomicOperation") !== undefined;
    add("CmmnOperation", op && t.kind === "class" && !t.mods.has("abstract") ? canonicalNameOf(t) : "", t, t.line);
  }
  return items;
}

/** The public API interface slices: d4 (services and their builders), d4q (runtime queries), d4s (statistics). */
export type ApiSlice = "d4" | "d4q" | "d4s";
const QUERY_INTERFACES = ["ProcessInstanceQuery", "ExecutionQuery", "TaskQuery", "ExternalTaskQuery", "JobQuery", "IncidentQuery",
  "EventSubscriptionQuery", "VariableInstanceQuery", "ProcessDefinitionQuery", "DeploymentQuery", "Query", "ActivityInstance",
  "TransitionInstance", "ProcessElementInstance"];
const STATISTICS_INTERFACES = ["ActivityStatisticsQuery", "ProcessDefinitionStatisticsQuery", "DeploymentStatisticsQuery",
  "JobDefinitionQuery", "ActivityStatistics", "ProcessDefinitionStatistics", "DeploymentStatistics", "IncidentStatistics", "JobDefinition"];
const SERVICES = ["RuntimeService", "TaskService", "ManagementService", "ExternalTaskService", "HistoryService", "FormService",
  "RepositoryService", "DecisionService"];

/**
 * d4: the methods of the eight services and of every builder interface reached from them through a method's return
 * type or an `extends` clause's type arguments (a non-builder an included builder extends comes along); d4q and d4s:
 * the methods of their named interfaces. Inherited methods count under their declaring interface; `<extends>` items
 * are the inheritance edges.
 */
export function extractApi(cibRoot: string, slice: ApiSlice): Item[] {
  const rel = relTo(cibRoot);
  const project: Project = loadProject(javaFiles(apiRoot(cibRoot), implRoot(cibRoot)));
  const api = project.types.filter((t) => !t.outer && t.kind === "interface");
  const pick = (n: string): TypeDecl => {
    const hits = api.filter((t) => t.name === n);
    const only = hits.length === 1 ? hits[0] : undefined;
    if (!only) throw new Error(`${slice}: ${n} is ${hits.length} top-level interfaces`);
    return only;
  };
  let selected: TypeDecl[];
  if (slice === "d4") {
    const services = SERVICES.map((n) => {
      const t = pick(n);
      if (t.unit.package !== "org.cibseven.bpm.engine") throw new Error(`d4: ${n} outside org.cibseven.bpm.engine`);
      return t;
    });
    const included = new Set(services);
    const queue = [...services];
    const consider = (name: string, from: TypeDecl, viaExtends: boolean): void => {
      const t = resolveType(project, name, from);
      if (t && t.kind === "interface" && !t.outer && !included.has(t) && (viaExtends || /Builder$/u.test(t.name))) { included.add(t); queue.push(t); }
    };
    for (let t = queue.shift(); t !== undefined; t = queue.shift()) {
      for (const m of t.methods) if (m.iface) for (const id of m.ret.match(/[A-Za-z_$][\w$]*/gu) ?? []) if (/Builder$/u.test(id)) consider(id, t, false);
      for (const e of t.ext) { consider(e.name, t, true); for (const a of e.args) consider(a.name, t, false); }
    }
    selected = [...included];
  } else {
    selected = (slice === "d4q" ? QUERY_INTERFACES : STATISTICS_INTERFACES).map(pick);
  }
  const items: Item[] = [];
  for (const t of selected) {
    for (const e of t.ext) items.push({ key: `${t.name}.<extends>(${typeText(e)})`, source: `${rel(t.file)}:${t.line}` });
    for (const m of t.methods) {
      if (m.iface) items.push({ key: `${t.name}.${m.name}(${m.params.map((p) => p.type).join(", ")})`, source: `${rel(t.file)}:${m.line}` });
    }
  }
  return items;
}

/**
 * d5: every complex type, simple type, element, element reference, attribute and wildcard `Semantic.xsd` declares,
 * keyed `<kind>:<parent>/<name>`, the parent `(schema)` for a global declaration and `(anonymous in element X)` inside
 * an anonymous type.
 */
export function extractXsd(semanticXsd: string): Item[] {
  const scan = parseXmlElements(readFileSync(semanticXsd, "utf8"));
  const schema = scan.roots[0];
  if (scan.structurallyMalformed || scan.roots.length !== 1 || schema?.name !== "schema") throw new Error("d5: Semantic.xsd is not one xsd:schema");
  const items: Item[] = [];
  const add = (kind: string, parent: string, name: string): void => { items.push({ key: `${kind}:${parent}/${name}`, source: "Semantic.xsd" }); };
  const attr = (e: XmlElement, n: string): string | undefined => e.attributes[n];
  const visit = (children: readonly XmlElement[], parent: string): void => {
    for (const c of children) {
      const name = attr(c, "name");
      switch (c.name) {
        case "complexType":
          if (name) add("complexType", "(schema)", name);
          visit(c.children, name ?? parent);
          break;
        case "simpleType":
          if (name) add("simpleType", "(schema)", name);
          break;
        case "element": {
          const ref = attr(c, "ref");
          if (ref) { add("elementRef", parent, ref); break; }
          add("element", parent, name ?? "");
          const anon = c.children.find((d) => d.name === "complexType" || d.name === "simpleType");
          if (anon) visit([anon], `(anonymous in element ${name ?? ""})`);
          break;
        }
        case "attribute":
          add("attribute", parent, name ?? attr(c, "ref") ?? "");
          break;
        case "any":
        case "anyAttribute":
          add(c.name, parent, "*");
          break;
        default:
          visit(c.children, parent);
      }
    }
  };
  visit(schema.children, "(schema)");
  return items;
}
