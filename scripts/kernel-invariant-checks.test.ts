import assert from "node:assert/strict";
import { readdirSync, readFileSync } from "node:fs";
import { join, relative } from "node:path";
import { test } from "node:test";

/**
 * Guard 25 (docs/kernel/ARCHITECTURE-SPEC.md): every runtime invariant check of the Lean kernel is a row of the register
 * docs/kernel/INVARIANT-CHECK-REGISTER.md with its class, so a check resting on argued unreachability (hub class H8) is listed
 * when it lands and an unclassified or reachable one fails.
 *
 * Sites read: under Kernel/ outside Laws and Proofs, comments stripped, each `semanticFailure .invariant "<code>"`, and in
 * Kernel/Hooks.lean each `refuse "<code>"` (the hook defaults' helper). One register row per site: a (code, file) pair
 * occurring n times needs n rows. A computed code (Publish.lean, Step/Stale.lean) is registered with a leading `~` on its
 * code, which asks that the file holds a computed `.semanticFailure .invariant <expression>` site and the code
 * as a string literal; a file with such a site and no `~` row fails. Either form may qualify the constructor or the cause
 * (`Failure.semanticFailure`, `SemanticCause.invariant`) and is found however it is raised (`.error`, `Except.error`,
 * `throw`, a helper returning the failure); a match pattern that reads a failure (`| .semanticFailure .invariant _`)
 * is no site.
 */

const root = join(import.meta.dirname, "..");
const registerPath = "docs/kernel/INVARIANT-CHECK-REGISTER.md";
const classes = new Set(["P", "O", "S", "X"]);

interface Row { readonly code: string; readonly file: string; readonly cls: string; readonly evidence: string }
interface Input {
  readonly lean: ReadonlyMap<string, string>;
  readonly typescript: string;
  readonly register: string;
}

/** Blank out `--` and `/- -/` comments, keeping newlines, so a comment never counts as a site. */
export const stripComments = (text: string): string => {
  let out = "";
  let i = 0;
  while (i < text.length) {
    if (text[i] === '"') {
      let j = i + 1;
      while (j < text.length && text[j] !== '"') j += text[j] === "\\" ? 2 : 1;
      out += text.slice(i, j + 1);
      i = j + 1;
    } else if (text.startsWith("/-", i)) {
      let depth = 1;
      let j = i + 2;
      while (j < text.length && depth > 0) {
        if (text.startsWith("/-", j)) { depth++; j += 2; } else if (text.startsWith("-/", j)) { depth--; j += 2; } else j++;
      }
      out += text.slice(i, j).replace(/[^\n]/g, " ");
      i = j;
    } else if (text.startsWith("--", i)) {
      let j = i;
      while (j < text.length && text[j] !== "\n") j++;
      out += " ".repeat(j - i);
      i = j;
    } else out += text[i++];
  }
  return out;
};

const isSiteFile = (file: string): boolean => !/^Kernel\/(Laws|Proofs)\//.test(file);

/** The invariant failure, its constructor and cause bare or qualified; group 1 is a literal code, if the code is one. */
const invariantFailure = /(?<![\w])(?:(?:\w+\.)*\w+\.|\.)semanticFailure\s+(?:(?:\w+\.)*\w+\.|\.)invariant\s+(?:"([^"]+)"|(?=[^"\s]))/g;

export const sitesOf = (lean: ReadonlyMap<string, string>): { literal: string[]; computedFiles: Set<string> } => {
  const literal: string[] = [];
  const computedFiles = new Set<string>();
  for (const [file, raw] of lean) {
    if (!isSiteFile(file)) continue;
    const text = stripComments(raw);
    if (file === "Kernel/Hooks.lean") for (const m of text.matchAll(/\brefuse\s+"([^"]+)"/g)) literal.push(`${m[1]}\t${file}`);
    for (const m of text.matchAll(invariantFailure)) {
      if (m[1] !== undefined) {
        literal.push(`${m[1]}\t${file}`);
        continue;
      }
      const before = text.slice(text.lastIndexOf("\n", m.index) + 1, m.index);
      if (/^\s*def\s+refuse\b/.test(before) || /^\s*\|(?:(?!=>).)*$/.test(before)) continue;
      computedFiles.add(file);
    }
  }
  return { literal, computedFiles };
};

const unescapedCells = (line: string): string[] => line.replace(/^\s*\|/, "").replace(/\|\s*$/, "").split(/(?<!\\)\|/).map((c) => c.trim());

export const parseRegister = (text: string): Row[] => {
  const rows: Row[] = [];
  for (const line of text.split("\n")) {
    if (!line.startsWith("| `")) continue;
    const cells = unescapedCells(line);
    assert.equal(cells.length, 8, `a register row has eight cells: ${line.slice(0, 80)}`);
    const unquote = (c: string): string => c.replace(/^`|`$/g, "");
    rows.push({ code: unquote(cells[0]!), file: unquote(cells[1]!), cls: cells[3]!, evidence: cells[4]! });
  }
  return rows;
};

/** Full names of the `theorem` and `lemma` declarations, namespaces resolved from `namespace` and `end` lines. */
export const declaredTheorems = (lean: ReadonlyMap<string, string>): string[] => {
  const names: string[] = [];
  for (const raw of lean.values()) {
    const stack: { name: string; segments: number }[] = [];
    let prefix: string[] = [];
    for (const line of stripComments(raw).split("\n")) {
      const ns = /^\s*namespace\s+([\w.]+)/.exec(line);
      if (ns) { const segments = ns[1]!.split("."); stack.push({ name: ns[1]!, segments: segments.length }); prefix = [...prefix, ...segments]; continue; }
      if (/^\s*section\b/.test(line)) { stack.push({ name: "", segments: 0 }); continue; }
      const end = /^end(?:\s+([\w.]+))?\s*$/.exec(line);
      if (end && stack.length > 0) { const top = stack.pop()!; prefix = prefix.slice(0, prefix.length - top.segments); continue; }
      const decl = /^\s*(?:(?:@\[[^\]]*\]|private|protected|nonrec)\s+)*(?:theorem|lemma)\s+([\w.'?!]+)/.exec(line);
      if (decl) names.push([...prefix, decl[1]!].join("."));
    }
  }
  return names;
};

const theoremNamesOf = (evidence: string): string[] | undefined => {
  const m = /^theorem\s+((?:`[^`]+`(?:,\s*)?)+):/.exec(evidence);
  return m ? [...m[1]!.matchAll(/`([^`]+)`/g)].map((x) => x[1]!) : undefined;
};

export const findings = (input: Input): string[] => {
  const out: string[] = [];
  const rows = parseRegister(input.register);
  const { literal, computedFiles } = sitesOf(input.lean);
  const sites = new Map<string, number>();
  for (const key of literal) sites.set(key, (sites.get(key) ?? 0) + 1);
  const listed = new Map<string, number>();
  const computedRowFiles = new Set<string>();
  for (const row of rows) {
    if (row.code.startsWith("~")) {
      const code = row.code.slice(1);
      computedRowFiles.add(row.file);
      if (!computedFiles.has(row.file)) out.push(`stale computed row ${code} in ${row.file}: the file has no computed invariant site`);
      else if (!input.lean.get(row.file)?.includes(`"${code}"`)) out.push(`stale computed row ${code} in ${row.file}: the code is no literal there`);
    } else {
      const key = `${row.code}\t${row.file}`;
      listed.set(key, (listed.get(key) ?? 0) + 1);
    }
    if (row.cls === "R") out.push(`reachable check ${row.code} in ${row.file} (class R is never allowed)`);
    else if (!classes.has(row.cls)) out.push(`bad class "${row.cls}" for ${row.code} in ${row.file}`);
  }
  for (const [key, n] of sites) {
    const [code, file] = key.split("\t");
    const have = listed.get(key) ?? 0;
    if (have < n) out.push(`unregistered site: ${code} in ${file} (${n} sites, ${have} rows)`);
  }
  for (const [key, have] of listed) {
    const [code, file] = key.split("\t");
    const n = sites.get(key) ?? 0;
    if (have > n) out.push(`stale row: ${code} in ${file} (${n} sites, ${have} rows)`);
  }
  for (const file of computedFiles) {
    if (file !== "Kernel/Hooks.lean" && !computedRowFiles.has(file)) out.push(`computed invariant site in ${file} has no ~ row`);
  }
  const theorems = declaredTheorems(input.lean);
  for (const row of rows.filter((r) => r.cls === "P")) {
    const named = theoremNamesOf(row.evidence);
    if (named === undefined && !/^definitional:/.test(row.evidence)) out.push(`P row ${row.code} in ${row.file} names neither theorems nor "definitional:"`);
    for (const name of named ?? []) {
      if (!theorems.some((t) => t === name || t.endsWith(`.${name}`))) out.push(`P row ${row.code} names a missing theorem ${name}`);
    }
  }
  for (const row of rows) {
    const code = row.code.replace(/^~/, "");
    if (!input.typescript.includes(code) && !/\bno-ts:/.test(row.evidence)) out.push(`code ${code} (${row.file}) is absent from packages/kernel/src; name why with "no-ts:" in the evidence`);
  }
  return out;
};

const walk = (dir: string, suffix: string): string[] =>
  readdirSync(dir, { withFileTypes: true }).flatMap((e) => (e.isDirectory() ? walk(join(dir, e.name), suffix) : e.name.endsWith(suffix) ? [join(dir, e.name)] : []));

const readTree = (): Input => ({
  lean: new Map(walk(join(root, "Kernel"), ".lean").map((f) => [relative(root, f), readFileSync(f, "utf8")])),
  typescript: walk(join(root, "packages/kernel/src"), ".ts").map((f) => readFileSync(f, "utf8")).join("\n"),
  register: readFileSync(join(root, registerPath), "utf8"),
});

test("every runtime invariant check is registered with its class", () => {
  const input = readTree();
  assert.ok(sitesOf(input.lean).literal.length > 100, "the scan must find the kernel's invariant sites");
  assert.deepEqual(findings(input), []);
});

const row = (code: string, file: string, cls: string, evidence: string): string => `| \`${code}\` | \`${file}\` | def | ${cls} | ${evidence} | - | - | - |`;
const fixture = (register: string[], extra: Record<string, string> = {}): Input => ({
  lean: new Map([
    ["Kernel/A.lean", 'def a := .error (.semanticFailure .invariant "alpha")\n-- .semanticFailure .invariant "commented"\n'],
    ["Kernel/Laws/A.lean", 'namespace Laws\ntheorem alpha_never : True := trivial\nend Laws\ntheorem x (h : f = .semanticFailure .invariant "alpha") : True := trivial\n'],
    ...Object.entries(extra),
  ]),
  typescript: 'const c = "alpha";',
  register: register.join("\n"),
});
const good = row("alpha", "Kernel/A.lean", "P", "theorem `Laws.alpha_never`: unreachable");

test("guard 25 sees what it must: a seeded violation of each kind is reported, a clean register is not", () => {
  assert.deepEqual(findings(fixture([good])), []);
  assert.match(findings(fixture([]))[0]!, /unregistered site: alpha/);
  assert.match(findings(fixture([good, row("beta", "Kernel/A.lean", "O", "x")])).join("\n"), /stale row: beta/);
  assert.match(findings(fixture([row("alpha", "Kernel/A.lean", "Q", "x")])).join("\n"), /bad class "Q"/);
  assert.match(findings(fixture([row("alpha", "Kernel/A.lean", "R", "x")])).join("\n"), /class R is never allowed/);
  assert.match(findings(fixture([row("alpha", "Kernel/A.lean", "P", "theorem `Laws.alpha_gone`: x")])).join("\n"), /missing theorem Laws\.alpha_gone/);
  assert.match(findings(fixture([row("alpha", "Kernel/A.lean", "P", "unproved")])).join("\n"), /names neither theorems/);
  assert.match(findings(fixture([good, good])).join("\n"), /stale row: alpha/);
  assert.match(findings({ ...fixture([good]), typescript: "" }).join("\n"), /absent from packages\/kernel\/src/);
  const computed = { "Kernel/B.lean": 'def b := .error (.semanticFailure .invariant (f x))\ndef c := "beta"\n' };
  assert.match(findings(fixture([good], computed)).join("\n"), /no ~ row/);
  assert.deepEqual(findings(fixture([good, row("~beta", "Kernel/B.lean", "S", "no-ts: x")], computed)), []);
  assert.match(findings(fixture([good, row("~gamma", "Kernel/B.lean", "S", "no-ts: x")], computed)).join("\n"), /no literal there/);
  // A raising helper in the qualified form is a computed site, and a qualified literal is a site; a pattern reads.
  const helper = { "Kernel/C.lean": 'def stop (c : String) : Except Failure Nat := Except.error (Failure.semanticFailure .invariant c)\n' };
  assert.match(findings(fixture([good], helper)).join("\n"), /computed invariant site in Kernel\/C\.lean has no ~ row/);
  const thrown = { "Kernel/C.lean": 'def stop (c : String) : M Nat := throw (.semanticFailure SemanticCause.invariant c)\n' };
  assert.match(findings(fixture([good], thrown)).join("\n"), /computed invariant site in Kernel\/C\.lean has no ~ row/);
  const qualified = { "Kernel/C.lean": 'def d := Except.error (Kernel.Failure.semanticFailure .invariant "delta")\n' };
  assert.match(findings(fixture([good], qualified)).join("\n"), /unregistered site: delta in Kernel\/C\.lean/);
  const reads = { "Kernel/C.lean": 'def r : Failure → Bool\n  | .semanticFailure .invariant _ => true\n  | _ => false\n' };
  assert.deepEqual(findings(fixture([good], reads)), []);
});


test("the theorem scan resolves namespaces and ignores a commented declaration", () => {
  const lean = new Map([["Kernel/T.lean", "namespace A\nnamespace B\ntheorem t1 : True := trivial\nend B\nsection\nprivate theorem t2 : True := trivial\nend\n-- theorem t3\nend A\ntheorem t4 : True := trivial\n"]]);
  assert.deepEqual(declaredTheorems(lean), ["A.B.t1", "A.t2", "t4"]);
});
