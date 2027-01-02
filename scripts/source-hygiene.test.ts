import assert from "node:assert/strict";
import {
  execFileSync,
} from "node:child_process";
import {
  existsSync,
  mkdtempSync,
  readFileSync,
  rmSync,
  writeFileSync,
} from "node:fs";
import { tmpdir } from "node:os";
import { join, relative, resolve } from "node:path";
import { reservedNames } from "./sql-reserved-names.ts";
import { sqlParts, textOrders } from "./sql-text-orders.ts";
import { readWorktreeSource, readWorktreeSources } from "./worktree-source-read.ts";
import test from "node:test";

import { analyzeLeanSource, leanHeader } from "./lean-source-analysis.ts";
import {
  hardCeiling,
  headroomReportLines,
  isHandWrittenSourcePath,
  isJavaScriptSourcePath,
  isTypeScriptSourcePath,
  nonblankLines,
  sizeExceptionReportLines,
  sizeFindings,
} from "./source-measure.ts";
import {
  erasableSyntaxDiagnostics,
  generatedOutputImports,
} from "./harness-source-policy.ts";

const leanUmbrellaModules = [
  "Kernel.lean",
] as const;

test("the source-size ceiling matches the owner-approved limit", () => {
  assert.equal(hardCeiling, 1_200);
});

function worktreeFiles(worktree = "."): string[] {
  return execFileSync(
    "git",
    ["ls-files", "--cached", "--others", "--exclude-standard"],
    { cwd: worktree, encoding: "utf8" },
  ).split("\n");
}

function worktreeSourceFiles(worktree = "."): string[] {
  return presentSourceFiles(worktreeFiles(worktree), worktree);
}

function presentSourceFiles(
  paths: ReadonlyArray<string>,
  worktree = ".",
): string[] {
  return paths
    .filter(isHandWrittenSourcePath)
    .filter((path) => !path.includes("/dist/"))
    .filter((path) => existsSync(resolve(worktree, path)));
}

/**
 * Project-authored JavaScript modules, in enumeration order.
 *
 * There is no allowlist: every hand-written module in this repository is strict
 * TypeScript checked by a no-emit gate, so any `.js`, `.cjs`, or `.mjs` file is
 * an unchecked execution path regardless of its size or role.
 */
function javaScriptModules(files: ReadonlyArray<string>): string[] {
  return files.filter(isJavaScriptSourcePath);
}

function assessLeanUmbrella(path: string, source: string): string | null {
  const invalidLine = analyzeLeanSource(source).code
    .slice(leanHeader(source).endOffset)
    .split(/\r?\n/u)
    .map((line) => line.trim())
    .find((line) => line.length > 0);
  return invalidLine === undefined
    ? null
    : `${path}: import-only umbrella contains ${JSON.stringify(invalidLine)}`;
}

function directTypeScriptHarnessFiles(): string[] {
  const shownConfig: unknown = JSON.parse(
    execFileSync(
      "./node_modules/.bin/tsc",
      ["--showConfig", "-p", "tsconfig.harness.json"],
      { encoding: "utf8" },
    ),
  );
  if (
    shownConfig === null ||
    typeof shownConfig !== "object" ||
    !("files" in shownConfig) ||
    !Array.isArray(shownConfig.files) ||
    !shownConfig.files.every((path) => typeof path === "string")
  ) {
    throw new TypeError(
      "TypeScript --showConfig did not return a string file list",
    );
  }
  return shownConfig.files.filter((path) => !path.endsWith(".d.ts"));
}

/**
 * Shipped TypeScript: package, runner, and platform-package `src` trees, excluding build output.
 *
 * Narrower than the size measurement, which covers every hand-written file. Tests and scripts build
 * report text and fixture lines with separators, which is not an identity claim, so the
 * composite-key rule applies only where a value can become a durable key.
 */
function shippedTypeScriptFiles(): string[] {
  return worktreeSourceFiles().filter((path) =>
    isTypeScriptSourcePath(path) &&
    /^(?:(?:packages|runners)\/[^/]+|platform\/(?:apps|foundation|modules|workers)\/[^/]+|platform\/(?:contracts|ui-kit))\/src\//u.test(path)
  );
}

/**
 * Separator-delimited composite strings, which no composite identity may use.
 *
 * `path.join` is a different API and stays admissible, as does an empty separator: that is pure
 * concatenation and claims nothing about delimiting. A non-empty separator does make such a claim,
 * and in this project it is always false — the shared wire domain admits every Unicode scalar value,
 * so no character is reserved and one part can absorb the separator to forge another part's key.
 */
const separatorJoinPattern =
  /(?<!\bpath)\.join\(\s*(?!(?:""|''|``)\s*\))/u;
const separatorTemplatePattern =
  /`[^`\r\n]*\$\{[^}]+\}(?:\\u0000|\u0000)\$\{/u;

/**
 * Reports composite values built by joining parts on a separator.
 *
 * Two host schedulers shipped a durable timer key joined on `U+0000` under a comment asserting that
 * the separator made forgery impossible. It did not: `isWellFormedWireString` admits that scalar, so
 * moving the separator into an identifier produced a byte-identical key for two different committed
 * timers. A composite identity delimits structurally instead, for example as the JSON encoding of a tuple.
 */
function separatorComposites(path: string, source: string): string[] {
  return source
    .split(/\r?\n/u)
    .flatMap((line, index) =>
      separatorJoinPattern.test(line) || separatorTemplatePattern.test(line)
        ? [`${path}:${index + 1}`]
        : []
    );
}

test("the headroom report names only files near the ceiling, with their room left", () => {
  assert.deepEqual(
    headroomReportLines([
      { path: "far.ts", lines: 900 },
      { path: "near.lean", lines: hardCeiling - 10 },
      { path: "over.ts", lines: hardCeiling + 1 },
    ]),
    [`SOURCE_HEADROOM near.lean ${hardCeiling - 10}/${hardCeiling} nonblank, 10 lines before the ceiling`],
  );
});

test("a file above the ceiling passes only with a size-exception mark, and a mark below it is stale", () => {
  const body = (lines: number): string => "x\n".repeat(lines);
  const mark = "-- guard-exception(10): no owned contract boundary, the halves share private lemmas\n";
  assert.deepEqual(sizeFindings("over.lean", body(hardCeiling + 1)), [
    `over.lean: ${hardCeiling + 1} nonblank lines, above 1,200 without a guard-exception(10) mark`,
  ]);
  assert.deepEqual(sizeFindings("marked.lean", mark + body(hardCeiling + 5)), []);
  assert.deepEqual(sizeFindings("stale.ts", "// guard-exception(10): an import cycle between the two halves\n" + body(10)), [
    "stale.ts: guard-exception(10) on 11 nonblank lines, at or under 1,200; remove the mark",
  ]);
  assert.deepEqual(sizeFindings("bare.lean", "-- guard-exception(10): short\n" + body(hardCeiling)), [
    `bare.lean: ${hardCeiling + 1} nonblank lines, above 1,200 without a guard-exception(10) mark`,
  ]);
  assert.deepEqual(sizeFindings("quoted.ts", 'const s = "guard-exception(10): inside a string literal";\n' + body(hardCeiling)), [
    `quoted.ts: ${hardCeiling + 1} nonblank lines, above 1,200 without a guard-exception(10) mark`,
  ]);
  assert.deepEqual(sizeExceptionReportLines([{ path: "marked.lean", source: mark + body(hardCeiling + 5) }]), [
    `SOURCE_EXCEPTION marked.lean ${hardCeiling + 6} nonblank: no owned contract boundary, the halves share private lemmas`,
  ]);
});

test("source enumeration includes non-ignored files before commit", (context) => {
  const worktree = mkdtempSync(join(tmpdir(), "bpmn-lean-source-hygiene-"));
  context.after(() => rmSync(worktree, { force: true, recursive: true }));
  execFileSync("git", ["init", "--quiet"], { cwd: worktree });
  const pendingSource = "pending-probe.tsx";
  writeFileSync(join(worktree, pendingSource), "export {};\n", "utf8");

  assert.equal(worktreeSourceFiles(worktree).includes(pendingSource), true);
});

test("source enumeration excludes files deleted from the worktree", () => {
  const deletedSource = ".source-hygiene-deleted-probe.ts";
  assert.equal(existsSync(deletedSource), false);
  assert.deepEqual(
    presentSourceFiles([
      "scripts/source-hygiene.test.ts",
      deletedSource,
    ]),
    ["scripts/source-hygiene.test.ts"],
  );
});

test("the JavaScript-module policy admits no extension and no location", () => {
  assert.deepEqual(
    javaScriptModules([
      "packages/semantic-core/test/fixture.mjs",
      "platform/apps/web/src/fixture.jsx",
      "packages/semantic-core/test/fixture.ts",
      "scripts/harness.cjs",
      "scripts/harness.js",
      "scripts/harness.ts",
      "BpmnSemantics/Core.lean",
      "runners/cibseven/src/main/java/Runner.java",
    ]),
    [
      "packages/semantic-core/test/fixture.mjs",
      "platform/apps/web/src/fixture.jsx",
      "scripts/harness.cjs",
      "scripts/harness.js",
    ],
  );
});

test("no project-authored JavaScript module remains", () => {
  assert.deepEqual(
    javaScriptModules(worktreeSourceFiles()).sort(),
    [],
    "hand-written modules must be strict TypeScript covered by a no-emit gate; JavaScript has no reviewed exception",
  );
});

test("Lean umbrellas reject executable declarations", () => {
  assert.equal(
    assessLeanUmbrella(
      "Umbrella.lean",
      "import Example.Core\n\n/-! Public imports. -/\n",
    ),
    null,
  );
  assert.equal(
    assessLeanUmbrella(
      "Umbrella.lean",
      "import Example.Core\n\ndef hiddenDefinition := 1\n",
    ),
    'Umbrella.lean: import-only umbrella contains "def hiddenDefinition := 1"',
  );
  assert.equal(
    assessLeanUmbrella("Umbrella.lean", "module\n\npublic import Example.Core\nimport all Example.Laws\n"),
    null,
  );
});

test("direct TypeScript rejects syntax that Node cannot erase", (context) => {
  const directory = mkdtempSync(join(tmpdir(), "bpmn-lean-erasable-syntax-"));
  context.after(() => rmSync(directory, { force: true, recursive: true }));
  const pendingSource = join(directory, "pending-probe.ts");
  writeFileSync(
    pendingSource,
    "enum InvalidDirectSyntax { Value = 'value' }\n",
    "utf8",
  );

  assert.deepEqual(
    erasableSyntaxDiagnostics([pendingSource]),
    [
      `${relative(process.cwd(), pendingSource)}(1,6): error TS1294: This syntax is not allowed when 'erasableSyntaxOnly' is enabled.`,
    ],
  );
});

test("direct TypeScript syntax rejection is color-independent", (context) => {
  const directory = mkdtempSync(join(tmpdir(), "bpmn-lean-erasable-color-"));
  context.after(() => rmSync(directory, { force: true, recursive: true }));
  const pendingSource = join(directory, "pending-probe.ts");
  const colorEnvironment: NodeJS.ProcessEnv = {
    ...process.env,
    FORCE_COLOR: "3",
  };
  delete colorEnvironment.NO_COLOR;
  writeFileSync(
    pendingSource,
    "enum InvalidDirectSyntax { Value = 'value' }\n",
    "utf8",
  );

  assert.deepEqual(
    erasableSyntaxDiagnostics([pendingSource], colorEnvironment),
    [
      `${relative(process.cwd(), pendingSource)}(1,6): error TS1294: This syntax is not allowed when 'erasableSyntaxOnly' is enabled.`,
    ],
  );
});

test("the build-output policy separates static specifiers from runtime paths", () => {
  assert.deepEqual(
    generatedOutputImports(
      "probe.test.ts",
      [
        'import { helper } from "../dist/helper.js";',
        "import {",
        "  sequencing,",
        '} from "../dist/sequencing.js";',
        'export { law } from "./dist/law.js";',
        'import "@bpmn-lean/temporal-client/dist/side-effect.js";',
        'const late = await import("./dist/late.js");',
        'import { Ajv2020 } from "ajv/dist/2020.js";',
        'const bundle = new URL("../dist/workflows.js", import.meta.url);',
        'import { contract } from "@bpmn-lean/semantic-core";',
      ].join("\n"),
    ),
    [
      "probe.test.ts: ../dist/helper.js",
      "probe.test.ts: ../dist/sequencing.js",
      "probe.test.ts: ./dist/law.js",
      "probe.test.ts: @bpmn-lean/temporal-client/dist/side-effect.js",
      "probe.test.ts: ./dist/late.js",
    ],
  );
});

test("the harness type gate resolves no project build output", () => {
  assert.deepEqual(
    directTypeScriptHarnessFiles().flatMap((path) =>
      generatedOutputImports(path, readFileSync(path, "utf8")),
    ),
    [],
    "the harness gate must type-check from package sources alone; import the package entry point instead of its build output",
  );
});

test("direct TypeScript harnesses use only erasable syntax", () => {
  assert.deepEqual(
    erasableSyntaxDiagnostics(directTypeScriptHarnessFiles()),
    [],
    "Node executes harness TypeScript without a transform step",
  );
});

test("the composite-key policy separates delimiting claims from concatenation", () => {
  assert.deepEqual(
    separatorComposites(
      "probe.ts",
      [
        // The exact shipped defect, and the same shape with the other quotings.
        '  ].join("\\u0000");',
        "  ].join('-');",
        "  ].join(`:`);",
        "  return parts.join(separator);",
        '  const key = `${instanceId}\\u0000${elementId}\\u0000${activation}`;',
        // Admissible: concatenation claims no delimiter, and `path.join` is another API.
        '  ].join("");',
        "  ].join('');",
        "  ].join(``);",
        '  const absolute = path.join(projectRoot, relativePath);',
      ].join("\n"),
    ),
    ["probe.ts:1", "probe.ts:2", "probe.ts:3", "probe.ts:4", "probe.ts:5"],
  );
});

test("no shipped composite value is built with an unescaped separator", () => {
  assert.deepEqual(
    shippedTypeScriptFiles().flatMap((path) =>
      separatorComposites(path, readFileSync(path, "utf8")),
    ),
    [],
    "build a composite identity structurally (for example the JSON encoding of a tuple); no separator character is reserved in the shared wire domain",
  );
});

test("the order policy meets each way to sort by the text of a number, and no right statement", () => {
  const faults = [
    "SELECT sent_at::text FROM sent ORDER BY sent_at DESC LIMIT 1", "select x.ordinal::text as ordinal from x order by id, ordinal", "SELECT count(*)::text AS n FROM x GROUP BY id ORDER BY n DESC",
    "SELECT max(at)::text AS at FROM x ORDER BY at", "SELECT CAST(at AS text) AS at FROM x ORDER BY at", "SELECT CAST(at AS text) FROM x ORDER BY at", "SELECT at::varchar AS at FROM x ORDER BY at",
    "SELECT at::character varying(20) AS at FROM x ORDER BY at NULLS LAST", "SELECT id, at::text AS at FROM x ORDER BY lower(id), at", "SELECT id, at::text FROM x ORDER BY 2", "SELECT ${columns}, id FROM x ORDER BY at",
    "SELECT ${taken} FROM x ORDER BY at", "SELECT y.* FROM (SELECT at::text FROM x ORDER BY at LIMIT 1) AS y ORDER BY y.id",
  ];
  const right = [
    "SELECT sent_at::text FROM sent ORDER BY sent.sent_at DESC", "SELECT head::text AS newest FROM x ORDER BY head", "SELECT at::text AS at FROM x ORDER BY at + 0", "SELECT at FROM x ORDER BY at; SELECT at::text FROM y",
    "SELECT y.at::text FROM (SELECT at FROM x ORDER BY at LIMIT 1) AS y", "SELECT at::text, (SELECT at FROM x ORDER BY at LIMIT 1) AS first FROM y", "SELECT at::text, row_number() OVER (ORDER BY at) FROM x", "SELECT id, at::text FROM x ORDER BY 1",
  ];
  const found = (statement: string) => textOrders("probe.ts", ["const columns = `id,", "  at::text`;", `const sql = \`${statement}\`;`].join("\n"), new Map([["taken", "at::text"]]));
  assert.deepEqual(faults.filter((each) => found(each).join() !== "probe.ts:3"), []);
  assert.deepEqual(right.filter((each) => found(each).length > 0), []);
});

test("no shipped statement sorts a number by its text", () => {
  const sources = [...shippedTypeScriptFiles(), ...worktreeFiles().filter((path) => /\/migrations\/[^/]+\.sql$/u.test(path))].map((path) => ({ path, source: readFileSync(path, "utf8") }));
  const parts = sources.flatMap(({ source }) => [...sqlParts(source)].filter(([name]) => source.includes(`export const ${name} `)));
  assert.deepEqual(sources.flatMap(({ path, source }) => textOrders(path, source, new Map(parts.filter(([name]) => new RegExp(`import [^;]*\\b${name}\\b`, "u").test(source))))), [],
    "name the column with its table: ORDER BY sent.sent_at");
});

test("a reserved word of PostgreSQL is found wherever a statement uses it as a name", () => {
  const faults = [
    "SELECT both.at FROM (SELECT at FROM x) AS both", "SELECT 1 FROM unnest($1::text[]) AS some (id)", "WITH user AS (SELECT 1) SELECT 1", "WITH x AS (SELECT 1), end (id) AS MATERIALIZED (SELECT 1) SELECT 1",
    "WITH x AS (SELECT 1), left AS NOT MATERIALIZED (SELECT 1) SELECT 1", "SELECT 1 FROM unnest($1::text[], $2::text[]) AS given (id, order)", "SELECT 1 FROM x AS\n  table",
  ];
  const right = [
    "SELECT all_of_both.at FROM (SELECT at FROM x) AS all_of_both", "WITH RECURSIVE given (id, kind) AS MATERIALIZED (SELECT 1) SELECT 1 FROM given AS one", "SELECT CAST(x.id AS text) FROM x WHERE x.id = ANY ($1)",
    "SELECT row_number() OVER own FROM x WINDOW own AS (PARTITION BY x.id)", "at bigint GENERATED ALWAYS AS (1) STORED", "both of them as all others",
  ];
  assert.deepEqual(faults.filter((each) => reservedNames("probe.ts", each).length !== 1), []);
  assert.deepEqual(right.flatMap((each) => reservedNames("probe.ts", each)), []);
});

test("no shipped statement uses a reserved word of PostgreSQL as a name", () => {
  const paths = [...shippedTypeScriptFiles(), ...worktreeFiles().filter((path) => /\/migrations\/[^/]+\.sql$/u.test(path))];
  assert.deepEqual(paths.flatMap((path) => reservedNames(path, readFileSync(path, "utf8"))), [], "take another name");
});

test("hand-written source stays within the module-size ceiling", () => {
  const sourceFiles = worktreeSourceFiles();
  const sources = readWorktreeSources(sourceFiles);
  const measurements = sources.map(({ path, source }) => ({
    path,
    lines: nonblankLines(source),
  }));
  assert.deepEqual(
    sources.flatMap(({ path, source }) => sizeFindings(path, source)),
    [],
    `hand-written source exceeds the ${hardCeiling}-nonblank-line ceiling without a size exception, or carries a stale one`,
  );
  for (const line of [...headroomReportLines(measurements), ...sizeExceptionReportLines(sources)]) {
    process.stdout.write(`${line}\n`);
  }
  const umbrellaViolations = leanUmbrellaModules.flatMap((path) => {
    assert.equal(
      sourceFiles.includes(path),
      true,
      `${path} must remain a tracked or pending source file`,
    );
    const source = readWorktreeSource(path);
    const violation = source === null ? null : assessLeanUmbrella(path, source);
    return violation === null ? [] : [violation];
  });
  assert.deepEqual(
    umbrellaViolations,
    [],
    "Lean umbrella modules must contain only imports, comments, and whitespace",
  );
});

/**
 * Tactic-position `decide` sites that pay for their reduction twice.
 *
 * Plain `decide` reduces the `Decidable` instance in the elaborator, confirms `isTrue`, then discards
 * that result and lets the kernel redo the whole reduction — the toolchain's own implementation says
 * so. `decide +kernel` reduces once, in the kernel, proving the same proposition from the same
 * instance with no new axiom and with the elaborator's `whnf` removed from the trusted path.
 *
 * Measured on this repository's clean Lean gate: 475s of CPU became 249s. Without a guard the saving
 * erodes one capsule at a time, because plain `decide` is what a contributor writes by default.
 *
 * Deliberately narrow. It matches only tactic position, so the Bool-valued `decide (…)` application
 * and `Decidable.decide` are untouched, and it says nothing about whether a finite decided fixture is
 * the right evidence for a claim — [guard 6](../docs/kernel/ARCHITECTURE-SPEC.md#guardrails-against-degradation) owns that question.
 */
function unkernelledDecideSites(path: string, source: string): string[] {
  // Both bounds are load-bearing and each was refuted by a live site rather than reasoned about.
  // The prefix must include the tactic combinators, because an alternation of only line-start, `by`,
  // and the bracket forms was blind to `cases outcome <;> decide`. The suffix must stay, because
  // without it the word "decide" in an English docstring matches, and `decide (x = y)` is the
  // Bool-valued application this guard deliberately leaves alone.
  const tacticPosition =
    /(?:^|\bby|<;>|·|;|\btry|\brepeat|\ball_goals|\bfirst|[|⟨,])\s*$/u;
  // A following combinator terminates the tactic too, so `first | decide | simp` counts. `\|(?!\|)`
  // keeps a Bool-valued `decide h || decide g` out, where `||` is disjunction rather than an
  // alternative branch.
  const tacticTerminator = /^\s*(?:[,⟩)\]]|\|(?!\|)|<;>|--|$)/u;
  // Own token only: `native_decide`, `Decidable.decide`, and `decide_eq_true` are other declarations.
  const ownToken = /(?<![\w.])decide(?![\w])/gu;

  return source.split("\n").flatMap((line, index) => {
    const sites: string[] = [];
    for (const match of line.matchAll(ownToken)) {
      const before = line.slice(0, match.index);
      const after = line.slice(match.index + "decide".length);
      // Per occurrence, not per line: a line-wide `includes("decide +kernel")` exempted the plain
      // half of `⟨by decide +kernel, by decide⟩`.
      if (!tacticPosition.test(before) || /^\s*\+\s*kernel\b/u.test(after)) {
        continue;
      }
      if (tacticTerminator.test(after)) {
        sites.push(`${path}:${index + 1}`);
      }
    }
    return sites;
  });
}

test("every Lean tactic-position decide reduces once, in the kernel", () => {
  const leanSources = worktreeSourceFiles().filter((path) => path.endsWith(".lean"));
  // A renamed kernel root must empty this scan loudly, never pass it by matching nothing (guard 23).
  assert.ok(leanSources.includes("Kernel/Step.lean"), `Lean enumeration missed the kernel: ${leanSources.length} files`);

  assert.deepEqual(
    readWorktreeSources(leanSources).flatMap(({ path, source }) =>
      unkernelledDecideSites(path, source),
    ),
    [],
    "replace `decide` with `decide +kernel` so the reduction is not performed twice",
  );
});

test("the kernel-decide policy detects a plain tactic site and ignores applications", () => {
  assert.deepEqual(
    unkernelledDecideSites("Probe.lean", [
      "theorem a : 1 = 1 := by decide",
      "  decide",
      "  exact ⟨by decide, rfl⟩",
      "theorem b : 2 = 2 := by decide +kernel",
      "  decide +kernel",
      "  hosts.filter (fun h => decide (h = target))",
      "  Decidable.decide (a = b)",
    ].join("\n")),
    ["Probe.lean:1", "Probe.lean:2", "Probe.lean:3"],
  );
});

/**
 * The combinator forms a live `cases outcome <;> decide` survived, plus the two exemptions that
 * make the predicate narrow. Each flagged line here was invisible to the predicate this replaced.
 */
test("the kernel-decide policy reaches combinator positions and per-occurrence exemptions", () => {
  assert.deepEqual(
    unkernelledDecideSites("Probe.lean", [
      "  cases outcome <;> decide",
      "  · decide",
      "  all_goals decide",
      "  try decide",
      "  repeat decide",
      "  exact ⟨by decide +kernel, by decide⟩",
      "  first | decide | simp",
      "  cases outcome <;> decide <;> simp",
      "  cases outcome <;> decide +kernel",
      "/-- A new variant must decide here which waits it exposes. -/",
      "  -- plain decide would be wrong here",
      "  hosts.all (fun h => decide h || decide g)",
    ].join("\n")),
    [
      "Probe.lean:1",
      "Probe.lean:2",
      "Probe.lean:3",
      "Probe.lean:4",
      "Probe.lean:5",
      "Probe.lean:6",
      "Probe.lean:7",
      "Probe.lean:8",
    ],
  );
});
