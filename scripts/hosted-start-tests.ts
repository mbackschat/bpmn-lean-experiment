/**
 * Which tests a check of `hosted-start.ts` runs, and which changed test files it needs proven.
 */
import path from "node:path";

import { typeScriptModuleSpecifiersFromSource } from "./platform-product-boundary.ts";

/** A green run of one content of a test file. It stays one when the sources that the test reads change. */
export type TestRecord = Readonly<{ blob: string; file: string }>;

const scripts = (names: string): string[] => names.trim().split(/\s+/u).map((name) => `scripts/${name}.test.ts`);
const platformScripts = (names: string): string[] => names.trim().split(/\s+/u).map((name) => `scripts/${name}.platform-test.ts`);

/** The repository's own rules: guard and source tests that need no build, no other checkout and no tool beside Node and Git. */
export const RULE_TESTS: readonly string[] = [
  ...scripts(`source-hygiene harness-source-policy temporal-package-boundary platform-product-boundary moddle-boundary
    kernel-guards kernel-guards-host kernel-guards-boundary kernel-guards-pairing kernel-guards-refusal kernel-guards-admission
    kernel-guards-justified kernel-guards-kept-double kernel-pairing-history kernel-shape-history kernel-root kernel-structure
    status-map-refusal-codes markdown-links decision-records pre-release-architecture operations-reference register-dashboard verification-entrypoint
    github-actions-runner-policy profile-register-selection kernel-field-deferrals build-coverage pre-push-selection
    job-time-budget test-selection-coverage hosted-start
    capability-catalog-disclosures capsule-roundtrip cib-observation-fidelity cibseven-overlay-placement
    compose-engine-deployment deep-assert-budget extension-option-readers kernel-invariant-checks mue-preview-beta
    occurrence-role-schema pipeline-budget publication-statistics row-closure-consistency scenario-incident-options
    strict-json compensation-start-policy shape-ledger shape-ledger-register kernel-vocabulary lean-ci-pin
    lean-proof-escapes lean-test-lane-policy cib-evidence-shards rc-showcase-catalog hub-census
    a12-boundary a12-preservation bpmn-schema-table canonical-ordering cib-declared-harness-failures cib-evidence-branch
    cib-variable-value-projection cibseven-population-evidence contract-artifact-projections contract-artifacts
    contract-schema-coverage engine-population-artifacts engine-population-contract execution-publication-contract-coverage
    flow-node-occurrence-publication-contract-schema java-home kernel-build-budget lean-native-driver live-demo
    message-payload-catch-scenario-contract message-start-contract-schema normative-reference-resolution pinned-toolchain
    playwright-loopback-ports portable-business-value-contract probe-cibseven-scenario schedule-boundary
    service-task-incident-cancellation-contract-schema service-task-incident-contract-schema structured-human-work-contract`),
  ...platformScripts(`ui-quality-boundary test-feedback-efficiency backup-guide-commands platform-harness-policy
    platform-http-json-boundary platform-shared-runtime-policy release-journey-coverage postgresql-migration-composition
    local-mode-quick-start`),
];

/** Script tests that a check does not run, by reason. The hosted run has all of them, and `test` runs one that a change touches. */
export const LEFT_OUT: ReadonlyMap<string, readonly string[]> = new Map([
  ["tests a script on examples of its own", scripts(`cib-bpmn-breadth cibseven-maven-budget cibseven-maven-build
    evaluation-distribution-restart kernel-guard-scan lean-declarations lean-source-header markdown-link-lexer
    scenario-binding-order time-budget-warnings`)],
  ["starts pnpm, Lean, Maven or other programs, or needs another checkout", [
    ...scripts(`bpmn-corpus-policy bpmn-xml-validation cibseven-maven-java-home clean-committed-head contributor-setup
      lean-full-gate memory-brake pnpm-project-config project-tags replace-cibseven-evidence run-command run-every run-guard
      summarize-command-receipts`),
    ...platformScripts(`backup-guide-blocks evaluation-distribution platform-license-policy walkthrough-screenshot-refresh`),
  ]],
]);

/** The generators whose check runs here in seconds, as `--check` or as what they do without `--write`. */
export const GENERATORS: ReadonlyArray<readonly string[]> = [
  ["scripts/compose-engine-deployment.ts"], ["scripts/shape-ledger-register.ts"], ["scripts/kernel-vocabulary.ts", "--check"],
];
export const UNCHECKED_GENERATORS = "row-fixtures and render:corpus-map, which need a build";

/** Tests that cannot pass without compiled files although no import of theirs shows it, each with its reason. */
export const GITHUB_ONLY: ReadonlyMap<string, string> = new Map<string, string>();
export const NEEDS_A_LANE = /\.(?:temporal|temporal-serial|hosted|integration|invariance|capacity)-test\.ts$|\/postgresql\/|\/e2e\/|^showcase\/|\.spec\.tsx?$/u;

export function isTestFile(file: string): boolean {
  return !file.startsWith("adoption/") && /\.(?:test|spec|[a-z-]+-test)\.tsx?$/u.test(file);
}

const NAMES_COMPILED = /["'`](?:(?:\.{1,2}\/)+|(?:packages|platform|showcase)\/(?:[\w-]+\/)*)?dist(?:\/|["'`])/u;
/** What Node drops with the types, and so loads nothing; braces that name only types still load their module. */
const TYPES_ONLY = /\b(?:import|export)\s+type\s+(?:\{[^{}]*\}|\*(?:\s+as\s+[\w$]+)?|[\w$]+)\s*from\s*["'][^"'\n]*["']|\btypeof\s+import\s*\(\s*["'][^"'\n]*["']\s*\)/gu;

/**
 * Why a test file cannot run without a build, or `null`: its imports, followed through the sources, reach a package
 * whose manifest exports compiled files, or one of its own files names a path below `dist`. `packages` holds each
 * workspace package's exports by its name.
 */
export function compiledNeed(file: string, read: (file: string) => string | null, packages: ReadonlyMap<string, object>): string | null {
  const seen = new Set<string>();
  const pending = [file];
  while (pending.length > 0) {
    const current = pending.pop()!;
    const source = seen.has(current) ? null : read(current);
    seen.add(current);
    if (source === null) continue;
    const through = current === file ? "" : ` in ${current}`;
    // A test loads what it names; a source may only know where its compiled file is.
    if (/^(?:packages|platform)\/.*\/test\//u.test(current) && NAMES_COMPILED.test(source)) return `names a compiled file${through}`;
    for (const specifier of typeScriptModuleSpecifiersFromSource(source.replace(TYPES_ONLY, ""))) {
      if (specifier.startsWith(".")) {
        const to = path.posix.join(path.posix.dirname(current), specifier);
        if (/(?:^|\/)dist\//u.test(to)) return `imports ${specifier}${through}`;
        pending.push(to, to.replace(/\.js$/u, ".ts"), to.replace(/\.js$/u, ".tsx"));
        continue;
      }
      const name = specifier.split("/").slice(0, specifier.startsWith("@") ? 2 : 1).join("/");
      const entry = (packages.get(name) as Readonly<Record<string, unknown>> | undefined)?.[`.${specifier.slice(name.length)}`];
      if (JSON.stringify(entry ?? null).includes("\"./dist/")) return `imports the compiled ${specifier}${through}`;
    }
  }
  return null;
}

/** The workflow whose green run has run a test file. */
export function hostedWorkflow(file: string): string | null {
  if (file.startsWith("platform/") || /^scripts\/[^/]+\.platform-test\.ts$/u.test(file)) return "platform-quality.yml";
  return file.startsWith("packages/") || file.startsWith("scripts/") ? "verify.yml" : null;
}

/** Changed test files without a green run in their present content, and those that only GitHub can run. */
export function unprovenTests({ changed, head, contained, blobAt, records, hosted, ranNow, buildNeed }: Readonly<{
  changed: readonly string[];
  head: string;
  contained: ReadonlySet<string>;
  blobAt: (commit: string, file: string) => string | null;
  records: readonly TestRecord[];
  /** Commits with a green run, by workflow file. */
  hosted: ReadonlyMap<string, readonly string[]>;
  /** Files that the same check has just run green. */
  ranNow: ReadonlySet<string>;
  buildNeed: (file: string) => string | null;
}>): Readonly<{ missing: string[]; githubOnly: Array<readonly [string, string]> }> {
  const missing: string[] = [];
  const onlyThere: Array<readonly [string, string]> = [];
  for (const file of changed.filter(isTestFile)) {
    const blob = blobAt(head, file);
    if (blob === null) continue;
    if (NEEDS_A_LANE.test(file)) onlyThere.push([file, "needs servers, a database or a browser"]);
    else if (
      !ranNow.has(file) &&
      !records.some((record) => record.file === file && record.blob === blob) &&
      !(hosted.get(hostedWorkflow(file) ?? "") ?? []).some((commit) => contained.has(commit) && blobAt(commit, file) === blob)
    ) {
      const reason = buildNeed(file);
      if (reason === null) missing.push(file);
      else onlyThere.push([file, reason]);
    }
  }
  return { missing, githubOnly: onlyThere };
}

/** The rule tests in processes of at most five files; `node --test` would leave a missing file out and end green. */
export function ruleProcesses(files: readonly string[], exists: (file: string) => boolean): string[][] {
  const gone = files.filter((file) => !exists(file));
  if (gone.length > 0) throw new Error(`named test files do not exist: ${gone.join(", ")}`);
  return Array.from({ length: Math.ceil(files.length / 5) }, (_, index) => files.slice(index * 5, index * 5 + 5));
}
