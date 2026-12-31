/**
 * Which tests a check of `hosted-start.ts` runs, and which changed test files it needs proven.
 */

export type TestRecord = Readonly<{ commit: string; blob: string; file: string }>;

/** The repository's own rules: guard and source tests that need no build. */
export const RULE_TESTS: readonly string[] = [
  "source-hygiene", "harness-source-policy", "temporal-package-boundary", "platform-product-boundary", "moddle-boundary",
  "kernel-guards", "kernel-guards-host", "kernel-guards-boundary", "kernel-guards-pairing", "kernel-guards-refusal",
  "kernel-guards-admission", "kernel-guards-justified", "kernel-guards-kept-double", "kernel-pairing-history", "kernel-shape-history",
  "kernel-root", "status-map-refusal-codes", "markdown-links", "pre-release-architecture", "register-dashboard",
  "verification-entrypoint", "github-actions-runner-policy", "profile-register-selection", "kernel-field-deferrals",
].map((name) => `scripts/${name}.test.ts`).concat([
  "ui-quality-boundary", "test-feedback-efficiency", "backup-guide-commands", "platform-harness-policy",
  "platform-http-json-boundary", "platform-shared-runtime-policy",
].map((name) => `scripts/${name}.platform-test.ts`));

/** Tests that cannot pass in a checkout without compiled files, each with its reason. */
export const GITHUB_ONLY: ReadonlyMap<string, string> = new Map([
  ["packages/temporal-host/test/arrival-entries.test.ts", "bundles the compiled Workflow file"],
  ["packages/temporal-host/test/change-mark.test.ts", "bundles the compiled Workflow file"],
  ["packages/engine-api/test/process-operations.test.ts", "the engine's model check starts a compiled file in a process of its own"],
  ["platform/foundation/engine-gateway/test/process-observation.test.ts", "the engine's model check starts a compiled file in a process of its own"],
  ["platform/apps/server/test/composition.test.ts", "needs built packages"],
  ["platform/apps/server/test/server-failure.test.ts", "three of its tests start dist/main.js or expect compiled places"],
]);
export const NEEDS_A_LANE = /\.(?:temporal|temporal-serial|hosted|integration|invariance|capacity)-test\.ts$|\/postgresql\/|\/e2e\/|^showcase\/|\.spec\.tsx?$/u;

export function isTestFile(file: string): boolean {
  return !file.startsWith("adoption/") && /\.(?:test|spec|[a-z-]+-test)\.tsx?$/u.test(file);
}

/** The workflow whose green run has run a test file. */
export function hostedWorkflow(file: string): string | null {
  if (file.startsWith("platform/") || /^scripts\/[^/]+\.platform-test\.ts$/u.test(file)) return "platform-quality.yml";
  return file.startsWith("packages/") || file.startsWith("scripts/") ? "verify.yml" : null;
}

/** Changed test files without a green run in their present content, and those that only GitHub can run. */
export function unprovenTests({ changed, head, contained, blobAt, records, hosted, githubOnly }: Readonly<{
  changed: readonly string[];
  head: string;
  contained: ReadonlySet<string>;
  blobAt: (commit: string, file: string) => string | null;
  records: readonly TestRecord[];
  /** Commits with a green run, by workflow file. */
  hosted: ReadonlyMap<string, readonly string[]>;
  githubOnly: ReadonlyMap<string, string>;
}>): Readonly<{ missing: string[]; githubOnly: Array<readonly [string, string]> }> {
  const missing: string[] = [];
  const onlyThere: Array<readonly [string, string]> = [];
  for (const file of changed.filter(isTestFile)) {
    const blob = blobAt(head, file);
    if (blob === null) continue;
    const reason = NEEDS_A_LANE.test(file) ? "needs servers, a database or a browser" : githubOnly.get(file);
    if (reason !== undefined) onlyThere.push([file, reason]);
    else if (
      !records.some((record) => record.file === file && record.blob === blob && contained.has(record.commit)) &&
      !(hosted.get(hostedWorkflow(file) ?? "") ?? []).some((commit) => contained.has(commit) && blobAt(commit, file) === blob)
    ) missing.push(file);
  }
  return { missing, githubOnly: onlyThere };
}

/** The rule tests in processes of at most five files; `node --test` would leave a missing file out and end green. */
export function ruleProcesses(files: readonly string[], exists: (file: string) => boolean): string[][] {
  const gone = files.filter((file) => !exists(file));
  if (gone.length > 0) throw new Error(`named test files do not exist: ${gone.join(", ")}`);
  return Array.from({ length: Math.ceil(files.length / 5) }, (_, index) => files.slice(index * 5, index * 5 + 5));
}
