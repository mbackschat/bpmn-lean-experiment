import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import path from "node:path";
import { test } from "node:test";
import { fileURLToPath } from "node:url";

import { requiresProduct1Verification } from "./ci-change-selection.ts";

const projectRoot = fileURLToPath(new URL("../", import.meta.url));

test("RC shutdown qualification is explicitly selected and reuses showcase builds", async () => {
  const workflow = await read(".github/workflows/showcase-quality.yml");
  assert.match(workflow, /workflow_dispatch:\n    inputs:\n      rc_shutdown:\n        description: [^\n]+\n        type: boolean\n        default: false/u);
  assert.match(workflow, /if: github\.event_name != 'workflow_dispatch' \|\| !inputs\.rc_shutdown\n        run: \.\/scripts\/pnpm\.sh run test:pre-push:showcase/u);
  assert.match(workflow, /if: github\.event_name == 'workflow_dispatch' && inputs\.rc_shutdown\n        run: \|\n          node scripts\/clean-committed-head\.ts\n          \.\/scripts\/pnpm\.sh run test:feedback-policy\n          \.\/scripts\/pnpm\.sh run build:release-product2\n          \.\/scripts\/pnpm\.sh --filter '\.\/showcase\/\*\*' --if-present run type-test\n          node --test showcase\/mue-preview-alpha\/test\/rc-showcase-shutdown\.integration-test\.ts/u);
});

test("skips the heavy Product 1 matrix only for Product 2-only paths", () => {
  assert.equal(requiresProduct1Verification(["platform/apps/web/src/app.tsx"]), false);
  assert.equal(requiresProduct1Verification(["showcase/m3-human-work/e2e/human-work.spec.ts"]), false);
  assert.equal(requiresProduct1Verification(["scripts/ui-quality-boundary.platform-test.ts"]), false);
  assert.equal(requiresProduct1Verification([".github/workflows/platform-postgresql-quality.yml"]), false);
  assert.equal(requiresProduct1Verification(["tsconfig.platform-postgresql-harness.json"]), false);
  assert.equal(requiresProduct1Verification(["tsconfig.platform-built-harness.json"]), false);
  assert.equal(requiresProduct1Verification(["packages/kernel/src/index.ts"]), true);
  assert.equal(requiresProduct1Verification(["docs/PLAN.md"]), true);
  assert.equal(requiresProduct1Verification(["package.json"]), true);
  assert.equal(requiresProduct1Verification([]), true);
  assert.equal(requiresProduct1Verification([
    "platform/apps/web/src/app.tsx",
    "packages/kernel/src/index.ts",
  ]), true);
});

test("builds feedback graphs once and keeps independent lanes parallel", async () => {
  const [verifyWorkflow, uiWorkflow, platformWorkflow, postgresqlWorkflow, showcaseWorkflow, rootSource, postgresqlRunner, webSource, uiKitSource, playwrightConfig, verifyScript, pipelineScript] = await Promise.all([
    read(".github/workflows/verify.yml"),
    read(".github/workflows/ui-quality.yml"),
    read(".github/workflows/platform-quality.yml"),
    read(".github/workflows/platform-postgresql-quality.yml"),
    read(".github/workflows/showcase-quality.yml"),
    read("package.json"),
    read("platform/foundation/postgresql-runtime/test/run-platform-postgresql-suites.ts"),
    read("platform/apps/web/package.json"),
    read("platform/ui-kit/package.json"),
    read("showcase/platform-ui-quality/playwright.config.ts"),
    read("scripts/verify.sh"),
    read("scripts/test-pipeline.ts"),
  ]);

  // Two jobs, since one took 435 of its 600 seconds on a slow runner (2027-01-01). A failure in one part hides nothing in the other.
  assert.match(platformWorkflow, /fail-fast: false\n\s+matrix:\n\s+part: \[engine, product\]\n[\s\S]*PLATFORM_PART: \$\{\{ matrix\.part \}\}\n\s+run: \.\/scripts\/pnpm\.sh run test:pre-push:platform\n/u);
  // Two jobs, since one took 451 of its 600 seconds on a slow runner (2027-01-02); the suites of each stand in the one list of the runner.
  assert.match(postgresqlWorkflow, /fail-fast: false\n\s+matrix:\n\s+part: \[modules, recovery\]\n[\s\S]*POSTGRESQL_PART: \$\{\{ matrix\.part \}\}\n\s+run: \.\/scripts\/pnpm\.sh run test:pre-push:platform-postgresql\n/u);
  assert.match(postgresqlWorkflow, /test:pre-push:platform-postgresql[\s\S]*run test:restore:hosted:built\n[\s\S]*run test:backup-guide:hosted:built\n[\s\S]*run test:calls:hosted:built\n[\s\S]*run test:sign-in:hosted:built\n/u);
  // A job of its own, since the times that it measures would push the job of the suites past its limit.
  assert.match(postgresqlWorkflow, /^  changes-in-the-lists:\n[\s\S]*?timeout-minutes: 10\n[\s\S]*?run build:platform-postgresql\n[\s\S]*?run test:lists:hosted:built\n/mu);
  assert.match(showcaseWorkflow, /test:pre-push:showcase/u);
  assert.match(uiWorkflow, /test:pre-push:ui/u);
  assert.match(verifyWorkflow, /node scripts\/ci-change-selection\.ts/u);
  assert.equal(matches(verifyWorkflow, /if: needs\.changes\.outputs\.product1 == 'true'/gu), 18);
  assert.match(verifyWorkflow, /^  verify_lean:$/mu);
  assert.match(verifyWorkflow, /^  verify_cib_oracle:$/mu);
  assert.match(verifyWorkflow, /^  verify_differential:$/mu);
  assert.match(verifyWorkflow, /^  verify_differential_invariance:$/mu);
  assert.match(verifyWorkflow, /^  verify_schedule_oracle:$/mu);
  assert.match(verifyWorkflow, /^  verify_lean_checks:$/mu);
  // Guard 15's clean-build readings build their own clones, so they wait for no other Lean job.
  for (const reading of ["verify_lean_clean_1", "verify_lean_clean_2"]) {
    assert.match(verifyWorkflow, new RegExp(`^  ${reading}:\\n[\\s\\S]*?needs:\\n      - changes\\n    if:`, "mu"));
  }
  // Guard 15's edits and guard 22's growth probe build on the Lean library job's output, so they wait for it.
  assert.match(verifyWorkflow, /^  verify_lean_increments:\n[\s\S]*?needs:\n      - changes\n      - verify_lean\n    if:/mu);
  // Guard 15 bounds the mean of the two clean-build jobs' readings, so its job waits for both.
  assert.match(verifyWorkflow, /^  verify_lean_bound:\n[\s\S]*?needs:\n      - changes\n      - verify_lean_clean_1\n      - verify_lean_clean_2\n    if:/mu);
  assert.match(verifyWorkflow, /^  verify_runtime:$/mu);
  for (const job of ["verify_temporal", "verify_temporal_capacity", "verify_temporal_failing", "verify_temporal_silent", "verify_temporal_rebuild", "verify_temporal_differential"]) {
    assert.match(verifyWorkflow, new RegExp(`^  ${job}:\\n[\\s\\S]*?needs:\\n      - changes\\n      - verify_runtime\\n    #`, "mu"));
  }
  assert.match(verifyWorkflow, /^  verify_pipeline:$/mu);
  assert.match(verifyWorkflow, /verify_lean_checks:[\s\S]*?needs:\n      - changes\n      - verify_lean/u);
  assert.match(verifyWorkflow, /verify_pipeline:[\s\S]*?needs:\n      - changes\n      - verify_lean_checks\n      - verify_runtime/u);
  assert.match(verifyWorkflow, /key: verify-lean-library-\$\{\{ runner\.os \}\}-\$\{\{ github\.run_id \}\}-\$\{\{ github\.run_attempt \}\}/u);
  assert.match(verifyWorkflow, /key: verify-lean-checks-\$\{\{ runner\.os \}\}-\$\{\{ github\.run_id \}\}-\$\{\{ github\.run_attempt \}\}/u);
  assert.match(verifyWorkflow, /key: verify-runtime-\$\{\{ runner\.os \}\}-\$\{\{ github\.run_id \}\}-\$\{\{ github\.run_attempt \}\}/u);
  assert.match(verifyWorkflow, /run: \.\/scripts\/verify\.sh lean-library/u);
  assert.match(verifyWorkflow, /run: \.\/scripts\/verify\.sh lean-checks/u);
  assert.match(verifyWorkflow, /run: \.\/scripts\/verify\.sh runtime/u);
  assert.match(verifyWorkflow, /run: \.\/scripts\/verify\.sh temporal\n/u);
  assert.match(verifyWorkflow, /run: \.\/scripts\/verify\.sh temporal-capacity\n/u);
  assert.match(verifyWorkflow, /run: \.\/scripts\/verify\.sh temporal-failing\n/u);
  assert.match(verifyWorkflow, /run: \.\/scripts\/verify\.sh temporal-silent\n/u);
  assert.match(verifyWorkflow, /run: \.\/scripts\/verify\.sh temporal-rebuild\n/u);
  assert.match(verifyWorkflow, /run: \.\/scripts\/verify\.sh temporal-differential\n/u);
  assert.match(verifyWorkflow, /run: \.\/scripts\/verify\.sh pipeline\n/u);
  assert.match(verifyWorkflow, /name: verify-complete/u);
  assert.match(verifyWorkflow, /test "\$\{\{ needs\.changes\.outputs\.product1 \}\}" = "false" \|\| \{\n            test "\$\{\{ needs\.verify_lean\.result \}\}" = "success"\n            test "\$\{\{ needs\.verify_lean_checks\.result \}\}" = "success"\n            test "\$\{\{ needs\.verify_lean_clean_1\.result \}\}" = "success"\n            test "\$\{\{ needs\.verify_lean_clean_2\.result \}\}" = "success"\n            test "\$\{\{ needs\.verify_lean_increments\.result \}\}" = "success"\n            test "\$\{\{ needs\.verify_lean_bound\.result \}\}" = "success"\n            test "\$\{\{ needs\.verify_runtime\.result \}\}" = "success"\n            test "\$\{\{ needs\.verify_cib_oracle\.result \}\}" = "success"\n            test "\$\{\{ needs\.verify_differential\.result \}\}" = "success"\n            test "\$\{\{ needs\.verify_differential_invariance\.result \}\}" = "success"\n            test "\$\{\{ needs\.verify_schedule_oracle\.result \}\}" = "success"\n            test "\$\{\{ needs\.verify_temporal\.result \}\}" = "success"\n            test "\$\{\{ needs\.verify_temporal_capacity\.result \}\}" = "success"\n            test "\$\{\{ needs\.verify_temporal_failing\.result \}\}" = "success"\n            test "\$\{\{ needs\.verify_temporal_silent\.result \}\}" = "success"\n            test "\$\{\{ needs\.verify_temporal_rebuild\.result \}\}" = "success"\n            test "\$\{\{ needs\.verify_temporal_differential\.result \}\}" = "success"\n            test "\$\{\{ needs\.verify_pipeline\.result \}\}" = "success"\n          \}/u);
  assert.doesNotMatch(uiWorkflow, /test:platform-operations-checkpoint/u);
  assert.doesNotMatch(platformWorkflow, /playwright|chromium|test:ui-quality/iu);
  assert.doesNotMatch(platformWorkflow, /postgres(?:ql)?:\d|BPMN_TEST_POSTGRES_URL/iu);
  assert.match(postgresqlWorkflow, /postgres:18\.7-bookworm@sha256:/u);
  assert.match(postgresqlWorkflow, /BPMN_TEST_POSTGRES_URL/u);
  assert.doesNotMatch(showcaseWorkflow, /playwright|chromium|test:ui-quality/iu);
  assert.match(showcaseWorkflow, /showcase\/m1-definition-deployment\/\*\*/u);
  assert.match(showcaseWorkflow, /showcase\/m2-definition-scheduling\/\*\*/u);
  assert.match(showcaseWorkflow, /showcase\/m2-correlated-message-ingress\/\*\*/u);
  assert.match(showcaseWorkflow, /showcase\/m2-message-start-ingress\/\*\*/u);
  assert.match(showcaseWorkflow, /showcase\/m2-process-instance-search\/\*\*/u);
  assert.match(showcaseWorkflow, /showcase\/m3-human-work\/\*\*/u);
  assert.match(showcaseWorkflow, /showcase\/m4-incident-operations\/\*\*/u);
  assert.match(showcaseWorkflow, /showcase\/mue-preview-alpha\/\*\*/u);
  for (const workflow of [platformWorkflow, postgresqlWorkflow, showcaseWorkflow, uiWorkflow]) {
    assert.match(workflow, /^\s*- "package\.json"$/mu);
    assert.match(workflow, /^\s*- "pnpm-lock\.yaml"$/mu);
    assert.match(workflow, /^\s*- "pnpm-workspace\.yaml"$/mu);
  }

  const root = scripts(rootSource);
  const web = scripts(webSource);
  const uiKit = scripts(uiKitSource);
  assert.equal(root["test:infrastructure:runtime"], "node --test --test-concurrency=2 scripts/*.test.ts");
  // The server-free component tests run first so a break fails before any Temporal server starts; the hosted lanes'
  // exact command form is owned by verification-entrypoint.test.ts.
  assert.equal(root["test:temporal-host"], "pnpm build:temporal-host && tsc -p packages/temporal-host/tsconfig.test.json && node --import ./scripts/deep-assert-budget.ts --test --test-concurrency=1 packages/temporal-host/test/*.test.ts");
  for (const lane of ["test:temporal-host:hosted:built", "test:temporal-capacity:hosted:built", "test:temporal-failing:hosted:built", "test:temporal-silent:hosted:built", "test:temporal-rebuild:hosted:built", "test:differential:hosted:built"]) {
    assert.doesNotMatch(root[lane] ?? "", /(?:^|\s)(?:pnpm\s+)?(?:run\s+)?build(?::|\s)/u, `${lane} must reuse prepared artifacts`);
  }
  assert.equal(root["test:pre-push:platform"], "pnpm check:clean-head && pnpm test:platform-operations-checkpoint");
  assert.equal(root["test:pre-push:platform-postgresql"], "pnpm check:clean-head && pnpm test:platform-postgresql");
  assert.equal(root["build:platform-postgresql"], "pnpm --filter @bpmn-lean/platform-server... --filter @bpmn-lean/platform-recovery-worker... --filter @bpmn-lean/platform-postgresql-migrate... --if-present run build");
  assert.equal(root["check:platform-postgresql-harness-types"], "tsc -p tsconfig.platform-postgresql-harness.json");
  assert.equal(root["test:platform-postgresql"], "pnpm build:platform-postgresql && pnpm check:platform-postgresql-harness-types && pnpm test:platform-postgresql:built");
  assert.equal(root["test:platform-postgresql:local"], "./scripts/with-postgresql-18.sh ./scripts/pnpm.sh test:platform-postgresql");
  assert.equal(matches(root["test:platform-postgresql"] ?? "", /\bbuild:/gu), 1);
  assert.doesNotMatch(root["test:platform-postgresql:built"] ?? "", /(?:^|\s)(?:pnpm\s+)?(?:run\s+)?build(?::|\s)/u);
  assert.equal(root["test:platform-postgresql:built"], "pnpm --filter @bpmn-lean/platform-postgresql-runtime exec node test/run-platform-postgresql-suites.ts");
  for (const script of ["test:restore:hosted:built", "test:backup-guide:hosted:built", "test:calls:hosted:built", "test:sign-in:hosted:built", "test:lists:hosted:built"]) {
    assert.equal(root[script], `pnpm --filter @bpmn-lean/showcase-m4-incident-operations run ${script}`);
  }
  assert.equal(matches(postgresqlRunner, /packageName: "@bpmn-lean\//gu), 13);
  assert.equal(matches(postgresqlRunner, /"test:postgresql:built"/gu), 1);
  assert.match(postgresqlRunner, /platformPostgresqlSuiteBudgetMs = 60_000/u);
  assert.equal(root["test:pre-push:showcase"], 'pnpm check:clean-head && node scripts/run-every.ts "pnpm test:feedback-policy" "pnpm check:all-types"');
  assert.equal(root["test:pre-push:ui"], 'pnpm check:clean-head && pnpm build:platform-web && node scripts/run-every.ts "pnpm test:feedback-policy" "pnpm test:platform-web:built" "pnpm test:ui-quality:built"');
  assert.equal(root["test:platform-web"], "pnpm build:platform-web && pnpm test:platform-web:built");
  assert.equal(root["test:platform-web:built"], "pnpm --filter @bpmn-lean/platform-ui-kit test:built && pnpm --filter @bpmn-lean/platform-web test:built");
  assert.equal(root["test:ui-quality:built"], "env PLAYWRIGHT_PREBUILT_WEB=true pnpm --filter @bpmn-lean/showcase-platform-ui-quality test:e2e:functional");
  assert.equal(root["test:platform-operations-checkpoint"], "pnpm build:platform-checkpoint && pnpm test:platform-operations-checkpoint:built");
  // Each name stands in full, since test-selection-coverage.test.ts follows the names to the tests that a gate runs.
  assert.equal(root["test:platform-operations-checkpoint:built"], 'case "${PLATFORM_PART:-both}" in engine) pnpm test:platform-part:engine:built ;; product) pnpm test:platform-part:product:built ;; both) pnpm test:platform-part:both:built ;; *) echo "PLATFORM_PART must be engine or product" >&2; exit 64 ;; esac');
  assert.equal(root["test:platform-part:both:built"], 'node scripts/run-every.ts "pnpm test:platform-part:engine:built" "pnpm test:platform-part:product:built"');
  const platformSuites = ["engine", "product"].flatMap((part) => {
    const [runner, ...commands] = (root[`test:platform-part:${part}:built`] ?? "").split(/"\s*"?/u).filter((command) => command !== "");
    assert.equal(runner, "node scripts/run-every.ts ");
    return commands;
  });
  assert.ok(platformSuites.length >= 20, "the suites were read");
  assert.equal(new Set(platformSuites).size, platformSuites.length, "no suite runs in both parts");
  assert.equal(root["build:showcase-runtime"], "pnpm --filter @bpmn-lean/platform-server... --filter @bpmn-lean/temporal-host... --filter @bpmn-lean/platform-ui-kit... --if-present run build");
  assert.equal(root["build:showcase-mue-preview-alpha"], "pnpm build:release-product2");
  assert.equal(root["build:release-product2"], "pnpm --filter @bpmn-lean/platform-server... --filter @bpmn-lean/temporal-host... --filter @bpmn-lean/platform-web... --if-present run build");
  assert.doesNotMatch(root["build:showcase-runtime"] ?? "", /platform-web/u);
  // The compile of every project took over from both; a second compile path would drift from it.
  assert.deepEqual([root["test:showcase:types"], root["build:showcase-types"]], [undefined, undefined]);
  assert.equal(root["hosted:start"], undefined);
  for (const name of [
    "test:showcase:m1",
    "test:showcase:m2",
    "test:showcase:m2-correlated-message-ingress",
    "test:showcase:m2-message-start-ingress",
    "test:showcase:m2-process-instance-search",
    "test:showcase:m3-human-work",
    "test:showcase:m4-incident-operations",
    "test:showcase:mue-preview-alpha",
  ]) {
    assert.match(root[name] ?? "", /^pnpm build:release-product2 && pnpm test:showcase:[^ ]+:built$/u);
    assert.equal(matches(root[name] ?? "", /\bbuild:/gu), 1, `${name} must prepare the union Product 2 graph once`);
  }
  const prebuiltShowcaseCommands = new Map([
    ["test:showcase:m1:built", 1],
    ["test:showcase:m2-definition-scheduling:built", 1],
    ["test:showcase:m2-correlated-message-ingress:built", 1],
    ["test:showcase:m2-message-start-ingress:built", 1],
    ["test:showcase:m2-process-instance-search:built", 1],
    ["test:showcase:m3-human-work:built", 1],
    ["test:showcase:m4-incident-operations:built", 1],
    ["test:showcase:mue-preview-alpha:built", 1],
  ]);
  for (const [name, expectedPrebuiltUses] of prebuiltShowcaseCommands) {
    assert.equal(matches(root[name] ?? "", /PLAYWRIGHT_PREBUILT_WEB=true/gu), expectedPrebuiltUses, `${name} must reuse the prepared production web build`);
  }
  for (const name of [
    "test:platform-foundation:built",
    "test:platform-m1:built",
    "test:platform-process-search-checkpoint:built",
    "test:platform-work-checkpoint:built",
    "test:platform-part:engine:built",
    "test:platform-part:product:built",
    "test:showcase:m2:built",
    "test:showcase:m3-human-work:built",
    "test:showcase:m4-incident-operations:built",
    "test:showcase:mue-preview-alpha:built",
    "test:ui-quality:built",
  ]) {
    assert.doesNotMatch(root[name] ?? "", /(?:^|\s)(?:pnpm\s+)?(?:run\s+)?build(?::|\s)/u, `${name} must reuse prepared artifacts`);
  }
  assert.equal(web.prebuild, undefined);
  assert.equal(web["test:built"], "pnpm run type-test && node --test --test-concurrency=1 test/*.test.ts");
  assert.equal(uiKit["test:built"], "pnpm type-test && node --test --test-concurrency=1 test/*.test.ts");
  assert.doesNotMatch(root["test:platform-web:built"] ?? "", /build/u);
  assert.doesNotMatch(root["test:ui-quality:built"] ?? "", /build/u);
  assert.match(playwrightConfig, /PLAYWRIGHT_PREBUILT_WEB/u);
  assert.equal(linesContaining(verifyScript, "test:infrastructure"), 1);
  assert.equal(linesContaining(verifyScript, "build:verification-typescript"), 1);
  assert.equal(matches(verifyScript, /run test:kernel$/gmu), 1);
  for (const command of [
    "test:bpmn-source:built", "test:differential:built", "test:differential-invariance:built", "test:temporal-host:hosted:built", "test:temporal-capacity:hosted:built", "test:temporal-failing:hosted:built", "test:temporal-silent:hosted:built", "test:temporal-rebuild:hosted:built", "test:differential:hosted:built",
    "test:engine-api:hosted:built",
  ]) {
    assert.equal(linesContaining(verifyScript, command), 1);
  }
  assert.doesNotMatch(verifyScript, /test:contracts|check:source-hygiene|test:infrastructure:runtime/u);
  assert.doesNotMatch(verifyScript, /lake\.sh build checkCheckedSourceRelationExperiment/u);
  for (const stage of ["verify_common", "verify_lean_library", "verify_lean_checks", "verify_lean_clean", "verify_lean_increments", "verify_lean_measured", "verify_runtime", "verify_cib_oracle", "verify_temporal", "verify_temporal_capacity", "verify_temporal_failing", "verify_temporal_silent", "verify_temporal_rebuild", "verify_temporal_differential", "verify_pipeline"]) {
    assert.notEqual(shellFunction(verifyScript, stage), null, `${stage} must own one verification stage`);
  }
  // Guard 6's axiom scan and the cross-cone compositions run after the library build, in the lane that owns it; guard
  // 15's timed lanes never include them.
  assert.match(
    shellFunction(verifyScript, "verify_lean_library") ?? "",
    /lake\.sh build Kernel kernelRun\n[\s\S]*lake\.sh run scripts\/kernel-axioms\.lean --self-test\n\s+\.\/scripts\/lake\.sh run scripts\/kernel-axioms\.lean\n/u,
  );
  assert.match(
    shellFunction(verifyScript, "verify_lean_library") ?? "",
    /lake\.sh build Kernel kernelRun\n[\s\S]*\n\s+\.\/scripts\/lake\.sh env lean scripts\/kernel-compositions\.lean\n/u,
  );
  for (const stage of ["verify_lean_checks", "verify_lean_clean", "verify_lean_increments", "verify_lean_measured"]) {
    assert.doesNotMatch(shellFunction(verifyScript, stage) ?? "", /kernel-axioms|kernel-compositions/u, `${stage} is a guard 15 lane`);
  }
  assert.match(verifyScript, /all\)\n\s+verify_common\n\s+verify_lean_library\n\s+verify_lean_measured\n\s+verify_runtime\n\s+verify_cib_oracle\n\s+verify_differential\n\s+verify_differential_invariance\n\s+verify_temporal\n\s+verify_temporal_capacity\n\s+verify_temporal_failing\n\s+verify_temporal_silent\n\s+verify_temporal_rebuild\n\s+verify_temporal_differential\n\s+verify_pipeline\n\s+;;/u);
  assert.match(shellFunction(verifyScript, "verify_lean_measured") ?? "", /verify_lean_checks\n\s+verify_lean_clean\n\s+verify_lean_clean\n\s+verify_lean_increments\n\s+node scripts\/kernel-build-budget\.ts bound /u);
  assert.match(verifyScript, /lean-library\) verify_lean_library ;;/u);
  assert.match(verifyScript, /lean-checks\) verify_lean_checks ;;/u);
  assert.match(verifyScript, /lean-clean\) verify_lean_clean ;;/u);
  assert.match(verifyScript, /lean-increments\) verify_lean_increments ;;/u);
  assert.match(verifyScript, /runtime\) verify_common; verify_runtime ;;/u);
  assert.match(verifyScript, /cib-oracle\) verify_cib_oracle ;;/u);
  // The live engine took a third to half of the runtime job, past 70% of its limit on a slower runner (Verify runs 52139864943, 52147621573).
  assert.doesNotMatch(shellFunction(verifyScript, "verify_runtime") ?? "", /cibseven/u);
  assert.match(verifyScript, /  temporal\) verify_temporal ;;/u);
  assert.match(verifyScript, /  temporal-capacity\) verify_temporal_capacity ;;/u);
  assert.match(verifyScript, /  temporal-failing\) verify_temporal_failing ;;/u);
  assert.match(verifyScript, /  temporal-silent\) verify_temporal_silent ;;/u);
  assert.match(verifyScript, /  temporal-rebuild\) verify_temporal_rebuild ;;/u);
  assert.match(verifyScript, /  temporal-differential\) verify_temporal_differential ;;/u);
  assert.match(verifyScript, /pipeline\) verify_pipeline ;;/u);
  assert.match(pipelineScript, /build:differential/u);
  assert.match(
    pipelineScript,
    /"kernelRun"/u,
  );
  assert.doesNotMatch(pipelineScript, /--no-parallel-scavenge|--no-sparkplug/u);
  assert.doesNotMatch(pipelineScript, /runProjectCommand\("tsc"/u);
});

test("serves every real-host showcase from the production web build", async () => {
  const configPaths = [
    "showcase/m1-definition-deployment/playwright.config.ts",
    "showcase/m2-definition-scheduling/playwright.config.ts",
    "showcase/m2-correlated-message-ingress/playwright.config.ts",
    "showcase/m2-message-start-ingress/playwright.config.ts",
    "showcase/m2-process-instance-search/playwright.config.ts",
    "showcase/m3-human-work/playwright.config.ts",
    "showcase/m4-incident-operations/playwright.config.ts",
    "showcase/mue-preview-alpha/playwright.config.ts",
  ];
  const configs = await Promise.all(configPaths.map(async (configPath) => [configPath, await read(configPath)] as const));
  const nonProductionConfigs = configs.flatMap(([configPath, source]) => {
    const buildsUnlessPrebuilt = /PLAYWRIGHT_PREBUILT_WEB/u.test(source) && /build:platform-web/u.test(source);
    const previewsProductionOutput = /exec vite preview/u.test(source);
    const startsDevelopmentServer = /exec vite --host/u.test(source);
    return buildsUnlessPrebuilt && previewsProductionOutput && !startsDevelopmentServer ? [] : [configPath];
  });

  assert.deepEqual(nonProductionConfigs, []);
});

test("keeps the MUE Preview release graphs build-once", async () => {
  const root = scripts(await read("package.json"));

  assert.equal(
    root["test:release:mue-preview-alpha"],
    "pnpm build:release-product2 && pnpm test:showcase:mue-preview-alpha:built && pnpm test:ui-quality:built",
  );
  assert.equal(matches(root["test:release:mue-preview-beta"] ?? "", /\bbuild:/gu), 1);
});

function scripts(source: string): Readonly<Record<string, string>> {
  return (JSON.parse(source) as Readonly<{ scripts?: Readonly<Record<string, string>> }>).scripts ?? {};
}

function linesContaining(source: string, value: string): number {
  return source.split("\n").filter((line) => line.includes(value)).length;
}

function matches(source: string, pattern: RegExp): number {
  return source.match(pattern)?.length ?? 0;
}

function shellFunction(source: string, name: string): string | null {
  return new RegExp(`^${name}\\(\\) \\{\\n([\\s\\S]*?)^\\}`, "mu").exec(source)?.[1] ?? null;
}

async function read(relativePath: string): Promise<string> {
  return await readFile(path.join(projectRoot, relativePath), "utf8");
}
