import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { glob, mkdtemp, readdir, readFile } from "node:fs/promises";
import { tmpdir } from "node:os";
import path from "node:path";
import { test } from "node:test";
import { fileURLToPath } from "node:url";

/** Locks portable contributor bootstrap, diagnostics, and external-source pins. */
const projectRoot = fileURLToPath(new URL("../", import.meta.url));

type WorkspacePackage = Readonly<{
  path: string;
}>;

/**
 * Run a repository command and fail on a nonzero status.
 *
 * The timeout is a hang guard, not a performance budget. `doctor.sh verify` hashes the pinned BPMN
 * corpus and measures 5.9 to 6.9 seconds on an idle development machine, so a ten-second bound left
 * roughly 1.5x headroom and failed intermittently under this suite's concurrent runner, reporting a
 * timeout as a doctor failure. A minute still catches a genuine hang while leaving the margin a
 * CPU-bound command needs when it is competing for cores.
 */
function runProjectCommand(command: string, args: ReadonlyArray<string>): string {
  const result = spawnSync(command, args, {
    cwd: projectRoot,
    encoding: "utf8",
    timeout: 60_000,
  });
  assert.equal(
    result.status,
    0,
    `${command} ${args.join(" ")} failed:\n${result.stdout}${result.stderr}`,
  );
  return result.stdout;
}

/** Sorted as `doctor.sh` sorts them: pnpm lists projects in dependency order since a release between 12.18.0 and 12.29.0. */
function workspacePackagePaths(): ReadonlyArray<string> {
  const packages = JSON.parse(runProjectCommand(
    "./scripts/pnpm.sh",
    ["list", "--recursive", "--depth", "-1", "--json"],
  )) as ReadonlyArray<WorkspacePackage>;
  return packages.map(({ path: packagePath }) => packagePath).sort();
}

async function workspaceDependencyOwner(dependencyName: string): Promise<string> {
  const owners: Array<string> = [];
  for (const packagePath of workspacePackagePaths()) {
    const manifestPath = path.join(packagePath, "package.json");
    const manifest = JSON.parse(await readFile(manifestPath, "utf8")) as Readonly<{
      dependencies?: Readonly<Record<string, string>>;
      devDependencies?: Readonly<Record<string, string>>;
    }>;
    const declaredVersion = manifest.dependencies?.[dependencyName]
      ?? manifest.devDependencies?.[dependencyName];
    if (declaredVersion !== undefined) {
      owners.push(
        `${path.relative(projectRoot, manifestPath)} declares ${dependencyName}@${declaredVersion}`,
      );
    }
  }
  assert.notEqual(owners.length, 0, dependencyName);
  return owners.join(", ");
}

type LockedSource = Readonly<{
  scope: string;
  relativePath: string;
  remote: string;
  reference: string;
  revision: string;
  materialKind: string;
}>;

function decodeLock(text: string): ReadonlyArray<LockedSource> {
  return text
    .split("\n")
    .filter((line) => line.length > 0 && !line.startsWith("#"))
    .map((line) => {
      const [scope, relativePath, remote, reference, revision, materialKind] =
        line.split("\t");
      assert.ok(
        scope && relativePath && remote && reference && revision && materialKind,
        line,
      );
      return { scope, relativePath, remote, reference, revision, materialKind };
    });
}

test("locks every registered external Git checkout for portable setup", async () => {
  const [lockText, sources] = await Promise.all([
    readFile(path.join(projectRoot, "scripts/external-sources.lock"), "utf8"),
    readFile(path.join(projectRoot, "docs/SOURCES.md"), "utf8"),
  ]);
  const locked = decodeLock(lockText);

  assert.equal(locked.length, 19);
  assert.deepEqual(
    locked.filter((source) => source.scope === "verify")
      .map((source) => source.relativePath),
    [],
  );
  assert.deepEqual(
    locked.filter((source) => source.scope === "adoption")
      .map((source) => source.relativePath),
    ["a12/a12-workflows"],
  );
  for (const source of locked) {
    assert.match(source.remote, /^https:\/\/github\.com\/.+\.git$/u);
    assert.match(source.reference, /^(?:commit|tag:[A-Za-z0-9._-]+)$/u);
    assert.match(source.revision, /^[0-9a-f]{40}$/u);
    assert.match(
      source.materialKind,
      /^(?:repository|submodule:[A-Za-z0-9._/-]+)$/u,
    );
    assert.match(sources, new RegExp(source.relativePath.replaceAll("/", "\\/"), "u"));
    assert.match(sources, new RegExp(source.revision, "u"));
  }
  assert.deepEqual(
    locked.filter((source) => source.materialKind.startsWith("submodule:"))
      .map((source) => [source.relativePath, source.revision]),
    [
      [
        "temporal/sdk-typescript/packages/core-bridge/sdk-core",
        "3dac9013b9031e5ffd51d7335838585b2db42efb",
      ],
      [
        "webassembly-spec/document/core/util/katex",
        "e751278cff42fada16dba6df331fda52aaa90f73",
      ],
      [
        "wasm-spectec/document/core/util/katex",
        "e751278cff42fada16dba6df331fda52aaa90f73",
      ],
      [
        "spectec/document/core/util/katex",
        "e751278cff42fada16dba6df331fda52aaa90f73",
      ],
    ],
  );
  assert.deepEqual(
    locked.filter((source) => source.reference.startsWith("tag:"))
      .map((source) => [source.relativePath, source.reference]),
    [
      ["fuml-reference-implementation", "tag:v1.5.0a"],
      ["webassembly-spec/document/core/util/katex", "tag:v0.13.19"],
      ["wasm-spectec/document/core/util/katex", "tag:v0.13.19"],
      ["spectec/document/core/util/katex", "tag:v0.13.19"],
    ],
  );
});

test("owns setup, fail-closed scoped preflights, doctor, and CI provisioning", async () => {
  const [
    setup,
    preflight,
    doctor,
    verification,
    corpusFetch,
    workflow,
    uiQualityWorkflow,
    packageManifest,
    webPackageManifest,
    m1ShowcasePackageManifest,
    m2ShowcasePackageManifest,
    m3ShowcasePackageManifest,
    caches,
    mavenWrapperProperties,
  ] =
    await Promise.all([
      readFile(path.join(projectRoot, "scripts/setup-external-sources.sh"), "utf8"),
      readFile(path.join(projectRoot, "scripts/check-external-sources.sh"), "utf8"),
      readFile(path.join(projectRoot, "scripts/doctor.sh"), "utf8"),
      readFile(path.join(projectRoot, "scripts/verify.sh"), "utf8"),
      readFile(path.join(projectRoot, "scripts/fetch-bpmn-corpus.sh"), "utf8"),
      readFile(path.join(projectRoot, ".github/workflows/verify.yml"), "utf8"),
      readFile(path.join(projectRoot, ".github/workflows/ui-quality.yml"), "utf8"),
      readFile(path.join(projectRoot, "package.json"), "utf8"),
      readFile(path.join(projectRoot, "platform/apps/web/package.json"), "utf8"),
      readFile(path.join(projectRoot, "showcase/m1-definition-deployment/package.json"), "utf8"),
      readFile(path.join(projectRoot, "showcase/m2-definition-scheduling/package.json"), "utf8"),
      readFile(path.join(projectRoot, "showcase/m3-human-work/package.json"), "utf8"),
      readFile(path.join(projectRoot, "scripts/workspace-cache.lock"), "utf8"),
      readFile(path.join(projectRoot, "runners/cibseven/.mvn/wrapper/maven-wrapper.properties"), "utf8"),
    ]);

  assert.match(setup, /external-sources\.lock/u);
  assert.match(setup, /fetch-bpmn-corpus\.sh/u);
  assert.match(setup, /git clone/u);
  assert.match(setup, /submodule update --init/u);
  assert.match(setup, /rev-parse --show-toplevel/u);
  assert.doesNotMatch(setup, /if test -e "\$checkout"; then\s+continue/u);
  assert.match(setup, /exists but is not a Git checkout root/u);
  assert.match(preflight, /verify-bpmn-corpus\.sh/u);
  assert.match(preflight, /git -C "\$checkout" rev-parse HEAD/u);
  assert.match(preflight, /git -C "\$checkout" remote get-url origin/u);
  assert.match(preflight, /refs\/tags\/\$\{reference#tag:\}/u);
  assert.match(preflight, /HEAD:\$submodule_path/u);
  assert.match(preflight, /rev-parse --show-toplevel/u);
  assert.match(doctor, /check-external-sources\.sh/u);
  // The pin values themselves are owned by scripts/pinned-toolchain.test.ts; the
  // doctor's obligation here is to report both tools from that single owner.
  assert.match(doctor, /pinned-toolchain\.sh/u);
  assert.match(doctor, /DOCTOR_OK Node \$required_node_version/u);
  assert.match(doctor, /DOCTOR_OK pnpm \$required_pnpm_version/u);
  assert.match(doctor, /DOCTOR_EXTERNAL_DECLARED/u);
  assert.match(doctor, /DOCTOR_DEPENDENCY_OWNER/u);
  assert.match(doctor, /workspace-cache\.lock/u);
  assert.match(doctor, /DOCTOR_CACHE/u);
  assert.match(doctor, /DOCTOR_CACHE_ARTIFACT/u);
  assert.match(doctor, /check_command unzip/u);
  assert.match(doctor, /2e181515ce8ae14b7a904c40bb4794831f5fd1d9641107a13b916af15af4001a/u);
  assert.match(verification, /doctor\.sh verify/u);
  // The A12 checkout is a research input only; no default or optional gate reads it (CLAUDE.md licence boundary).
  assert.doesNotMatch(verification, /a12/iu);
  assert.match(corpusFetch, /mktemp -d "\$corpus_parent\/\.bpmn-corpus-fetch\.XXXXXX"/u);
  assert.match(workflow, /setup-external-sources\.sh verify/u);
  assert.doesNotMatch(workflow, /playwright|chromium|test:showcase:m\d+/iu);
  assert.match(uiQualityWorkflow, /mcr\.microsoft\.com\/playwright@sha256:/u);
  assert.match(uiQualityWorkflow, /test:release:product2/u);
  assert.match(workflow, /sudo apt-get install --no-install-recommends --yes libxml2-utils/u);
  assert.doesNotMatch(workflow, /if: runner\.os/u);
  // The corpus cache path is written as an expression, so the relative-segment guard below can
  // only see the template. `pwd` is what makes the exported root absolute, and absolute is what
  // actions/cache requires; without it the expansion reintroduces the segment the guard rejects.
  assert.match(workflow, /BPMN_EXTERNAL_ROOT=[^\n]*pwd\)[^\n]*>> "\$GITHUB_ENV"/u);
  assert.match(packageManifest, /"test:showcase:m1"/u);
  assert.match(packageManifest, /"test:showcase:m2"/u);
  assert.match(packageManifest, /"test:showcase:m3-human-work"/u);
  const webManifest = JSON.parse(webPackageManifest) as {
    dependencies?: Record<string, string>;
    devDependencies?: Record<string, string>;
  };
  assert.equal(webManifest.dependencies?.["@playwright/test"], undefined);
  assert.equal(webManifest.devDependencies?.["@playwright/test"], undefined);
  const showcaseManifests = [
    m1ShowcasePackageManifest,
    m2ShowcasePackageManifest,
    m3ShowcasePackageManifest,
  ].map((source) =>
    JSON.parse(source) as {
      dependencies?: Record<string, string>;
      devDependencies?: Record<string, string>;
    }
  );
  for (const showcaseManifest of showcaseManifests) {
    assert.equal(showcaseManifest.dependencies?.["@playwright/test"], undefined);
    assert.match(showcaseManifest.devDependencies?.["@playwright/test"] ?? "", /^\d+\.\d+\.\d+$/u);
    assert.equal(
      showcaseManifest.devDependencies?.["@bpmn-lean/temporal-host"],
      "workspace:*",
    );
  }
  assert.equal(
    showcaseManifests[1]?.devDependencies?.["@playwright/test"],
    showcaseManifests[0]?.devDependencies?.["@playwright/test"],
  );
  assert.equal(
    showcaseManifests[2]?.devDependencies?.["@playwright/test"],
    showcaseManifests[0]?.devDependencies?.["@playwright/test"],
  );
  assert.match(
    mavenWrapperProperties,
    /^distributionSha256Sum=2e181515ce8ae14b7a904c40bb4794831f5fd1d9641107a13b916af15af4001a$/mu,
  );
  for (const dependencyOwner of [
    ".nvmrc",
    ".node-version",
    "pnpm-workspace.yaml",
    "pnpm-lock.yaml",
    "lean-toolchain",
    "lakefile.toml",
    "lake-manifest.json",
    "runners/cibseven/pom.xml",
    "runners/cibseven/.mvn/wrapper/maven-wrapper.properties",
    "runners/cibseven/.mvn/wrapper/maven-wrapper.jar",
    "scripts/external-sources.lock",
    "scripts/workspace-cache.lock",
    "docs/reference/bpmn-2.0.2/LOCAL-CORPUS.sha256",
  ]) {
    assert.ok(doctor.includes(`  ${dependencyOwner}`), dependencyOwner);
  }
  assert.match(caches, /^dependency\tnode_modules\tpnpm-lock\.yaml$/mu);
  assert.match(caches, /^cache\t\.cache\/temporal-cli\tTemporal CLI v1\.8\.1$/mu);
  assert.match(caches, /^cache\t\.cache\/temporal-test-server\tworkspace-dependency:@temporalio\/testing$/mu);
  assert.match(caches, /^external-cache\t\$MAVEN_USER_HOME\/repository\tMaven artifact repository$/mu);
  assert.match(caches, /^external-cache\t\$PLAYWRIGHT_BROWSERS_PATH\tworkspace-dependency:@playwright\/test$/mu);
  assert.match(doctor, /\$PLAYWRIGHT_BROWSERS_PATH\) material_path="\$playwright_browsers_path"/u);
  assert.deepEqual(
    caches.split("\n")
      .filter((line) => line.length > 0 && !line.startsWith("#"))
      .map((line) => line.split("\t")[1]),
    [
      "node_modules",
      ".pnpm-store",
      ".lake",
      ".uv-cache",
      "dist",
      "coverage",
      ".cache/temporal-cli",
      ".cache/temporal-test-server",
      "runners/cibseven/target",
      "$MAVEN_USER_HOME/repository",
      "$MAVEN_USER_HOME/wrapper/dists",
      "$PLAYWRIGHT_BROWSERS_PATH",
      "$BPMN_EXTERNAL_ROOT/omg-bpmn-2.0.2/BPMN-2.0.2.md",
      "$BPMN_EXTERNAL_ROOT/omg-bpmn-2.0.2/BPMN-2_0_2_images",
    ],
  );
});

test("doctor derives every workspace dependency owner and build cache from pnpm", async () => {
  const doctorOutput = runProjectCommand("./scripts/doctor.sh", ["verify"]);
  const reportedOwners = new Set(
    [...doctorOutput.matchAll(/^DOCTOR_DEPENDENCY_OWNER (?<path>.+) sha256=/gmu)]
      .flatMap((match) => match.groups?.path === undefined ? [] : [match.groups.path]),
  );
  const reportedCaches = new Set(
    [...doctorOutput.matchAll(/^DOCTOR_CACHE .+ path=(?<path>\S+) owner=/gmu)]
      .flatMap((match) => match.groups?.path === undefined ? [] : [match.groups.path]),
  );
  const reportedCacheOwners = new Map(
    [...doctorOutput.matchAll(/^DOCTOR_CACHE .+ path=(?<path>\S+) owner=(?<owner>.+)$/gmu)]
      .flatMap((match) => match.groups?.path === undefined || match.groups.owner === undefined
        ? []
        : [[match.groups.path, match.groups.owner] as const]),
  );

  for (const packagePath of workspacePackagePaths()) {
    const relativePackagePath = path.relative(projectRoot, packagePath);
    const manifestPath = relativePackagePath.length === 0
      ? "package.json"
      : `${relativePackagePath}/package.json`;
    assert.ok(reportedOwners.has(manifestPath), manifestPath);
    if (relativePackagePath.length > 0) {
      assert.ok(reportedCaches.has(`${relativePackagePath}/dist`), relativePackagePath);
    }
  }
  assert.equal(
    reportedCacheOwners.get(".cache/temporal-test-server"),
    await workspaceDependencyOwner("@temporalio/testing"),
  );
  assert.equal(
    reportedCacheOwners.get("$PLAYWRIGHT_BROWSERS_PATH"),
    await workspaceDependencyOwner("@playwright/test"),
  );
});

test("external evidence consumers fail closed and honor the shared root", async () => {
  const [
    metamodel,
    miwg,
    breadth,
    cibGate,
    cibTests,
    validator,
    sharedRoot,
  ] = await Promise.all([
    readFile(path.join(projectRoot, "scripts/check-bpmn-semantic-process-metamodel.ts"), "utf8"),
    readFile(path.join(projectRoot, "packages/bpmn-source/calibration/miwg-observation.ts"), "utf8"),
    readFile(path.join(projectRoot, "scripts/cib-bpmn-breadth.ts"), "utf8"),
    readFile(path.join(projectRoot, "scripts/test-cibseven-oracle.sh"), "utf8"),
    readFile(path.join(projectRoot, "scripts/run-cibseven-tests.ts"), "utf8"),
    readFile(path.join(projectRoot, "scripts/validate-bpmn-xml.sh"), "utf8"),
    readFile(path.join(projectRoot, "scripts/external-root.ts"), "utf8"),
  ]);

  // The TypeScript consumers honor the root through the one helper that reads `BPMN_EXTERNAL_ROOT`.
  for (const consumer of [metamodel, miwg, breadth]) {
    assert.match(consumer, /import \{ externalRoot \} from "[./]*(scripts\/)?external-root\.ts";/u);
  }
  assert.match(sharedRoot, /BPMN_EXTERNAL_ROOT/u);
  assert.match(validator, /BPMN_EXTERNAL_ROOT/u);
  assert.doesNotMatch(metamodel, /METAMODEL_CHECK skipped/u);
  assert.doesNotMatch(miwg, /BPMN_MIWG_IMPORT skipped/u);
  assert.match(cibGate, /check-external-sources\.sh" verify/u);
  assert.doesNotMatch(cibGate, /runner_a12_model/u);
  assert.match(cibTests, /!CibSevenMappedSuccessScenarioRunnerTest/u);
  assert.match(cibTests, /!CibSevenMappedBoundaryErrorScenarioRunnerTest/u);
  assert.match(cibTests, /resolveCibSevenMavenTimeoutMs/u);
  assert.match(cibTests, /wrapCibSevenMavenFailure/u);
  assert.doesNotMatch(cibTests, /externalTargetCarriesTheReviewedEmptyAttributeShape/u);
  assert.doesNotMatch(validator, /well-formedness only/u);
});

/**
 * Requires the default lane to pass without any optional external cache.
 *
 * The `verify` scope is declared complete for the MIT engine and hosted runs with only the hash-bound
 * OMG corpus, so a gate that reads an artifact the cache lock marks optional is green on whichever
 * machine happens to hold it and red everywhere else. That shipped once: the normative-reference
 * guard read the Markdown conversion of the OMG PDF and failed both hosted platforms while every
 * local gate passed.
 *
 * The probe set is derived from the lock rather than listed, so a file that starts reading an
 * optional cache tomorrow is covered without editing this guard, and the oracle is the lane's real
 * behavior rather than a lexical proxy for tolerating absence.
 */
test("no default-lane gate requires an optional external cache", async () => {
  const caches = await readFile(
    path.join(projectRoot, "scripts/workspace-cache.lock"),
    "utf8",
  );
  const optional = caches
    .split("\n")
    .filter((line) => line.startsWith("external-cache\t"))
    .map((line) => line.split("\t"))
    .filter(([, , owner]) => owner?.startsWith("optional") === true)
    .flatMap(([, cachePath]) => (cachePath === undefined ? [] : [path.basename(cachePath)]));
  assert.ok(optional.length > 0, "the lock declares no optional external cache");

  // This file names those paths to lock the inventory above, and a guard cannot be its own probe
  // without recursing, so it is excluded by identity rather than by a listed exception.
  const self = path.relative(projectRoot, fileURLToPath(import.meta.url));
  const readers: string[] = [];
  for await (const entry of glob("scripts/*.test.ts", { cwd: projectRoot })) {
    const source = await readFile(path.join(projectRoot, entry), "utf8");
    if (entry !== self && optional.some((name) => source.includes(name))) {
      readers.push(entry);
    }
  }
  // Anti-vacuity: an empty probe set would pass this test while proving nothing about the lane.
  assert.ok(readers.length > 0, "no default-lane gate mentions an optional external cache");

  const absentRoot = await mkdtemp(path.join(tmpdir(), "bpmn-absent-external-"));
  // `NODE_TEST_CONTEXT` must not reach the probe. Inherited, the spawned runner believes it is
  // already a test child, reports over IPC, and exits `0` however many assertions failed — which
  // made an earlier version of this guard accept a deliberately seeded reacquisition.
  const { NODE_TEST_CONTEXT: _runnerContext, ...environment } = process.env;
  const probe = spawnSync(process.execPath, ["--test", ...readers], {
    cwd: projectRoot,
    encoding: "utf8",
    env: { ...environment, BPMN_EXTERNAL_ROOT: absentRoot },
  });

  assert.equal(
    probe.status,
    0,
    `${readers.join(", ")} require an optional external cache:\n${probe.stdout}${probe.stderr}`,
  );
});

/** Yields each `path:` value declared by an `actions/cache` step, one entry per cached path. */
function cachedPaths(workflow: string): ReadonlyArray<string> {
  return workflow
    .split(/^ *- name:/mu)
    .filter((step) => /uses: actions\/cache@/u.test(step))
    .flatMap((step) => {
      const declaration =
        /^ *path: *(?<block>\|-?|>-?)?(?<inline>.*)$(?<lines>(?:\n +\S.*)*)/mu.exec(step);
      assert.ok(declaration?.groups, `an actions/cache step declares no path:\n${step}`);
      const { block, inline = "", lines = "" } = declaration.groups;
      return block === undefined
        ? [inline.trim()]
        : lines.split("\n").map((line) => line.trim()).filter((line) => line.length > 0);
    });
}

test("every cached CI path resolves without a relative segment", async () => {
  // `actions/cache` refuses a glob containing `.` or `..` and its restore step reports only a
  // miss, so the pattern surfaces once as a post-job warning and the run stays green while
  // nothing is ever stored. The corpus cache shipped that way and saved nothing on both
  // platforms. Rejecting the segment here is the only signal that does not require reading a
  // successful run's cleanup log.
  const relativeSegment = /(^|\/)\.\.?(\/|$)/u;
  const workflows: string[] = [];
  for await (const entry of glob(".github/workflows/*.yml", { cwd: projectRoot })) {
    workflows.push(entry);
  }
  assert.ok(workflows.length > 0, "no workflow declares a cache to check");

  for (const entry of workflows) {
    const declared = cachedPaths(await readFile(path.join(projectRoot, entry), "utf8"));
    for (const cachedPath of declared) {
      assert.doesNotMatch(
        cachedPath,
        relativeSegment,
        `${entry} caches "${cachedPath}", which actions/cache silently declines to save`,
      );
    }
  }
});

test("an external-source selection names only locked sources of its scope and touches nothing otherwise", async () => {
  const root = await mkdtemp(path.join(tmpdir(), "external-selection-"));
  for (const script of ["setup-external-sources.sh", "check-external-sources.sh"]) {
    for (const [scope, selected] of [["research", "no/such-source"], ["research", "a12/a12-workflows"]] as const) {
      const run = spawnSync(path.join(projectRoot, "scripts", script), [scope, selected], {
        encoding: "utf8",
        env: { ...process.env, BPMN_EXTERNAL_ROOT: root },
      });
      assert.equal(run.status, 2, `${script} ${scope} ${selected}: ${run.stderr}`);
      assert.match(run.stderr, new RegExp(`${selected} is not a locked ${scope} source`, "u"));
    }
  }
  assert.deepEqual(await readdir(root), []);
});

test("only the external-root helper reads BPMN_EXTERNAL_ROOT in TypeScript", async () => {
  // A hand-kept consumer list above missed the shape-ledger guard, which read the variable itself and skipped when it was
  // unset (2026-12-09); scanning every TypeScript source keeps the default `../oss` and the no-skip rule for all of them.
  const readers: string[] = [];
  for await (const file of glob("{scripts,packages,model-corpus}/**/*.ts", { cwd: projectRoot, exclude: (name) => name === "node_modules" || name === "dist" })) {
    if (/process\.env(?:\["|\.)BPMN_EXTERNAL_ROOT/u.test(await readFile(path.join(projectRoot, file), "utf8"))) readers.push(file);
  }
  assert.deepEqual(readers, ["scripts/external-root.ts"]);
});
