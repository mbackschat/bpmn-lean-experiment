# Contributor setup

## Status

Implemented. This guide owns clean-machine bootstrap and diagnostics for human contributors and coding agents.

## Clean-clone path

A checkout is ready only when the exact project toolchain, workspace packages, and external verification inputs are present. From a fresh clone:

```sh
nvm install
nvm use
npm install --global --ignore-scripts --no-audit --no-fund pnpm@12.29.0
./scripts/setup-external-sources.sh verify
./scripts/pnpm.sh install --frozen-lockfile
./scripts/doctor.sh verify
./scripts/pnpm.sh run test:pre-push:verify
```

The pre-push entry point requires the checkout to be at a clean committed `HEAD`, matching the tree GitHub will verify. During development, use the local loop of the [engineering policy](kernel/ENGINEERING-POLICY.md#local-loop); do not use the complete pre-push entry point as a substitute for the red/green loop.

`setup-external-sources.sh` provisions the external sibling root at `../oss` by default. Set `BPMN_EXTERNAL_ROOT` to an absolute directory when repositories on a machine use another shared location. Setup, diagnosis, schema/metamodel checks, the explicit A12 source-adoption check, MIWG calibration, CIB breadth inventory, and the complete default gate honor that override.

The setup script is intentionally narrower than a machine package installer. Install the prerequisites listed in the top-level [README](../README.md) with the operating system's normal package manager, then let the script provision only content whose exact identity this repository owns.

Registered real-host milestone and preview browser acceptance additionally need the development-only Chromium revision pinned by Playwright. It is not a production or engine prerequisite. Install it once after the frozen workspace install, then run the applicable browser gates:

```sh
./scripts/pnpm.sh --filter @bpmn-lean/showcase-m1-definition-deployment exec playwright install chromium
./scripts/pnpm.sh run test:showcase:m1
./scripts/pnpm.sh run test:showcase:m2
./scripts/pnpm.sh run test:showcase:m3-human-work
./scripts/pnpm.sh run test:showcase:m4-incident-operations
./scripts/pnpm.sh run test:showcase:mue-preview-alpha
./scripts/pnpm.sh run test:release:mue-preview-alpha
./scripts/pnpm.sh run test:release:mue-preview-beta
```

The MUE Preview Beta command builds the Product 2 graph once, then reuses the Alpha and definition-scoped correlated Message real-host journeys plus the deterministic UI-quality lane. It creates no separate Beta showcase package.

Hosted Linux CI uses `playwright install --with-deps chromium` to provision both that browser revision and its image-specific shared libraries before running the same acceptance commands. The Playwright packages, browser binary, and host libraries do not enter the static web distribution or reachable production package graph.

Tokei-backed README statistics are a maintainer-only publication aid. Tokei is available only on the maintainer's machine and is not required by contributor setup, hooks, normal builds, tests, or CI.

Product 2 shared-persistence work has a separate opt-in PostgreSQL 18 lane. On macOS install `postgresql@18` with Homebrew, but do not start a persistent service merely for tests. `./scripts/pnpm.sh run test:platform-postgresql:runtime:local` is the smallest runtime and migration witness. `./scripts/pnpm.sh run test:platform-postgresql:local` creates one isolated temporary cluster, builds the complete shared API, recovery-worker, and migration graph once, checks the strict PostgreSQL harness, gives each reuse-only package suite its own temporary database, and removes the cluster. Ordinary package, platform, Product 1, and complete engine gates neither require nor start PostgreSQL. Set `POSTGRESQL_BIN_DIR` only when the PostgreSQL 18 binaries are outside `/opt/homebrew/opt/postgresql@18/bin` and outside `PATH`.

## Evaluation distribution

To run the product without Docker, follow the [quick start of the local mode](../platform/apps/server/README.md#quick-start).

The explicit evaluation path requires Docker Engine with Compose v2. It does not require a host PostgreSQL or Temporal installation and is not part of ordinary contributor verification. Set it up once with [the commands of the README](../README.md#evaluate-the-current-kernel), which build it, register its Namespace and create the engine's population. From then on, start the complete shared platform and Product 1 Worker with:

```sh
./scripts/pnpm.sh run evaluation:start
```

Open [http://localhost:3000](http://localhost:3000). The first build of the four project runtime images may take several minutes; later starts reuse Docker layers and the named `postgresql-data` and `temporal-data` volumes. Stop containers without deleting state through `./scripts/pnpm.sh run evaluation:stop`. Use `./scripts/pnpm.sh run evaluation:reset` only to remove both named evaluation volumes; the platform then needs its setup again. The exact roles and passwords in `compose.yaml` are local evaluation credentials, not production defaults.

The Compose topology runs PostgreSQL 18.7, the Temporal development service, the separate migration application, one persistent Product 1 BPMN Worker, the shared Product 2 API serving the built web bundle, and the Product 2 recovery Worker. It exposes only port 3000, and that only to this computer unless you [open it on purpose](../README.md#open-the-page-to-other-computers). It is neither a production Temporal deployment nor evidence of throughput or capacity.

The BPMN Worker is the `@bpmn-lean/temporal-host` evaluation entry (`packages/temporal-host/src/evaluation-worker-main.ts`). It reads only `BPMN_TEMPORAL_*` and `BPMN_WORKER_*` variables, refuses a missing or unknown one before it connects ([those of a secured server](ARCHITECTURE.md#the-connection-to-temporal) are optional; this distribution says `BPMN_TEMPORAL_TLS: "off"`, which whoever replaces the address replaces too), and serves the business handlers that `BPMN_WORKER_EFFECTS_JSON` declares by effect protocol and operation, never by model identity. A step whose effect no entry declares waits until a Worker serves it, so its Process stays open instead of committing an undeclared result. The distribution declares a handler for every operation that a showcase-catalog, published-bundle or walkthrough model binds, and a platform test derives that set from those models and fails when one lacks a handler. The probe operation of `scenarios/service-task-effect` reports one incident and then succeeds after a Retry, as the walkthrough's incident section needs; declare a handler for a model of your own by adding an entry to that variable in `compose.yaml`.

The maintained [browser walkthrough](BPM-PLATFORM-BROWSER-WALKTHROUGH.md) is text-first and needs no screenshot tooling. A maintainer who intentionally refreshes its images additionally installs the screenshot project's pinned Chromium revision, then runs one isolated capture command:

```sh
./scripts/pnpm.sh --filter @bpmn-lean/showcase-platform-browser-walkthrough exec playwright install chromium
./scripts/pnpm.sh run walkthrough:screenshots:refresh
```

The refresh command allocates a dynamic loopback port, uses a distinct Compose project with fresh volumes, and removes those containers and volumes on success or failure. It does not reuse or delete the ordinary evaluation distribution's state.

## Provisioning scopes

| Scope | Inputs | Required for |
|---|---|---|
| `verify` | The 15-file official OMG BPMN 2.0.2 corpus; no A12 checkout | The complete MIT engine verification gate and CI |
| `adoption` | The OMG corpus plus exact A12 Workflows `release/2025.06` source at its pinned commit | Optional downstream exact-source evidence through `./scripts/test-a12-adoption.sh` |
| `research` | The OMG corpus plus every checkout registered as research input, including the A12 full-stack blueprint | Calibration, breadth inventory, and source-grounded proposal work |
| `all` | The union of `verify`, `adoption`, and `research` | A deliberately complete multi-purpose workspace |

The scope split is an architecture boundary. Default verification is complete for the MIT BPMN engine and does not obtain or inspect A12. The optional adoption lane is not a weakened default lane: when selected, it fails unless the external EUPL-1.2 checkout is present at the exact pinned pristine revision and both registered source facts pass. `verify.sh` announces `A12_ADOPTION_EVIDENCE status=not-run` so absence of downstream evidence is explicit without turning A12 into a lower-layer dependency.

Run the exact A12 source-adoption lane only after deliberately selecting that license-separated input:

```sh
./scripts/setup-external-sources.sh adoption
./scripts/doctor.sh adoption
./scripts/test-a12-adoption.sh
```

Prepare a full research workstation with:

```sh
./scripts/setup-external-sources.sh research
./scripts/doctor.sh research
```

An explicitly invoked adoption or research lane must fail when its registered input is absent or at the wrong revision. It must never skip, substitute web memory, or make a weaker claim. `all` is available when one task genuinely needs every class of material; it is not the routine setup recommendation.

## Lean builds

Ordinary Lean development runs through [`scripts/lake.sh`](../scripts/lake.sh), never `lake` or `lean` directly ([CLAUDE.md](../CLAUDE.md#verification)). Its fixed `LEAN_NUM_THREADS` pin bounds build parallelism, its fail-closed project lock is shared by every checkout of this repository, and it refuses a full build outside GitHub CI unless its first argument is `--full-build` in a terminal; full builds and suites belong to GitHub CI, and on the owner's computer the option is the owner's alone. [lakefile.toml](../lakefile.toml) caps every Lean process at 2 GiB with `-M2048`, and the [memory brake](../scripts/memory-brake.sh) stops a runaway process tree. [`scripts/pnpm.sh`](../scripts/pnpm.sh) runs every pnpm command under the same brake at the manifest's `nodeMemoryBrakeMiB` limit, which `NODE_MEMORY_BRAKE_MIB` may only lower. Lean is absent from the engine and platform runtime dependency graphs.

## What setup guarantees

[`external-sources.lock`](../scripts/external-sources.lock) is the machine-readable Git material inventory. Each row fixes a scope, relative path, canonical GitHub remote, immutable-reference kind, full 40-character commit, and whether the material is a top-level repository or a named submodule of another locked repository. A release branch is recorded in [SOURCES.md](SOURCES.md) as provenance context but never substitutes for the commit. When the inspected commit has an exact tag, the lock records and validates the tag-to-commit association; untagged sources say `commit` explicitly. The OMG corpus has a separate [official-input digest manifest](reference/bpmn-2.0.2/LOCAL-CORPUS.sha256) because it is an OMG download set rather than a Git repository.

Setup downloads the OMG inputs only from `www.omg.org`, stages them inside the target parent filesystem, verifies all hashes, and installs the corpus with one same-filesystem rename only after the complete set passes. Top-level Git inputs are cloned to temporary paths and detached at their exact revisions before atomic installation. Declared submodules are then initialized from the superproject gitlink and independently verified against their redundant lock rows. An existing initialized target is never reset, cleaned, switched, or overwritten.

If a target path is a partial or non-Git directory, or an existing checkout has the wrong revision or tracked/untracked source changes, setup stops and distinguishes those cases. Preserve the work, then explicitly repair the checkout, select another `BPMN_EXTERNAL_ROOT`, or replace the checkout after deciding that its local state is disposable. The automation does not make that destructive decision.

[`doctor.sh`](../scripts/doctor.sh) is read-only. It checks Git, curl, XML and hash tools, exact Node and pnpm versions, Java 21 using the project Java-home resolver, Lean/Lake, installed workspace packages, corpus hashes, canonical Git remotes, exact commits, declared tag associations, superproject gitlinks, and checkout cleanliness. It always lists all eighteen external Git material pins—fourteen top-level repositories and four submodules—including research inputs outside the selected scope, then verifies the selected scope.

The doctor asks pnpm for the current workspace package graph and hashes every reported package manifest, then hashes the fixed non-pnpm owners: Node selectors, pnpm workspace and frozen lock, Lean toolchain/build manifest, Maven POM/wrapper, both machine-readable external/cache inventories, and the OMG manifest. It reads shared and external cache roots from [`workspace-cache.lock`](../scripts/workspace-cache.lock), resolves dependency-backed cache owners from package-name selectors, and derives each workspace package's build-output cache from that same pnpm graph, so adding or moving a package does not require a second diagnostic inventory. The report includes `node_modules`, the pnpm store, Lean and uv caches, root and package build outputs, coverage output, both Temporal download caches, Maven build output, external Maven artifact/wrapper caches, and the optional external BPMN Markdown/figure conversion caches with present/absent status and size. It also reports the observed hashes of cached Temporal platform binaries and verifies an existing Apache Maven `3.8.8` distribution against its known SHA-256. Derived caches may be absent; their owner and regeneration identity remain visible. Required dependency material and selected source evidence may not be absent.

The Maven wrapper pins release `3.8.8` by versioned Maven Central URL and enforces distribution SHA-256 `2e181515ce8ae14b7a904c40bb4794831f5fd1d9641107a13b916af15af4001a`; the tracked wrapper JAR identifies wrapper `3.2.0`, and Git pins both wrapper files. Node `26.15.1`, pnpm `12.29.0`, Lean `v4.34.1`, Temporal SDK `1.21.0`, Temporal CLI `v1.8.1`, CIB Seven artifacts `2.0.0`/`2.2.0`, and every direct package dependency remain exact in their owning manifests. Java has one local pin, [`.sdkmanrc`](../.sdkmanrc): Temurin `21.0.13.1+2-tem` through [SDKMAN](https://sdkman.io), installed with `sdk env install`, the distribution and major version of every hosted `setup-java` step, which a fast guard holds equal (owner, 2026-12-02; it replaced the unpinned Java 21 capability range). The [Java-home resolver](../scripts/java-home.ts) takes `BPMN_JAVA_HOME` first, then the installed pin, read from the file because SDKMAN's `sdkman_auto_env` switches only interactive shells, then a Java 21 `JAVA_HOME`, the platform's Java 21 and `PATH`, so a machine without SDKMAN still runs on any Java 21; the doctor reports the resolved home. Temurin is GPLv2 with the Classpath Exception and serves only the CIB Seven oracle's local compile and probes, never the kernel or the products; removing the pin deletes the file and the resolver's pin step.

The Node and pnpm pins have exactly one owner: [package.json](../package.json) declares pnpm through `packageManager` and Node through `engines.node`. [`pinned-toolchain.sh`](../scripts/pinned-toolchain.sh) reads that manifest and prints both as shell assignments, and the pnpm wrapper, the doctor, and the CI setup steps derive their required versions from it. Bumping either tool therefore edits that one manifest field plus the prose that quotes it; an executable guard fails when a Node selector, `engines` entry, derived consumer, or documented version disagrees with the owner.

Node 26 does not bundle Corepack. The clean-clone path installs the existing pinned pnpm through npm with dependency scripts disabled; ordinary project commands continue through the pnpm wrapper.

Targeted diagnostics may override `BPMN_XSD_PATH`, `BPMN_CMOF_PATH`, or `BPMN_MIWG_ROOT`. Those variables select another complete input for the named command; they do not allow the default gate or CI to omit an input. `BPMN_EXTERNAL_ROOT` applies uniformly to all four setup/check/doctor scopes and to the optional A12 adoption harness. A cold or contended host may set `BPMN_CIB_MAVEN_TIMEOUT_MS` to a larger positive integer of milliseconds for each release-specific CIB Maven invocation; the normal workstation deadline remains 120000 milliseconds.

## Why the engine repository has no submodules

Git submodules are useful when every checkout is Git-addressable, belongs inside one repository's worktree, and shares its clone/update lifecycle. This workspace fails all three conditions: the OMG normative corpus is an official download set rather than a Git repository; A12 is license-separated EUPL evidence that must remain outside the MIT project tree; and most large reference checkouts are optional research inputs rather than build or runtime dependencies.

Putting those trees into this repository as submodules would not make the workspace self-contained—the OMG fetch would still be required—and would blur the project's redistribution and dependency boundaries. It would also force ordinary engine contributors to initialize unrelated large research trees. The repository therefore owns reproducibility through an exact lock plus idempotent provisioning and fail-closed diagnosis, while keeping source material outside its worktree.

If repeated onboarding of every research tree later justifies one Git operation, create a separate `bpmn-lean-workspace` meta-repository whose submodules point at the engine and Git-addressable reference repositories. That workspace meta-repository is an optional convenience only: this engine repository must remain independently bootstrappable, CI must continue to use its setup script, and the OMG corpus must still be fetched and hash-verified.

## Fork and source-loss policy

A controlled fork is appropriate when an upstream repository cannot reliably serve a recorded commit, is deleted, or requires a stable organization-owned mirror. Create the fork only when that concrete availability risk occurs. Preserve the upstream URL and commit provenance, record the fork URL and relationship in [SOURCES.md](SOURCES.md), update the lock atomically, verify that the pinned tree is byte-identical, and review the new license/distribution boundary before relying on it.

A fork is not a place to mix instrumentation into the pristine evidence baseline. Reference-source experiments still follow [REFERENCE-INSTRUMENTATION-POLICY.md](REFERENCE-INSTRUMENTATION-POLICY.md) with a separate branch or worktree and shadow comparison. OMG artifacts must not be placed in a new Git repository without explicit owner resolution of their redistribution terms.

## CI contract

Both CI platforms provision the `verify` scope from the repository-owned OMG hash manifest before installing workspace packages and running the full MIT engine gate. They do not fetch A12. Network availability is part of provisioning, not semantic execution. Once provisioned, verification is fail-closed and offline with respect to the normative corpus identity; a missing or mismatched input fails before semantic claims are evaluated. A hosted A12 adoption job may be added only as a separately named opt-in job that invokes the same fail-closed `adoption` scope and never becomes a prerequisite for the engine gate.

Product 2 uses separate clean-commit entry points for ordinary platform, PostgreSQL, showcase compatibility (which compiles every TypeScript project), and UI work: `test:pre-push:platform` (GitHub runs its two parts in a job each, chosen by `PLATFORM_PART`), `test:pre-push:platform-postgresql` (in two jobs as well, chosen by `POSTGRESQL_PART`), `test:pre-push:showcase` and `test:pre-push:ui`. GitHub runs them; on a development computer the pnpm wrapper refuses them. A committed version is checked there and then pushed and started with `node scripts/hosted-start.ts check` and `node scripts/hosted-start.ts start <lanes>`, [the compile lane first](kernel/ENGINEERING-POLICY.md#hosted-lanes-and-budgets). These boundaries are deliberately independent so GitHub can run cross-boundary work concurrently and no wrapper serially rebuilds the same dependency graph. The hosted Verify workflow likewise skips its unrelated two-operating-system Product 1 matrix for a Product 2-only diff, while shared manifest, lockfile, workspace, documentation, and mixed changes still require Product 1 verification.

## Dependency manifests and build graph

Declare only direct production dependencies in the owning `package.json`, commit `pnpm-lock.yaml`, and require frozen-lockfile installation in CI so the lockfile remains the one exact resolution authority. Use `overrides` only for a documented transitive correction, not to duplicate the lockfile. Review the resolved production graph when adopting or upgrading a direct dependency and keep the whole graph inside the approved licence policy. Do not maintain a second hand-copied transitive-version inventory or an arbitrary resolved-package-count budget. The BPM platform uses pnpm's production licence report as its graph oracle; [`platform/license-policy.json`](../platform/license-policy.json) owns only the permissive licence allowlist and exact non-standard licence exceptions. Prefer a built-in capability, a bounded hand-written owner, or doing without over a dependency whose value is convenience.

Every workspace package that publishes `dist/` owns its own `build` script. Root build commands select a target package and let pnpm derive and topologically build its transitive workspace closure from package manifests. Do not duplicate that graph with a root-level `tsc` chain or hand-maintained package order; such a chain is allowed only after explaining a concrete limitation of pnpm's graph and obtaining owner approval.

## Dependency security procedure

Routine direct and transitive npm updates use stable releases published at least 14 days ago. [pnpm-workspace.yaml](../pnpm-workspace.yaml) enforces `minimumReleaseAge: 20160`, strict resolution, refusal of missing publication timestamps and verification of existing lockfiles. Local, CI and container installs use the same settings. Frozen lockfiles preserve identity; they do not bypass the age check. Keep dependency lifecycle scripts disabled unless individually reviewed. See [pnpm's supply-chain guidance](https://pnpm.io/supply-chain-security).

An update of the Temporal SDK also needs [`change-mark.test.ts`](../packages/temporal-host/test/change-mark.test.ts) and the hosted Temporal tests to pass. The SDK marks the interface of the interceptor that writes [the mark of each step](TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#the-mark-of-each-step) as experimental, so a release may change it without a new major version, and a step without its mark would let the lists of tasks and incidents grow old unseen.

High or critical advisories require prompt assessment of application, developer-machine and CI exposure. Active exploitation or credible package compromise requires immediate remediation: patch, disable the affected functionality or remove the dependency. An applicable security fix need not wait 14 days when delay presents the greater risk. Severity alone does not authorize blindly installing a new release; an inapplicable advisory requires recorded evidence and a review date rather than silent suppression.

1. Verify the maintainer's advisory, affected versions, fixed version and exposure in our runtime or build tools. Prefer an already aged, supported fixed release when available.
2. Select the smallest supported fix. Review published package changes, provenance where available, lifecycle scripts and newly introduced dependencies. Provenance and a clean vulnerability scan do not prove absence of malicious code.
3. If the fix is younger than 14 days, add only its exact stable `package@version` to pnpm's `minimumReleaseAgeExclude` and the register below. Record the advisory link, registry publication timestamp, expiry exactly 14 days after publication, reviewer and concrete risk justification. Review any required transitive exception separately. No wildcards, ranges, package-wide exemptions or global weakening are permitted.
4. Review the lockfile diff, run `./scripts/pnpm.sh run test:dependency-security` and relevant affected-package tests, and exercise the affected application journey. Never use automatic forced upgrades or audit-ignore flags as remediation. Any acceptance of an unresolved vulnerability requires explicit owner approval, mitigation, evidence and a review deadline; it is separate from an age exception.
5. Remove the exclusion and register row once the release reaches 14 days. The guard fails expired, broad or undocumented exceptions. Dependency changes retain the [ordinary approval requirement](../CLAUDE.md#dependencies); the exception record cannot manufacture approval.

[Dependency security CI](../.github/workflows/dependency-security.yml) runs daily at 05:43 UTC, on pull requests, pushes to `main` and manual dispatch. It installs the locked dependencies with scripts disabled, runs [the policy guard](../scripts/pnpm-project-config.test.ts) and audits runtime and development dependencies. High/critical advisories and registry failures fail the job; no full build, Lean, Docker or browser suite runs. The workflow never upgrades or auto-merges packages. GitHub schedules may be delayed, and the workflow becomes active only after it reaches the default branch. It then checks the last pushed lockfile without further pushes; unpushed changes need local checks. In public repositories GitHub disables scheduled workflows after 60 days without repository activity; see [GitHub schedule behavior](https://docs.github.com/en/actions/reference/workflows-and-actions/events-that-trigger-workflows#schedule).

Enable GitHub dependency alerts and security notifications in repository/account settings as a complementary signal; adding this workflow does not configure those settings or branch protection. A failed check is visible in Actions and PR checks, with notifications controlled by GitHub preferences. The scan detects known advisories, not all supply-chain attacks. To run the same policy and advisory checks locally after installation: `./scripts/pnpm.sh run test:dependency-security`. The complete `test:pre-push` command runs this same check before selecting code gates, even for documentation-only changes or an unchanged lockfile. Advisory findings at the high/critical threshold and registry errors fail both local and hosted qualification.

### Active security release-age exceptions

Each entry must match one exact pnpm exclusion; use UTC ISO timestamps.

| Package | Advisory | Published | Expires | Reviewer | Risk justification |
|---|---|---|---|---|---|

The `source-map-js@1.2.2` exception approved on 2026-10-07 expired on 2026-10-14, when the release reached fourteen days, and was removed. The `zod@4.6.6` exception approved on 2026-10-24 expired on 2026-10-25 for the same reason and was removed.
