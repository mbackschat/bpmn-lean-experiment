# Sources

This document owns source provenance and controlled reference navigation. Reference checkouts are not project dependencies. Recorded baseline revisions remain pristine evidence anchors; separately named local branches or worktrees may be instrumented under [REFERENCE-INSTRUMENTATION-POLICY.md](REFERENCE-INSTRUMENTATION-POLICY.md).

Hosted verification also executes external GitHub Actions. Their exact revisions are recorded where they are used, as a commit pin plus a version comment on each `uses:` line in [the workflow directory](../.github/workflows/); those files own them, and this document deliberately keeps no second copy to drift from them.

Local external reference trees live by default under repository sibling `../oss`; `BPMN_EXTERNAL_ROOT` selects another shared root. The machine-readable [`external-sources.lock`](../scripts/external-sources.lock) binds every registered top-level Git tree and Git submodule below to its canonical GitHub remote, full revision, immutable commit/exact-tag classification, relative path, material kind, and provisioning scope. Branch and release names in this document provide human provenance context only; the 40-character commit is the immutable identity, and an exact tag is additionally checked only when it resolves to that commit. The [contributor setup guide](CONTRIBUTOR-SETUP-GUIDE.md) owns clean-machine commands, complete dependency/cache inventory, diagnosis, and the decision to use an exact lock rather than engine-repository submodules. The repositories and revisions recorded here remain provenance authority, and the checkouts remain read-only research or optional adoption-evidence inputs unless an explicitly named experiment follows the instrumentation policy.

Run `./scripts/setup-external-sources.sh verify` for the normative corpus required by the default MIT engine gate, `./scripts/setup-external-sources.sh research` before source-grounded research, or `./scripts/setup-external-sources.sh adoption` before the optional exact-A12-source lane. The matching `doctor.sh` scope is the read-only preflight. `all` deliberately selects every scope. A selected evidence lane fails on absent or mismatched input; a scope not selected makes no claim and is reported as such rather than silently degraded.

## Project-created local reference checkouts

The following checkouts under default sibling `../oss` were cloned specifically for this project. Future research must inspect the applicable trees rather than relying only on remembered summaries or web search. The links show the default workspace navigation; the repository and evidence revision remain the source identity when `BPMN_EXTERNAL_ROOT` selects another location.

| Local checkout | Repository and evidence revision | Project role |
|---|---|---|
| [`cibseven/cibseven`](../../oss/cibseven/cibseven) | `cibseven/cibseven` at `5a45b47ea22688d774de97277c3ff7013f54fdd2` | Pinned complete CIB Seven source oracle and diagnostic reference |
| [`temporal/sdk-typescript`](../../oss/temporal/sdk-typescript) | `temporalio/sdk-typescript` at `2595d1b62cf5c3ff1748df0df2f9b303902bb31c` | TypeScript SDK implementation evidence |
| [`temporal/samples-typescript`](../../oss/temporal/samples-typescript) | `temporalio/samples-typescript` at `fb0aa23d75394a132646de883842dfacdacd5aa0` | Concrete Workflow, Activity, testing, and interpreter examples |
| [`temporal/documentation`](../../oss/temporal/documentation) | `temporalio/documentation` at `16c1899a0380eaf3457a0b163b2b2b2232c39a5d` | Temporal behavior and operational contract documentation |
| [`bpmn-io/bpmn-moddle`](../../oss/bpmn-io/bpmn-moddle) | `bpmn-io/bpmn-moddle` at `47d8f75eed773829f20537adbb7086b290096006` | BPMN XML and metamodel implementation reference |
| [`bpmn-miwg/bpmn-miwg-test-suite`](../../oss/bpmn-miwg/bpmn-miwg-test-suite) | `bpmn-miwg/bpmn-miwg-test-suite` at `cb2629519cee6280ab521f99dc46a9815a221a35` | BPMN interchange corpus |
| [`uniba-dsg/betsy`](../../oss/uniba-dsg/betsy) | `uniba-dsg/betsy` at `fd402415665e914ba7e4d9948de66c4156f08bab` | Historical cross-engine execution cases |
| [`camunda/camunda-bpm-examples`](../../oss/camunda/camunda-bpm-examples) | `camunda/camunda-bpm-examples` at `6c7f4c4adb4beb9a2f5d4c5e49fc1ddfc6dab3fc` | Camunda 7 example models of the third-party model census, read by the walk checker's corpus guard |
| [`fuml-reference-implementation`](../../oss/fuml-reference-implementation) | `ModelDriven/fUML-Reference-Implementation` at `45e506336d4cd56965d4ad3b684149245f899f3a` | Executable semantic-representation reference |
| [`webassembly-spec`](../../oss/webassembly-spec) | `WebAssembly/spec` at `dfa3f32a881aecc60a8c792da3c25787ccb15572` | Specification/interpreter/conformance-workbench precedent |
| [`wasm-spectec`](../../oss/wasm-spectec) | `Wasm-DSL/spectec` at `acc6e834ff403c82554d081237f327346190ad96` | SpecTec development and multi-backend mechanization evidence |
| [`spectec`](../../oss/spectec) | `zilinc/spectec` at `6191426aeaa1e9a30f2372526b5d1018eb34f0ac` | Generated Lean/Isabelle experiment evidence |

Four of those exact trees declare source submodules. They are material parts of the registered research source rather than incidental Git metadata, so setup initializes them and the preflight checks the canonical remote, superproject gitlink, exact checkout revision, and cleanliness independently:

| Local submodule checkout | Repository and superproject-pinned revision | Owning checkout |
|---|---|---|
| [`temporal/sdk-typescript/packages/core-bridge/sdk-core`](../../oss/temporal/sdk-typescript/packages/core-bridge/sdk-core) | `temporalio/sdk-rust` at `3dac9013b9031e5ffd51d7335838585b2db42efb` | `temporal/sdk-typescript` |
| [`webassembly-spec/document/core/util/katex`](../../oss/webassembly-spec/document/core/util/katex) | `KaTeX/KaTeX` tag `v0.13.19` at `e751278cff42fada16dba6df331fda52aaa90f73` | `webassembly-spec` |
| [`wasm-spectec/document/core/util/katex`](../../oss/wasm-spectec/document/core/util/katex) | `KaTeX/KaTeX` tag `v0.13.19` at `e751278cff42fada16dba6df331fda52aaa90f73` | `wasm-spectec` |
| [`spectec/document/core/util/katex`](../../oss/spectec/document/core/util/katex) | `KaTeX/KaTeX` tag `v0.13.19` at `e751278cff42fada16dba6df331fda52aaa90f73` | `spectec` |

The three A12 sibling checkouts are registered with exact revisions below even when they predated this project. A12 Workflows belongs to the explicit `adoption` scope; the widget set and the full-stack blueprint belong to optional `research`. Ignore unknown or unregistered repositories and folders; local presence alone never makes a tree a project input.

## A12 Workflows product target

The project compatibility target, the canonical downstream blueprint, and A12's own React widget set are checked out read-only under the shared A12 reference tree:

| Local checkout | Repository and inspected revision | License and project role |
|---|---|---|
| [`a12/a12-workflows`](../../oss/a12/a12-workflows) | `mgm-tp/a12-workflows`, branch `release/2025.06`, revision `bb79e490ecc1bfebfb959c79edb44264aa003060` | EUPL-1.2; A12 Workflows is the product compatibility target layered on CIB Seven for downstream A12 projects |
| [`a12/a12-full-stack-project-template`](../../oss/a12/a12-full-stack-project-template) | `mgm-tp/a12-full-stack-project-template`, branch `release/2025.06`, revision `5083b5cd2b99dbc6b58da8124a00407c1e4e5e0d` | EUPL-1.2; canonical downstream-project blueprint and future Workflows-enabled integration fixture |
| [`a12/a12-widgets`](../../oss/a12/a12-widgets) | `mgm-tp/a12-widgets`, branch `main`, revision `f924a855b4c2b11b85647da83d3c9615d7b36102` | `EUPL-1.2 OR LicenseRef-commercial`; A12's own React styled component kit. Registered because the finding that it is React-only and dual-licensed is what justifies the owner's 2026-08-07 decision to drop platform reuse levels 2 and 3, recorded in [the platform stack research](research/BPM-PLATFORM-STACK-RESEARCH.md) |

A12 Workflows `release/2025.06` declares CIB Seven `2.0.0`. The local CIB checkout has tag `v2.0.0` at revision `57ed69550f1c9c2619b9711d8877418bb084a371`. The project keeps its `2.0.0` CreateDocument target profile and its `2.2.0` semantic profiles distinct, runs each against the corresponding published engine artifact, and never treats a result from one as evidence for the other. The [A12 Workflows compatibility ledger](research/A12-WORKFLOWS-COMPATIBILITY-LEDGER.md) owns the defined product denominator and resulting priorities.

Source and executable CIB revisions must not diverge inside one evidence claim. If the selected source checkout, published engine artifact, retained evidence, or declared profile names a different revision, the lane fails closed until each fact is routed to its exact revision-specific owner; a source inspection against one revision cannot validate execution against another.

All three A12 repositories remain external research, compatibility, and optional exact-source evidence inputs, EUPL-1.2 for the first two and `EUPL-1.2 OR LicenseRef-commercial` for the widget set, neither arm of which permits MIT redistribution. They must not be linked into this project, vendored, used as build or runtime dependencies, copied into project-authored artifacts, redistributed from this repository, or represented as MIT-licensed material. This project must remain distributable under the root MIT license. A confirmed or potential breach of that boundary blocks affected work until the owner resolves it explicitly.

The default `verify` scope and hosted engine gate do not fetch or inspect any A12 repository. `./scripts/test-a12-adoption.sh` is the separately selected fail-closed lane for the two currently registered A12 Workflows source facts: unchanged `CreateDocument.bpmn` admission and the exact boundary-error empty-attribute/delegate-expression shape. It honors `BPMN_EXTERNAL_ROOT`, requires `a12/a12-workflows` at the pinned pristine commit, and makes no runtime, delegate, or full-model adoption claim.

## Project license audit

Project-authored code and documentation are released under the root [MIT License](../LICENSE). The current dependency surface permits that choice:

| Surface | License status | Project consequence |
|---|---|---|
| Lean `v4.34.1` toolchain and Lake | Apache-2.0 in the installed distribution and the [upstream Lean repository](https://github.com/leanprover/lean4/tree/v4.34.1) | External toolchain, not vendored or redistributed; it retains its own license |
| Lake packages | `lake-manifest.json` records an empty `packages` array | No external Lean package license enters the tracked source or package graph |
| Shell verification tools | Git, curl, `jq`, `xmllint`, and either `shasum` or `sha256sum` are environment prerequisites | Invoked as external tools and not distributed by this repository; setup fetches exact inputs and doctor verifies availability |
| Node and pnpm | Official Node `26.15.1` LTS and pnpm `12.29.0`; both are MIT | External runtime and package manager; both pins are owned by `package.json` and derived by every wrapper, doctor, and CI consumer; exact nvm/asdf pins and a non-mutating Homebrew fallback are tracked; the project wrapper disables pnpm's automatic project-driven CLI switching after performing its own exact version check so offline and sandboxed runs cannot stall in a hidden tool download |
| TypeScript compiler graph | `typescript@7.0.2` and the resolved `@typescript/typescript-darwin-arm64@7.0.2` platform package are Apache-2.0 | Development-only compiler; exact integrities are locked, packages are not vendored, and no runtime dependency enters the semantic core |
| Node TypeScript declarations | Direct development dependency `@types/node@26.6.11` and its locked `undici-types@8.9.0` dependency are MIT | Strict no-emit checking for directly executed Node TypeScript harnesses only; the declarations match the major version of the pinned Node runtime, which performs type stripping, neither package enters runtime or the semantic core, and both are removable if Node later supplies an equivalent checked declaration surface |
| JSON Schema validation | Direct development dependency `ajv@8.20.0` is MIT | Draft 2020-12 boundary validation and mutation tests only; it is removable with the artifact-validation harness and never enters Lean, the semantic core, or Temporal Workflow code |
| BPMN source graph | Direct `bpmn-moddle@10.3.1` plus locked `moddle@8.2.1`, `moddle-xml@12.3.2`, `min-dash@5.1.0`, and `saxen@11.2.0` are MIT | External parser graph isolated to deployment-time `@bpmn-lean/bpmn-source`; no package is vendored and no parser type enters Lean, the semantic core, or Temporal Workflow code |
| BPMN definition-projection graph | Direct `bpmn-auto-layout@1.3.0`, `bpmn-moddle@10.3.1`, `min-dash@5.1.0`, and `saxen@11.2.0`, plus locked `moddle@8.2.1` and `moddle-xml@12.3.2`, are MIT | Adopted only in the Product 2 `@bpmn-lean/platform-bpmn-definition-projection` worker and private parser boundary; it emits closed diagram and Human Task catalog projections, and no dependency enters Product 1, Lean, the semantic core, or Temporal |
| Product 2 structured-form validation | Direct [`zod@4.6.7`](https://www.npmjs.com/package/zod/v/4.6.7) is MIT and has no runtime dependencies | Pinned only in Product 2 platform contracts and Work; it strictly decodes the public catalog and validates/computes structured submissions, while form schemas and Zod stay out of Product 1, Lean, the semantic core, and Temporal Workflow code |
| Platform production dependency graph | Direct production dependencies are declared by their owning workspace packages and the complete resolved graph is fixed only by `pnpm-lock.yaml`; reachable licences must be 0BSD, MIT, Apache-2.0, BlueOak-1.0.0, BSD-3-Clause, ISC, or the exact `bpmn-js@18.33.1` identity-scoped `LicenseRef-bpmn.io` text | React 19.3.1, React DOM 19.3.1, the viewer-only `bpmn-js` adapter, the concrete Temporal client, and the PostgreSQL runtime ship in their respective Product 2 runtime closures; the exact bpmn.io notice ships beside the web distribution and its supplied visible attribution remains unchanged and linked |
| Product 2 PostgreSQL runtime and migrations | Direct [`pg@8.23.1`](https://www.npmjs.com/package/pg/v/8.23.1), [`@types/pg@8.23.1`](https://www.npmjs.com/package/@types/pg/v/8.23.1), and [`node-pg-migrate@9.0.1`](https://www.npmjs.com/package/node-pg-migrate/v/9.0.1) are MIT; exact resolution and integrity are fixed by `pnpm-lock.yaml`. The isolated hosted witness and evaluation distribution use the official [`postgres:18.4-bookworm`](https://hub.docker.com/_/postgres) image at digest `sha256:882236b897e39051d2368c5ccc6cda944904723506b2dfc97f2a8f5bc9afa382`. | `pg` owns low-level runtime transport and the isolated per-package test-database driver; `node-pg-migrate` executes only the forward checksum-bound administrative migration command. The PostgreSQL image is pulled as an external evaluation runtime and is not copied into a project-built image. The production closure adds `@isaacs/nonrecursive-glob-match@1.1.0`, `glob@14.0.7`, `lru-cache@11.5.2`, `minimatch@11.0.10`, `minipass@7.1.3`, and `path-scurry@3.0.3` under [BlueOak-1.0.0](https://blueoakcouncil.org/license/1.0.0); their distributed package licence files preserve the required notice. No driver or migration dependency enters Product 1, Lean, the semantic core, or Temporal Workflow code. |
| Platform browser-test graph | Direct `@playwright/test@1.65.2`, transitive `playwright@1.65.2` and `playwright-core@1.65.2` are Apache-2.0 | Development and CI only. Playwright downloads its pinned Chromium revision into an external user cache; no Playwright package or browser binary enters the static distribution or reachable production graph |
| Platform web build graph | Direct development roots `vite@7.3.8`, `@types/react@19.3.3`, and `@types/react-dom@19.3.0` are MIT; their locked build-only graph is MIT, BSD-2-Clause, or BSD-3-Clause | Development and CI only; no build package enters the static distribution or reachable production graph, and pnpm denies `esbuild@0.28.2` its optional install script because the locked native binary is sufficient |
| Temporal host graph | Direct `@temporalio/activity`, `client`, `testing`, `worker`, and `workflow` packages at `1.27.0` are MIT; the locked non-vendored graph contains MIT, Apache-2.0, BSD-2-Clause, BSD-3-Clause, ISC, 0BSD, Unlicense, `Apache-2.0 AND MIT`, and CC-BY-4.0 data | Dependencies of `@bpmn-lean/temporal-host` only, which owns every Temporal SDK dependency ([package-boundary guard](../scripts/temporal-package-boundary.ts)); no Temporal dependency enters Lean or the kernel |
| Temporal CLI `v1.8.1` | MIT; downloaded from the official Temporal distribution endpoint and Git-ignored. The evaluation distribution pulls the official [`temporalio/temporal:1.8.1`](https://hub.docker.com/r/temporalio/temporal) image at digest `sha256:59561b9ef060eaeb1f46cb6a1842d6cbdd8a393eb3b6d315ecef5fe2f0b1d7a6`. | Full local development server for M0.5 integration tests and the evaluation Compose topology. The cached host binary is not redistributed, and the official image is referenced directly rather than copied into a project-built image. |
| Evaluation Node base image | Node is MIT; the evaluation Dockerfile pins official [`node:26.15.1-bookworm-slim`](https://hub.docker.com/_/node) at digest `sha256:91800df00693b328158b9ed5ed77eb28d63afdba500fed37789eed57dc17e214`. | Builder and four unprivileged project runtime stages only. Production closures are installed from the frozen workspace lock; repository research, Lean, Java, showcases, and tests are absent from final stages. |
| Temporal time-skipping Test Server selected by SDK `1.27.0` | Apache-2.0; downloaded by `@temporalio/testing` under its SDK-version-bound `default` selector and Git-ignored | Optional timer calibration only; cached locally, not redistributed, and removable with `test:timer-time-skipping` |
| Maven wrapper and build plugins | Wrapper `3.2.0`, Maven `3.8.8`, Compiler Plugin `3.14.1`, and Surefire Plugin `3.5.4` are Apache-2.0 | The wrapper script/JAR is retained under its upstream license; build tooling is isolated to the Java oracle |
| CIB Seven oracle graph | CIB engine `2.2.0`, directly declared test-scope `cibseven-bpmn-model` at the matching release, and most transitives are Apache-2.0; the resolved graph also contains MIT and BSD-3-Clause components | External Java oracle and typed probe-fixture construction only; the model artifact was already engine-transitive, so the direct declaration adds no resolved artifact, and no CIB type or algorithm enters Lean, the semantic core, or project-authored semantic authority |
| H2 `2.3.232` | Dual MPL-2.0 or EPL-1.0 | External in-memory oracle database; compatible with distribution of MIT-licensed project source |
| Jackson `2.21.5` | Apache-2.0 | External Java JSON transport implementation in the local CIB oracle; the owner-approved 2026-07-30 patch upgrade aligns it with the advisory-clean family selected for the deferred JUEL evaluator Worker |
| GraalJS `21.3.12` | `org.graalvm.js:js` and `js-scriptengine`, with transitive `org.graalvm.regex:regex`, `org.graalvm.truffle:truffle-api` and `org.graalvm.sdk:graal-sdk` at `21.3.12`, are UPL-1.0 (`js` also lists MIT); transitive `com.ibm.icu:icu4j:71.1` is under the Unicode/ICU License | Owner-approved 2026-11-12 for the CIB oracle runner only, runtime scope, at the version CIB Run pins (`parent/pom.xml` `version.graal.js`), so the oracle executes JavaScript Script Tasks as a CIB installation does; never in the TypeScript and Temporal solution; removal costs one POM block and the Script evidence |
| JUnit `4.13.2` and Hamcrest | EPL-1.0 and BSD-3-Clause | Test-only Java oracle dependencies |
| Temporal, MIWG, Betsy, fUML, and other research trees | Separate checkouts under their own upstream terms | Evidence inputs only; they are not project dependencies and are not relicensed |
| OMG BPMN corpus | Copyrighted external material retained only in ignored local paths | Excluded from the MIT-licensed tracked repository material |

The owner approved the official Node Current runtime `26.10.0` on 2026-10-09, its move to `26.14.0` LTS on 2026-12-18, and the move to `26.15.1` on 2027-01-01. The first move was for the upstream correction of a heap overflow in `readFileSync(fd, "utf8")` on a pipe's short reads ([nodejs/node#66341](https://github.com/nodejs/node/issues/66341), corrected by [nodejs/node#66939](https://github.com/nodejs/node/pull/66939)), which aborted Verify's change classification on Linux in about one run in five (hosted probes of 2026-12-18 on the classification's real input: 8 of 40 piped runs aborted on `26.10.0`, 0 of 80 on `26.14.0`). The second is a security update: `JSON.parse` of every Node 26 up to `26.15.0` can corrupt memory on malformed, deeply nested text, which ends the process and in published conditions runs foreign code ([CVE-2026-143945](https://nodejs.org/en/blog/vulnerability/december-2026-json-parse-vulnerability), rated critical, with no remedy but the update), and text from outside reaches `JSON.parse` in Product 2's servers. Its release date, 2026-12-17, puts it beyond the 14-day age threshold; the [official release checksums](https://nodejs.org/dist/v26.15.1/SHASUMS256.txt) bind archive provenance. Replacement requires host, Temporal native-bridge and evaluation-image qualification. No private runtime correction is adopted.

The approved M0.2 Java, M0.4 TypeScript compiler, BPMN source, and M0.5 Temporal graphs remain compatible with releasing project-authored source under MIT. `unionfs@4.6.0` omits a package-manifest license value, but its distributed `LICENSE` is the Unlicense/public-domain dedication. The CC-BY-4.0 entry is `caniuse-lite` browser-support data pulled transitively by the Worker bundler and is neither copied into project source nor separately redistributed by this repository. Before adopting any further Maven, pnpm, Lake, parser, Temporal, test, build, or runtime package, inspect its exact transitive license graph, preserve required notices, and update this record. An incompatible future dependency must be replaced, isolated behind a non-distributed research boundary, or explicitly reconsidered; it must never silently alter the project license.

## OMG BPMN 2.0.2

The normative standard source is OMG **Business Process Model and Notation, Version 2.0.2**, January 2014, document `formal/13-12-09`. The official specification catalog and machine-readable catalog are:

- `https://www.omg.org/spec/BPMN/2.0.2`
- `https://www.omg.org/spec/BPMN/machine-readable`
- `https://issues.omg.org/issues/spec/BPMN/2.0.2`

The downloaded PDF, normative CMOF/XSD/XSLT files, informative examples, and optional digital-first conversion cache are described by the tracked [BPMN 2.0.2 reference pointer](reference/bpmn-2.0.2/README.md). The source material lives outside this repository at the default sibling `../oss/omg-bpmn-2.0.2`; the project fetches only official OMG inputs and verifies their tracked hashes before installation. The full Markdown is a modified copy of the copyrighted standard and remains external; the tracked [BPMN conformance target](BPMN-CONFORMANCE-TARGET.md) is an original project digest.

## DMN 1.3 and FEEL

The [decision semantics](kernel/semantics/DECISION-SEMANTICS-SPEC.md) take OMG **Decision Model and Notation, Version 1.3** as normative for the decision table and for FEEL simple unary tests. The official catalog is `https://www.omg.org/spec/DMN/1.3`, and the model namespace is `https://www.omg.org/spec/DMN/20191111/MODEL/`. The specification is OMG-copyrighted and is never redistributed. Its reading copy is not yet in the external corpus, so the decision semantics cite DMN constructs by name. Until it is fetched, the DMN 1.3 XSD that CIB validates against is the copy inside the pinned CIB checkout (`model-api/dmn-model/src/main/resources/org/cibseven/bpm/model/dmn/schema/DMN13.xsd`).

CIB evaluates FEEL with `org.camunda.feel:feel-engine` `1.19.3`, released from [camunda/feel-scala](https://github.com/camunda/feel-scala) and licensed under Apache-2.0 according to its published POM. The pinned CIB root `pom.xml:31` (`version.feel-scala`) fixes that version. It is an oracle-side component that ships with CIB. It is never a dependency of Lean, the kernel or the TypeScript solution, which evaluate their own FEEL subset.

## Architecture handoff

The [archived architecture and assurance handoff](https://github.com/mbackschat/bpmn-lean-experiment/blob/404a39d7/docs/archived/ARCHITECTURE-AND-ASSURANCE-HANDOFF.md) preserves the supplied content with trailing Markdown whitespace normalized as provenance. Its adopted durable decisions now live in [PROJECT-DESIGN.md](PROJECT-DESIGN.md), and its release-readiness criteria live in [TESTING-SPEC.md](kernel/ENGINEERING-POLICY.md#profile-release-readiness); the archive is no longer a mandatory current requirements source.

The handoff reports an investigation of CIB Seven source revision `5a45b47ea22688d774de97277c3ff7013f54fdd2` (`2.3.0-SNAPSHOT`) while its embedded prototype executed published CIB Seven `2.2.0`, Java 17, and H2 `2.3.232`. This mismatch is architectural evidence only; it must not become one merged semantic profile.

## Controlled source experiments

The CIB Seven and Temporal source checkouts may host local experimental branches for profiling, deterministic fault points, tracing, batching, or reduced harness overhead. The exact pinned revision remains the evidence lane. A modified build is a diagnostic surrogate until the same neutral scenarios have been shadow-compared against that lane.

Every such experiment must record its base revision, patch or branch revision, build and runtime configuration, question, measurements, and shadow scenarios. See [REFERENCE-INSTRUMENTATION-POLICY.md](REFERENCE-INSTRUMENTATION-POLICY.md) for permitted acceleration, candidate probe locations, and the shadow-equivalence gate.

## CIB Seven

Pinned baseline checkout: [cibseven/cibseven at `5a45b47`](https://github.com/cibseven/cibseven/tree/5a45b47ea22688d774de97277c3ff7013f54fdd2)

- Remote: `https://github.com/cibseven/cibseven.git`
- Checked-out revision: `5a45b47ea22688d774de97277c3ff7013f54fdd2`
- Published `v2.2.0` tag revision: `834a9874760de8a0107f7c1b32806e37f17fb017`
- Inherited baseline: Camunda `7.22.0` at `1727de82ed7b655ade4f84fe70eff7b52e81a5ca`
- License: Apache-2.0
- Role: complete executable behavioral oracle source and diagnostic reference, never a semantic-core dependency

The read-only JUEL feasibility check inspected the published Maven Central artifact [`org.cibseven.bpm.juel:cibseven-juel:2.0.0`](https://repo1.maven.org/maven2/org/cibseven/bpm/juel/cibseven-juel/2.0.0/cibseven-juel-2.0.0.jar), corresponding to source tag [`v2.0.0`](https://github.com/cibseven/cibseven/tree/57ed69550f1c9c2619b9711d8877418bb084a371). The Apache-2.0 jar has SHA-256 `f0d5c3c35e98ff9cf9aaf2bf12b2f81e10d6fbea5144039810e827dd5b5d8453`; its published POM shades Jakarta EL `4.0.0` into the CIB namespace. It is present only in the user's external Maven cache for the bounded feasibility probe and candidate graph audit and is not a project dependency, lockfile entry, redistributed artifact, or active runtime. The [JUEL evaluation architecture decision](JUEL-EVALUATION-ARCHITECTURE-DECISION.md) owns the deferred adoption prerequisites.

The checked-out `main` revision exactly matches the source revision named by the handoff.

The CIB oracle runner directly declares `org.cibseven.bpm.model:cibseven-bpmn-model` at the same version as `cibseven-engine` for test-scope BPMN construction. The artifact was already a transitive engine dependency, so this declaration changes dependency ownership rather than the resolved graph. Ordinary Exclusive Gateway probes use a project helper that can construct only the exact two-condition-plus-default profile shape. The lexical declaration-order witness remains literal XML, and the excluded language-qualified control uses a private typed-model helper that explicitly registers the BPMN namespace and writes a qualified formal-expression type. The pristine engine and model artifacts remain unmodified.

The core BPMN Java and resource trees, and the BPMN model-API Java and resource trees, are byte-identical between CIB Seven `v2.2.0` and the investigated `main` revision. The initial executable oracle can therefore use the published release without losing any core BPMN test evidence found on `main`.

| Test tree | Git tree identity |
|---|---|
| Core BPMN Java tests | `bda480226e6537d97d656395cfa3ed056c37f351` |
| Core BPMN resource fixtures | `ac70d17dce2e5e26878e8b6dc7f43bfc48caabfb` |
| BPMN model-API Java tests | `e171ab57b80291bd1225ed8efbb700befd38c231` |
| BPMN model-API resource fixtures | `e03b50769d00a6ca559179ab5e99a66c7d5e5cba` |

The core execution corpus at both revisions contains 261 Java files, 1,808 explicit `@Test` methods, and 1,144 paired BPMN fixtures under `engine/src/test/.../bpmn`. The entire engine test resource tree contains 1,947 BPMN models. Most of this evidence is inherited from Camunda 7.22; the CIB fork adds only one core BPMN test class and five net engine fixtures relative to that baseline.

CIB’s [implemented-standards page](https://docs.cibseven.org/manual/latest/introduction/implemented-standards/) claims support for BPMN 2.0, while its [BPMN implementation reference](https://docs.cibseven.org/manual/latest/reference/bpmn20/) documents product coverage. Neither the repository nor the documentation declares BPMN 2.0.2 Process Execution Conformance, an OMG certificate, or passage of an OMG execution TCK. Its executable corpus is the compatibility oracle for a pinned CIB profile, not proof of the independent standards claim.

## Candidate Java JUEL evaluator Worker

The owner decision of 2026-11-08 replaced this direction: JUEL is evaluated inside the kernel and no JVM enters the TypeScript and Temporal solution ([JUEL decision](JUEL-EVALUATION-ARCHITECTURE-DECISION.md)). The record below is retained as provenance of the 2026-07-30 audit, not as an approved candidate.

The owner-approved [JUEL evaluation architecture decision](JUEL-EVALUATION-ARCHITECTURE-DECISION.md) selects an isolated Java Temporal Activity Worker if the deferred CIB compatibility lane is reopened. Independent review verified this exact dependency record and the owner approved the set on 2026-07-30, but the standards-first expression decision removed the uncommitted empty Worker module and no dependency is adopted. The candidate graph was resolved from Maven Central on 2026-07-30 with direct runtime roots [`org.cibseven.bpm.juel:cibseven-juel:2.0.0`](https://repo1.maven.org/maven2/org/cibseven/bpm/juel/cibseven-juel/2.0.0/) and [`io.temporal:temporal-sdk:1.35.0`](https://repo1.maven.org/maven2/io/temporal/temporal-sdk/1.35.0/), plus build-time import of [`com.fasterxml.jackson:jackson-bom:2.21.5`](https://repo1.maven.org/maven2/com/fasterxml/jackson/jackson-bom/2.21.5/). Temporal Java SDK [`v1.35.0`](https://github.com/temporalio/sdk-java/releases/tag/v1.35.0) is the inspected released source line. Direct artifact integrity is:

| Artifact | SHA-256 |
|---|---|
| `cibseven-juel-2.0.0.jar` | `f0d5c3c35e98ff9cf9aaf2bf12b2f81e10d6fbea5144039810e827dd5b5d8453` |
| `temporal-sdk-1.35.0.jar` | `b6d903f5fecbc36ddffae3b6005bf6abd70ba4cc3a8bab37a1dfbbbb855e5009` |
| `jackson-bom-2.21.5.pom` | `57fe22dec659de0655357fad0582ef7c8b2fe5a8906a6f1ff1bcbbd1e4554846` |

The resolved runtime graph contains exactly 38 jars:

- JUEL: `org.cibseven.bpm.juel:cibseven-juel:2.0.0`.
- Temporal and Nexus: `io.temporal:temporal-sdk:1.35.0`, `io.temporal:temporal-serviceclient:1.35.0`, and `io.nexusrpc:nexus-sdk:0.5.0-alpha`.
- gRPC: `io.grpc:grpc-api:1.76.0`, `grpc-stub:1.76.0`, `grpc-netty-shaded:1.76.0`, `grpc-util:1.76.0`, `grpc-core:1.76.0`, `grpc-context:1.76.0`, `grpc-protobuf:1.76.0`, `grpc-protobuf-lite:1.76.0`, `grpc-services:1.76.0`, and `grpc-inprocess:1.76.0`.
- Protobuf: `com.google.protobuf:protobuf-java:3.25.8`, `com.google.protobuf:protobuf-java-util:3.25.8`, and `com.google.api.grpc:proto-google-common-protos:2.59.2`.
- Jackson: `com.fasterxml.jackson.core:jackson-databind:2.21.5`, `jackson-annotations:2.21`, `jackson-core:2.21.5`, `com.fasterxml.jackson.datatype:jackson-datatype-jsr310:2.21.5`, and `jackson-datatype-jdk8:2.21.5`.
- Guava family: `com.google.guava:guava:33.4.8-android`, `failureaccess:1.0.3`, `listenablefuture:9999.0-empty-to-avoid-conflict-with-guava`, `org.jspecify:jspecify:1.0.0`, `com.google.errorprone:error_prone_annotations:2.36.0`, and `com.google.j2objc:j2objc-annotations:3.0.0`.
- Metrics and serialization support: `com.uber.m3:tally-core:0.13.0`, `org.slf4j:slf4j-api:1.7.36`, `com.google.code.gson:gson:2.10.1`, `io.micrometer:micrometer-core:1.9.9`, `org.hdrhistogram:HdrHistogram:2.1.12`, and `org.latencyutils:LatencyUtils:2.0.3`.
- Annotations and instrumentation: `com.google.code.findbugs:jsr305:3.0.2`, `org.codehaus.mojo:animal-sniffer-annotations:1.24`, `com.google.android:annotations:4.1.1.4`, and `io.perfmark:perfmark-api:0.27.0`.

The aggregate SHA-256 over sorted `group:artifact:version:scope sha256(jar)` lines is `6925110b2e869eae35aa47234d352ae3d4db3537a7d86630c8254abd5b62c918`. Published metadata reports only Apache-2.0, BSD-3-Clause, BSD-2-Clause/CC0, CC0, and MIT across this graph. An OSV batch query for every exact Maven coordinate returned no known advisory on 2026-07-30.

Temporal SDK `1.35.0` otherwise resolves Jackson `2.15.4`; that unaligned family and the oracle's former direct `jackson-databind:2.21.2` each returned current advisories in the same scan. The candidate therefore imports Jackson BOM `2.21.5`, whose complete aligned runtime family returned no known advisory. The owner separately approved the oracle's `2.21.2 → 2.21.5` hygiene update, which is now adopted without changing its transport contract.

The graph is cached only under ignored external Maven storage and is not a project dependency, lockfile entry, or redistributed artifact. Its future runtime role is confined to the deferred Java evaluator Worker: CIB JUEL parses and evaluates the approved read-only compatibility profile; Temporal SDK hosts the Activity and payload boundary; Jackson serializes that boundary. The active Simple Boolean profile requires none of this graph.

## Temporal TypeScript SDK

Pinned baseline checkout: [temporalio/sdk-typescript at `2595d1b`](https://github.com/temporalio/sdk-typescript/tree/2595d1b62cf5c3ff1748df0df2f9b303902bb31c)

- Remote: `https://github.com/temporalio/sdk-typescript.git`
- Inspected revision: `2595d1b62cf5c3ff1748df0df2f9b303902bb31c`
- License: MIT
- Role: authoritative implementation reference for TypeScript Workflow replay, timers, Activities, cancellation, delivery, and SDK boundaries

M0.5 first pinned the released packages `@temporalio/client@1.21.0`, `@temporalio/testing@1.21.0`, `@temporalio/worker@1.21.0`, and `@temporalio/workflow@1.21.0` across four adapter packages, which the 2026-11-09 rewrite deleted. Today [`@bpmn-lean/temporal-host`](../packages/temporal-host/package.json) declares them at `1.27.0`, with `@temporalio/activity`, and exposes one entry per execution environment (`workflow`, `worker`, `client`, `host`, `memory-host` and `testing`); the [package-boundary guard](../scripts/temporal-package-boundary.ts) keeps each entry's closure to the SDK its environment may load, and Product 2 reaches Temporal only through `@bpmn-lean/engine-api`. The kernel remains SDK-free. The SDK requires Node `>=20.3.0`, satisfied by the project’s pinned Node `26.15.1`.

The resolved pnpm graph is locked. Direct Temporal versions live only in the owning package manifests and the frozen lockfile owns the complete resolution; the Temporal package-boundary guard enforces execution-environment reachability without restating those versions. pnpm’s supply-chain guard explicitly denies install scripts for `@swc/core@1.15.46` and `protobufjs@7.6.5`; the installed native SWC binding was verified without its optional fallback script, and protobufjs’s postinstall is not required for runtime behavior. Temporal’s published declarations currently fail library checking under TypeScript `7.0.2`, so only `@bpmn-lean/temporal-host` sets `skipLibCheck: true`; project source remains strict and the kernel continues to check dependency-free with library checking enabled.

The host's [test server](../packages/temporal-host/src/ephemeral-server.ts) uses Temporal CLI `v1.8.1` through `TestWorkflowEnvironment.createLocal` with the SDK’s `cached-download` strategy. The CLI starts the full local development server, is cached under ignored `.cache/temporal-cli/`, and is not committed. Current pre-release tests fetch and replay histories produced during the same clean server run; no external Temporal history is redistributed or committed.

The optional timer calibration uses `TestWorkflowEnvironment.createTimeSkipping`. Its `cached-download` executable selector is `default`, which `@temporalio/testing` resolves against the pinned SDK name and version; the resulting binary is cached under ignored `.cache/temporal-test-server/` and is not redistributed. This lane runs the same exact semantic result and durable timer-history assertion but does not replace the pinned CLI full-server duration, Worker-restart, replay, or cleanup evidence.

## Node and V8 crash source evidence

The [native crash investigation](research/NODE-V8-CRASH-INVESTIGATION-RESEARCH.md#2026-10-01-source-binary-and-live-stack-evidence) inspected individual upstream source files on 2026-10-01: Node `v24.18.0` at immutable revision [`20da4aeadabc5b0a01e3fcf520f91df8285c68a2`](https://github.com/nodejs/node/tree/20da4aeadabc5b0a01e3fcf520f91df8285c68a2), its V8 ARM64 baseline prologue and linkage definitions, and corrective V8 commit [`0b94a9fd23ba5f59b3f675fb04d60a9b0102e27d`](https://github.com/v8/v8/commit/0b94a9fd23ba5f59b3f675fb04d60a9b0102e27d). Node is MIT with bundled component notices; these V8 files carry the V8 BSD-style license. The downloaded files remain temporary read-only diagnostic inputs, not a registered checkout, copied project source, adopted runtime patch or distribution artifact. The research owner binds the installed binary hash, disassembly and live crash evidence; project toolchain pins were unchanged during that investigation. The [corrected-build validation](research/NODE-V8-CRASH-INVESTIGATION-RESEARCH.md#2026-10-01-corrected-build-validation) additionally built private executables from the official `node-v24.18.0.tar.xz` archive (SHA-256 `e94afde24db08e0c564ee7110a2d5aab51ee0059382c9fd8233c54eec47b28f9`), with and without the unmodified upstream `0b94a9fd` patch. Both executables and the patch remain temporary diagnostic material, outside the repository and distribution. The TD-005 investigation also used a private ten-line `src/node_contextify.cc` correction on that tree, plus official `v24.21.0` and `v26.10.0` darwin-arm64 release archives, the `v27.0.0-nightly20261001cede7e6740` darwin-arm64 nightly, and the linux-arm64 and linux-x64 archives of `v24.18.0` and `v26.10.0`, downloaded from nodejs.org after their published SHA-256 sums were checked. Those diagnostic archives remain temporary evidence rather than project-installed dependencies. The repository retains the corrections as review evidence under [`experiments/node-runtime-corrections`](https://github.com/mbackschat/bpmn-lean-experiment/blob/404a39d7/docs/experiments/node-runtime-corrections/v8-0b94a9fd.patch). The upstream V8 patch is verbatim and carries V8's BSD-style license, reproduced beside it as [`LICENSE.v8`](https://github.com/mbackschat/bpmn-lean-experiment/blob/404a39d7/docs/experiments/node-runtime-corrections/LICENSE.v8). The Node patch's context lines come from Node's MIT-licensed `src/node_contextify.cc`, whose notice is reproduced as [`LICENSE.node-contextify`](https://github.com/mbackschat/bpmn-lean-experiment/blob/404a39d7/docs/experiments/node-runtime-corrections/LICENSE.node-contextify). Its ten added lines, and the diagnostic listings in the [investigation](research/NODE-V8-CRASH-INVESTIGATION-RESEARCH.md#retained-diagnostic-sources), are project-authored under the MIT license. None is compiled, linked or distributed with either product.

## Temporal TypeScript samples

Pinned baseline checkout: [temporalio/samples-typescript at `fb0aa23`](https://github.com/temporalio/samples-typescript/tree/fb0aa23d75394a132646de883842dfacdacd5aa0)

- Remote: `https://github.com/temporalio/samples-typescript.git`
- Inspected revision: `fb0aa23d75394a132646de883842dfacdacd5aa0`
- License: MIT
- Role: concrete Workflow, Activity, signal, update, timer, cancellation, testing, replay, and data-driven DSL-interpreter research

The [`dsl-interpreter`](https://github.com/temporalio/samples-typescript/tree/fb0aa23d75394a132646de883842dfacdacd5aa0/dsl-interpreter) sample parses YAML into a data AST and recursively interprets sequence, parallel, and Activity nodes inside one Workflow rather than generating TypeScript. It supports the project’s hosting direction but cannot define BPMN behavior; its lessons and limitations are recorded in [TEMPORAL-EXECUTION-RESEARCH.md](research/TEMPORAL-EXECUTION-RESEARCH.md).

## Temporal documentation

Pinned baseline checkout: [temporalio/documentation at `16c1899`](https://github.com/temporalio/documentation/tree/16c1899a0380eaf3457a0b163b2b2b2232c39a5d)

- Remote: `https://github.com/temporalio/documentation.git`
- Inspected revision: `16c1899a0380eaf3457a0b163b2b2b2232c39a5d`
- Role: authoritative current documentation for Workflow execution, Event History, Commands, messaging, retries, concurrency, Continue-As-New, versioning, testing, and operational features

The project-authored [Temporal execution-model research](research/TEMPORAL-EXECUTION-RESEARCH.md) combines this documentation with pinned TypeScript SDK implementation evidence and records the consequences for the BPMN adapter boundary. Current documentation can describe features newer than the eventual project dependency, so every implemented feature still requires an exact SDK and server version pin.

## Formal methods and behavioral refinement

The project-authored [formal-methods toolbox](research/TLA-AND-BISIMULATION-RESEARCH.md) evaluates temporal specification, model checking, process algebra, behavioral relations, relational modeling, and Petri-net analysis against this project’s existing Lean, differential, Temporal-refinement, and replay boundaries.

Primary sources inspected:

- Leslie Lamport’s [Specifying Systems](https://lamport.azurewebsites.net/tla/book.html) for TLA+ behaviors, stuttering, refinement mappings, fairness, composition, and TLC
- Abadi and Lamport’s [The Existence of Refinement Mappings](https://lics.siglog.org/archive/1988/AbadiLamport-Theexistenceofrefin.html) for the lower-level-to-higher-level implementation relation
- the [TLA+ Wiki](https://docs.tlapl.us/) and [TLC trace validation](https://docs.tlapl.us/using%3Atlc%3Atrace_validation) for current tool behavior
- the [Apalache documentation](https://apalache-mc.org/docs/apalache/index.html) for bounded symbolic checking and its documented experimental status
- [Quint](https://quint-lang.org/) for typed executable TLA-style specifications, simulation, model checking, and model-based testing
- the [P language](https://github.com/p-org/P) for event-driven state machines, systematic asynchronous testing, safety, liveness, and implementation trace validation
- [SPIN](https://spinroot.com/spin/whatispin.html) for mature Promela process/channel verification, assertions, progress, and LTL
- the [mCRL2 user manual](https://mcrl2.org/web/user_manual/index.html) for process algebra, labelled transition systems, behavioral-relation comparison, deadlock, and modal properties
- [FDR](https://cocotec.io/fdr/) for CSP traces, failures, failures-divergences, refinement, and deadlock
- [Alloy](https://alloytools.org/) and [Electrum](https://haslab.github.io/Electrum/) for relational and temporal structure exploration
- [LoLA](https://theo.informatik.uni-rostock.de/theo-forschung/tools/lola/) for Petri-net reachability, deadlock, and temporal properties
- [UPPAAL](https://uppaal.org/) for timed automata and [PRISM](https://www.prismmodelchecker.org/) for probabilistic model checking
- van Glabbeek and Weijland’s [Branching Time and Abstraction in Bisimulation Semantics](https://theory.stanford.edu/~rvg/abstraction/) for branching bisimulation and silent actions
- Kiepuszewski, ter Hofstede, and van der Aalst’s [Fundamentals of Control Flow in Workflows](https://pure.tue.nl/ws/files/1688655/612177.pdf) for simulation, branching, deadlock, termination, and workflow-net equivalence

The latest stable GitHub releases inspected on 2026-07-23 were TLA+ tools `v1.7.4` under MIT and Apalache `v0.58.3` under Apache-2.0. These are research observations, not approved dependencies or project pins. The alternatives have not been selected or installed. No first-party formal adapter model was located in the inspected Temporal documentation, TypeScript SDK, samples, or current server repository tree, so the project cannot inherit an official Temporal formal specification.

## WebAssembly specification and semantics workbench

Read-only checkout: [WebAssembly/spec at `dfa3f32`](https://github.com/WebAssembly/spec/tree/dfa3f32a881aecc60a8c792da3c25787ccb15572)

- Remote: `https://github.com/WebAssembly/spec.git`
- Inspected revision: `dfa3f32a881aecc60a8c792da3c25787ccb15572`
- License: directory-specific; SpecTec, the OCaml interpreter, and tests are Apache-2.0, while specification documents use the W3C Software and Document Notice and License
- Role: research reference for declarative operational semantics, generated prose and formal notation, reference interpreters, language-neutral conformance scripts, versioned specifications, and proof-claim boundaries

Read-only checkout: [`Wasm-DSL/spectec` at `acc6e83`](https://github.com/Wasm-DSL/spectec/tree/acc6e834ff403c82554d081237f327346190ad96)

- Remote: `https://github.com/Wasm-DSL/spectec.git`
- Inspected main revision: `acc6e834ff403c82554d081237f327346190ad96`
- Inspected experimental revisions: Lean 4 `16b70bde873d7ded498f9b81fd13ddcee95281fa`, Isabelle `9bcba3d1b8599b1c2cdff9f26e21a745949f85f2`, and Rocq `65187f939a83d3206f50813cd362592fc4ec0a62`
- License: directory-specific; SpecTec, the OCaml interpreter, and tests are Apache-2.0, while specification documents use the W3C Software and Document Notice and License
- Role: standalone SpecTec development incubator and research evidence for multi-backend mechanization; not an independent semantic oracle

Read-only checkout: [`zilinc/spectec` at `6191426`](https://github.com/zilinc/spectec/tree/6191426aeaa1e9a30f2372526b5d1018eb34f0ac)

- Remote: `https://github.com/zilinc/spectec.git`
- Inspected main revision: `6191426aeaa1e9a30f2372526b5d1018eb34f0ac`
- Inspected experimental revisions: Lean 4 `40077cfe8e5879d742462f915ca2e29e4c7574ed` and Isabelle proof-first `8c20098523514559add26233844e714bb53f314b`
- License: directory-specific; the repository root delegates terms to top-level directories, with specification documents under the W3C Software and Document Notice and License, the interpreter and tests under Apache-2.0, and papers under CC BY 4.0
- Role: fork and active experimental-branch evidence for generated Lean and Isabelle definitions and proof work; not an independent semantic oracle

These repositories share lineage and periodically synchronized code, so agreement among them is not differential evidence. All remain external research inputs and contribute no dependency or copied source to this project. The [WebAssembly and SpecTec semantics transfer study](research/WEBASSEMBLY-SEMANTICS-RESEARCH.md) records which mechanisms fit this project and why a general SpecTec-like DSL, generated TypeScript semantic core, or current proof-assistant backend is not recommended now.

## BPMN XML/metamodel reference

Read-only checkout: [bpmn-io/bpmn-moddle at `47d8f75`](https://github.com/bpmn-io/bpmn-moddle/tree/47d8f75eed773829f20537adbb7086b290096006)

- Remote: `https://github.com/bpmn-io/bpmn-moddle.git`
- Inspected revision: `47d8f75eed773829f20537adbb7086b290096006`
- Role: independent research reference for parsing, serializing, and representing BPMN 2.0 XML and its metamodel in JavaScript

This checkout remains a research reference and is not a normative semantic authority. The adopted production dependency is the separately published package described below, not this mutable source checkout.

The adopted production dependency is the separately published [`bpmn-moddle@10.3.1`](https://www.npmjs.com/package/bpmn-moddle), whose registry `gitHead` is `f35959afc443444b706a4f39542530134233db07`. Its registry tarball integrity is `sha512-xjJ8GzseRkjjM0MX/rODVB6iv+rhGLt8FCHJIovLAjJsDEAUjITfyiJZYczJ4pp3wmesbY3sQR7eRT+q5uroVA==`. The exact locked runtime graph—`bpmn-moddle@10.3.1`, `moddle@8.2.1`, `moddle-xml@12.3.2`, `min-dash@5.1.0`, and `saxen@11.2.0`—is MIT-licensed and has no registry `preinstall`, `install`, or `postinstall` scripts. The owner raised the dependency from `10.0.0` on 2026-12-16: its bundled BPMN, BPMNDI, DC and DI descriptors and its entry module are byte-identical to `10.0.0`'s, and what changed sits in `moddle`, `moddle-xml` and `saxen`, which now key identifiers, namespace prefixes and element names in null-prototype maps (an identifier or reference text that names an `Object.prototype` member such as `toString` is an ordinary name), refuse an `xmlns:xml` declaration bound to any other namespace, escape namespace URIs and reference identifiers in `toXML`, and walk deep documents with explicit stacks. It is isolated in [`@bpmn-lean/bpmn-source`](../packages/bpmn-source/README.md); no parser dependency enters Lean, the semantic core, or the Temporal Workflow bundle.

The adopted Product 2 presentation dependency is the separately published [`bpmn-auto-layout@1.3.0`](https://github.com/bpmn-io/bpmn-auto-layout/tree/v1.3.0). Its registry tarball integrity is `sha512-ufjMy1MaaZxkQF7f2wY6EL6TnRMSFr/r9eBhp0QvS41UHXW77aQVt65+dn2MmVMlHdyvZyOMNYXO2qYpgX6bQA==`; the exact resolved graph is `bpmn-auto-layout@1.3.0`, `bpmn-moddle@10.3.1`, `moddle@8.2.1`, `moddle-xml@12.3.2`, `min-dash@5.1.0`, and `saxen@11.2.0`, all MIT; its `bpmn-moddle@^10.0.0` range resolves to the direct `10.3.1`, so layout and projection share one parser graph (`pnpm dedupe --check` reports no change). The published manifest declares a `prepare` lifecycle script for source/package preparation; the committed pnpm registry installation did not execute it. The dependency is confined to [`@bpmn-lean/platform-bpmn-definition-projection`](../platform/foundation/bpmn-definition-projection/README.md), which runs layout in a killable worker, discards generated non-DI XML, and exposes only validated DI plus closed provenance or the separately decoded exact-source-bound Human Task catalog.

The pre-adoption [ingestion spike](https://github.com/mbackschat/bpmn-lean-experiment/blob/404a39d7/docs/experiments/BPMN-XML-INGESTION-EXPERIMENT.md) loaded the published UMD bundle from a temporary directory without changing this repository’s dependency graph. The exact tag’s BPMN20, BPMNDI, DC, and DI CMOF resources are XML-canonical-identical to the official local BPMN 2.0.2 files, and its five published XSDs are content-identical after CRLF normalization. The inspected `main` revision has newer dependency ranges and unpublished generated-type work; it must not be conflated with the installed `10.3.1` package.

## BPMN MIWG interchange corpus

Read-only checkout: [bpmn-miwg/bpmn-miwg-test-suite at `cb26295`](https://github.com/bpmn-miwg/bpmn-miwg-test-suite/tree/cb2629519cee6280ab521f99dc46a9815a221a35)

- Remote: `https://github.com/bpmn-miwg/bpmn-miwg-test-suite.git`
- Checked-out revision: `cb2629519cee6280ab521f99dc46a9815a221a35`
- Role: OMG working-group BPMN XML import, export, round-trip, and cross-tool reference models
- License: Creative Commons Attribution 3.0 Unported

This suite supports the optional local ingestion/interchange observation gate. It is not an execution-semantics oracle.

The suite should be reused at three boundaries:

1. Validate that the XML front end accepts the published reference models and resolves their namespaces and references without inventing execution meaning.
2. If export is implemented, compare normalized import/export/import models while preserving allowed extension and diagram-interchange data.
3. Record tool-specific fixtures as interoperability evidence, separately from semantic execution cases.

Passing these models demonstrates interchange coverage only. It does not establish token semantics, Activity lifecycle behavior, CIB compatibility, or Temporal refinement.

At the pinned revision, `Reference/` contains 21 BPMN models and 25 reference images. `test-case-structure.json`, `BPMN 2.0 Attribute Coverage Matrix.xlsx`, and submitted vendor round-trip results provide additional interchange inputs. `./scripts/pnpm.sh run test:miwg` reads the external checkout without copying it, retains exact source identity, and currently classifies fourteen models as structurally imported but outside the first compiler, six as unsupported encoding, and one as parser-warning-blocked. These are honest boundary results, not 21 execution passes.

## Betsy cross-engine execution benchmark

Read-only checkout: [uniba-dsg/betsy at `fd40241`](https://github.com/uniba-dsg/betsy/tree/fd402415665e914ba7e4d9948de66c4156f08bab)

- Remote: `https://github.com/uniba-dsg/betsy.git`
- Checked-out revision: `fd402415665e914ba7e4d9948de66c4156f08bab`
- Last release: `2.1.0`, September 2015
- Role: historical black-box BPMN execution cases and cross-engine observation strategy
- License: LGPL-3.0

Betsy groups executable cases into gateways, Activities, errors, Events, basics, data, patterns, and minimal cases, and it automates deployments and observations against old Camunda, Activiti, and jBPM releases. Its models can seed modern separating examples, but its installers and engine transforms are obsolete, its supported engines predate current CIB Seven, and it is not an OMG-issued TCK. Adopt only independently reviewed cases with recorded provenance.

## Other engine evidence

The public evidence pattern across Camunda 7, Camunda 8, Flowable, Activiti, jBPM, and Kogito is a product coverage matrix plus product-specific regression suites. No maintained OMG-issued BPMN Process Execution TCK or public execution-conformance certificate was found.

- Camunda 7’s [`7.24` BPMN implementation reference](https://docs.camunda.org/manual/7.24/reference/bpmn20/) is a coverage map, and its core BPMN package has 261 Java files and 1,144 paired BPMN models. This is the direct lineage of nearly all CIB evidence.
- Camunda 7’s public examples, `camunda/camunda-bpm-examples` at `6c7f4c4adb4beb9a2f5d4c5e49fc1ddfc6dab3fc` (Apache-2.0), supply the 54 Camunda models of the [third-party model census](THIRD-PARTY-MODEL-CENSUS-LEDGER.md). They are read from the [registered checkout](#project-created-local-reference-checkouts) at that revision and are not redistributed.
- Activiti exposes named project “conformance” test sets, but they assert Activiti APIs and runtime events rather than OMG conformance points.
- Flowable, jBPM, Kogito, and Camunda 8 publish substantial execution suites while also documenting subsets, deviations, or separate profiles.

These engines are useful for discovering ambiguity and constructing hostile separating cases. They cannot vote on the standard, override the pinned CIB oracle, or substitute for the Lean and Temporal assurance lanes. Additional large checkouts are deferred until a requirement needs one that CIB, MIWG, or Betsy does not already supply.

## Enterprise process orchestration competitive landscape dossier

Owner-supplied research document received on 2026-08-07 as `process-engine-competitive-landscape-technical-company-dossiers-2026-07-31.md`. Its SHA-256 is `cd011669b06702771da033c6583d6bbf9f6724f38a2521cd4e3116795023e606`, binding the 1,833-line, 23,766-word text researched on 2026-07-31. The owner confirmed that ChatGPT generated the dossier for them and authorized its inclusion as the tracked [enterprise process orchestration competitive landscape research](research/ENTERPRISE-PROCESS-ORCHESTRATION-COMPETITIVE-LANDSCAPE-RESEARCH.md).

The imported document compares enterprise BPM, durable orchestration, automation-suite, and process-intelligence products. It is research input, not a project dependency, implementation claim, product contract, or substitute for current primary-source verification. The project-authored [competitive platform-scope research](research/BPM-PLATFORM-COMPETITIVE-SCOPE-RESEARCH.md) records the findings and recommendations this project draws from it, while retaining its own limits and authority boundary.

## BPM platform UI/UX and information-architecture sources

The project-authored [BPM platform UI/UX and information-architecture research](research/BPM-PLATFORM-UI-UX-INFORMATION-ARCHITECTURE-RESEARCH.md) inspected official documentation and documentation screenshots on 2026-08-13. Current documentation is preferred; the exact CIB Seven 1.0 dashboard page is retained only as labeled historical interaction evidence. These sources establish product interaction precedents only. They do not select an implementation stack, define BPMN meaning, prove accessibility or responsive quality beyond each product's documented claims, or authorize copying proprietary visual design.

| Product surface | Primary source | Research role |
|---|---|---|
| CIB Seven Tasklist and Cockpit | [Current 2.2 Tasklist](https://docs.cibseven.org/manual/2.2/webapps/tasklist/), [current 2.2 focus and shortcut configuration](https://docs.cibseven.org/manual/2.2/webapps/configuration-options/), [current User Task forms](https://docs.cibseven.org/manual/latest/user-guide/task-forms/), [current 2.2 Process Definition View](https://docs.cibseven.org/manual/2.2/webapps/cockpit/bpmn/process-definition-view/), [current 2.2 Process Instance View](https://docs.cibseven.org/manual/2.2/webapps/cockpit/bpmn/process-instance-view/), and [historical 1.0 dashboard](https://docs.cibseven.org/manual/1.0/webapps/tasklist/dashboard/) | Current list, focus-region, assignment, Process-start, form, running-position, incident, diagram-navigation, and instance-detail precedent; historical Form/Diagram sibling-tab evidence only |
| Camunda 8 Tasklist and Operate | [Tasklist overview](https://docs.camunda.io/docs/components/tasklist/userguide/using-tasklist/), [starting Processes](https://docs.camunda.io/docs/components/tasklist/userguide/starting-processes/), and [Operate navigation](https://docs.camunda.io/docs/components/operate/userguide/basic-operate-navigation/) | Task queue, selected form, Process context, startable Process catalog, and model-to-instance detail precedent |
| Flowable Work and Control | [Work tasks](https://documentation.flowable.com/latest/user/work/work-tasks) and [Control Processes](https://documentation.flowable.com/latest/user/control/processes) | Inbox, substantial task detail, contextual tabs, definition/instance diagrams, and operations navigation precedent |
| Bonita User Application | [User Task list](https://documentation.bonitasoft.com/bonita/2025.1/runtime/user-task-list) and [User Case list](https://documentation.bonitasoft.com/bonita/latest/runtime/user-application-case-list) | Master/detail, wide-form expansion, responsive case collection, and case overview precedent |
| IBM Business Automation Workflow Process Portal | [Dashboards](https://www.ibm.com/docs/en/baw/25.0.x?topic=ipp-dashboards) and [working with tasks](https://www.ibm.com/docs/en/baw/26.0.x?topic=mw-completing-work-tasks) | Work queues, saved searches, Process context, and explicit responsive-subset limitation |
| Appian Tempo | [Tasks](https://docs.appian.com/suite/help/26.3/Tasks.html) | Task views, filtering, acceptance, form validation, save-draft, and completion precedent |
| ServiceNow Workspace | [Working with lists](https://www.servicenow.com/docs/en-US/bundle/zurich-platform-user-interface/page/administer/workspace/task/work-with-lists.html) and [workspace lists](https://www.servicenow.com/docs/r/platform-user-interface/lists-configurable-workspace.html) | Default/personal filtered lists, list-to-record navigation, optional preview, and bookmarkable-list precedent |
| ProcessMaker participant experience | [ProcessMaker Knowledge Center](https://docs.processmaker.com/) | Role-oriented Process participant and inbox framing; insufficient evidence for detailed M3 layout selection |

The same research uses [React Aria styling guidance](https://react-spectrum.adobe.com/react-aria/getting-started.html) and [React Spectrum layout guidance](https://react-spectrum.adobe.com/v3/layout.html) only for interaction-state styling and responsive layout practice. The already selected dependency and licence assessment remains owned by [the platform stack research](research/BPM-PLATFORM-STACK-RESEARCH.md).

## Parallel independent research effort

Colleague-authored review of this project's architecture and feasibility summary, inspected as local read-only documents on 2026-07-29 and 2026-07-30. External authorship; the documents are retained outside this repository and are deliberately neither committed nor summarized here. Their content digests are recorded so that a later citation can be bound to the exact text reviewed:

| Inspected document | SHA-256 |
|---|---|
| `bpmn-lean-experiment-review-grounded.md` | `a5966df6ef39529218a164ac38f73220e6034ed2b2b8c5c355f14f69d92d2f7c` |
| `sema-enabled-apply-schedule-split.md` | `9628047a2e0832bc09bbe2a0481bf6b94f77cbeeda5b8bf94ff7109fad3611c8` |
| `CONSOLIDATED-BPMN-LEAN-RECOMMENDATIONS.md` | `a16820e2cd71533edd9650ef7797ede9277df2b748fda2b1babbdcfad97fe21a` |

**Standing: unvalidated external design input. It is not a semantic authority and is not evidence for any claim in this project.** Nothing in it may be carried on its authority. A suggestion from it may be acted on only after this project independently establishes the underlying fact from its own source, gates, or normative review, and the result is then recorded as this project's finding in the owning document rather than as an external one.

Two reasons for that standing, both established after the review was written. The owner has confirmed that the workload profile underpinning its central argument was a hypothetical illustration rather than a recorded requirement. Independent re-check separately found that the same argument measured the wrong unit for this architecture. Neither the argument nor its corrected arithmetic is retained here, and the deferral it bore on was already recorded in [PLAN.md](PLAN.md).

The third document was inspected on 2026-08-04 under the same standing, and only that one of its sibling extracts was read. Two of its statements about this project were independently re-established from project source and are recorded as this project's findings by their owners: one ordered-work item contradicted the same document's own resume point, now corrected and bound by [an executable guard](https://github.com/mbackschat/bpmn-lean-experiment/blob/7f85d302750487fa2c30e54597200dadb2568c3d/scripts/plan-status-consistency.test.ts), and the runtime uniqueness invariant the boundary-timer capsule carries as a hypothesis has a settled shape in two existing state predicates rather than being an open design question, now recorded in the [kernel status map](kernel/KERNEL-STATUS-MAP.md) and recorded with its residue in the same owner. Nothing else from it is adopted, and neither finding carries its authority.

The second document was independently checked against project source on 2026-07-31 under the same standing. The defect it named in this project was narrower than stated: Lean's `closeSupported` refused an unresolved multiple-enabled state rather than selecting the enabled-list head. The later committed-execution publication checkpoint closed that TypeScript divergence through complete-enabled-set classification, one exact checked independent User Task pair, and fail-closed refusal of every other multiple-enabled shape, as recorded in the [kernel status map](kernel/KERNEL-STATUS-MAP.md). Its remaining recommendations are not adopted, because their deciding facts are unmade product decisions rather than named consumers or standing obligations. Separating enabled-operation computation from selection inside the TypeScript core did land, but under the [profile-parameterized admission gate](kernel/semantics/ADMISSION-SEMANTICS-SPEC.md) and forced by that gate's need for a checkable enabledness predicate; it is this project's finding and carries none of the document's authority.

Third-party product assessments, comparative substrate claims, effort estimates, and tool or prover comparisons appearing in the review are explicitly **not** carried into this repository. Where this project needs such an assessment it produces its own under the applicable [research owner](research/README.md).

One durable takeaway is retained, as this project's own and about form rather than content. The review labels the confidence of individual claims and closes by listing those most likely to be wrong, which is good practice worth borrowing. But it attaches no label to *premise selection*, so a hypothetical premise carried a chain of individually-labelled reasoning to a confident conclusion. Per-claim confidence labels do not protect against an unlabelled premise, and a document that reads as rigorous is not thereby grounded. [TESTING-SPEC.md](kernel/ENGINEERING-POLICY.md#verification) owns evidence-lane discipline; this is its review-reading counterpart.

## Documentation-discipline precedent

Read-only checkout: [mbackschat/a12-dmkits at `446e668`](https://github.com/mbackschat/a12-dmkits/tree/446e668de19e86447458f89a89ee201affce1ee0)

- Remote: `https://github.com/mbackschat/a12-dmkits.git`
- Inspected revision: `446e668de19e86447458f89a89ee201affce1ee0`
- Inspected artifact: [`docs/DOC-DISCIPLINE.md`](https://github.com/mbackschat/a12-dmkits/blob/446e668de19e86447458f89a89ee201affce1ee0/docs/DOC-DISCIPLINE.md)
- License: MIT
- Role: owner-authored precedent for lifecycle-sensitive `-SPEC`, `-PROPOSAL`, `-GAPS`, and `-LEDGER` naming, proposal graduation, documentation indexing, same-change updates, and the separation of stable contracts from moving results

The checkout’s `DOC-DISCIPLINE.md` matched its committed revision when inspected on 2026-07-26; unrelated files in the worktree had uncommitted owner changes and were ignored. This project applies the shared lifecycle rules in its own words in [DOC-DISCIPLINE.md](kernel/ENGINEERING-POLICY.md#documentation). It deliberately retains [PLAN.md](PLAN.md), the root router in [kernel status map](kernel/KERNEL-STATUS-MAP.md), and its detail maps as assurance-specific living owners rather than copying `a12-dmkits`’ no-status-surface architecture.

## Lean sibling experiment

Read-only checkout: [mbackschat/a12-kernel-lean at `6f9bbf6`](https://github.com/mbackschat/a12-kernel-lean/tree/6f9bbf64489c3eee9ffebf72b70116f7e02e36b5)

- Inspected revision: `6f9bbf64489c3eee9ffebf72b70116f7e02e36b5`
- Role: precedent for a pinned dependency-free Lean toolchain, executable-first semantic capsules, proof/evidence separation, documentation ownership, honest claim boundaries, and shared `CLAUDE.md`/`AGENTS.md` guidance

This project adopts those working conventions where they fit, but it does not copy A12 domain semantics, evidence, or project-specific governance.

The bounded process-transfer study in [research/A12-KERNEL-LEAN-PROCESS-RESEARCH.md](research/A12-KERNEL-LEAN-PROCESS-RESEARCH.md) also inspected the sibling’s ongoing worktree on 2026-07-24 at committed base [`d25a0ce`](https://github.com/mbackschat/a12-kernel-lean/tree/d25a0ce2fcd61e4b3df50b054adc07d490331875). That worktree contained uncommitted owner changes and was treated as read-only evolving process evidence, not as a replacement pinned semantic source. The stable reference revision above remains unchanged.

On 2026-07-26 the later read-only worktree at committed base [`a225157`](https://github.com/mbackschat/a12-kernel-lean/tree/a2251579e2205a6b051ccabb0291285abb8406c4) supplied the archived [`SEMANTIC-CORE-IL-PROPOSAL.md`](https://github.com/mbackschat/a12-kernel-lean/blob/a2251579e2205a6b051ccabb0291285abb8406c4/docs/archived/SEMANTIC-CORE-IL-PROPOSAL.md) as negative design evidence. A12 rejected its universal Core IL because material domain semantics preceded the boundary, typed structure was erased, legacy family evaluators remained underneath it, malformed structure was conflated with semantic uncertainty, and preservation obligations were not fixed before implementation. The BPMN project’s bounded [Semantic Process IL](kernel/IL-SPEC.md) adopts those rejection criteria rather than transferring the rejected architecture. The evolving sibling worktree had unrelated uncommitted changes and remained a read-only research input.

On 2026-08-01 the later clean read-only checkout at [`50fdd19`](https://github.com/mbackschat/a12-kernel-lean/tree/50fdd19f1b349b1a85755e5d105c920a944119ca) supplied only lexical comment-shape and `tokei` measurements for [the archived Lean comment discipline proposal](https://github.com/mbackschat/bpmn-lean-experiment/blob/404a39d7/docs/archived/LEAN-COMMENT-DISCIPLINE-PROPOSAL.md). That MIT-licensed sibling remains comparative process evidence rather than semantic authority; no source or comments were copied, and this observation does not replace the stable reference revision above.

## fUML reference implementation

Read-only checkout: [ModelDriven/fUML-Reference-Implementation at `45e5063`](https://github.com/ModelDriven/fUML-Reference-Implementation/tree/45e506336d4cd56965d4ad3b684149245f899f3a)

- Remote: `https://github.com/ModelDriven/fUML-Reference-Implementation.git`
- Inspected revision: `45e506336d4cd56965d4ad3b684149245f899f3a`
- Role: concrete Java companion for understanding fUML 1.5 syntax, Locus/Executor setup, semantic visitors, Activity node activations, edge instances, offers, and tokens

The repository describes itself as an open-source reference implementation of fUML and accepts conforming UML XMI for execution. It is a research reference, not a project dependency, BPMN authority, or proof that its implementation satisfies every fUML requirement. Its architecture and transfer limits are recorded in [semantic-representation research](https://github.com/mbackschat/bpmn-lean-experiment/blob/404a39d7/docs/research/SEMANTIC-REPRESENTATIONS-RESEARCH.md).

Normative authority remains the [OMG fUML 1.5 specification catalog](https://www.omg.org/spec/FUML/1.5) and its syntax, semantics, library, and PDF artifacts.
