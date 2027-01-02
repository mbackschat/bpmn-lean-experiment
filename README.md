# BPMN on Temporal Workflows

This project builds a BPMN execution engine on Temporal Workflows, with Lean to make process behavior precise. One execution kernel, written in Lean and transcribed to TypeScript, decides what a BPMN process does; Temporal keeps processes running across waits and failures.

The goal is practical BPMN 2.0.2 execution within **CIB Seven's implemented element breadth and feature depth**. [Practical CIB7 Coverage](docs/PRACTICAL-CIB7-COVERAGE-TARGET.md) is the delivery target, covering useful feature depth and whole-process combinations. Full OMG Process Execution Conformance is not promised. A BPM platform adds human work and process operations through the engine's public API.

- 🧱 **Evaluate the current kernel:** [Build and run the stack from a checkout](#evaluate-the-current-kernel) with Docker Compose only.
- 💻 **Run it without Docker:** [Go from the checkout to a completed task](platform/apps/server/README.md#quick-start) with Node and Temporal's command line on your own computer.
- 🐳 **Try the earlier release candidate:** [Run the Docker or Rancher Desktop demo](#try-the-release-candidate-with-docker-or-rancher-desktop) without a checkout or build. It runs the engine generation that preceded the current kernel.
- 🔬 **Understand the approach:** Read [why this project exists](#why-this-project-exists) and [the architecture at a glance](#architecture-at-a-glance).
- 🛠️ **Contribute:** [Prepare a contributor environment](#prepare-a-contributor-environment).

## Evaluate the current kernel

The qualified evaluation distribution of the current kernel is the evaluation stack built from a repository checkout; no bundle of it is published yet, and the [browser walkthrough](docs/BPM-PLATFORM-BROWSER-WALKTHROUGH.md) and its screenshots describe it ([decision](docs/kernel/ARCHITECTURE-SPEC.md#owner-decisions-on-the-path)). From the checkout, with Docker Compose only, run these commands once and open `http://localhost:3000/`; afterwards the last one alone starts the stack again, and `docker compose down --volumes` removes it with its data:

```sh
docker compose build
docker compose up --no-build --wait temporal
docker compose run --rm --no-deps bpmn-worker initialize-fresh-namespace --retention-seconds 604800
docker compose up --no-build --wait
```

**Temporal keeps what has ended for 604,800 seconds, 7 days, which is for trying out.** For real use name at least 30 days (`2592000`), and at least twice the age of the oldest backup that you would still put back ([why](docs/BACKUP-AND-RESTORE-GUIDE.md#before-anything-happens)).

`docker compose logs` shows what the services wrote. Each keeps its last 50 MB, in five files of at most 10 MB, and Docker drops what is older. The limit stands in [compose.yaml](compose.yaml) because Docker alone [keeps everything](https://docs.docker.com/engine/logging/configure/) until the disk is full. An installation of your own needs a limit too, set where its processes run: the platform writes to standard output and standard error and removes nothing itself.

If `docker compose ps` shows `bpmn-worker` as `unhealthy` for more than a few minutes while `temporal` is `healthy`, run `docker compose restart bpmn-worker`. One that [hangs](docs/ARCHITECTURE.md#an-engine-worker-that-hangs) ends itself after a minute and is started again.

### Open the page to other computers

**Only the computer that runs the stack reaches the page.** Started as above, it asks nobody to sign in: whoever opens the page can complete every task, cancel every instance and read every history, and the action history names the same person for all. So open it only to people who may do all of that, or let them [sign in under their own names](docs/SIGN-IN-GUIDE.md), for which the web server below also tells the platform who each one is.

**With a Docker Engine older than 28.0.0, computers in the same network segment may still reach the port,** although it is open at `127.0.0.1` alone ([Docker](https://docs.docker.com/engine/network/port-publishing/)). `docker version` tells yours under **Server**. Update it.

To open the page to others, choose the way on purpose:

- **One person, through SSH.** Nothing changes on the computer of the stack. The person runs `ssh -N -L 3000:127.0.0.1:3000 <user>@<computer>` on their own computer and opens `http://localhost:3000/` there.
- **Several people, through a web server with HTTPS on the same computer.** It asks who they are and hands their requests on to `http://127.0.0.1:3000`. Tell the stack its public address: `BPMN_EVALUATION_ORIGIN=https://<name> docker compose up --no-build --wait`. If the web server itself runs in a container, `127.0.0.1` is that container and on Linux it does not reach the port. Let it join the network of the stack, which `docker network ls` lists as the name of the project with `_default`, and hand the requests on to `http://platform-api:3000`.
- **Several people, and that web server runs on another computer.** Then the port itself has to be open to it. Besides the public address, set `BPMN_EVALUATION_ADDRESS` to the address of this computer at which the port shall be reached, or to `0.0.0.0` for all of them. With one address alone, `http://localhost:3000/` no longer opens on this computer either. Whoever reaches the port passes by the sign-in of the web server, so let a firewall in front of this computer admit that web server alone.

Set the variables at every `docker compose up`: one without them closes the port again. `docker compose port platform-api 3000` shows where it is open, `127.0.0.1:3000` if only here.

**Plain `http://` with the address of this computer is not enough for other computers.** The page opens there, but nobody can start a process, complete a task, see a diagram or download a decision table, because browsers give a page [what it needs for that](https://developer.mozilla.org/en-US/docs/Web/API/Crypto/randomUUID) only over HTTPS or from `localhost`.

## Try the release candidate with Docker or Rancher Desktop

The [v0.2.0-rc.1 evaluation bundle](https://github.com/mbackschat/bpmn-lean-experiment/releases/download/v0.2.0-rc.1/mue-evaluation-v0.2.0-rc.1.tar.gz) runs the browser app and its engine from published Docker images. It packages release candidate `v0.2.0-rc.1` (commit `16c5b9f6`), built on the engine generation that preceded the current kernel. You need Docker Compose `2.24.4` or later, a browser, `curl`, and `shasum`. No repository checkout, Node, pnpm, Lean, Temporal installation, or image build is needed.

**🐳 1. Start your container engine.** On macOS, use Docker Desktop or [Rancher Desktop](https://docs.rancherdesktop.io/getting-started/installation/). On Linux, use Rancher Desktop or Docker Engine with the Compose plugin. In Rancher Desktop, select **dockerd (moby)** as the container engine so the same Docker commands work. Check that `docker info` succeeds and `docker compose version` shows `2.24.4` or later.

On Windows, the Docker images require Linux-container mode, and the `demo` launcher requires a Unix shell. Native PowerShell and Command Prompt cannot run it as written. Running the commands inside a WSL 2 Linux distribution with [Docker Desktop WSL integration](https://docs.docker.com/desktop/features/wsl/) is a possible route, but this project has not qualified that Windows setup.

**📦 2. Download and start the demo.** Copy these commands into a terminal:

```sh
mkdir -p bpmn-evaluation && cd bpmn-evaluation
curl --fail --location --output demo.tar.gz https://github.com/mbackschat/bpmn-lean-experiment/releases/download/v0.2.0-rc.1/mue-evaluation-v0.2.0-rc.1.tar.gz
tar -xzf demo.tar.gz
./deploy/evaluation/demo prepare
```

**This release candidate opens its page to every computer that reaches yours,** and it has no sign-in either, so start it only in a network whose people may use it. The last command downloads the published images, starts the stack, and prepares three interactive processes. You complete their human tasks yourself.

**🌐 3. Try a process.** Open the printed `LIVE_DEMO_READY` address. Choose **Definitions → Explore process showcases**, start a prepared process, then complete its task under **Work**.

The [browser walkthrough](docs/BPM-PLATFORM-BROWSER-WALKTHROUGH.md#zero-build-demo-machine) covers the evaluation limits; its steps describe the current kernel, whose History and behavior differ in places from this release candidate. From the same directory, use `./deploy/evaluation/demo stop` when finished and `./deploy/evaluation/demo start` to resume later.

## Why this project exists

Moving BPMN processes from an engine such as CIB Seven to Temporal raises a question: **will the processes still behave as their BPMN models specify?** Parallel work, messages, timers, and cancellation must keep their meaning even when the underlying runtime changes.

- **BPMN 2.0.2** defines what the process elements mean and how they should execute.
- **CIB Seven** provides a mature implementation against which we compare selected behavior, including explicitly scoped compatibility choices.
- **Temporal** provides reliable workflow execution and recovery. The BPMN engine still has to decide how a BPMN process behaves.

The approach separates **process meaning** from **execution infrastructure**. The BPMN rules live in one execution kernel; Temporal hosts it and never decides BPMN behavior. This makes the rules reviewable without having to infer them from retries, queues, or runtime scheduling.

### Why Lean and TypeScript?

**Lean states the rules precisely.** A BPMN engine must handle more than the happy path: parallel work may finish in different orders, and a process may be cancelled while it is waiting. The kernel is first written in Lean, a programming language with a mathematical proof checker, as an executable specification, and each feature states its rules declaratively beside the code that implements them.

**TypeScript runs those rules.** A separately written TypeScript transcription of the Lean kernel decides which process steps run next, what must wait, and how tasks and events change a process. It performs no network or database operations, so it can be tested on its own and then inside a Temporal Workflow. Lean is used during development and verification; you do not need it to run the engine.

**Checks answer different questions.** The Lean kernel checks the execution model; tests check that the TypeScript kernel and the Temporal hosting follow it, and selected scenarios are compared with retained CIB Seven results. Neither proves that the whole engine conforms to BPMN: two implementations agreeing does not establish that their shared interpretation is correct, so every interpretation is also reviewed against the BPMN standard.

<p align="center">
  <a href="docs/assets/project-infographics/why-lean-helps.avif"><img src="docs/assets/project-infographics/why-lean-helps.avif" alt="Why Lean helps: describe and check BPMN execution rules, implement them in TypeScript, and test that Temporal hosting preserves their behavior." width="560"></a>
</p>

The graphic connects the execution model, the running engine, and their checks. Its source notes are in the [infographics guide](docs/INFOGRAPHICS.md).

### Why Temporal?

Business processes may wait hours or days for people, messages, timers, or external services. Temporal records their execution so they can resume after a worker fails. It also supplies durable timers, messaging, and retried service calls, avoiding the need to build that infrastructure from scratch.

The kernel runs inside a Temporal Workflow. The kernel owns the BPMN decisions; Temporal owns durable coordination and recovery. A retried service call can still repeat an external action, so integrations must handle duplicate requests. A handler that throws is called again a few seconds later, and its fifth error in one run counts as a failure of the task ([errors a handler throws](docs/TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#errors-a-handler-throws)). The [Temporal research](docs/research/TEMPORAL-EXECUTION-RESEARCH.md#executive-model) explains the tradeoffs.

Two runtime defects without a released correction are accepted as disclosed qualification exceptions: Temporal SDK Core can time an input delivered during a read differently live and on replay (TD-002), and Node can abort a Worker when a Script Task's timeout stops it (TD-005). A third, a native V8 crash during garbage collection (TD-003), is corrected in the adopted Node 26.15.1, whose prologue matches the witnessed 26.10.0 on every platform, but that correction's separating witness has not run on 26.15.1 or on Linux arm64, the evaluation image's platform. The [Temporal defects ledger](docs/TEMPORAL-DEFECTS-LEDGER.md#qualification-exceptions) records their exposure and withdraws each exception when its correction is adopted.

<details>
<summary>Optional: repository statistics</summary>

#### Repository statistics

These counts describe the scale of the formal model and implementation. Several declarations can support one behavior, so their number does not measure BPMN conformance or independent guarantees.

##### Lean declarations

<!-- publication-statistics:lean-declarations:start -->
| Metric | Count |
|---|---:|
| Public theorem declarations | 24 |
| Supporting lemma declarations | 0 |
| All declaration commands | 726 |
| Proof declarations / all declaration commands | 3.3% |

Supporting lemmas count `private theorem` and every explicit `lemma` command, matching the repository convention. All declaration commands count `theorem`, `lemma`, `def`, `abbrev`, `opaque`, `axiom`, `constant`, `inductive`, `structure`, `class`, and `instance` after masking Lean comments and literals.
<!-- publication-statistics:lean-declarations:end -->

##### Language footprint

<!-- publication-statistics:language-footprint:start -->
| Language | Files | Code | Comments | Blanks |
|---|---:|---:|---:|---:|
| Java | 75 | 12,185 | 581 | 1,384 |
| TypeScript | 1,013 | 169,345 | 6,442 | 12,968 |
| Lean | 42 | 5,771 | 1,251 | 943 |
<!-- publication-statistics:language-footprint:end -->

Maintainers refresh these tables with `./scripts/pnpm.sh run publication-stats:update`. Tokei measures source size and is needed only for this publication step.

</details>

## Architecture at a glance

```mermaid
flowchart LR
  XML[BPMN process file] --> Reader[Source reader]
  Reader --> IL[Kernel IL]
  IL --> Admission[Kernel admission]
  Admission --> TS[TypeScript kernel]
  TS --> Host[Temporal host]
  Host --> Platform[BPM platform]
  Admission --> Lean[Lean kernel]
  Lean --> Compare[Scenario comparison]
  TS --> Compare
  CIB[Retained CIB Seven results] --> Compare
```

| Component | What it contributes |
|---|---|
| Source reader | Reads the BPMN file, preserves the exact bytes, and emits the kernel IL; it refuses only what it cannot read faithfully |
| Kernel IL | One flat table of elements (activities, scopes, events, gateways, starts) shaped for the whole target; a field outside the admitted surface is refused with a stable code |
| Lean kernel | The executable specification: admission, a pure step function per input, population mechanisms across instances, and declarative laws per feature |
| TypeScript kernel | A separately written transcription of the Lean kernel, with no Temporal or CIB dependency |
| Temporal host | Drives the kernel from durable starts, commands, message deliveries, timers, and effect results, without defining BPMN behavior |
| BPM platform | Adds process deployment, a task inbox, forms, monitoring, and Action history through the engine's API |

A process definition is immutable kernel IL; each running instance has its own changing state, and every input (start, command, delivery, timer firing, effect result) is applied by the same pure step. The [kernel architecture](docs/kernel/ARCHITECTURE-SPEC.md) explains the design and its guardrails, and the [architecture](docs/ARCHITECTURE.md) maps it to packages and deployments.

<p align="center">
  <a href="docs/assets/project-infographics/correctness-stack.avif"><img src="docs/assets/project-infographics/correctness-stack.avif" alt="How the checks fit together: review BPMN rules, check the execution model in Lean, compare the TypeScript engine with Lean, and test execution on Temporal." width="560"></a>
</p>

This graphic shows how the different checks build confidence together. Its source notes are in the [infographics guide](docs/INFOGRAPHICS.md).

## Key decisions

- **Execute process models through an interpreter.** BPMN files become process data for one shared kernel, rather than separately generated TypeScript workflows.
- **Keep definitions traceable.** Each definition records its original BPMN file and the selected execution rules, called a **semantic profile**. Changing either creates a different definition.
- **Make unsupported behavior visible.** The kernel admits only the surface a profile supports and refuses everything else with a stable code. It does not silently approximate an unsupported BPMN feature or invent an ordering for ambiguous concurrent work.
- **Keep BPMN and CIB compatibility distinct.** BPMN is the standard; comparisons with CIB Seven establish only the explicitly selected compatibility behavior, classified in the [CIB–BPMN relation register](docs/CIB-BPMN-RELATION-REGISTER.md). See the [conformance target](docs/BPMN-CONFORMANCE-TARGET.md) for the full goal.

## Prepare a contributor environment

The full verification environment needs Node `26.15.1`, pnpm `12.29.0`, Git, `curl`, `jq`, `xmllint`, `unzip`, Lean through `elan`, and Java 21, pinned by [`.sdkmanrc`](.sdkmanrc) (`sdk env install` with [SDKMAN](https://sdkman.io)):

```sh
nvm install
nvm use
npm install --global --ignore-scripts --no-audit --no-fund pnpm@12.29.0
./scripts/setup-external-sources.sh verify
./scripts/pnpm.sh install --frozen-lockfile
./scripts/doctor.sh verify
./scripts/pnpm.sh run test:pre-push:verify
```

Use [`./scripts/lake.sh`](scripts/lake.sh) for every Lean build. It is the single owner of repository Lean parallelism and prevents concurrent build trees. Setup and clean-machine recovery are in the [contributor setup guide](docs/CONTRIBUTOR-SETUP-GUIDE.md); the local and hosted gates are in the [engineering policy](docs/kernel/ENGINEERING-POLICY.md#verification).

## Repository guide

```text
Kernel/              Lean kernel: IL, state, step, features, admission, population, runner
contracts/           Language-neutral JSON Schemas
docs/                Kernel architecture and semantics, specifications, research, and the plan
examples/            Example Worker with effect handlers, and neutral runnable configurations
model-corpus/        Retained and classified executable whole-model corpus
packages/            Source reader, TypeScript kernel, Temporal host, engine API, and differential comparison
platform/            BPM platform applications, modules, foundations, and UI
profiles/            Reviewed semantic-profile artifacts
runners/             Pinned adapters to external executable oracles
scenarios/           Answer-free BPMN scenarios and separate content-bound evidence
scripts/             Maintained verification and infrastructure guards
showcase/            BPM platform acceptance harnesses
```

| Need | Read |
|---|---|
| Try a process and complete its tasks | [Browser walkthrough](docs/BPM-PLATFORM-BROWSER-WALKTHROUGH.md) |
| Understand the kernel design | [Kernel architecture](docs/kernel/ARCHITECTURE-SPEC.md) |
| Check which coverage rows the kernel implements | [Kernel status map](docs/kernel/KERNEL-STATUS-MAP.md) |
| Understand the approach and component responsibilities | [Project design](docs/PROJECT-DESIGN.md) |
| Write a handler for a Service Task | [Effect handlers](packages/effect-handlers/README.md) and the [example Worker](examples/effect-worker/README.md) |
| Understand packages and deployment | [Architecture](docs/ARCHITECTURE.md) |
| Back up and restore Product 2 | [Backup and restore guide](docs/BACKUP-AND-RESTORE-GUIDE.md) |
| Inspect the executable model collection | [Model corpus](model-corpus/README.md) |
| Prepare a clean machine | [Contributor setup guide](docs/CONTRIBUTOR-SETUP-GUIDE.md) |
| Review dependency security and urgent fixes | [Security update procedure](docs/CONTRIBUTOR-SETUP-GUIDE.md#dependency-security-procedure) |
| Navigate all maintained documentation | [Documentation registry](docs/README.md) |
| Resume current work | [Plan](docs/PLAN.md) |

## Contributing

Read [CLAUDE.md](CLAUDE.md), also exposed through the [AGENTS.md](AGENTS.md) symlink, before changing the project. Changes to execution rules start from the BPMN standard, with scenarios that distinguish the intended behavior from plausible mistakes. The [engineering policy](docs/kernel/ENGINEERING-POLICY.md) owns reviews, verification and the red/green workflow.

## License

Project-authored code and documentation are licensed under the [MIT License](LICENSE). External standards, fixtures, reference repositories, and locally ignored research material retain their own licenses and provenance; see [SOURCES.md](docs/SOURCES.md).
