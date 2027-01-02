# Shape completeness ledger

The ledger answers the owner's question whether every representation gap of the `asyncAfter` job-shape class has been found: it lists every item of six denominators extracted from the pinned CIB Seven engine and the OMG BPMN 2.0.2 schema, and classifies each as held by the kernel's shape, derived from it, excluded with a reason, or a gap with the stage that must carry it. An item cannot hide unclassified, because [the guard](../../scripts/shape-ledger.test.ts) re-extracts the denominators and requires the extracted key set to equal the ledger's. It is the completeness ledger of [PLAN's stage S](../PLAN.md#mechanism-tracks-then-rows).

## Files

| File | Denominator | Extracted from | Rows (2026-12-09) |
|---|---|---|---:|
| [d1-parse.tsv](d1-parse.tsv) | d1: the XML attribute and element names CIB's BPMN parser reads, and its parsing sources' String constants | CIB `engine/src/main/java`: sources under `impl/bpmn` whose name contains `Pars`, `impl/util/xml`, and every source importing `impl.util.xml.Element` | 503 |
| [d2-state.tsv](d2-state.tsv) | d2: CIB's persisted runtime state: declared fields, `getPersistentState` keys and superclasses of the runtime entities and of every `JobHandlerConfiguration` | CIB `impl/persistence/entity` and the job handler configurations | 589 |
| [d3-jobs.tsv](d3-jobs.tsv) | d3: job handlers, PVM atomic operations, event and incident handlers, the job failure path, job and subscription declarations, CMMN operations | CIB `engine/src/main/java` | 247 |
| [d4-api.tsv](d4-api.tsv) | d4: the eight engine services' public methods and the builder interfaces reached from them | CIB `org.cibseven.bpm.engine` outside `impl` | 753 |
| [d4q-queries.tsv](d4q-queries.tsv) | d4q: ten runtime and repository query interfaces, their `Query` base and the activity-instance tree | the same | 475 |
| [d4s-statistics.tsv](d4s-statistics.tsv) | d4s: the statistics queries and results, and the job-definition query and result | the same, `org.cibseven.bpm.engine.management` | 57 |
| [d5-xsd.tsv](d5-xsd.tsv) | d5: every complex type, simple type, element, element reference, attribute and wildcard of `Semantic.xsd` | OMG `omg-bpmn-2.0.2/machine-readable/Semantic.xsd` | 581 |
| [pending-register-entries.tsv](pending-register-entries.tsv) | register entries a `register-classified` row is owed by a later stage | the stage S decisions below | |

The pins are the CIB Seven revision of [`external-sources.lock`](../../scripts/external-sources.lock) and the `Semantic.xsd` digest the [BPMN schema table](../../packages/bpmn-source/src/bpmn-2.0.2-schema-table.json) records. The sixth denominator of the extraction, d6 (the element and attribute names the third-party census models use), cross-checked d1 once and holds no rows: of its names, 73 are absent from d1: 3 that CIB reads as diagram data, inert under CIB-AGR-0028, and 70 that CIB never reads; it is no guard input, since a census name is no CIB item to classify.

## Row format

One row per item, sorted by `key`, tab-separated, no empty cell (`-` for none).

| Column | Content |
|---|---|
| `denominator` | `d1`, `d2`, `d3`, `d4`, `d4q`, `d4s` or `d5`, the file's own |
| `key` | the item's stable key (below) |
| `verdict` | `mapped`, `derived`, `excluded` or `gap` |
| `stage` | for a `gap`, the [PLAN stage](../PLAN.md#mechanism-tracks-then-rows) that must carry it (`S`, `J`, `H1`–`H3`, `P1`–`P3`, …), never a [landed](../PLAN.md#landed-stages) one: a stage's closure moves the gaps it leaves to a later stage; `-` otherwise |
| `target` | for `mapped`, the shape that holds the item's full meaning: a `Kernel/…` file and qualified name (IL field, State slot, `Input` arm, `Transition` fact, `Hooks` field, `ProfileOptions`/`Bounds` field), or a reader, platform contract or `refused: <code>` path; for `derived`, the shapes it is computed from and how; a gap may name the partial holder |
| `fixture` | a fixture or test that encodes an instance in its hardest multiplicity and lifecycle; required (a path or an explanation) for a d2 `mapped` or `derived` row, optional elsewhere |
| `reason` | for `excluded`, its class and a citation; for `gap`, the missing representation; a d5 reason starts with its subset (`subset=exec`, `desc` or `nocib`); a row cites its [conformance risk register](../kernel/CONFORMANCE-RISK-REGISTER.md#ledger-dispositions) family by key (`[R-N3]`) where the register's ledger dispositions require one; earlier classifications are kept after `Prior classification:` |
| `evidence` | the CIB `file:line` or BPMN clause read to decide |

Keys: d1 `<namespace prefix>:<name>@<reading method>#<enclosing method>[<-<caller>]`, suffixed `:<line>` when several reads share it; d2 `Class.field`, `Class.field#state-key`, `#state-key-conditional`, `Class.<extends>#extends` or `Class.<super.getPersistentState>#state-super`; d3 `<kind>:<name or class>` (`JobDeclaration.field:<class>.<field>`, `PvmAtomicOperation.class:<class>`); d4, d4q, d4s `Interface.method(paramTypes)`, `Interface.<extends>(Super)`; d5 `<kind>:<parent>/<name>`.

## Verdicts

- `mapped`: the kernel carries the item, admitted or refused with a stable code, in a shape that can hold every value CIB can give it in scope.
- `derived`: the kernel does not store it because it is a function of stored shape (CIB's `revision`, a cached count, a parent the kernel holds by identifier, a builder entry that composes mapped commands); the target names the function's inputs.
- `excluded`: outside the product boundary, in one class of this closed list, with a citation of why the class applies to the item: `history` (its content is under assessment in the [conformance risk register](../kernel/CONFORMANCE-RISK-REGISTER.md)'s history row), `identity-admin`, `batch-admin`, `metrics`, `deployment-admin`, `cmmn`, `definition-suspension`, `engine-config` (a JVM or engine setting the profile pins), `implementation-detail` (ORM, caching, locking, persistence identifiers; only for an item no BPMN-visible behaviour reads), `reflection-unreachable`, `outside-conformance` (a BPMN item outside Process Execution Conformance or the [conformance target](../BPMN-CONFORMANCE-TARGET.md)), `product-exclusion` (an explicit exclusion of the [platform proposal](../BPM-PLATFORM-PROPOSAL.md) or a recorded owner decision), `register-classified` (a CIB behaviour a [register](../CIB-BPMN-RELATION-REGISTER.md) entry classifies outside the claim; the row cites the entry, or a `register-entry-pending <tag>` listed in [pending-register-entries.tsv](pending-register-entries.tsv)), `optional-integration` (an integration the [coverage target](../PRACTICAL-CIB7-COVERAGE-TARGET.md) lists as optional, naming the evaluation context it must not change).
- `gap`: no shape holds it and no exclusion applies; the row names its stage, which carries it in the type, refused with a stable code until its behaviour lands.

## Rules

1. Decide from the CIB source and the BPMN clause, never from the kernel's current design or a document's claim alone.
2. Multiplicity and lifecycle are part of the meaning: a field mapped to a slot that holds one value per occurrence where CIB holds one per flow, per retry or per incident is a gap.
3. A public command (d4) is mapped only to an `Input` or `CommandAction` arm that can address its target exactly, role, generation and subject included.
4. A gap whose stage the scope documents do not settle is decided by the root before the row lands, never by the classifier: an open question (`SCOPE:` and a recommendation) is refused by the guard, while one the root parks with the owner reads `SCOPE O-S-n (owner-parked, …)` with its recommendation.
5. The retro-test, that `AsyncContinuationJobHandler.AsyncContinuationConfiguration.transitionId` classifies `gap` against K0's original job shape (`JobDetail` without a flow), is a property of rules 1 and 2 applied by a reader of the CIB source, not of any data the rows carry: a row holds no machine-readable multiplicity, so no check can recompute its verdict from a shape. A check pinned to that row's current verdict would test history and turn red when J lands the flow. The guard therefore does not encode it; the row keeps its `RETRO-TEST` mark as the worked example of rule 2.

## The guard

[`shape-ledger.test.ts`](../../scripts/shape-ledger.test.ts) runs in the fast suite (`node --test scripts/*.test.ts`); [`shape-ledger.ts`](../../scripts/shape-ledger.ts) holds its checks, [`shape-ledger-extract.ts`](../../scripts/shape-ledger-extract.ts) the extractors and [`shape-ledger-java.ts`](../../scripts/shape-ledger-java.ts) their Java source model.

| Check | Holds when |
|---|---|
| (a) rows | every file has the eight columns, its own denominator and sorted unique keys; every verdict is one of four; every gap names a stage of PLAN's stage table that has not landed, and no other row a stage; every exclusion starts with a class of the closed list; a `register-classified` row cites an existing register entry or a listed pending tag, and every listed tag is cited; every cited `CIB-…` identifier exists; every cited rule `[Dnn]` is in the table below; a d2 mapped or derived row fills its fixture cell; a d5 reason starts with its subset; no current classification carries an open `SCOPE:` question |
| (b) targets | every `mapped` and `derived` target names existing files under `Kernel/`, `packages/`, `platform/`, `runners/`, `contracts/`, `scripts/`, `profiles/` or `scenarios/` (or a file name unique among the kernel's, packages' and platform's sources), a `path:line` within its file, a symbol after a Lean path whose leading components are a declaration the declaration scan finds in that file and whose last component occurs there, a symbol after another path whose first and last components occur there, and a `refused:` code some source holds; a target naming a holder a later stage must build is a finding |
| (c) fixtures | every repository path a fixture cell names exists |
| (d) extraction | the CIB checkout under the external root (`BPMN_EXTERNAL_ROOT`, else the sibling `../oss`) is at its pinned revision and `Semantic.xsd` has its pinned digest, and each extracted key set equals the ledger's exactly; never skipped, so a lane without the checkout fails |
| (e) register | [`shape-ledger-register.test.ts`](../../scripts/shape-ledger-register.test.ts), with [`shape-ledger-register.ts`](../../scripts/shape-ledger-register.ts): every `gap`, `excluded` and refused `mapped` row resolves to one disposition of the register's [ledger dispositions](../kernel/CONFORMANCE-RISK-REGISTER.md#ledger-dispositions), every admission refusal code to one of its [code dispositions](../kernel/CONFORMANCE-RISK-REGISTER.md#admission-code-dispositions), every cited `[R-…]` key is a register row, and the register's inventory is the generator's output (`node scripts/shape-ledger-register.ts --write` rewrites it) |

A rename or removal of a target's declaration turns (b) red; a CIB item a new pin adds or removes turns (d) red until its row is added or deleted.

## Updating

When a shape lands, its gap rows become `mapped` to it (or `derived` from it) in the same change, through a declared bulk edit ([CLAUDE.md Rule 2](../../CLAUDE.md#rule-2-declare-and-check-every-bulk-change)), with the earlier text kept after `Prior classification:`. A row stays a gap when the landed shape cannot hold every value (rules 2 and 3), its reason naming what remains and its stage.

## Stage S decisions the rows cite

A reason citing `DECISIONS-S` or `DECISIONS-J` cites the root's stage S or J decision record of 2026-12-09, which these lines summarize; `[Dnn]` cites the rule that wrote a decision into the rows.

| Decision | Content |
|---|---|
| S1 | `Value.int` carries its Java class (`IntClass`: unknown, integer, long, short) and a null its type; landed (`0d1845471`, `1c2573802`), S1-F1's classed CIB ingress landed (`779d3f928`, `da0e6547f`) |
| S2 | `OccurrenceRef.role : ActivationRole`, so a Multi-Instance body's job and incident are addressable; landed (`73825f354`) |
| S3 | the job shape: one job per outgoing flow after an `asyncAfter` Activity completed, a job subject, the failure, the job's resumption through an existing entry point (no stored begin request: [commit invariant](../kernel/ARCHITECTURE-SPEC.md#runtime-state-and-step)), the effect retry due time, CIB's job defaults as profile data; the default retry count landed (`5b9c18c4a`, `ProfileOptions.defaultJobRetries`, CIB-CFG-0022), the closure budget as `Bounds` fields (`a6564eade`) |
| S5 | `CommandAction.raiseError` and `raiseEscalation` on a User Task, refused until H3; landed (`5e28cc46e`) |
| S6 | variable commands address an instance or an occurrence (`CommandSubject`) and may be local; a local write without a scope is refused for good (CIB-LIM-0099); landed (`5e28cc46e`) |
| S7 | a delivery's and a publication's local and triggered-scope variables, refused until H2/H3; landed (`ce58011dc`). S7a, a delivery's at its four receivers, filled (2026-12-19; CIB-EXT-0025, CIB-LIM-0197); S7b, a publication's, held behind [#337](https://github.com/mbackschat/bpmn-lean-experiment/issues/337) Tier 2 ([hub classes](../kernel/HUB-CLASSES-REGISTER.md)) |
| S8 | a publication's cardinality (`exactlyOne`, `all`), `all` refused until a reviewed contract; landed (`ce58011dc`) |
| S9 | instance and job suspension state with `suspend`/`activate` commands, refused until O-S-2; landed (`d00d52fd6`), a Timer's and an effect's job suspension (`7ee1237af`) |
| S10 | a population withdrawal of a deployment, refused until P2; landed (`f54a57d3a`) |
| S11 | read what the reader classifies: correlation key properties (landed `cf6547898`), Error and Escalation catch identity (premise refuted: BPMN and CIB agree, CIB-AGR-0042, `f24719f2f`), an Operation's Messages and a task's `implementation`/`operationRef` retained for the profile's inert table (`54a9c8e6b`, CIB-LIM-0097, CIB-LIM-0100) |
| S12 | external-task Error definitions as an IL field (`DeclaredImplementation.errorDefinitions`), refused until R-N3 evaluated them (CIB-EXT-0066); legacy `camunda:formProperty` and fox `failedJobRetryTimeCycle` register-classified (CIB-LIM-0166, CIB-LIM-0167); landed |
| S13 | each occurrence's published parent and each process instance's published record (landed `552172166`); an incident's cause message and a wait's resolved Message name, landed (`aa1a9e35f`, CIB-LIM-0171) |
| S14 | a deployed definition's job definitions, identified at definition level (element, subject, kind), published with J and P1; landed (`a6cc44568`, CIB-LIM-0172) |
| S15 | priority: an evaluated priority slot on job, timer and effect details and a job definition's override value, read at creation (`JobDeclaration.java:150-155`, `DefaultJobPriorityProvider.java:42`), and `camunda:jobPriority` and `taskPriority` as value sources refused until admitted; found by the S-gap triage (2026-12-09); carrier (carrier spike, 2026-12-09, no hub by the census): the override as a `Program` list the population's job-definition command writes into every program carrying the definition, read at job creation, since it decides inside the step whether the `jobPriority` expression is evaluated at all (`DefaultJobPriorityProvider.java:38-46`); its writer is an arm of the guarded `Population.Command`; landed (`bcf464023`, `57329ff09`, CIB-LIM-0173) |
| S16 | `camunda:failedJobRetryTimeCycle` as a value source, which J's retries read (`DefaultJobRetryCmd.java:148-186`); moved to stage C at S's closure, since the expression slot is an IL shape change owed before K5b; landed with its evaluating signature (`Hooks.retryCycleOf`), an expression refused `job.retryCycleExpression` (R-44) |
| S17 | an external-task topic as a value source (`BpmnParse.java:2468-2476`): `DeclaredImplementation.topic`, an expression refused `work.service.topicExpression`; landed |
| S18 | a script body named by `camunda:resource`, carried in the program (`BpmnParse.java:2210`): `Program.scriptResources`, bound from the deployment's resources the reader receives beside the BPMN bytes, every resource script still refused (CIB-LIM-0168); landed |
| S19 | a Send Task's `camunda:resultVariable`, which CIB parses as a Service Task's (`BpmnParse.java:2514`): `SendWork.resultVariable` beside `SendWork.declared`, the Send Task still refused `work.send`; landed |
| S20 | a Data Store as an item kind and an association end, refused, since the coverage target selects no Data Store execution; carrier (carrier spike, 2026-12-09, no hub): a Data Store reference on the item declaration (`ItemDecl.dataStore`), refused first by the data admission (`data.store`), since association ends resolve through the declarations; the reader red test `c28faae05` confirmed that an association to an unbound Data Store Reference or to a Data Store ran as a process variable of its identifier; landed, the reader consuming `dataStoreRef` so a bound reference reaches the same refusal and one no association names is inert (CIB-LIM-0102, CIB-AGR-0041) |
| S21 | an Integer beyond ±2^53 on the wire (`VariableInstanceEntity.longValue`); carrier (root, 2026-12-28, no hub by hand, the census tool still to run): an Integer within ±(2^53 − 1) keeps its JSON number, and only a larger one gets a form of its own, `{"kind":"largeInteger","digits":"9007199254740993"}`, always of class `long`, with a `bigint` in the TypeScript value. Every decoder (both kernel codecs, the engine API's reader and the CIB runner) refuses one within the smaller range, so each number has one spelling. The carrier spike of 2026-12-09 wrote every Integer as a decimal string, so that the wire would change once with A3's negative Integers; those landed without a change of the wire, and that form would re-encode 977 scenario and evidence files. Delivered last in A3 or when a customer needs it; open |
| taskPriority | `camunda:taskPriority` becomes a `ValueSource` beside `jobPriority`, refused until admitted |
| formData | Product 2 converts, validates and defaults form data before the engine command; its gaps are P stages |
| Cascade delete | composed in P2 (cancel each root instance, then withdraw); a called instance inside another deployment's caller is refused with a register entry |
| Excluded | running-instance migration and standalone DMN execution (product exclusions), task-local variables, application-defined incidents, `skipSubprocesses` deletion (H3), from Product 2's first subset; under the conformance goal (owner, 2026-12-10) migration is register N5 and `skipSubprocesses` deletion register R-66 |
| O-S-1 | owner decision 2026-12-09: instance modification, start at activities and restart stay out of Product 2's first subset; under the conformance goal (owner, 2026-12-10) the shape lands in stage C (register N1), the handler after K5b |
| O-S-2 | owner decision 2026-12-09: suspension behaviour is a P2 operate intervention |
| O-S-3 | owner decision 2026-12-09: task reassignment and delegation are P2, platform-only; standalone tasks and subtasks out |
| O-S-4 | owner decision 2026-12-09: task attachments and comments stay out until the owner adds them, platform-only |

| Rule | Decision it writes |
|---|---|
| D01 | running-instance migration is a product exclusion (proposal :209) |
| D02 | the migration's listener flag with it |
| D03 | standalone DMN execution is a product exclusion (proposal :202) |
| D04 | taskPriority |
| D05 | formData's parse rows are platform gaps |
| D05b | the date pattern Product 2 converts by |
| D06 | `FormService` start and task form variables are platform gaps |
| D07 | O-S-4: task attachments and comments |
| D08 | S9 / O-S-2: a definition suspension's `includeProcessInstances` and `includeJobs` reach running instances and jobs |
| D09 | S9 / O-S-2: instance and job suspension |
| D10 | `deleteJob` and `recalculateJobDuedate` are product exclusions (job editing, INCIDENT-OPERATIONS-SPEC:23) |
| D11 | stack traces cite INCIDENT-OPERATIONS-SPEC:23 |
| D12 | CIB-LIM-0090's boundary names the external-task worker protocol's CIB-visible choices |
| D13 | S5 |
| D14 | S6 (refined) |
| D15 | S7 |
| D16 | S8 |
| D17 | S10 |
| D18 | cascade delete, with S10 |
| D19 | S11 (1): correlation property identity |
| D20 | S11 (2): Error and Escalation catch identity |
| D21 | S11 (3): an Operation's `inMessageRef` and `outMessageRef` |
| D22 | S11 (4): a Business Rule Task's `implementation` |
| D23 | S12: external-task Error definitions |
| D24 | S12: legacy `formProperty` and fox `failedJobRetryTimeCycle` |
| D25 | task-local variables |
| D26 | S6 (refined): CIB's per-path concurrent-local frame |
| D27 | application-defined incidents (INCIDENT-OPERATIONS-SPEC:23) |
| D28 | `deleteProcessInstance` with `skipSubprocesses` (register R-66) |
| D29 | O-S-1: modification, start at activities, restart |
| D30 | O-S-3: task reassignment and delegation |
| D31 | the `outside-conformance` class |
| D32 | `bpmn:property` custom extensions are read at run time and set the scope; the reader refuses `Activity.properties` |
| D33 | S11 (5): `implementation` and `operationRef` beside a binding or a keyed CIB implementation |
| D34 | element rows whose identity is an S11 gap elsewhere |
| D35 | the process definition of a job or incident inside a called instance |
| D36 | the async Signal throw flag is carried and refused |
| D37 | a list deletion is one CIB command (`DeleteProcessInstancesCmd.java:48`) |
| D38 | tenant selectors are product exclusions (proposal :205, multi-tenancy) |
| D39 | S13 (2): the activity-instance tree's nesting |
| D40 | S14: job definitions are a publication gap |
