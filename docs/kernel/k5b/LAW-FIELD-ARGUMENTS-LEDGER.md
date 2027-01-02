# Law fields that leave an argument open

A law field that quantifies over an argument Step's dispatch fixes claims more than the kernel needs, and can be false (hub class H4). This ledger holds, for each such field, its state on `tracks-c` and on the proof line, the verdict with its witness, and what makes the next step due; [the K5b record](README.md) holds the plan.

**Scope and method.** The census (2026-12-22, commit `c96c89804`) took all 240 fields of `HookContract` and the twelve feature operation records. Each argument is pinned by a premise, only constrained by one, or free, and each one not pinned is traced to its executable call sites. The count is broad: 228 fields have an argument that is not pinned, since membership in a state collection only constrains; 127 have one the executable derives. It left out `ctx`, which every hook field quantifies over, and the records listed [below](#records-outside-the-census). The open fields were then judged one by one (2026-12-26), by reading and by probes on the compiled TypeScript kernel, without Lean.

**The two states.** "`tracks-c`" is `85f9377ef8c036b6856daab73ae6f8bf21754f5a`. "Proof line" is `spike/pilot-17` at `72f9ff85953a57eaf6753b9e07c2a5d56f226571`, which contains `k5b/stage-one`, where the narrowings below were made; a hash in that column is the commit that made one. None of them is on `tracks-c`.

**What "false" means.** Every field is proved for `WellFormed`, so none is false for it. A field is false for a further invariant that K5b needs, and each verdict names that invariant.

**Decision.** A field takes what its caller selects, as a premise about the program and the occurrence, never as a runtime check. Neighbouring fields already do (`behaveActivity`, `openTimers`: `(ctx.program.element? occurrence.element).bind (·.activity?) = some (header, payload)`). The premise must come from Step's own dispatch or from the one feature that owns the call; a premise every feature would owe is a hub and rules the narrowing out. A field is narrowed when a proof needs it, not to tidy the contract.

**Next steps.** No field is narrowed anew now. The narrowings from `e9b445d3b34944217264451527c5f89f619eb461` to `0abd165ba85908d45c7ef077a71c828c1341266c` are block A in the tables: eleven kernel commits in 39 kernel files, which apply to `tracks-c` except for one hunk in `Kernel/Proofs/Step.lean` (checked by `git apply --check`, not built). Block A is ported when K5b lands.

## `HookContract`

| Field | Open on `tracks-c` | Proof line | Verdict and witness | Next step due when |
|---|---|---|---|---|
| `openBegun` | `boundaries`, `opened`: any flag, any standing scope occurrence | narrowed: `Opens ctx.program host state boundaries opened` (`e9b445d3b34944217264451527c5f89f619eb461`) | False for `NestedInv` through `boundaries`: `field_false` in `spikes/k5b-cfills/OpenBegun.lean` (`spike/k5b-cfills`). Through `opened`, false only for "a loop's body scope holds only its instances" (probe 1) | K5b lands (block A) |
| `behaveSubProcess` | `scope` may be a loop's body scope; `payload` | scope narrowed: the occurrence stands and has the role `.element` (`e9b445d3b34944217264451527c5f89f619eb461`, `b609b001c49e62e62b091b4ce41135a38227c285`); `payload` open | False only for "a loop's body scope holds only its instances" (probe 1), not for `Nests` or the level lane | K5b lands (block A) |
| `outflow` | the occurrence handed over is not tied to the one left | narrowed: `occurrence.continuation = .flow`, and `LeavesFrom` ties the kept continuation (`e9b445d3b34944217264451527c5f89f619eb461`) | False for `NestedInv`: `outflow_field_false`, same file as `field_false` | K5b lands (block A) |
| `arriveThrow` | `payload`, `thrown` | narrowed: the element's own event and that payload's own throw (`912d2b2aa4a6711b3c4bb9f5c8bb364b084b20e8`) | False by substitution (second external review, 2026-12-22), and for `ReadinessHooks` ([PF1](PILOT-FINDINGS-LEDGER.md)), which also needs an empty batch | K5b lands (block A) |
| `completeBody` | any occurrence that stands, at any time; `envelope`, `loop` | open | False for `FinishHooks` (PF2, probe 2) | `FinishHooks` is proved through this contract: then element, role, loop and an empty batch, all from Step |
| `arriveStart`, `arriveLink` | any begun occurrence, also a parked arrival; `payload` | open | False for `ParkedHooks` (PF5), `arriveLink` also for `FinishHooks` (PF2) | the guarded hooks PF5 recommends are given up; they need no change here |
| `instanceCompleted`, `instanceEnded` | `body`, and an occurrence not tied to the state | open | Not refuted; open for `FinishHooks` (PF2). `occurrence.continuation = .multiInstance body` alone would not tie the occurrence to the state; `LeavesFrom`, which `outflow` gets, would | `FinishHooks` is proved through this contract |
| `handlerCompleted`, `handlerEnded` | an occurrence not tied to the state | open | Not refuted | with `instanceCompleted`, by the same premise |
| `completeScope`, `completeCall` | `payload` | open | Not refuted: another element's payload can add an instance end, which breaks no invariant on record | a proof reads the payload: then the lookup premise |
| `openCatch` | `subscription`: the premise says only that the element catches | open | Not refuted: another subscription opens an item of another kind, which breaks no invariant on record | a proof reads the item's kind: then the element's own subscription |
| `enterActivity`, `enterSubProcess`, `enterEvent` | `payload`; what the occurrence owns | `payload` open; the occurrence owns no scope occurrence (`15794ccf336ccf6b34dc4b76c7e69d44841af834`), and for the Activity and the Event the element is no Scope (`fa4a7cdabf6b1b5ea71bac2c03ba55b2fda86789`) | Not refuted | the accuracy proofs land |
| `enterBody`, `behaveBody` | `envelope`; `loop` is pinned | `envelope` open; nothing was entered for the occurrence (`Laws.Flow.Unentered`, `15794ccf336ccf6b34dc4b76c7e69d44841af834`) | Keep: the hooks ignore the envelope | – |
| `arriveGateway` | `header`, `payload` | as on `tracks-c` | Keep: `Laws.Flow.GatewayOf` ties them to the occurrence's element or its parked wait's target | – |
| `take` | nothing: `TakenFlow` ties flow, scope and source | as on `tracks-c` | Keep, exactly right | – |
| `evaluateBegun`, `evaluateTaken`, `evaluateRoot`, `behaveCatch`, `cancelled`, `processListen` | `boundaries`, `opened`, `writes`, `occurrence`, `event`, `root` | as on `tracks-c` | Keep: they place no work | – |
| `behaveActivity` | `inputs` | as on `tracks-c` | Keep: data | – |

`instanceCompleted` covers only `.counted`. That is no gap: Step also calls it with `.interrupted` but discards that result's state (`Step.continueAfter`).

A hook that leaves a begin queued in a scope occurrence it removed does not refute its field. For a fabricated occurrence `instanceCompleted` and `handlerCompleted` do that, but `WellFormed` allows queued work whose scope occurrence has gone (`QueueSound`), and the placement lane speaks only of scope occurrences that stand.

### The probes

Each substitutes an argument that the premises allow, on an admitted program at a state the TypeScript kernel reached (`85f9377ef8c036b6856daab73ae6f8bf21754f5a`, 2026-12-26).

| Probe | Field | Program and state | Result |
|---|---|---|---|
| 1 | `behaveSubProcess`, `openBegun` | a parallel loop of the embedded Sub-Process `X` over two items, with the start `XS` and a non-interrupting Signal Event Sub-Process `G` inside; at the body's behaviour the body's own scope occurrence satisfies `ScopeEntered` | `behaveSubProcess` queues the begin of `XS`, and `openBegun` opens `G`'s start, in the body scope |
| 2 | `completeBody` | the same loop while its instances run, the field applied twice | two completions of the one body are queued |
| 3 | `WorkOps.enterCalled` | Call `C1` binds process `A`, Call `C2` binds `B`; `C1` is entered with `B`'s definition | the called root holds the elements of `B`, which `C1` does not bind |
| 4 | `PropagationOps.compensate` | a completed Task `A` with a handler at the root, then a Compensation throw inside the Sub-Process `P`; the scope is substituted in the hook that runs what the field queues | with the root as `scope` the root's handler begins; with the throw's own scope none does |

### The context's own functions

`ctx` carries functions Step chooses, and no premise says which, so a hook law also speaks of contexts Step never builds. The fourth external review (2026-12-22) broke a K5b fact at a reached state twice by substituting one, every premise of the field holding: with `ctx.eventStart` a `compensate` call took a process-level record below a Transaction (visibility, V), and with `ctx.scopeRole` a loop instance's completion left its record in its iteration scope (retention, R).

Decided: a query that is one function of the state or the IL is no context field. Both cases are closed on `tracks-c`: `Kernel.scopeRole` reads the state, and `visibleScopes` reads the program and the state (`6657611ef224574a94e8a45d03a41b420d3399ab`), so nothing can be substituted and no law needs a premise for them. The other readers of `ctx.eventStart` keep the query, since the registry corrects a Compensation start's interrupting flag. Rejected: a coherence premise on the hook laws. Step could supply it (`Laws.Step.inputCtx_queries`), but `Proofs.MultiInstance.Awaited.continues_retained` and three more proof files apply the laws at any context and would owe it too.

### Fields whose caller picks the scope

`openBegun` and `behaveSubProcess` take a scope occurrence that their premises on `tracks-c` let be a loop's body scope. Step supplies the exclusion, since `Step.entryOf` reaches `scopeEntry` only where `bodyLoop?` finds no loop, and the proof line has it. Excluding body scopes everywhere, as an invariant of its own, is stopped as a hub: every feature that places work would owe the premise.

`standBefore` takes any element and any standing scope occurrence, and needs no premise for that: `Feature.Flow.openJob` refuses an element the scope occurrence does not declare (`job-unplaced`), and `Laws.Flow.standBefore_keeps` hands the declaration a successful call shows to `FlowOps.openBefore`. The declaration gives neither the Call a called root is bound to nor the exclusion of body scopes. Its call sites are seven: three in Step, one in Subscriptions for a marked Event Sub-Process, one each in Subscriptions and Propagation for a boundary's job, and `Registry.standCalled` for a called process's start; admission refuses the last three today (`job.asynchronous.boundary`, `job.asynchronous.calledStart`).

### Where a stored compensation record comes from

`CompensationOps.store` and `RunsOps.store` say it with `RecordFrom`, which admits any scope occurrence linked to the one the record was held in. That is wider than retention (R) allows, so R cannot be an invariant of those records as they stand. Decided: no change to them. R is proved over the registered functions by an induction of its own beside `Laws.Compensation.runs_keep` (branch `spike/k5b-retention2`, `spikes/k5b-retention`, 2026-12-22), and only the premises of `Hooks.completed` still speak of placement. Visibility (V) needs the same placement fact, so both are priced once, with the placement row (Q4).

## Feature operation records

| Field | Open on `tracks-c` | Proof line | Verdict and witness | Next step due when |
|---|---|---|---|---|
| `MultiInstanceOps.enter` | an owner in `parent`, of any element | narrowed: `Laws.Flow.EntrySource` (`014c7636dfdc4b6036db0b9b066f0dba3274a460`), the body's own entry since apart in `BodyOps.enterBody` (`a22b84e0b95e9ec544eebcb967fe112607783cfd`) | False for the level lane, by reading only: an entry lies where its owner does | K5b lands (block A; `BodyOps` with the accuracy proofs) |
| `WorkOps.enterCalled` | `definition` | narrowed: `Laws.IL.BindsProcess program call.element definition` (`1e49b8a8f2fc986bd7f6d0985adf6b2b8c8f2da8`) | False for the called root's link to its Call: `recorded_lies` in `spikes/k5b-f2/F2Nested.lean` (`spike/k5b-f2`) needs that link, and probe 3 breaks it | K5b lands (block A) |
| `PropagationOps.raise` | `raised` | narrowed: a Cancel only from an element that throws one (`e9c571f0522a4d084e6bc365ee6378f4484c64c1`) | False for a fact that says where a Cancel came from, by reading: the field admits a Cancel from any begun occurrence. The codes of an Error or Escalation stay open: data | K5b lands (block A) |
| `PropagationOps.compensate` | `scope`, `activity` | partly narrowed: the element throws some Compensation record (`e9c571f0522a4d084e6bc365ee6378f4484c64c1`); `scope` and `activity` open | False for visibility V (probe 4). Exact form: `scope = state.ownScope occurrence.id occurrence.scope`, and `activity` is that record's; Propagation alone supplies both (`throwCompensation`) | the proof of V starts |
| `PropagationOps.failScope`, `rollBack` | the profile option; the element whose boundary catches | narrowed: `errorExitCompensation = .compensatesContained` (`e9c571f0522a4d084e6bc365ee6378f4484c64c1`); `OffersBoundary` (`b609b001c49e62e62b091b4ce41135a38227c285`) | Wider than the caller, not refuted | K5b lands (block A) |
| Arguments named `trigger` | nothing: an equation in `PropagationOps.compensate`, `RollsBack` in `rollBack` | as on `tracks-c` | Keep | – |
| Arguments named `run` | constrained by membership in the held runs | an added scope occurrence is one of the run's active slots (`0abd165ba85908d45c7ef077a71c828c1341266c`) | Keep: not refuted | K5b lands (block A) |
| The four `subscribe*` fields; `bind`, `defer`, `write` and `begin` of Multi-Instance; the split of `FlowOps` | what their producers do | narrowed after block A (`e4bc190b66c97d5d11fbcc56545187341f1de39f`, `fe5bf540e02275e9855c3ad8899b323b067751c7`, `43ed54801ff59563b1eb1a44e758f9e70ced4ba6`, `231164c7ac4aca2cb16aa062dac2ecf26cbbbb2a`, `d1580e19c34a133350cc38a67c73a61d5b3c9321`) | Needed by the accuracy proofs; not judged here | the accuracy proofs land |

The other fields are decided by what their open argument can change. This split is by argument name, not checked field by field.

| Group | Arguments | Decision |
|---|---|---|
| Place work | `element`, `scope`, `leave`, `incoming`, `home`, `target`, `activity`, `parent`, `context`, queued requests | not repaired one by one: `k5b/stage-one` tried that and stopped, since each round found the next. Placement goes through the frame records (`FrameAlongside`, `OccursAlongside`, `Alongside`) and the level lane. A single field is narrowed only where a proof stops at it |
| Features' variable writes | `write` | leave open: every feature that writes would owe the premise, a hub |
| Carry data | `facts`, `locals`, `variables`, `writes`, `rule`, `status`, `le`, priorities and due times | leave open: the placement invariant reads none of them |
| Carry data, with exceptions | `detail` | leave open where it is only data; a job's phase and a timer's recurrence place items (`ItemsSited`), and the fields that write them already say so |

## Records outside the census

Their statements were read on 2026-12-26, not every proof that fills them.

| Records | Verdict | Next step due when |
|---|---|---|
| `BodyPhases` | `begin`, `reserve` and `unqueue` are false for "no work lodges in a held compensation context" (PF26). Keep: the predicate `Housed` carries the fact instead | the fact is needed for the other hooks, whose contracts must then say more |
| `ClosurePhases`, `Phases`, `PipelinePhases`, `StateFacts`, `Operations` | keep, not refuted | – |
| `Laws.Propagation.SearchHooks`, `RaiseFacts`, `QuietSteps` | keep, not refuted | – |
| `Laws.Work.CalledListened`, `CalledStood`, `CalledOpened` | keep, not refuted | – |
| `MultiInstanceKeeps`, `CompensationKeeps` | they repeat hook clauses, so the verdicts of `completeBody`, `instanceCompleted` and `handlerCompleted` hold for them too | with the hook field each repeats |
