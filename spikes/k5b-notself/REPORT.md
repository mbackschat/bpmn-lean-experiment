# K5b `notSelf` calibration: the proposed route fails at a Multi-Instance body

The spike branch `spike/k5b-notself` in `<session scratch>/a2/k5b-checker` starts from `spike/k5b-d2` (`b0db7cf9cbd70512918b6dd02b223834f4941678`). It has one commit, `afd100e0df647280aab5e940a9a5fb07cf7aaecd`, pushed to `../../archive.git`; the archive ref reads the same SHA. The commit adds `spikes/k5b-notself/NotSelf.lean` and three fixtures. It changes no kernel file: no executable, Laws or Proofs edit.

Evidence is in `<session scratch>/a2/review-c/notself/`:

- `notself-5.log`: the final green elaboration, with axioms;
- `neg/`: 7 mutant controls and their logs;
- `probe/`: the TS kernel probes `mib.mjs`/`mib.log` and `mihb-run.mjs`/`mihb-run.log`;
- `census-delta.txt`: the census against the base;
- `census-base-full.txt`: the producers and fan-in tables;
- `fanin-fields.txt`: the fan-in field lists.

## 1. Result: stop trigger 1 fired

**The route D2 proposed does not establish `notSelf`.** Its Step premise is false at a reachable call. Without that premise, `notSelf` for a boundary on a Multi-Instance body needs a fact that other features' producers must supply. That is stop trigger 1 ("a premise needs another feature's producer fact"). I stopped the implementation there, at about 15 min of measured work, and did not restate `LiesIn.self` in the kernel. The supplier census is in section 5.

`notSelf` itself is **true** on the reachable admitted witness and was applied there through the real step (section 4). Trigger 2 did not fire. Trigger 3 (2.5 h) did not fire.

### The mechanism

`Step.bodyEntry` (`Kernel/Step/Begin.lean:268-272`) opens a Multi-Instance body's boundaries with `boundaries := !envelope.boundaries.isEmpty`, not with `opensBoundaries`. So `Hooks.openBegun` runs with `boundaries = true` on a host whose element loops. D2's premise, `boundaries = true → multiInstance = none`, is false at that call, so Step cannot supply it.

The premise can be corrected to `… ∨ host.role = .multiInstanceBody`; Step owns that fact. But then the body branch needs this: a body occurrence never lies in a scope occurrence of its own element. An IL reason cannot give it. A body and its instances have the same element, and the instances legitimately lie in `X`'s scope occurrences through `self`, with the IL reason satisfied. `Nests`, even with a reasoned `self`, permits a body in an `X` scope occurrence (countermodel, section 4). The only thing that excludes it is where body-making begins and tokens are produced.

## 2. Old and new types

No kernel type changed (census: all zeros, section 5). These are the types the route touches:

| Declaration | Today | D2's proposal | Measured |
|---|---|---|---|
| `Laws.State.LiesIn.self` (`Kernel/Laws/State/Nested.lean:81`) | `holder.element = some id → LiesIn program holder id` | gains an IL reason: the element loops, or runs as a compensation handler | the reason holds for the body's element too (`reason_x`), so it cannot separate a body from its instances |
| `Laws.Step.HookContract.openBegun` (`Kernel/Laws/Step/Contract.lean:807-811`) | no placement premise | Step premise `boundaries = true → multiInstance = none` | **false** at the body's entry (`proposed_premise_false`) |

Spike-local definitions in `NotSelf.lean`:

- `selfReasonB program id`: the element's envelope loops, or `AdmissionRegistry.compensationHandler` holds of it. That covers a marked Activity or Scope and a Compensation Event Sub-Process.
- `reasonedB program t`: every occurrence placed in a scope occurrence of its own element has the reason.

**The consumer cost of the reason itself is small.** Kernel `| self` destructurings:

- `Proofs/Concurrency/Removal.lean:140,169,229`;
- `LiesIn.congr` (`Nested.lean:115`).

Constructors: Q4's `MultiInstanceNested.lean:61` and the two checkers, `Q4Pair.lean:795` and `F2Nested.lean:143`. These ports are not measured, but each is one pattern variable.

## 3. The acyclicity fact and its owner

**It exists. Admission owns it, and it is already a proved law.**

- `Admission.Scopes.membership`'s `rooted` (`Kernel/Admission/Scopes.lean:122-152`) refuses a parent chain longer than the element count as `il.reference`.
- `Laws.Admission.Scopes.membership_chainEnds` and `Laws.AdmissionRegistry.chainEnds_of_admit` (`Kernel/Laws/AdmissionRegistry.lean:294`) state `ChainEnds` of every admitted program.

D2 missed this because it searched for "acyclic" by name in the IL modules.

The spike proves the one consequence a strong `notSelf` needs, in about 20 lines with only the standard axioms:

- `chain_no_self`;
- `ilParent_irrefl_of_admit`: `admit p = none → element? id = some el → ilParent p id ≠ some id`.

It is applied at the witness as `ilParent_x`.

**The boundary route does not need acyclicity.** `boundary_lies` uses `notSelf` only to refute the `self` case. Its `inside` and `called` cases go through without it. So the premise can be weakened from `holder.element ≠ some host` to "the host has no self reason". Only the strong form F2 states also needs:

- irreflexivity (the `inside` case), proved here;
- no recursive Call (the `called` case). Admission refuses that as `work.call.cycle` (`Kernel/Admission/Work.lean:412-417`, CIB-LIM-0034), but there is no law for it yet.

## 4. Statements proved and the controls

The file is `spikes/k5b-notself/NotSelf.lean`. It elaborates green in 4–7 s per run and contains no `sorry`.

**The witness `mibw`** is admitted:

- `S → X → E`;
- `X` is a parallel Multi-Instance Receive Task over `items = ["a","b"]`;
- `X` carries an interrupting `PT1S` Timer boundary `XB` that flows to `BE`.

`s := Step.step Registry.hooks p none input` is the registered start step. These hold of it:

| Theorem | Statement | Premises and owner |
|---|---|---|
| `admitted`, `ran` | `admit p = none`; the step commits `s` | evaluation |
| `nests_s`, `formed_s`, `nestedInv_s` | `Nests p s`, `WellFormed p s`, `NestedInv p s` | F2's checker `nests_of`; `registered_startIs` |
| `host_body` | `XB`'s host is `X`'s occurrence with `role = .multiInstanceBody`, begun | evaluation |
| `xb_on_body` | `XB`'s open item has site `.boundary host.id`, which only `openHost`, inside `openBegun`, writes | evaluation; the writer is attributed by reading |
| `body_flag`, `proposed_premise_false` | `!envX.boundaries.isEmpty = true`, `envX.multiInstance.isSome`, `opensBoundaries envX = false`; so `¬ (boundaries → multiInstance = none)` | evaluation |
| `notSelf_s` | no scope occurrence keyed by the host's is one of `X`'s | evaluation; **`notSelf` is true here** |
| `xb_placed` | `PlacedAt p s host.scope xb` | **F2's `boundary_placed` applied** at the real state, from `nests_s`, `notSelf_s`, `one_x` (from evaluation), `xb_bound` (`Laws.IL.boundary?_declared` + `one_x`) |
| `reason_x`, `self_used`, `reasoned_s` | `X` has the IL reason; `X`'s instances lie in `X`'s scope occurrences with the element role; every self placement at `s` is reasoned | evaluation |
| `ilParent_irrefl_of_admit`, `ilParent_x` | section 3 | admission (`chainEnds_of_admit`) |

**The separating countermodel `moved`.** It is `s` with the body moved into one of `X`'s instance scope occurrences, and `XB` withdrawn. It is unreachable by construction.

| Theorem | Statement |
|---|---|
| `nests_moved` | `Nests p moved` |
| `reasoned_moved` | every self placement there has the IL reason |
| `notSelf_fails_moved` | the body lies in a scope occurrence of `X` |
| `xb_unplaced_moved` | no `PlacedIn` places `XB` there, so opening it would break `Nests` |

So `Nests` plus the reasoned `self` does not give `notSelf` for a body.

**Evidence limit:** `WellFormed p moved` was not established. `WellFormed` carries no IL placement, so I do not expect it to exclude this shape, but that is unproved.

**A real run where admission is load-bearing: `mihb`.** It is refused as `compensation.handlerMultiInstance`: a looping handler `H` with a Timer boundary `HB`. `m1` is the start step and `m2` is a `completeUserTask` on `A`, both through `Step.step Registry.hooks`.

| Theorem | Statement |
|---|---|
| `hBody_self` | `H`'s body (`role = .multiInstanceBody`) lies in `H`'s context scope occurrence, and `HB` is reserved on that body: **`notSelf` is false there** |
| `mihb_not_nests` | `¬ Nests mTriple.1 m2` (by `lies_complete`) |

The TS probe agrees (`probe/mihb-run.log`): body `1:H#0@1:H#0/` is in scope `1:H#0/` of element `H`, and `HB`'s site is that body. So, besides `compensation.handlerBoundary`, admission's **`compensation.handlerMultiInstance` is load-bearing for `notSelf`**. It is the only reason a handler's body never hosts boundaries in its own context.

**Controls, in file:**

- `hb_refused`: `admit pHb = some "compensation.handlerBoundary"`;
- `mihb_refused`: `admit pMihb = some "compensation.handlerMultiInstance"`;
- `hb_reason_and_boundary`: in the refused `hb`, `H` has both the reason and a boundary;
- `reason_rejects`: the reason is false for the non-looping, non-handler `A` and for the start `S`.

**Mutant controls** (`neg/*.lean`: the spike file plus one mutant, each elaborating with exactly one error, at the mutant, `native_decide` false):

| Mutant | Claim |
|---|---|
| n1 | `notSelf` at `moved` |
| n2 | the body's element does not loop |
| n3 | `X` lacks the reason |
| n4 | a handler-only reason keeps `moved` reasoned: false, so the MI disjunct is what admits the self placements |
| n5 | the checker accepts `Nests` at the refused run |
| n6 | admission admits `mihb` |
| n7 | `notSelf` at the handler's body |

## 5. Census and manual supply check

**Census delta** against `b0db7cf9c…` (`census-delta.txt`): 0 everywhere, because no kernel type changed. The route was stopped before its retype, so this census measures no design. A rerun is owed for whichever route is adopted.

**Manual supply check of D2's route:**

| Premise | Supplier | Verdict |
|---|---|---|
| `self` reason (loops, or handler) | Multi-Instance's instance begin; Compensation's handler begin (each its own applier) | own facts; not form 4 |
| `boundaries → multiInstance = none` on `openBegun` | Step | **false at `bodyEntry`**; cannot be supplied |
| corrected `… ∨ host.role = .multiInstanceBody` | Step (`bodyLoop?`, `roleOf`) | Step's own; but it leaves the body branch open |
| host is no handler | admission, `compensation.handlerBoundary` (and `handlerMultiInstance` for a handler's body) | admission; the generic lemma is not proved (D2's `startsSingle_of_admit` pattern, about 15 min there) |
| **body never self-placed** | **none of Step, Subscriptions or admission alone** | **trigger 1** |

**Supplier census for the missing fact.** A body occurrence is made by `Step.begin` → `beginOccurrence` with `roleOf = .multiInstanceBody`: a begin of a looping element whose continuation is not `.multiInstance`. Its origin (`BeginOrigin`) is a popped flow token or a queued `Signal.begin`. Each must be shown not to lie in a scope occurrence of its own element.

- **Tokens.** One executable emitter, `Feature.Flow.leaveBy` → `State.emit` (`Kernel/Feature/Flow.lean:300`), reached through `HookContract.leave` (`Laws/Step/Contract.lean:917`). Its supply follows from three facts:
  - the leaving occurrence's own placement (a body: inductive; a non-looping non-handler element: the IL reason);
  - the flow's target sharing the source's parent (admission, `flowReference`, no law located);
  - "a Multi-Instance instance never leaves by flows" (continuation `.multiInstance`, routed by Step's completion; Step or Multi-Instance), plus "a handler has no outgoing flow" (admission, `compensation.handlerFlow`).

  Owners: **Flow**, Step or Multi-Instance, admission.
- **Queued begins.** `Signal.begin` has fan-in 32 fields in 15 records (`fanin-fields.txt`). Those that can begin a looping element with a `.flow` continuation:
  - `SubscriptionsOps.jobBegin`/`jobRelease`/`insideStand`, through an `asyncBefore` body job (`Element.bodyStanding`, `Kernel/IL/Types.lean:789`), whose reservation `FlowOps.openBefore` opens (`openSubscription` fan-in 16). These copy their placement from a reservation, so the reservation clause must carry strictness. Owner: **Subscriptions, Flow**.
  - All the others discharge by admission or by their own continuation, by reading:
    - `CompensationOps`/`RunsOps.begin`: a handler, not looping (`handlerMultiInstance`);
    - `PropagationOps.begin`, `QuietSteps.begin` and the Event Sub-Process begins of Subscriptions: an Event Sub-Process, not looping (`scope.multiInstance`);
    - `ScopesOps.begin` and `WorkOps.begin`: start Events;
    - `MultiInstanceOps.begin`: continuation `.multiInstance`;
    - `BodyPhases.admittedSignal`/`admittedToken`: Step's own.

**Hub judgment for the missing fact.** The fact is keyed on the producers' arguments (element loops, continuation `.flow`). It needs a premise on producing fields of Flow (`leave`, `openBefore`) and Subscriptions (job fields). By the census rule that is a **form 4 finding**. The design stops, unless that supply rides on Q4's planned per-field placement premise (K5B-Q4 recommendation: an IL-level `PlacedAt`/`BeginPlaced` premise on about 8 census fields, each supplied by its own callers). In that case it is a retype of a premise not yet built, not a new kind.

**Candidate route, unmeasured.** Make `self` admissible only for work whose continuation is not `.flow`. Instances (`.multiInstance`) and handlers (`.compensation`) set that continuation themselves (`Kernel/State/Occurrence.lean:18-25`). Then:

- `PlacedAt`/`BeginPlaced` gain the work's continuation;
- the `flows` clause becomes strict, since every token is `.flow`;
- strict placement for `.flow` work is what Q4's placement premises supply. Each supplier places by `root`/`top`/`inside`/`called`/`below`, except the copy sites: Step's pop, Subscriptions' job begins, and Flow's leave from a strict source.

`notSelf` for every host then follows: a body host is `.flow`, hence strict; an Activity or Scope host is non-looping; admission rules out a handler host. This should be calibrated together with Q4's placement premise, not after it, because both retype the same fields.

## 6. Axioms

From `notself-5.log`:

- `boundary_placed` and `ilParent_irrefl_of_admit` carry `[propext, Classical.choice, Quot.sound]` only;
- the witness, countermodel and control theorems add per-use `native_decide` axioms: `pair`, `s`, `host`, `hostEl`, `envX`, `instanceScope`, `mTriple`, `m1`, `m2` and each evaluated check;
- no `sorryAx` appears;
- the kernel is untouched.

## 7. Times

All times are wall-clock.

| Phase | Time |
|---|---|
| Reading (CLAUDE.md, D2, F2, `Nested.lean`, `openBegun`, `Begin.lean`, admission) | 05:04–05:07 |
| TS probes (witness, controls, refused handler run) | 05:07–05:15 |
| Lean spike (witness, countermodel, refused run, acyclicity) | 05:11–05:18 |
| Builds | 5 green-or-failing elaborations of 4–7 s each; 7 mutants of about 5 s each |
| Census, fan-in, commit and push | 05:16–05:19 |
| Report | 05:19–05:28 |
| **Total** | **about 25 min** |

## 8. Re-estimate

| Item | D2 (h) | Now (h) | Basis |
|---|---:|---:|---|
| `notSelf`, non-looping hosts (reason on `self`, Step premise for Activity and Scope entry, admission `handlerBoundary` lemma, 3 constructor ports, 2 checkers, weakened `boundary_lies`) | in 2–7 | 1–2 | acyclicity measured as unneeded; reason consumers counted (4 kernel and 3 spike sites); the admission lemma follows D2's measured pattern; unmeasured |
| `notSelf`, Multi-Instance body host (strict placement for `.flow` work: Flow `leave`, `openBefore`; Subscriptions job fields; Step pop; "instances never leave by flows"; `handlerMultiInstance`, `handlerFlow`, `scope.multiInstance` and flow-sibling admission lemmas; writer lemmas in `Nested.lean`) | – | 4–10 | **unmeasured**; the scope comes from the supplier census; shared with Q4's placement-premise rows, whose share this may partly be |
| **boundary placement including `notSelf`** | **2–7** | **5–12** | the sum, unmeasured |
| **Q4 total** | **≈24–71 (center ≈43)** | **≈27–76 (center ≈46)** | this row's delta only; the overlap with Q4's placement-premise rows could lower it |

The costliest unmeasured items:

1. the ghost `Steps` family (8–17.5 h);
2. C1 (4–10 h);
3. now the strict-placement route for Multi-Instance bodies (4–10 h). It crosses Flow, Subscriptions, Multi-Instance, Step and admission, so it falls under owner disclosure (a proof that crosses features).

## 9. Hub judgment

- **D2's route as proposed: not adoptable.** Its Step premise is false at a reachable call. It is not a hub, it is unsound.
- **The IL-reason route for non-looping hosts: no hub.** Each premise has its own supplier (Step, admission, the own appliers).
- **`notSelf` for a Multi-Instance body host: open hub risk (form 4).** It needs strict placement supplied by Flow's and Subscriptions' producing fields. That becomes a priced retype instead of a hub only if it is designed into Q4's not-yet-built per-field placement premise.
- **Recommendation:** run one calibration spike for the continuation-reasoned `self` (section 5) jointly with Q4's placement premise, on the Flow `leave` and Subscriptions `jobBegin` fields first. Those are the copy sites, and the costliest part.

## 10. Unverified

- `WellFormed` at the countermodel `moved`.
- The supplier classification of the 32 `begin` fields is by reading (section 5); the census lists the fields, not which can begin a looping element.
- "A Multi-Instance instance never leaves by flows" and "an `asyncBefore` body job begins the body through `jobBegin`" are by reading of `Continuation` and `bodyStanding`.
- No law states the flow-sibling fact (`flowReference`) or `work.call.cycle`.
- Whether a Compensation Event Sub-Process can carry boundaries (it would be a handler host with the reason) was not checked.
