# K5b leaves calibration: stopped on a reachable counterexample (2026-12-22)

Clone `scratchpad/a2/k5b-checker`, branch `spike/k5b-leaves` from `spike/k5b-cfills` (`fa6f10c188df293f306df1e907adcffaf7023f04`). Logs, probe and fixtures are under `review-c/leaves/`. Times are wall clock CET. Work started 08:16:04; the stop trigger fired at 08:28:19 (Task 2 item 5); the report was written by 08:31. No kernel module was edited; one spike file was added.

## Stop

Task 2 item 5 (the C5 concern) found a counterexample on a reachable admitted state: reason C's `NestedKey` (`Kernel/Laws/State/Nested.lean` on this branch) is false at a committed state of an admitted schedule, and the state before it nests, so `Step.step` does not keep reason C's `Nests`. Per the brief's stop trigger I stopped all further work after making the counterexample exact in Lean. Everything below the counterexample section is what had been measured by then; nothing after 08:28:19 was started.

This is very likely not a kernel defect. The checkpoint README at `1f57afec9`, item 7, records the same shape under the earlier `NestedKey` (2026-12-20). The external interpretation review approved the kernel's placement as BPMN-consistent and CIB-compatible, and named the cure: a narrow compensation-context case of `EnteredUnder`. Reason C on this branch has no such case, so the finding carries over to reason C unchanged. The decision whether to resume is the root's.

## The counterexample (Task 2 item 5, verdict: false)

### Program, stimuli and state

- Model: `scenarios/open-rows/compensation-event-subprocess-throws/throw-parent-activity.bpmn`, profile `bpmn-2.0.2`, compiled by the TypeScript reader (`review-c/leaves/dump.ts`).
- Fixture: `spikes/k5b-leaves/fixtures/throws-parent-activity-standards.program.json`. Admitted: `AdmissionRegistry.admit p = none`, theorem `admitted`.
- Stimuli (`throws-parent-activity-standards.scenario.json`), the first four inputs:
  1. start
  2. complete `UserTask_Task`
  3. complete `UserTask_Pause`
  4. complete `UserTask_UndoGroup`
- States `s1`–`s4` are the committed results of `Step.step Registry.hooks p` chained over those inputs (`ran1`–`ran4`).
- At `s4`, the handler context of `UserTask_UndoTask` stands with its parent the scope occurrence of the Compensation Event Sub-Process `EventSubProcess_Group`. That context is a scope occurrence whose element is `UserTask_UndoTask`, with no owner occurrence and no called instance.
- The IL parent of both `UserTask_UndoTask` and `EventSubProcess_Group` is `SubProcess_Group`, and both are compensation handlers (`handles = true`).
- No `PlacedIn` case places `UserTask_UndoTask` in a holder whose element is `EventSubProcess_Group`:
  - `inside` needs the IL parent to be `EventSubProcess_Group`.
  - `self` needs the holder's element to be `UserTask_UndoTask`.
  - `below` needs `SubProcess_Group` to lie in the holder.
  - `root`, `top` and `called` do not apply.

### What `RunsOps.enter` admits there

At `s4`, the compensation run whose scope is that holder has the record (subject `UserTask_Task`, handler `UserTask_UndoTask`) in `running`. The record was pending when the context was entered.

`RunsOps.enter` (`Kernel/Laws/Compensation/Runs.lean:91-95`) takes `Laws.Flow.RecordAnchor state element parent` as its only placement premise. That premise holds for `UserTask_UndoTask` at the holder, so the field asks `NestedInv` to survive an entry that `NestedKey` rejects. The two disagree on a reachable state.

I did not decide the field at the exact pre-entry intermediate state. The committed pair `Nests p s3`, `ran4`, `¬ Nests p s4` is what is proved.

### Lean

File `spikes/k5b-leaves/C5.lean`, namespace `K5bLeaves.C5`. The checker is reason C's, copied from `spikes/k5b-cfills/OpenBegun.lean`.

- `admitted : AdmissionRegistry.admit p = none`
- `before_nests : Nests p s1 ∧ Nests p s2 ∧ Nests p s3` (control: the failure is the fourth input's).
- `shape`: the child's element is `UserTask_UndoTask`, the holder's is `EventSubProcess_Group`, both IL parents are `SubProcess_Group`, and both `handles`.
- `not_nested : ¬ NestedKey p s4`. It is proved for every continuation by `PlacedIn.rework` onto `.flow` or `.multiInstance default` (whichever the work's `body?` gives) and `Check.placed_complete`, with `placedB … = false` decided.
- `not_nests : ¬ Nests p s4`

Axioms (`c5-4.log`): `not_nests`, `admitted` and `before_nests` depend on `propext`, `Classical.choice`, `Quot.sound` and `native_decide` axioms only. No `sorryAx`.

Command:

```
nice -n 10 timeout 1800 ./scripts/lake.sh env lean spikes/k5b-leaves/C5.lean
```

The final elaboration ran 08:28:16–08:28:19 (3 s), rc 0.

The sibling schedule `throws-nested-activity-standards` fails the same way at its fourth state (`UserTask_UndoDeep` under `EventSubProcess_Group`). That program is refused (`throw.compensation.activityLevel`), so it is not an admitted witness.

### Negative control and positive control

- **Positive:** the same checker accepts `s1`, `s2` and `s3` (`before_nests`) and the fifth and sixth committed states (`#eval` in `c5-1.log`).
- **Negative:** `not_nested` must fail if the holder were `SubProcess_Group`'s. Not run; I stopped.

## Task 1: `LeavesFrom`'s named-complete branch (verdict: stopped; route L as typed is false at a reachable admitted producer, TypeScript evidence only)

### Producers of a named `complete` (C11, by write sites)

The sites come from `grep` of `.complete` over `Kernel` outside `Laws` and `Proofs`, then the `Leave` each site can carry. The TypeScript pair has the same 31 `completeSignal` sites plus `hooks.js:871`; all go through `state.js` `signal`.

| Site | Leave | Named flows | Lists from own facts? (read, not proved) |
| --- | --- | --- | --- |
| `Feature/Flow.lean:100` `exclusive` | `.flows [flow]` | a candidate or the default of the gateway the hook runs | yes, given `GatewayOf`'s element is the occurrence's; `arriveGateway_exclusive` (`Laws/Flow.lean:120`) already gives the taken flow |
| `Feature/Flow.lean:166` `join`, one incoming | `.flows (← flows state)` | the gateway's `outgoing` or `inclusiveFlows` | yes, same premise |
| `Feature/Flow.lean:182` `join` firing | `.flows selected` for `firing` | as above, for the consumed occurrence `firing`, possibly another parked one | needs `firing`'s element to be the gateway (`ParkedTargets`, `target? flow = occurrence.id.element` check at `:170`, `occurrenceElements`) |
| `Feature/Flow.lean:340` `arriveLink` | `.flows target.outgoing` | the catching Link's outgoing flows | **no:** the throw's element does not list them (below) |
| `Hooks.lean:651` `Boundary.fire`, reserved (from `Subscriptions.lean:382,386` `fireBoundary`) | `.flows boundary.outgoing` | the boundary's flows | yes, given the reservation's element is `boundary.id` (Lists' boundary disjunct). **Missed** by the previous report's family list. |
| `Feature/Subscriptions.lean:486` `fireJob` `.after` | `.flows [flow]` | checked against `outgoing? item.element` | yes, given `item.element = item.id.occurrence.element` (not checked which `WellFormed` clause gives it) |
| `Feature/Compensation.lean:307` resume | the stored `Resume.complete` leave | whatever the run stored | only producer of `Resume.complete` is `Propagation/Throws.lean:49` with `throwLeave` (`.flows []` or `.outgoing`), so never named. Compensation owns no fact saying so: the leave enters by Propagation's `Signal.compensate`. **Potential form 4.** The existing `PlacedLane` carries exactly this as `compensates`/`resumes : … → Unnamed leave` (`Proofs/Former/PlacedLane.lean:260,287`). |
| `Scopes.lean:116` `leaveOf` | `.outgoing` or `.raised` | never named | the previous report's family list was wrong here |
| `Subscriptions.lean:398,490,499,502,516,601`, `Work.lean:185`, `Throws.lean:165`, `throwLeave` `.finish`, join's others | `.flows []` | none | vacuous |

### Search (TypeScript probe, verdict for route L: false)

`review-c/leaves/probe.ts` runs every admitted corpus run on a copy of the built kernel (`review-c/leaves/kdist`) whose `signal` is instrumented:

- **Corpus:** `discoverScenarios`. That gave 1,955 admitted runs. Skipped: 362 runs the kernel's `admit` refuses and 9 the reader refuses. No thrown runs.
- **Attribution:** each producer is attributed by its stack frame.
- **Lists:** approximated in TypeScript by a key scan of the element's JSON (`outgoing`, `defaultFlow`, `candidates`, `default`, excluding `boundaries` and `incoming`), and for a boundary its own `outgoing`.

Command:

```
nice -n 10 timeout 900 node --max-old-space-size=1024 review-c/leaves/probe.ts review-c/leaves/kdist
```

It ran 08:25:04–08:25:37. Output: `review-c/leaves/probe-2.out`. `probe-1.out` is a superseded run with an id-parsing bug and no admission filter.

| Producer (TS frame) | Hits | Unlisted |
| --- | --- | --- |
| `exclusive` (`flow.js:300`) | 144,977 | 0 |
| `join` single (`flow.js:411`), two callers | 3,964 + 43 | 0 |
| `join` firing (`flow.js:430`), two callers | 115 + 423 | 0 |
| `arriveLink` (`flow.js:481`) | 23 | **23** |
| `boundaryFire` interrupting (`subscriptions.js:580`) | 132 | 0 |
| `boundaryFire` non-interrupting (`subscriptions.js:583`) | 62 | 0 |
| `fireJob` `.after` (`subscriptions.js:715`) | 68 | 0 |
| Compensation resume (`compensation.js:332`) | 0 named | untested (zero hits) |

Example: `scenarios/link-events/onboarding-account-first.scenario.json`. The occurrence of `ThrowWelcomeTrack` completes naming `Flow_WelcomeTrackCaught`, which only the catching Link lists.

So the brief's route L (the named branch carries `Lists program occurrence.element flow`) is false at a reachable admitted producer. That is the intended BPMN §10.5.6 behavior, and Flow's own law already reads it as the sibling-Link disjunct of `Offered` (`arriveLink_keeps`, `Laws/Flow.lean:558`), not as a defect.

A Flow-owned variant L′ would carry "`Lists` of the occurrence's element, or of a catching Link among its siblings". It keeps the IL level fill (a) needs, but it was **not measured**: no Lean proof and no census.

### Further observations, not measured

- `LeavesFrom`'s `occur` branch (`Sources.lean:81-83`) has the same gap: named flows without `Lists`.
  - The named `occur` producers are `Hooks.lean:651` (fresh boundary), `Subscriptions.lean:494`, and `Propagation.lean:302` via `Resume.occur`, plus `Compensation.lean:308`.
  - All name `boundary.outgoing` for `element = boundary.id`.
  - Reason C's `ScopePlaced.occurs` places only the element. `PlacedLane.occurs` also carries `Lists`.
- `Laws.Flow.LeaveOffered`/`Offered`, which every `complete` producer already supplies through `FrameAlongside.complete` and `FlowOps.complete`, is too weak for `Nests`.
  - An occurrence of a looping `X` or of a handler lies in its own scope occurrence by `self`.
  - It lists `X`'s outgoing flows, so those flows count as "offered" in a scope occurrence where their targets do not lie.
  - Reading by code; no witness was built.
- No route-L Lean proof, no time measurement, no `C9` application, no injected negative control and no hub census were done for Task 1. All were stopped.

## Task 2: other premises

| Item | Verdict | Evidence |
| --- | --- | --- |
| 1. A body occurrence's continuation has no `body?` | searched, no counterexample | 11,358 instance continuations checked at every state a signal was queued in (1,955 admitted runs); no body occurrence continues into a body. Only states at `signal` calls were examined. Not proved in Lean. |
| 2. R2 behavior neutrality | not run (stopped) | — |
| 3. A flow's target shares its source's `ilParent` on admitted programs | searched, no counterexample | Static: 7,384 flows over 940 distinct admitted programs, 0 with differing IL parents (a boundary read as its host's parent). Admission citation (`ReferencesPlaced` or other) not looked up. |
| 4. A `.flow` compensation handler lists no outgoing flow | searched, no counterexample on admitted programs | Static: 160 handlers on admitted programs, 0 listing an outgoing flow. The one hit before the admission filter (`compensation-handler-form-refusals/handler-with-sequence-flow`) is refused as `compensation.handlerFlow`. Dynamic: 14 `.flow` handler occurrences at signal-time states, 0 hits. Citation not looked up. |
| 5. C5 | **false** | Above. |

## Hub census

Not run; the stop came first. The only committed delta is a spike file that nothing imports.

## Premises assumed, not verified

1. That the C5 kernel behavior is the one the 2026-12-20 interpretation review approved. I matched it by the README's description of the shape and scenario name, not by re-reading the review.
2. The TypeScript `Lists` approximation, and that the TypeScript kernel pairs the Lean producers one to one. Task 1's counts rest on both.
3. `item.element = item.id.occurrence.element` (for `fireJob`) and that a boundary reservation's element is the boundary (for `fireBoundary`).
4. That `Resume.complete` has no producer besides `Throws.lean:49` and the renaming at `State/Rename.lean:64`. Found by grep of `.complete` and `.resume` construction forms only.
5. That checking only the states at `signal` calls samples items 1 and 4 adequately. It is a sample of intermediate states, not every reachable state.

## Remaining (all unmeasured)

- **C5 cure:** reason C plus a compensation-context case of `EnteredUnder`, and its supply in `RunsOps.enter` from `RecordAnchor`. The README prices the recovery of the throw and handler from the run record as costly and unmeasured (#422). I add no measurement.
- **Task 1:** route L′ (Flow-owned `Lists ∨ sibling Link`) on two producers, the census, and the `C9` application: about 1.5–3 h if L′ holds.
- **Compensation resume producer:** needs `Unnamed` from Propagation's `Signal.compensate`, which looks like form 4 unless reused from an existing clause such as `PlacedLane.compensates`. That is to be classified before L′ is priced.
- **Task 2:** item 2 (R2 behavior neutrality, a JS patch of `openHost` and a whole-result diff, about 15 min), and the citations for items 3 and 4 (about 10 min).

## Final state

Branch `spike/k5b-leaves` on the archive at `78a0472ecb2df5c9fb8356fca1ba030318416edc` (verified by `git -C ../../archive.git rev-parse refs/heads/spike/k5b-leaves`). One commit: `spikes/k5b-leaves/C5.lean` plus four fixtures.

## Resume

The coordinator ruled the C5 counterexample the known #422 shape and not a stop. `spikes/k5b-leaves/C5.lean` stays as the reason C regression witness. Work resumed at 08:31:49 and the last run ended at 08:45:55, about 14 min of the 2 h line. No kernel module was edited. Four spike commits were made, none of them imported by anything. Logs are under `review-c/leaves/` (`l-*.log`, `c5-*.log`, `census-*.log`, `r2-*.out`), and scratch scripts under `review-c/leaves/scripts/`.

### R1. Route L′ (verdict: proved at three producers of two features; applied on a reached admitted state; negative control fails as required)

L′ is defined in `spikes/k5b-leaves/Leaves.lean`, namespace `K5bLeaves.L`. The named flows of a completion of `id` are each `LinkedOut program id.element flow`:

- `Laws.Flow.Lists` of the occurrence's element, or
- the outgoing flows of a catching Link among its siblings.

The second disjunct is the one `Laws.Flow.Offered` already reads (`Kernel/Laws/Flow/Sources.lean:42-43`, `∃ link ∈ program.siblings element.header, … flow ∈ payload.outgoing`). It is the same one that `Laws.Flow.arriveLink_keeps` (`Kernel/Laws/Flow.lean:558`) discharges through `linkCatches_siblings` (`Kernel/Laws/Flow/Reach.lean:29`).

`Named program id leave` is the leave-level form. It is stated over the signal's own arguments and the program only, keyed by `id.element`, which `WellFormed.owned.occurrenceElements` (`Invariant.lean:105`) makes the occurrence's element.

| Theorem | Producer | Premises and their suppliers | Time | Axioms |
| --- | --- | --- | --- | --- |
| `arriveLink_named` | Flow, `Feature/Flow.lean:340` | `named`, the element whose header the hook runs: what Step's begin dispatch already passes (`arriveLink_keeps`'s premise). `keyed`: `WellFormed` (State). | 08:31:49–08:34:25 together with `fireJob_named` (two runs, one fix), elaboration about 1 s | `propext`, `Classical.choice`, `Quot.sound` |
| `fireJob_named` | Subscriptions, `Feature/Subscriptions.lean:486` | `WellFormed` and the item's membership in the state's open items (State, via `item_keyed`); the hook's own `outgoing?` check, through `outgoing_lists` (IL, `Laws.IL.boundary?_declared`). The other phases complete by `.flows []`. | as above | the standard three |
| `boundary_named` | Subscriptions, `Hooks.lean:651` via `fireBoundary` (`Subscriptions.lean:382,386`) | `WellFormed`, item membership, and `program.boundary? item.element = some (host, boundary)`, which is `trigger`'s own match at `:625`. Both reservations `fireBoundary` passes are `item.id.occurrence`. | about 1 min (08:37:51–08:37:57 run) | the standard three |

Caveat on `boundary_named`: it proves the fact of the signal's arguments. It does not unfold `fireBoundary` to show that this is the signal queued. `arriveLink_named` and `fireJob_named` do unfold their hooks.

#### Compensation resume producer (`Compensation.lean:307`, inside the fuel recursion `advance`)

Verdict: the flowlessness follows from premises that already exist. It is not a new form-4 premise, but it is not provable from what Compensation owns alone.

- The stored leave enters only through `Signal.compensate` with `Resume.complete`, built only at `Propagation/Throws.lean:49` with `throwLeave`.
- `Laws.Propagation.throwLeave_unnamed` (`Kernel/Laws/Propagation.lean:64`; my duplicate `K5bLeaves.L.throwLeave_unnamed` uses no axioms) is Propagation's own law. It already feeds two existing premises:
  - the `unnamed` premise of `PropagationOps.compensate` (`Laws/Propagation.lean:125`);
  - `OccursAlongside.throwCompensate`'s `(∀ selected, leave = .flows selected → selected = [])` (`Kernel/Proofs/Frame/Alongside.lean:81-85`, used at `Proofs/Cancellation/Registered.lean:392`).
- The existing `PlacedLane` keeps that fact as two clauses: `compensates` (queued compensations) and `resumes` (runs) (`Proofs/Former/PlacedLane.lean:260,287`). Reason C's `Nests` has neither.

What is missing, exactly: the run-level clause `∀ run ∈ s.slots.compensation.runs, ∀ id leave, run.resume = some (.complete id leave) → Unnamed leave`, plus its queued-signal twin, in the invariant `Nests` is carried with.

- Supplier at the signal: the existing `throwCompensate` premise (Propagation's own law, already paid).
- Supplier at the run store: Compensation's run writers, as `PlacedLane` does.

I did not prove the `advance` side (a fuel induction like `runs_listed`). Unmeasured; about 0.5–1 h by the `runs_listed` rate (C-fills Step 2).

#### Producers not proved (read only)

- Flow's `exclusive` (`Flow.lean:100`) and `join` (`:166`, `:182`): the gateway's lists. The firing occurrence of a join needs its element to be the gateway's: `join-arrival-off-target` at `:170`, `occurrenceElements`, and `ParkedTargets`.
- Unmeasured; about 0.5 h. The premises are Flow's, State's and Step's dispatch premise (`GatewayOf`). None is another feature's.

#### C9 application (`K5bLeaves.C9`)

Witness:

- `fixtures/link-direct.program.json`: `fan-in-links.bpmn` compiled, with the split, both preparations and `BToJoin` cut out.
- Admitted: `admitted`, decided.
- Start stimulus only. `step_commits` shows the whole input commits.

The opening is replayed as `Step.step` runs it:

1. `admittedStartsFired >>= chooseStart`
2. `advanceClock`
3. `admitHead_ok`
4. the first `microStep` with `beginRoot`

The closure's first unit is then picked as `settleIndexed` picks it:

- `no_signal`: no queued signal.
- `nextIndexed` over `TokenQueue.ofQueued`.
- Its body is run under `unitCtx`: `Step.arrive` to `mid`.
- Inside it, `takeFlow`, `beginOccurrence` with `roleOf`, and the start listeners give `heard`, the state `afterEntry` hands the behaviour to.

Theorems:

- `same_queue`: the hook's result queues the same named completion as Step's own micro-step body, `[(AToJoin's id, [Flow_Continue])]`.
- `applied`: `arriveLink_named`'s premises are discharged there, and its conclusion is read at the reached state as `Named p id (.flows [Flow_Continue])`.
- `routeL_false : ¬ Laws.Flow.Lists p AToJoin Flow_Continue`, in Lean: route L as first typed is false here.
- Injected negative control `injected_unlisted : ¬ Named p id (.flows [Flow_Opened])`. The completion is injected with the flow that ends at the thrower, which neither `AToJoin` nor a sibling Link lists, so the check fails as required.
- All are decided by `native_decide` over the reached values.
- Axioms are the standard three plus `native_decide` axioms; no `sorryAx` (`l-5.log`).

Command:

```
nice -n 10 timeout 1800 ./scripts/lake.sh env lean spikes/k5b-leaves/Leaves.lean
```

The last run (08:45:43–08:45:47, `l-6.log`) took 4 s, rc 0.

### R2. The `occur` branch and `LeaveOffered` under `self`

**`LeaveOffered` under `self`: confirmed by a counterexample** (`K5bLeaves.Self` in `C5.lean`).

- Witness: the admitted `mibw` at its committed start state, with `NestedInv` from `registered_startIs` and the checker.
- An instance of the looping `X` lies in its own scope occurrence. `offered` proves that a completion of it by `X`'s outgoing flow `xe` is `LeaveOffered (NestedInv p)`, which is the premise every `complete` producer already supplies through `FrameAlongside.complete` and `FlowOps.complete`.
- `unplaced` proves `¬ PlacedAt p s .flow inst.scope E` for `xe`'s target `E`.
- So a `Nests` clause on queued completions cannot be filled from `LeaveOffered`; it needs L′ (`Named`) at the producer.
- Time: 08:39:29–08:39:35, 6 s, first attempt. Axioms: the standard three plus `native_decide` axioms.

**`occur` branch: not counterexampled (unmeasured), and closable by an existing premise.**

- As typed, reason C's `ScopePlaced.occurs` places only the element, so `LeavesFrom`'s `occur` branch gives flows without `Lists` under `NestedInv`.
- A counterexample to `FlowOps.emit` for `NestedInv` would need a `WellFormed` state with a queued `Signal.occur` naming an unlisted flow. No producer makes one: all name `boundary.outgoing` for `element = boundary.id`. Building that state through `signal_wellFormed` (`Kernel/Laws/State/Keeps.lean:491`) was too costly to attempt.
- The existing `FrameAlongside.occur` and `compensate` fields already take `Laws.Flow.OccurAnchored` (`Sources.lean:199-203`), which carries `Lists` for every named flow or a resume (`ResumedBy`). `PlacedLane.occurs` keeps exactly that conjunct.
- So adding `Lists` to `ScopePlaced.occurs` would be supplied by an existing premise. This is reasoning, not proved.

### R3. Hub census

The spike delta, `node scripts/hub-census.ts --base fa6f10c188df293f306df1e907adcffaf7023f04` (`census-spike.log`), ran 08:39:45–08:40:16 (31 s). Verbatim:

> hub-census: 0 types with new strict (i) consumers outside their owner family, 0 new obligation fields, 0 vacuity facts changed, 0 producers with changed fan-in, 0 State producers added, removed or reclassified, 0 types with a changed shape, 0 retyped record fields, 0 law theorems with changed premises

#### Integration design, variant b (adopted reading)

`LeavesFrom` is unchanged. Instead `ScopePlaced` gains `completes`, which states `LinkedOut` of every queued named completion. Fill (a) reads it off the held state, as `Proofs.Former.leavesFrom_placed` reads `PlacedLane.completes`. `FlowOps.complete` and `FrameAlongside.complete` gain the `Named` premise.

- It was applied as a text-only scratch edit by `review-c/leaves/scripts/design-lb.py`.
- The script's declared scope is four files: `Kernel/Laws/Flow/Sources.lean`, `Kernel/Laws/State/Nested.lean`, `Kernel/Laws/Flow.lean` and `Kernel/Proofs/Frame/Alongside.lean`. The limit was +20 net lines; the result was +10/−1, net 9.
- The patch is saved as `review-c/leaves/design-lb.patch`. The edit was reverted with `git checkout --` of the four files; `git status` was then clean.

`census-design-lb.log`, verbatim:

```
# types delta
type	strict_i_sites	strict_i_files	groups	new_files	gone_files	shape
Kernel.Laws.Flow.FlowOps	2->2 (+0)	1->1 (+0)				~field complete
Kernel.Laws.State.ScopePlaced	-	-				+field completes
Kernel.Proofs.Frame.FrameAlongside	15->15 (+0)	8->8 (+0)				~field complete

# obligations delta
record	change	new_fields	gone_fields	retyped_fields	enumerating_decls	new_enumerating	gone_enumerating
Laws.Flow.FlowOps	changed			complete	2->2 (+0)		
Laws.State.ScopePlaced	changed	completes			1->1 (+0)		
Proofs.Frame.FrameAlongside	changed			complete	8->8 (+0)		

# fan-in delta
producer	fields	records	files	new_fields	gone_fields
complete	30->31 (+1)	17->18 (+1)	14->15 (+1)	Laws.State.ScopePlaced.completes	

hub-census: 0 types with new strict (i) consumers outside their owner family, 1 new obligation fields, 0 vacuity facts changed, 1 producers with changed fan-in, 0 State producers added, removed or reclassified, 3 types with a changed shape, 2 retyped record fields, 0 law theorems with changed premises
```

#### Variant a (rejected)

Variant a changes `LeavesFrom`'s named branch to carry `LinkedOut` (`design-l.py`, `census-design-l.log`, same scope and net +8, reverted). It additionally shows `Kernel.Laws.Flow.LeavesFrom … body` and `Kernel.Signal 99->98`. I rejected it because `Step` builds `LeavesFrom` for a generic source invariant at five sites (`Laws/Step/Contract.lean:943,1226`, `Ends.lean:341`, `Keeps.lean:136`, `Parked.lean:517`). The clause would then have to live in `WellFormed`, taking a new premise into `signal_wellFormed` and every caller of it. The census does not see that, because the edit did not reach it.

#### Every new premise and its supplier

| New premise or field | Supplier | Class |
| --- | --- | --- |
| `ScopePlaced.completes` (new field) | the `Nests` frame lemmas (`signal_nests`, `Nests.queue`), from `Named` at the signal | State or owner; a premise on reason C's own frame lemmas, which this census undercounts ("0 law theorems with changed premises" because the edit did not touch `signal_nests`) |
| `FrameAlongside.complete` and `FlowOps.complete` gain `Named` (2 retyped fields; 8 + 2 enumerating fills) | each producer from its own facts (see below) | priced: a field the records already carry per producer |
| Flow producers (`arriveLink` proved; `exclusive` and `join` read) | Flow, `WellFormed`, Step's existing dispatch premise | owner |
| Subscriptions producers (`fireJob`, `Boundary.fire` proved) | Subscriptions' own check and `trigger`'s match, `WellFormed`, IL | owner |
| Compensation resume | the run-level and queued `Unnamed` clauses, supplied by the existing `throwCompensate`/`PropagationOps.compensate` premise from Propagation's own `throwLeave_unnamed` | existing premise, not new; Compensation keeps the run clause (owner) |
| Other `complete` producers (Work, Multi-Instance, Scopes, Starts, Propagation throws) | each leaves by `.outgoing`, `.raised` or `.flows []`, its own code | trivial, but each contract field whose `leave` is generic needs the premise added |

The candidate fields, by `grep` of contract structures whose fields queue `.complete` (23 found; the census counts 30 fields in 17 records):

- `RunsOps.complete`
- `FlowOps.complete`
- `JoinOps.complete`, `JoinOps.completed`
- `MultiInstanceOps.complete`
- `PropagationOps.complete`, `PropagationOps.hostLeave`, `PropagationOps.compensate`
- `ScopesOps.complete`
- `StartsOps.complete`
- `SubscriptionsOps.closeComplete`, `gatewayComplete`, `reopenComplete`, `jobBegin`, `jobHandler`, `jobOccur`, `deliver`
- `WorkOps.complete`, `completeOwner`, `completeBegun`, `closeTimeout`
- `OccursAlongside.throwCompensate`
- `FrameAlongside.complete`

**Hub verdict.** No form-4 finding: no premise needs another feature's producer fact that is not already carried. It is a broad but priced retype of the `complete` contract fields. Each fill is from the producer's own facts, and for most it is the trivial "names no flow".

### R4. Task 2 item 2: R2 behavior neutrality (verdict: searched, no counterexample; the check never fires)

Setup:

- `review-c/leaves/kdist-r2` is the built kernel copy with `openHost` patched so that a host whose continuation is `.multiInstance _` opens no boundaries, with hit counters. It is probe-local, not a kernel change.
- `review-c/leaves/r2.ts` runs every admitted corpus run on `kdist` and `kdist-r2` and compares whole `runHostView` results as JSON. The program is re-decoded and `admit` checked for each run.

Command:

```
nice -n 10 timeout 900 node --max-old-space-size=1024 review-c/leaves/r2.ts
```

It ran 08:43:21–08:44:01. Output, `r2-1.out`:

> admitted runs 1955 (refused 371), identical 1955, differing 0, thrown on both 0
> openHost with boundaries=true: 1344 on non-instance hosts; 0 on instance hosts (the R2 check's hits)

Control (`r2-control.ts`, `r2-control.out`, 08:44:52):

- The mutant `kdist-mut` opens no boundaries for `.flow` hosts. The comparison reports 369 of 1,955 runs differing, so it separates results.
- 492 calls reached `openHost` on instance hosts, all with `boundaries = false`.

Why it never fires (Lean, `Leaves.lean`):

- `opensBoundaries_looping`: an Activity entry of a looping element opens no boundaries (`Step.opensBoundaries`, `Kernel/Step/Begin.lean:156`). Axioms: `propext`.
- `roleOf_body`: an occurrence begun on the body counter, the only one `bodyLoop?` and hence `bodyEntry` runs for, was begun from a request with no `body?`. Axioms: `propext`, `Quot.sound`.

The remaining premise, unverified: an instance's element always loops, which is the Multi-Instance owner's fact. The Scope entry path was not read.

### R5. Task 2 item 1 (body occurrence has no `body?`)

- `roleOf_body` proves it at the body's begin.
- That the continuation is kept afterwards was not checked in Lean. The earlier search found no counterexample (11,358 checks).

### R6. Admission citations for items 3 and 4

**Item 3 (verdict: proved by an existing theorem).** `Laws.Admission.Flow.flowParents_of_references` (`Kernel/Laws/Admission/Flow.lean:462`) gives:

- for a flow of an admitted program, `target.header.parent = source.header.parent`;
- for a source that is a boundary, its host's parent.

That is `ilParent` equality. It rests on `Admission.Flow.flowReference` (`Kernel/Admission/Flow.lean:38-43`, same `place`) and is reached from `admit = none` by `Laws.AdmissionRegistry.references_of_admit` (`Kernel/Laws/AdmissionRegistry.lean:78`). No profile gate.

**Item 4 (verdict: by admission under every profile; cited, not proved in Lean).**

- An Activity or Scope marked for compensation with any incoming or outgoing flow is refused as `compensation.handlerFlow` (`Kernel/AdmissionRegistry.lean:57-58`, in `handlerPlacement`, called unconditionally from `kindChecks` at `:363` and `:378`).
- A Compensation Event Sub-Process is refused any sequence flow as `flow.eventSubProcess` (`Kernel/Admission/Scopes.lean:54-57`, registry `:563`).
- A default flow must be one of the element's outgoing flows (`defaultFlow_of_references`, `Laws/Admission/Flow.lean:322`).
- A Lean bridge would go through `element_of_admit` (`Laws/AdmissionRegistry.lean:413`). Unmeasured; about 20–30 min.

### R7. C5 negative control

`control_reparented` (`C5.lean`) re-parents the holder to `SubProcess_Group`, the handler's IL parent. The same child is then placed for both continuations the refutation reads (`placedB … = true`, and `PlacedIn … .flow` by `placed_of`). The refutation therefore rests on the holder's element, not on the checker refusing the child.

Time: 08:38:31–08:38:35, 4 s.

### Premises assumed, not verified (resume)

1. Variant b's cost beyond the census: the `Nests` frame lemmas' new premise and its callers, and which of the 23 or 30 `complete` fields have a generic `leave`. Not counted.
2. That `exclusive` and `join` supply `Named` as read, including the firing occurrence's element. Not proved.
3. That an instance's element always loops (R4).
4. That the derived witness `link-direct` stands in for its source model. It is admitted and reached by `Step.step`, but its `identity.sourceSha256` names the original file.
5. The `occur` branch closure via `OccurAnchored` (R2): reasoning only.

### Remaining estimates (unmeasured unless marked)

- L′ integration (variant b), excluding C5 or #422:
  - the `ScopePlaced.completes` clause through reason C's frame lemmas: 1–2 h;
  - the `Named` premise in the retyped `complete` fields and their fills: 2–4 h, most of them trivial;
  - the `exclusive`/`join` proofs: about 0.5 h;
  - the Compensation `Unnamed` clauses with the `advance` induction: 0.5–1 h.
- Each of the three producer proofs here took 1–3 min. These are statement-local rates, measured; they do not price the kernel cone builds.
- The `occur` `Lists` conjunct: 0.5–1 h.

### Final state (resume)

Branch `spike/k5b-leaves` on the archive at `d37321b9f8ca84b0dd59bd786a7db51f3175fe8f` (verified by `git -C ../../archive.git rev-parse refs/heads/spike/k5b-leaves`). Commits since `fa6f10c18`:

- `78a0472ec` C5 witness
- `f8f566195` route L′ and C9
- `be486a676` C5 control and `LeaveOffered`-under-`self`
- `d37321b9f` body and `opensBoundaries` lemmas

Spike files:

- `spikes/k5b-leaves/C5.lean`
- `spikes/k5b-leaves/Leaves.lean`
- `spikes/k5b-leaves/fixtures/*`

No kernel module was edited, and no importer exists.

The probe kernel copies `kdist`, `kdist-r2` and `kdist-mut` were deleted after the runs, under the session-scratch rule. Each is rebuilt by copying `packages/kernel/dist` of the clone at `fa6f10c18` (built with `tsc -p tsconfig.json`) and applying the `openHost` patches quoted in R4 (`kdist`: the `signal()` hook from the first stop).
