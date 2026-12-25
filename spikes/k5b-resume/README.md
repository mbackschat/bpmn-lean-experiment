# Trial 2: a reservation's placement through Compensation

Question (task #422): if every reservation still to be made is placed where its element's work may lie, does that survive a caught Cancel's way through Compensation, on the facts the contracts already carry? A new premise on Compensation's records would be a hub.

Elaborate from the repository root: `./scripts/lake.sh env lean spikes/k5b-resume/Resume.lean` (base `e9b445d3b`, trial 1). No kernel file changes; no `sorry`; axioms propext, Classical.choice, Quot.sound.

## Proved

- `PendingPlaced` states the clause over the three forms a reservation waits in: a queued `occur`, a queued compensation's resume and a stored run's resume. It implies the clause `ScopePlaced.occurs` that stands today (`PendingPlaced.occurs`).
- `stored`: from a queued compensation to the stored run, `Laws.Compensation.ResumeQueued` suffices.
- `resumed`: from the run's end to the emitted `occur`, `Laws.Flow.ResumedBy` suffices.

So Compensation's contracts gain nothing.

## Not proved

- The clause's preservation by the other writers of the three forms, `storeRun` and the removals among them, and by the commit's renaming.
- The producer. Since `b609b001c`, `PropagationOps.rollBack` says which scope occurrence offers the boundary (`OffersBoundary`): entered for the element that declares it, and ordinary in the state searched. Propagation proves it in its own search. That an ordinary one does not lie as `self` still needs the clause below.
- The boundary of a scope occurrence's element lies around it by `Placement.lean` (`beside_apart`) if that element lies apart there. A loop's instance offers no boundaries (`role == .multiInstanceInstance` in `searchScopes`), and a handler has none (`compensation.handlerBoundary`); the clause `Apart` below says that these are the only two cases.

## What the narrowed fields still leave open

Each argument a field's statement leaves free, varied by hand (C15), at `b609b001c`:

| Field | Tied to the call | Still free, and what it allows |
|---|---|---|
| `outflow` | the continuation is `.flow`; the source has the same id, element, scope and continuation | the source's second arm takes any queued `occur` of that element and scope, so a `held` with a made-up one admits an instance's record in its iteration; the clause on pending reservations must exclude `self` |
| `outflow` | as above | an unbegun reservation of a triggered start continues by its flows and stands one level above them, so a clause about begun occurrences alone misses it |
| `openBegun` | the host stands and has begun; what it may open (`Opens`) | nothing found |
| `behaveSubProcess` | the occurrence stands, is of the element role and entered the scope occurrence | `entry.inner` names a reservation of any element: `InnerPlaced` gives its scope occurrence, not its start, so the begin it queues may name another element's reservation. Its one producer is `Subscriptions.fireEventStart`, whose item is that start (`StartsPlaced`) |
| `rollBack` | the host offers the boundary, ordinary in the state searched | the state searched is any that keeps the invariant with the same scope occurrences, so the invariant itself must rule out an ordinary host that lies as `self` |

## The clause, run on models

Candidate: work of an element lies in a scope occurrence of that same element (no called root) only if the scope occurrence is unowned or its owner continues elsewhere than by its flows, and an occurrence or queued begin that continues by its flows never does.

False as stated, found by the checker and by the review on the same day: a compensation handler with `asyncBefore` waits as a job in its own context, and its anchor continues by its flows, unbegun and, once it runs, begun (`compensation-event-subprocess-async-before`, two scenarios under two profiles). With "and its element lists an outgoing flow" added, no violation in 1,892 generated program variants (38,374 commands) and 4,341 corpus programs (7,531 commands); the control without the exceptions fails.

That does not make it provable over the fields. The review names fields that lose what their caller knows: `SubscriptionsOps.jobBegin` the job's phase, `ScopesOps.begin` and `PropagationOps.begin` a strict placement (`Linked` is reflexive), and `HookContract.raise` the tie between a raise's origin and the scope occurrence it searches from.

## The inventory

Every field of a law record whose statement places work or takes work that was placed, read from the records' text (63 fields). Repairing them one at a time is stopped: each round found the next.

| Record | Fields | Names |
|---|---|---|
| `RunsOps` | 8 | `triggered`, `enter`, `entered`, `fresh`, `occur`, `raise`, `begin`, `stand` |
| `FlowOps` | 4 | `emit`, `openBefore`, `openAfter`, `openFinish` |
| `ListenersOps` | 2 | `raise`, `raiseTaken` |
| `MultiInstanceOps` | 4 | `stage`, `enter`, `begin`, `defer` |
| `PropagationOps` | 7 | `raise`, `fire`, `compensate`, `failScope`, `begin`, `occur`, `rollBack` |
| `ScopesOps` | 2 | `enter`, `begin` |
| `HookContract` | 2 | `raise`, `compensate` |
| `BodyPhases` | 4 | `fireUntimed`, `resumable`, `raisable`, `reserve` |
| `WaitingHooks` | 1 | `written` |
| `SubscriptionsOps` | 23 | `fire`, `subscribeTimer`, `subscribeMessage`, `subscribeSignal`, `subscribeConditional`, `follow`, `subscribed`, `reopenComplete`, `occur`, `insideBegin`, `insideStand`, `closeBegin`, `reopenBegin`, `bareBegin`, `jobRelease`, `jobBegin`, `jobHandler`, `jobOccur`, `reopenCancel`, `closeCancelBegin`, `reopenCancelBegin`, `schedule`, `deliver` |
| `WorkOps` | 6 | `raise`, `enter`, `openTimeout`, `followTimeout`, `enterCalled`, `begin` |

## Decided on 2026-12-22

- **The direct-placement row over all fields is stopped.** The review read the callers of all 63 fields. `RunsOps.enter` is false with it: a handler's context commits in the run's scope occurrence, which may be another level than the handler's (`compensation-event-subprocess-throws/error-esp-throws-untargeted` with `interruptedScopeEnd = completed`). `PropagationOps.occur` and `rollBack` need an argument over the search's path, `ScopesOps.begin` the identity of the inner reservation. A raise's producer with a thrower knows its scope occurrence and element; carrying that through the queue and the search is still open, and a take listener's raise has no thrower. The inventory misses `MultiInstanceOps.standAfter`, `BodyPhases.begin` and `PipelinePhases.startReserved`.
- **Selecting compensation records by the model relation is rejected.** `compensate` would take a covered record only if its subject is also related to the thrower in the IL. Measured is one direction only: each of the 2,323 handlers taken is named by admission's relation for its thrower, in 1,830 compensations that found a record (1,598 on generated models, 232 on the corpus; 2,304 more found none), with a control that fails. That both selections take the same records or groups is not measured, and no Error exit was looked at apart. But `Laws.Compensation.compensate_spec` says that a run takes exactly the covered records, for any trigger, so the theorem would change without a change of behaviour; the equality of both selections is the fact the filter was to avoid; and a gap in the relation would silently skip a compensation. Filtering by the table's subjects is wrong on an admitted run (`compensation-context/late-data-after-completion`: a group without a handler of its own).
- **No stored field on the retained record.** The subject already determines its static chain, and what is open, the later throw and the record's place after promotion or restoration, is not known when it is made.

## Trial 3: the compensation edge against its consumer

`Edge.lean` (elaborate it like `Resume.lean`; no `sorry`, axioms propext, Classical.choice, Quot.sound) gives the scope tree a separate relation for compensation contexts and proves the removal bridge over it, `mayRemove_of_run`. The bridge's one use, `Bridge.ExposedApart`, asks for `MayRemove`, which already covers a handler begun by a throw the region may remove. `removes_of_run` concludes the stronger `Removes`, which is false for a handler's context below its throw; nothing in `Kernel/` applies it yet.

- `Edge.ordinary` is `EnteredUnder` unchanged. It asks nothing of the parent, only that the entered key, a fresh one, carries no group's throw.
- `Edge.handler` says that a throw lies in the parent scope occurrence, or inside its element, that may begin the handler (`HandlersOf`). It names no run, so it still holds once the run is gone.
- `Edge.taken`, `member` and `nested` place a group's context, its members' and the groups in it. A group carries the one throw that took it (`taker`, evidence of the proof and not state), passed on to the groups in it.
- The conclusion is `MayRemove` of the work's element, or that the work stands below a group's context whose throw the region may remove (`InGroup`). Work in a member's own context is named exactly only where the derivation passes from the group to it by `member`: the disjunction alone does not say which case holds, and `InGroup` accepts every scope occurrence below. Without a compensating element the second case is empty (`not_inGroup`).

The first form (`5ae23d24b`) was refuted by the review in three places, all repaired here:

- `member` asked the handler of every throw that may reach the group's subject. A called process's throw at the same process level reaches it by that reading and does not name the handler: the review's `edge16.bpmn`, on which the old form fails 40 times and the new one holds.
- No work in a group's context was a premise on the parent. `standBefore` and `ScopesOps.begin` both place work there when called with free arguments. The new form does not ask it: such work satisfies `PlacedIn`, and the conclusion's second case covers it.
- No removal anchored at a group's context was asked of every scope occurrence that looks like an anchor, which is false. `PlainRemoves` asks it of the one anchor the removal names.

Checked on every state the hooks see (1,896 generated program variants, 2,787 corpus programs, `interruptedScopeEnd = completed` as a second variant): every edge, `member` with the throw its group carries. 57,805 sightings of a handler's context are placed by its throw alone, where the old row is false. Four controls fail. No occurrence, queued begin or queued token was seen in a group's context.

Open, and not to be counted as done. The second review (2026-12-22, `signal17.bpmn` and `twin17.bpmn`) sharpened the first three:

1. **One labelling for everything.** An arbitrary `taker` that satisfies `Edged` need not satisfy `PlainRemoves`: on `edge16.bpmn` with its boundary fired, all scope occurrences of a loop may be labelled although no group was ever taken. Nor does the label of a real group name its throw: of two throws that may both begin the handler, either satisfies the edges. The invariant needs one existential package that ties the same labelling to the edges, to the group's actual creation, to the trigger of a live run, and to the anchors of removals, kept on surviving keys once the run is gone and carried through the commit's renaming.
2. The introduction at `beginHandler`: that the throw may begin the selected handler (V for an actual selection), that it lies there, and that it is the run's trigger. `RunsOps.enter` and `RunsOps.store` do not say which trigger. Ordinary removals need only negative evidence at their own anchor, such as that an owned scope occurrence carries no label.
3. The consumer's second case. That the other unit descends from the throw is **not** enough: in `signal17.bpmn` a Signal wakes work inside a group's member in a later closure, the pair parts at the Signal throw, and the account of neither unit exposes the compensation throw. The obligation is to be stated for an active unordered pair, an actual removal and a place it reaches, classifying the step out of a group by `member` or `nested` first.
4. `PlainRemoves` at the real removals, the end of a group included. Not run.
5. Preservation of the edges by removal, renaming and entry.
6. `ThrowsIn` allows any depth inside the parent's element. That suits this bridge only, never a claim about the actual throw or the scope occurrence it resumes in.

## Stage one, first stop: no compensation arises

`Absence.lean` (elaborate it like `Resume.lean`; no `sorry`, axioms propext, Classical.choice, Quot.sound; base `3263e6232`, whose full build is green) proves for a program in which no element compensates (`Laws.Flow.Compensates`) and whose profile compensates no Error exit: no compensation run is stored, and no compensation and no Cancel raise is queued (`Free`). It holds after every committed start and input (`step_absent`) and at every state the closure relation reaches, whichever enabled unit runs (`reaches_absent`). Admission gives the profile half under `orderInvariant` (`Laws.Admission.Profile.standards_of_options`).

It is one more property beside `WellFormed`, on the records every such property uses, and adds no obligation to a feature. It needed four facts that contracts forgot (`arriveThrow`, `PropagationOps.raise`, `compensate`, `failScope`), each a test the one caller makes. The compensation hooks close by contradiction, `RunsOps` is not built for it.

What it does not say, found by the review before the proof was tried (`bare18.bpmn`): the frame every property passes through cannot see a queued readiness signal or a job's phase, and admits a begin that continues a compensation. So these stay separate obligations, each true in every state run (1.88 million states of programs without a compensating element, corpus under both schedules; each clause fails in the control over compensating programs):

1. No readiness signal is queued. With no run stored, the hook that takes one can only fail. The review gives a direct proof where the queue is filled: a successful transfer computes each signal's key, and a readiness key without its run is an invariant failure (`Step/Finish.lean`, `Laws.Step.groupKeys_at`). Needed at the queue, not in every batch.
2. No occurrence and no queued begin continues a compensation. `MultiInstanceOps.begin` and `defer` know their own continuation.
3. No job stands in the handler phase. `SubscriptionsOps.jobHandler` forgets the phase its caller has just matched.

Records are retained in such programs too, so settle keeps completions, retention and their order.

## The price sample: what is left of the row

Read off the kernel on 2026-12-22. Every phase of a step, the commit and every state writer keep the row already (`Laws.Step.NestedInv`: `phases_nested`, `orderJournal_nests`, the `_nests` lemmas); `Proofs.Step.reaches_nested` and `step_nested` wait for one premise, `HookContract Registry.hooks registeredWrites NestedInv`. A property beside `WellFormed` gets that contract from the frame records (`FrameAlongside`, `OccursAlongside`, `Alongside`, `StoresAlongside`), about 25 clauses, not from the 63 fields one by one: the features' records follow from them (`featureOps_frame`). So `SubscriptionsOps` is no sample of its own; its fields reach the frame through `signalBegin`, `reserve`, `occur`, `complete` and removals.

The row itself was false. Evaluated literally on every state the hooks see, `LiesIn.called` missed a boundary on a process-level Activity of a called process (479 sightings, six corpus scenarios). It now asks which process the identifier belongs to, element or boundary (`Laws.IL.processAt`), and holds on the whole corpus and 1,896 generated variants, with a control that fails. The bridge reads it unchanged in what it concludes.

What decides the price is one step: from `Laws.Flow.Anchored`, which every placing clause carries, to `PlacedAt`. `Placement.lean` proves its core (no `sorry`, standard axioms):

- `declared_placed`: what a scope occurrence declares lies there. It covers a root start, a Scope's children, a called process's top level and an Event Sub-Process beside its start.
- `beside_apart`: what stands beside an anchor, a host's boundary (`boundary_beside`) or a flow's target (`target_beside`), lies where the anchor does, if the anchor lies *apart*: otherwise than in a scope occurrence of its own element.
- `placed_apart`: the row splits exactly into lying apart and lying in a scope occurrence of one's own element.

They rest on two facts the invariant does not hold yet:

- `CalledBound`: a called root runs a process its Call binds. Tested on the corpus and 1,896 generated variants (28,200 sightings, a failing control). `WorkOps.enterCalled` and `OccursAlongside.enterCalled` carry it now (`Laws.IL.BindsProcess`), so the clause can be kept.
- **`Apart`: work that continues by its flows lies apart.** Occurrences and begins are read by their continuation; a queued flow's target and a queued occurrence always continue by flows. Only a loop's instance and a compensation handler lie in a scope occurrence of their own element, and their continuation says so.

`Apart` was tested literally on the same models. It holds in every program that declares no compensation handler (over 72 million sightings; dropping the exemption fails in 166 models). Programs that declare a handler but in which nothing compensates belong to stage one too; the first run counted them with the compensating ones, and the repeat with the law's own reading is running. **With compensation it is false** in the four scenarios of `open-rows/compensation-event-subprocess-async-before`: a handler's job stands in the handler's context with the continuation `.flow` and completes by no flow (`State.openHandlerJob`). So `Apart` carries stage one's premise. Stage two may state it with that one exception, since a handler has no flow and hosts no boundary; that form is not tested.

Two limits of that test: almost all generated variants compensate, so the evidence for stage one is the corpus; and no model holds a called process whose Call names its own process. Admission refuses every such cycle (`work.call.cycle`), so `LiesIn.self` excluding a called root is never decisive.

**What the frame drops**, found by the review by single calls on states of an admitted run without compensation, and what became of each. The admitted models are `anchor23.bpmn` and `paired23.bpmn`; their first versions, `anchor20` and `paired21`, are refused as read (`profile.interruptedScopeEnd.terminated`), which the review corrected:

| Clause | Admits | Answer |
|---|---|---|
| `enterScope` | a scope occurrence for a boundary | closed: the row asked for a declared element, which every reader derives (`Removal.entered_known`) |
| `signalBegin`, `instanceBegin`, `defer` | a begin that names another element's reservation in the same scope occurrence | the row asks only that the reservation lies where the begin puts it; one that stands there does (`BeginPlaced.here`). Open for an Event Sub-Process's inner start, which moves |
| `emit` | the flows of an instance in its iteration | `Apart`: `LeavesFrom` compares the continuation in both of its cases; `outflow` knows it is `.flow` and drops it |
| `reserve` (through `Anchored`), `openBegun` | a boundary beside an instance in its iteration | `Apart`, if the anchor says that it continues by flows |

**No public list of anchor shapes** (review): it would be a case split every property beside `WellFormed` meets. `Anchored` keeps one owner; stronger evidence enters as introductions there, with a projection to today's weak form and one elimination for placement. Only `Proofs/Former/Placed*` opens it today. The producers are thirteen link and anchor combinations and the held raise; an earlier count here said eleven and missed `openJob_alongside`.

The row's root case asks that the work's process is the root process, for a boundary as for an element. Before, a called process's boundary passed there vacuously and its flow's target did not (review).

`emit` carries the continuation since `8b2bd202b` (`FlowOps.emit`, `FrameAlongside.emit`): the outflow, its one producer, knew it.

### Only the level is left to prove

`Proofs/Former/Placed*` (`PlacedLane`) already keeps the same shape of statement for the **process** instead of the scope occurrence: every occurrence, queued flow, begin, occurrence and raise, the flows a completion names, join waits, Multi-Instance runs and compensation records. It holds of every registered hook, every phase and the commit.

So `Level.lean` states work that lies apart by what that lane leaves open, one equation (`OnLevel`): the parent of the work's element, or of its boundary's host, is the level the scope occurrence holds. That level is the occurrence's element, or none for the root and a called root. A start of an Event Sub-Process may lie one level below. Proved (standard axioms): with `PlacedLane` and `CalledBinds` the equation gives the row's clause (`placed`), and a neighbour keeps it with no premise about the holder (`beside`).

This also names a clause the row lacked: the flows a queued completion or occurrence names must end on the level where it lies, since `LeavesFrom` reads them (`PlacedLane.completes` and `occurs` are the model). The literal tests of the equation and of that clause are running; neither is adopted before they pass.

**Calibration.** `PlacedLane`, with its witnesses and the anchor contracts it had to strengthen first, was built from `924aa634d` (2026-11-15 16:23) to `ca10ad2bd` (2026-11-16 05:53): at most 13.5 hours of elapsed time for a lane with more clauses, about 3,200 lines today. How many agents worked on it then is not recorded here, so it bounds elapsed time, not effort. The level lane reuses its instance-root and process proofs but adds the distinction by continuation, which that lane does not make.

### Where the evidence goes

`Anchored` keeps its weak form and its readers (review). Work that continues by its flows gets a stronger source, asked only where such work is made, with a projection to `Anchored`. For a begin it covers the requested element and a live reservation, both read by the request's continuation: a begin of `W` in `G`'s inner scope occurrence that names the begun `G` satisfies today's `BeginAnchored`, although `Step.Startable` refuses it.

Two producers have lost their evidence before the frame sees them:

- **A raise caught by its host.** `raise_spec` drops that the host is no instance (`runsAsInstance`) and that no own start catches first (`ownStart?`). They must reach the point where the raise is popped.
- **The boundary a search finds.** The search offers it only at a scope occurrence that reads as ordinary. While a loop enters its instances, an instance's scope occurrence reads as ordinary too, until the run is stored. So "without an owner means an instance of a running loop" cannot be kept by the frame; it belongs to the hook contract.

Candidate for the frame: a scope occurrence's element is on its parent's level, or it is the parent's own element and the entry has no owner or a live one that is a loop's instance (`continuation.body?`). The review found it at every real search point it instrumented and in all 384 windows. Its literal test is being repeated: the checker had excluded every program that declares a compensation handler, not only those in which an element compensates (`Laws.Flow.Compensates`), so its first results say less than was claimed.

A raise records its level when it is queued, since its thrower may be gone when it is taken (192 of 896 in the review's probes), and only for an origin that bears a host. An instance's own raise is off its level and its own boundaries are suppressed (`mi24.bpmn`); work inside an instance is on its level (`own24.bpmn`).

The price of all of stage one is drafted in [BUDGET-STAGE-ONE.md](BUDGET-STAGE-ONE.md).

Still open besides: the moved inner start, `CalledBinds` as a clause, and the frame records themselves.

## Next

1. Stage one of K5b under the premise that no element of the program compensates, stated in the theorem, admission unchanged: the three separate obligations above, where a use needs them; then the row: `Anchored` to `PlacedAt`, the frame records for `Nests`, and the contract that `reaches_nested` waits for. Stage one says nothing about the cost of stage two.
2. Stage two: the open points. The implication for an actual selection has three cases first: a passed Event Sub-Process with a handler of its own, a restored child (`marked.bpmn`) and a loop's group (`case-esp.bpmn`).

## Trials T1 and T2 (2026-12-23)

The review of `b433fb95b` passes T1 and held T2 until the mixed offer below was proved and its dependency split was explicit. Both are done since; that part is not reviewed yet.

**This branch does not pass the structure guards, and never lands as it stands.** On 2026-12-23 six of the fast guard tests fail on it: guard 6 (one proof), guard 9 (six patterns), guard 15 (one importer count, three commit scopes) and the line ceiling (four files, counted by two tests). All but one of these findings are older than the trials; T1 added one pattern (`Sources.lean`, `EntrySource.owned`). The budget's rows L2 and L5 price this work.

**One more, missed in that list: guard 15's cone.** An invariant instantiated for the registered hooks (`Absence`, `Sole`, soon the nesting and the held entries) reaches `Kernel.Laws.Registry` through `Proofs.Step`, so every feature edit rebuilds it outside the feature's cone. That module already has its five permitted importers. Cure before landing: each invariant's module stays general in the hooks, and one module instantiates all of them, imports the registry's laws itself and replaces one of the five. This moves lemmas and changes no statement. Unpriced.

### T1, placement

`Split.lean` (standard axioms) proves that entering a scope occurrence, entering a called process, every removal, putting an occurrence and the commit keep the split; that storing a loop's run, ending an instance, clearing, leaving and the commit keep "unowned means an active instance of a standing run"; that a search at a scope occurrence it reads as ordinary knows the level; and that a raise caught by its host is on the host's level even when the host is gone. Both negative controls are refused (`refused_element`, `refused_scope`). The proofs took about 13 minutes by the clock, against a stop box of 3 h.

The kernel changes it needs build in full (533 jobs). The hub census shows no new obligation field and no new producer. Three types have a new reader outside their family, each for one lemma: `EntrySource` (Flow) is stated for the loop's entry, and two loop proofs name `Anchored` in a changed premise; none is a case split. `enterScope` in `FrameAlongside` and `enter` in `MultiInstanceOps` ask for the stronger `EntrySource`, which every caller already had.

The premises hold literally on the whole corpus, raises with a host included (178 in programs that do not compensate). On the generated models a control passed that has to fail, because they hold too few states of such programs, so the controls run on the corpus. All seven fail there, each by corrupting one clause or premise: 48 models for a leave, 182 for the level, 371 for unowned work, 372 each for the other four.

Left for row P1 and P2: `Work`'s clauses, which the lemmas assume and no lane derives yet; the same split for reservations and queued work; and the coverage fact in the hook contract.

### T2, accuracy

**Answer: given one invariant, no unit enabled beside another meets a stale item, and that step needs no fact from Q4 or Q9.** Applying it to a pair of units is Q4's: it establishes `Quiet` for each offer at the state its unit's writes leave, on each of the two paths. The other unit may change a condition's value and the item's record together, as both units of `two-offers47` do; the confirming offer must still find the two in agreement. Items a unit opens, removes, replaces or skips are accounted for separately, and so is that both orders keep the same effects. No trial builds that square. `Accuracy.lean` (standard axioms), about the kernel's own `offerBeside`, `evaluateItem` and `enabledUnits`:

- `offer_accurate`: offering writes to accurate items fires nothing and changes nothing but the join-reach index and its reports. `co_offer` is the special case of an offer that changes no item at all.
- `offer_mixed`, **the law an admitted pair needs**: an offer usually changes some items and only confirms others, and leaving out the confirmations changes neither what it fires and drops nor the state it leaves, for several writes at once, sorting and contests included. `offer_mixed_error`: an offer that fails, by a condition that cannot be evaluated or a contest nothing decides, fails alike without them. The review showed the need with `two-offers47` (Pack and Track each offer two items and each changes one), which `co_offer` does not cover. `reach_same`: every scope occurrence's entry in the reach index is the same too, given that both states count their positions (`ReachCounted`), which the shortened run must therefore keep as well; the index's outer map need not be equal.
- **The law belongs to `settle` and `settleUnder`, not to the indexed loop.** They empty the reach reports before each unit runs, so a difference there is lost. The loop the kernel runs reads them first (`OfferQueue.markReported`), and in the review's `parked48` its queue does take fewer reports. It is reached through `settleFrom_settle`, which needs no mixed offer.
- `evaluate_records`: an evaluation leaves its item accurate. `stale_fires`: a stale item whose condition holds fires for whoever offers first, so the premise is not idle, and a rule that suppressed the firing would lose it.
- `chosen_unsignalled`, `picked_unsignalled`, for `choose` and for the default order: a token or an idle check runs only where no signal is queued.
- `accurate_beside`: where two different units are enabled, no item is stale.

**The interface to S3.** The invariant speaks of the batch the closure relation drains (`Proofs.Concurrency.drains`), not of `settleUnder`'s own argument, which is none after every signal of the default order. Read with that argument it is false at 4 of 20 stale picks of the default order (found by the review, reproduced, F1's `root` models); read with the draining batch it holds at all of them. S3 owns that the default pick is a unit of the relation while that batch drains (#415). T2 owns that the relation's steps keep the invariant and that no unit offers a stale item before its withdrawal.

The invariant is `AccurateBeside`: every open Conditional item records the value its condition reads now, or a queued fire withdraws it whose batch is being drained or is the only batch queued. The earlier form (`Acc†`) did not say where that fire stands, which left two signal batches open.

**Evidence.** In F1's route family 312 sightings of a stale item, all with one enabled unit; the invariant holds at each. With only its first half it breaks 240 times, with only its second 72 times. On the 148 admitted corpus programs 1,892 picks offer two signal batches and no item is stale. The registered square: in F1's admitted model where Pack writes the name Z reads and Track offers Z another, all 630 orders agree; with an injected stale record two orders differ. The mixed offer, in the running kernel and under one schedule each: leaving out the confirmations gave the same state in all 1,082 runs that had any, on three fixtures and 838 generated models; leaving out the evaluations that change an item gave another state in all 456. A sweep of 1,650 admitted generated models (2,285,000 orders, 137 models truncated) met no stale item at all, so it is no evidence for the invariant; its only two order differences are the order of journal and broadcast intents after parallel Signal throws ([#216](https://github.com/mbackschat/bpmn-lean-experiment/issues/216)).

**A false "0 violations".** The first run of that monitor crashed on exactly the stale states, and the script swallowed the error; it was noticed because F1 had found 16 cases there and the run found none. A search that expects findings now fails on a swallowed error.

**What is still needed, by owner.** Each is unmeasured. The last row is the pair's premise; the others are one unit's own and belong to Q3:

| Fact | Owner |
|---|---|
| A write is offered to every item whose condition can read it, before its unit ends | Subscriptions, Step |
| Every variable change is such a write, or touches only a new frame | Data, State |
| An item is evaluated in the unit that opens it, except where that unit's own write interrupts its begin | Subscriptions |
| Such a begin is a Message start's, delivered by the input, and nothing else is queued beside it | Subscriptions |
| The signals before the withdrawing fire in its batch offer nothing, and leave the fire and its target effective until it runs | Subscriptions, Step; if it rests on hidden tails, after Q9 |
| Leaving a scope and the commit keep the records true | State |
| Writing a name the condition does not read keeps an item accurate | Data |
| Two enabled units never change one item: they write no common name. Admission refuses such models (`flow.concurrentWrite`), but that two running units are such a pair is a separateness fact (`Bridge.bridge_footprint` asks for two `Sound` witnesses) | Q4 |

**The invariant rests on what admission refuses today.** Only a Message start writes outward at its begin. Execution and task listeners, an Error's or Escalation's code variable and installed Signal data would write there too, and a parallel loop queues several such begins in one batch, so two batches could stand while an item is stale. All are refused now; admitting one of them (#383 for listeners) has to extend the invariant first.

## Obligations the review of S1 leaves to Q3

The external review cleared the public statements on 2026-12-23 (`8d6d70a10`) and left these, each with a program of its own.

- **A queued firing beside its host's end is allowed; an end that can overtake it is not.** A loop of no items whose boundary is true on entry queues the firing and then its own completion in one step, both under one parent, so every schedule runs them in that order. An invariant that no step queues both would be false. What Q3 may use is that no independently selectable end of the host, a group root, can run before the firing, after a batch began to drain included.
- **From a pending firing to its writer.** The third clause of `Laws.Flow.Apart` (`FinishDisarms`) speaks of names a loop's completion may write. Nothing yet connects a firing queued at a reached state to the step that wrote and to that clause's `WriteWakes`: an offer evaluates an edge even for a write of another name, and several writes may land before one offer, so the item's last evaluation and the writes since it have to be accounted for.
- **`GeneralAgrees` asks for more than the public statement**: it also speaks of runs that mix both offers, as premise and as target. No example separates the two.

## Q3: what is proved and what is open (2026-12-24)

**Q3 has two halves. The first is proved. The second was called closed at `d2065b797`, and the external review reopened it the same day**: two of its named effects did not tell of what admitted runs do, because `Told` asked for a queued signal's key where a token's or an idle check's unit completes. That and two more premises were repaired; a second review the same day found three more gaps, repaired in turn ([which](../k5b-footprint/README.md#what-each-theorem-assumes-of-the-state-and-how-that-was-checked)). **The review cleared the row at `986ba453a2cfc3bce000be5494da1f1d941183db` on 2026-12-24**, for hook contracts that hold under their stated premises; what composes them into units is Q2's and Q4's and is not cleared. The sections below are the way there; where they call something open, this one is newer.

| Half | State |
|---|---|
| Conditions stay accurate along every schedule | proved, `Accuracy.lean` and `Stands.lean`, standard axioms |
| What each hook reads, writes and does when it fails, for the real offers and listeners (the draft's `HookSound`) | proved per hook after two repairs, standard axioms, cleared by the external review ([which hooks, and what each assumes](../k5b-footprint/README.md)). The facts of the state each hook starts from were checked on runs, not proved; Q2 owes them |

**The statement** (`K5bStands.opening_beside`). The program is of stage one, the state before was committed by a run of it, and the input's opening succeeds. Then at every point any run of the general schedule reaches from `Metered.initial`, where `Agreement.GeneralAgrees` starts, each open Conditional item is one of:

- accurate: it records the value its condition reads now;
- unstarted: it stands on a start of a called process whose own begin is still queued;
- doomed: a queued firing withdraws it, no group root is queued, and that firing's batch is the one draining or the only one queued.

`opening_pairs` is what a pair of units reads: where two different units are offered, there and wherever the closure goes from there, every item is accurate or unstarted (`Fine`). It does not say that no removal reaches the item: an accurate one may lie where a unit withdraws. Who uses it still owes that an unstarted item is offered no write, and carries accuracy to the state the offer runs in. No premise is left beside the ones named: the walk's premises on admission are discharged in `wired_input`, and the facts of a reached state in `beside_extras`.

**How the place of the doomed ones is proved.** A closure is always in one of three stages (`Stage`), and each unit leads from a stage to a stage (`stages`):

| Stage | What is queued | Stale conditions |
|---|---|---|
| calm | anything | none |
| falling | one batch, of firings and releases, the firings first | only what the batch's own due firings withdraw |
| loading | one begin, which carries start values | none yet; its unit leads to calm or falling |

An input queues at most one begin that carries values (`valued_or_laden`): a loop's instances carry none, and a condition's firing ends no loop (`Kernel/Proofs/Concurrency/Looped.lean`).

**It rests on what admission refuses under `orderInvariant`.** Installed Signal data, a Signal's payload variables, execution and task listeners, task properties and code variables would each write at a begin or a firing. Admitting one of them (#383 for listeners) has to extend the stages first.

**Checked.** The route families rerun on this branch's kernel: 312 sightings of a stale condition, each with one enabled unit and its firing's batch draining or alone. Compile with the other spikes' oleans on the path (`Accuracy.lean` reads the footprint port's `EqualRead`):

```sh
mkdir -p .lake/k5b
for m in Extra EqualLocal EqualBound EqualPair EqualHook EqualRead; do LEAN_PATH=$PWD/.lake/k5b ./scripts/lake.sh env lean -o .lake/k5b/$m.olean -i .lake/k5b/$m.ilean spikes/k5b-footprint/$m.lean; done
LEAN_PATH=$PWD/.lake/k5b ./scripts/lake.sh env lean -o .lake/k5b/AccuracyLaws.olean -i .lake/k5b/AccuracyLaws.ilean spikes/k5b-resume/AccuracyLaws.lean
LEAN_PATH=$PWD/.lake/k5b ./scripts/lake.sh env lean -o .lake/k5b/Accuracy.olean -i .lake/k5b/Accuracy.ilean spikes/k5b-resume/Accuracy.lean
LEAN_PATH=$PWD/.lake/k5b ./scripts/lake.sh env lean -o .lake/k5b/Along.olean -i .lake/k5b/Along.ilean spikes/k5b-resume/Along.lean
LEAN_PATH=$PWD/.lake/k5b ./scripts/lake.sh env lean spikes/k5b-resume/Stands.lean
```

**What the shared contracts took for it** (`959c8b4ce62853026363850124ff6e5ae55acbac` to `d774a4f4842eb63d68a90be6def9c0a8821e59fd`, reviewed on 2026-12-23 and passed):

| Change | Why, and who owes it |
|---|---|
| `MultiInstance.BodyOps`: a body's own `hold` and `enterBody`, apart from what its instances do | both change what may hang on the occurrence; `hold` takes only begun occurrences, which every caller had |
| `MultiInstanceOps.begin` says that an instance's begin carries no writes and no offers, `defer` that the schedule is `declarationDepthFirst` and its element loops, `write` that the counters are written for good | each is what its one producer does; before, a proof had to allow values no feature builds |
| `RunsTransition` says what a due item's firing may carry | the same |
| what is a Call's frame is said wherever work is anchored or a scope occurrence entered | the caller's own value: `EntrySource` and `AnchoredBy` leave frames out where they apply, and `OwnsFrame` says of which kind an owned entry is, not that there is one (`Laws.Flow.CalledAnchor` is unchanged) |
| new invariants, each proved of the registered hooks and of every reached state: no work lies in a frame, where admission leaves programs `Plain` and the IL is nested (`Unframed`), held occurrences are begun (`Held`), only a looping element's own occurrence continues into its body (`Looped`) | `Proofs/Concurrency`; no field of `HookContract` names them |

Hub census against `959c8b4ce`: no State producer added, two new obligation fields (`BodyOps`), one more file that enters scope occurrences by contract, the vacuity facts changed in use alone. By hand: every retyped field's new premise is discharged by the one caller from its own value, so no feature learns of another's producers. Verdict: no hub.

**Admission changed twice**, both under `orderInvariant` alone: a handler whose two held occurrences one write releases is refused (a race, landed on `tracks-c` too; a one-shot Timer's handler is refused with them although it has none), and so is a handler that may be held with start values (no shipped profile loses a model). An Event Sub-Process's start copy is now admitted by admission's own verdict on both copies.

**Handed to Q4, from the review of S1** (the section above): nothing connects a firing queued at a reached state to the step that wrote and to `FinishDisarms`. The review filed it under Q3. It speaks of two units offered together, the firing of a loop's boundary and the loop's own finish, and no hook's theorem can state it, so Q4 owes it. It is the third of the measurements taken before Q4 is priced.

## Q3, first step: the invariant along the general schedule

`AccurateBeside` excludes a second unit of `enabledUnits` while an item is stale. The general schedule (`Schedules.general`) also offers a group root that is the breadth minimum, beside a draining batch, so the invariant as stated does not cover it. With the clause "no group root is queued" added to its stale arm it does: `K5bAlong.fine_beside` (`Along.lean`, standard axioms). In the running kernel under that schedule the clause holds at all 312 sightings of a stale item (the route families, which queue no group root), and at 24,259 picks with a group root queued beside open Conditional items (192 loop models, 17,726 orders, at most 100 a model) no item is stale. No model seen has both, so the clause's own case is untested; the argument is that a stale item arises only in an input's delivery to a Message start, beside which nothing else is queued.

## Q3, second step: the invariant inside a unit (checked literally, not proved)

Between units `K5bAlong.Beside` says which items may be stale. To prove that a unit keeps it, the form has to hold inside the unit as well. Every open Conditional item is, at every state a hook receives or returns, one of:

| Arm | Meaning | Ends |
|---|---|---|
| accurate | it records the value its condition reads now | |
| owed | a write the unit logged and no stage offered yet is one the item is offered (`Feature.Subscriptions.offer`) | the stage's offer, or the unit's conclusion |
| fresh | the running unit opened it and has not evaluated it | the begin's or the catch's own evaluation |
| doomed | a queued fire, the running batch included, withdraws it | that fire |
| withdrawn by the running fire | the fire that withdraws it is the popped signal the unit runs | `Hooks.trigger` |

Two facts the check corrected. At the unit's conclusion the log is emptied before the offer (`journalDraft`), so `Hooks.written` receives the owed writes as its argument and not in the state. And an item whose own begin was interrupted stays unevaluated into the next unit, so it counts there as doomed and never as fresh.

**What makes it true, by program.** Under `orderInvariant` admission refuses what would break it: conditions with a variable or event filter and `eachWrite` (`event.condition.filter`, `profile.branchSchedule.orderInvariant`), and the one producer of writes that are never offered (`Writer.offered := false`, a worker's failure report under `technicalFailure = incident`). Each becomes a premise read off `StageOne`.

**Evidence.** The compiled TypeScript kernel with every hook wrapped: 717 admitted models (three seeds of the generated shapes and the `orderInvariant` corpus), 58,277 orders, 1,931,104 states, 888,704 item readings; and the message families, where stale items occur (2,120 states under the default order). No reading falls outside the arms. Dropping any one arm fails. States inside a hook are not seen, so an operation that breaks the form and repairs it within one hook is found only by the proof.

**Plan and hub assessment.** **(Wrong as planned, see the fourth step.)** The body of a unit is a lane beside the frame (`Proofs.Frame.FrameAlongside`): it reads the variables, the write log, the open items and the scope tree, all State's own, and Subscriptions' evaluation. The conclusion is proved directly, as `Schedules.conclude_unready` is, because the phase that empties the log is no step of the lane; no field of `Laws.Hooks` changes. The one place that could need another feature's fact is a scope occurrence entered or left under the host of a standing boundary, whose home scope then changes (`homeScope`): entering is safe if the host's items are fresh or none, leaving if the host completes in the same unit. Those two are proved first; if either needs a premise about another feature's producers, the plan stops.

**The two scope steps, read off the kernel (2026-12-23, not proved).**

- Leaving: a host's own scope occurrence is left only by `State.removeOccurrence`, whose callers have disarmed the host, and `Feature.Scopes.completeScope` queues the host's completion while its scope still stands. `Proofs.Frame.LeavesOwned` does not say that no open item hangs on the owner; the lemma that removes an occurrence already takes that fact (`free`, `Laws/State/RemovalKeeps.lean`), so the frame's premise can carry it.
- Entering: `enterActivity`, `enterSubProcess`, `enterBody` and `enterEvent` are handed an occurrence "just begun", but their contract does not say that no open item hangs on it. `Step` has the fact where it begins an occurrence (`Laws/State/Begins.lean`), and `HookContract` already states a premise of that form elsewhere. It would be a premise `Step` discharges, so every hook's obligation gets weaker and no feature learns anything about another. The release of a held occurrence enters too (`Step.releaseHeld`), where the request says nothing, since a held occurrence has begun; see the next paragraph, which replaces this route.

**The entering step needs no premise (2026-12-23, replaces the route above).** Carrying "no open item hangs on a held occurrence" would put a premise "this occurrence is not held" on every hook that opens an item, at least five fields of `HookContract`: a recurring obligation on other features, so it is rejected. It is not needed. The begin's first evaluation (`Feature.Subscriptions.evaluateBegun`, stage 4b) reads every item attached to the host, not only those the begin opened. So the arm "fresh" is keyed on the host the running unit begins: an item whose home owner is that host is awaiting the unit's own evaluation, whenever it was opened. What remains is a begin that opens no boundaries, an element without any or a loop's instance. There the lane carries one clause about its own subject: a boundary's item hangs on an occurrence of the element that declares the boundary, and that occurrence is a loop's body or its element does not loop. Its producer is `openHost`, which has both facts (`Laws.Step.Opens.hosted`); a reopened Timer keeps its site.

Checked literally in the compiled TypeScript kernel (537 admitted models, 17,233 orders, 554,595 states): the clause holds at all 307,397 sightings of a boundary's item, and fails when either half is corrupted. No loop body in this sample carries a Conditional boundary. Not covered yet: a begin whose start listener raises returns before stage 4b; stage one admits no execution listener, and the proof has to read that off the program.

## P1, second hand-back: what was decided

The level lane is on `k5b/p1-level` (`8c197d1ace06d9ec7ec576fee3fe54af669a71f0`): work lies on its scope occurrence's level or one below it, which is all its consumer needs (`LevelLane.nests` derives `Laws.State.Nests` from it, given `CalledBinds`). Root rebuilt both end modules; standard axioms.

| Risk the first hand-back named | Decision |
|---|---|
| A. The exact level would need a clause in `Unmoved` and `FrameAlongside.complete` | Rejected. The exact form was the brief's error; the weak lane needs no contract change |
| B. A begin that names an inner start has to say that the start lies in the element begun | Still needed, as a clause on the request's own content beside `Laws.State.InnerPlaced`, with three producers, all from `fireEventStart`. It waits for its own hub census |
| C. An instance scope occurrence without a running iteration | The proposed clause in the shared frame is rejected. `Proofs.MultiInstance.framed_contract` was the intended route, but `FrameAlongside.enterScope` admits an unowned entry, after which the fact is false: open |

For some hours on 2026-12-23 Q3 seemed to need P1's instance half as well; it does not (fourth step below), so P1 is due with Q4 again.

## Q3, third step: the lane's first proofs (2026-12-23)

In `Accuracy.lean`, all with the standard axioms:

- `visible_unwritten`: a change of variables that no walk up from a scope occurrence reaches is not seen from there. The offer's walk (`State.inSubtree`) and the reading (`State.visible`) take the same steps, and a standing key is shorter than the scope occurrences are many (`key_short`), so the two bounds do not matter.
- `read_or_offered`: a change of one scope occurrence's variables leaves what an open Conditional item reads as it was, or every write to that scope occurrence is offered the item. It reads the program's part, no filter, as a premise (`Unfiltered`), which `Laws.AdmissionRegistry.read_of_admit` proves of every admitted program under `edge` (2026-12-23); its assembly for `conditionOf?` is left to the wiring.
- `Upkept.wrote`: setting or removing a variable keeps the lane's invariant, since the item is then owed the logged write.
- `offerBeside_settles` and `Upkept.offers`: an offer of every write not yet offered leaves only the items it skips (`opensItem`, which the begin evaluates itself) and the withdrawn ones other than accurate.

The definition changed: `Accurate` also holds of an item that is no Conditional, the job an `asyncBefore` opens at a Conditional's element, which the earlier `AccurateBeside` wrongly asked a recorded value of ([misses ledger](../../docs/kernel/k5b/REVIEW-MISSES-LEDGER.md)).

The file opens executable bodies, so its lemmas belong in `Laws` when it leaves the spike.

## Q3, fourth step: how the lane meets the hooks (2026-12-23)

**Proved** (`Accuracy.lean`, standard axioms): `Upkept.moved`, one lemma for entering, leaving and opening, since an item reads and is offered what stands above its home; `Upkept.entered`, whose one premise is that the begin evaluates the items of the occurrence it enters for; `Upkept.leaves`, whose premise is that no item that stays has its home in what is left.

**The plan's wiring was wrong.** `FrameAlongside.frame` hands a property over every change of `Unmoved`, which says nothing about open items, the variables or the write log. So `Upkept` is no property of that record. The lane is split in two:

- *The log's half*: every variable set that differs from the unit's start is one a logged write names. Every feature takes part.
- *The items' half*: which open Conditional items stand, with what they record. Only Subscriptions opens and evaluates them.

**Measured** (branch `spike/q3-frame`, not adopted): two more clauses in `Unmoved`, `variables` and `writes`. The frame, its derivation and every existing property build unchanged; so do `MultiInstance.Framed`, `MultiInstance.Continued` and `Former.PlacedLane`. Three places in `Cancellation/Registered.lean` fail, the ones that change variables beside the frame: `setUnoffered` and `bindLocals` twice.

**Unlogged changes of a standing scope occurrence's variables.**

| Site | Why no condition goes stale in stage one | Rests on |
|---|---|---|
| `Writer.offered := false`, a worker's failure report | `technicalFailure = incident` is refused under `orderInvariant` (`unclaimed`) | admission, and that no queued write carries the flag |
| `MultiInstance.behaveBody` binds the counters in the body's scope occurrence | the list is empty but under `cibLocals`, refused under `orderInvariant` | admission |
| `Work.enterLocal` binds the inputs in the scope occurrence of an instance that is its own frame | it binds nothing: a looping Activity's own input mappings are refused under the standards loop binding (`multiInstance.mappings`), the only binding `orderInvariant` admits | admission: `Laws.AdmissionRegistry.loopInputs_of_admit`, then `Upkept.bindsNothing` |
| `State.dropTransients` deletes at commit the names a writer marked as held by the transaction alone (`Writer.transients`) | no site marks one: an input's marks are rejected (`TransientMark`, R-41) | that no queued write carries a mark, as in the first row |

The table is the census of every site that sets `State.variables` (2026-12-23): the others log their change, enter a new scope occurrence, remove one, or rename. The third row first read "no condition's home lies in or below it", a placement fact, and with it that Q3 needs P1. **It does not** (2026-12-23): I had looked at who reads the scope occurrence before asking whether anything is ever written there. Admission run on 24 decodable programs agrees: a loop with an own input mapping is refused, the same loop without one and the same mapping without a loop are admitted. The placement claim was checked too and holds, but nothing rests on it now: 317,390 sightings of a condition while such a scope occurrence stands, none inside it (192 loop models, 1,152 orders); the control that takes any scope occurrence fails. The generated shapes of the earlier runs hold no state with both, so they said nothing here. The same loop models hold 3,014 sightings of a Conditional boundary on a loop's body, the gap named above, and every arm of the invariant holds there.

**Decided: the four features' `write` fields stay wide.** That no queued write carries `offered := false`, or a mark in `transients`, would have been a premise on every feature that queues a write. The walk reads each producer's own writer instead, and carries the fact for the queue (`Sorts`). Only `MultiInstanceOps.write` is narrowed, to what a body does.

## Q3, fifth step: conditions evaluated a unit later (2026-12-23)

**The statement was false.** `AccurateBeside`, and the premise of `K5bAlong.fine_beside`, say that between units every open Conditional item is accurate or withdrawn by a queued fire. An item opened in one unit and first evaluated in a later one is neither. The sites that open a Conditional item are three, read off the kernel:

| Opened by | First evaluated by | In the same unit |
|---|---|---|
| a begin (`openBegun`, `openCatch`) | the same begin (`evaluateBegun`, `behaveCatch`) | yes, or an interrupting fire withdraws it |
| a Call, on the called process's Conditional starts (`Work.Call.invoke`) | the called start's begin (`Step.openInstance`, `evaluateRoot`) | no |
| the root's start (`openRootStart`) | the start's begin (`evaluateRoot`) | no, where the start stands as its `asyncBefore` job: across commands |

**The root's case was a race on an admitted program**, now refused: `flow.concurrentInterference`, `Laws.Flow.DefersArming`, the fourth clause of `Laws.Flow.Apart`. An unevaluated item is fired by a write of any name, and admission holds a write only against conditions that read its name. In the invariant this case is therefore gone.

**The called case stays and is harmless as far as searched.** Up to three units are offered beside such an item (loops of Calls, several thousand orders, none different). The invariant gets one more arm:

- *Unstarted*: the item stands on a start of a called root whose own start is still queued.

`fine_beside` needs no change, since its `Fine` is a parameter: it is now *accurate or unstarted*. What changes is its use. `co_offer` needs an item both units offer to be accurate, so for an unstarted item the pair has to show that at most one of the two offers it. A write reaches a called root's condition only if the called root owns the variable (`inSubtree` does not leave a called root), and the called start's own unit reads those variables, so the pair needs "the other unit writes nothing in that called root" in any case, for the read. That is placement (P1, Q4), not a new fact about producers. **Not proved.**

**Writes a raise carries.** A caught raise takes its unoffered writes into its queued signal (`State.carryUnoffered`), which would leave a condition owed a write that no log holds. In stage one no raise has any: catch variables, a worker's Error variables and an external task's error definitions are each refused under `orderInvariant`. The lane has to read that off admission, as it does for `offered` and `transients`.

**Proved** (`Accuracy.lean`, standard axioms): `evaluateItems_settle`, a first evaluation leaves accurate everything it evaluates and everything that was accurate, repeated items included; `begun_settles`, what `Hooks.evaluateBegun` leaves: every condition accurate or withdrawn, but the begun occurrence's own (`behaveCatch` evaluates it next) and what an interrupted begin opened; `root_settles` and `catch_settles`, the same for `Hooks.evaluateRoot` and `Hooks.behaveCatch`. Their premise `Listed` (every condition in the scope occurrence stands alone on one of its Event Sub-Process starts) is a fact about what `openStarts` opens, Subscriptions' own. `interrupted_struck`: what an interrupted begin opened is withdrawn by the firing that interrupts it, since a firing from outside can only interrupt by removing a region around the host. `written_settles`: after a unit's conclusion, which empties the log and offers what no stage offered, every condition is accurate or withdrawn, which is the invariant between units.

**Premises of these still to discharge**, each about the running begin's own unit: `Listed`, and `EnteredFor` (the scope occurrence a begin entered lies right below its host's and is owned by the host), which the entering hooks produce. The second is there: `EnteredFor.of_entered`, from `Laws.Step.ScopeEntered`, which `HookContract.enterSubProcess` concludes and `Opens` carries. The first needs two facts besides `openStarts`' own body:

- *Element identifiers are unique*, so that two Event Sub-Processes have two start Events: `starts_apart`, from `Laws.Admission.Flow.ids_of_references` and `Laws.Admission.Scopes.membership_nodup`. The second is new: admission let a called process list a child twice, which would have opened its start twice, although the specification already promised to refuse a repeated entry. No source reads to such a program.
- *A scope occurrence a begin has just entered holds no open item*: `Fresh.lean`, `enterSubProcess_empty`, proved of `Feature.Scopes.enterSubProcess` from what `WellFormed` already says (every item lies in a scope occurrence that stands, and an entered one's key was never issued). **No contract change**: the lane reads it off the concrete hook, as `Kernel.Proofs.Cancellation.Registered` does, so the conjunct considered earlier is not needed. It could not have gone into `ScopeEntered`, which the behaviour also takes, after the opening. `enterCalled_empty` is the same for a called root, `initial_empty` for the instance's, whose state is new. Measured first: 28,123 openings, all empty, and the control (the enclosing scope occurrence) is not.

`openStarts_listed` then gives `Listed` after the opening.

**The begin, with "doomed" made concrete** (2026-12-23). `Removes` is the reading of a firing's withdrawal the between-units form left open, and `taken_iff` proves that a withdrawal removes exactly the items its region names, read off the scope occurrences and the item's place, so no evaluation changes it (`DoomedHere.moved`). `offerBeside_launched`: what an offer answers as fired stands queued and is none it was told to skip. With these `begun_upkept` states what `Hooks.evaluateBegun` leaves without a loose case: every condition is accurate, doomed by a queued firing, or a catch's own item where nothing interrupted the begin, which `behaveCatch` evaluates next. Its premises are the begin's own facts (above) and that a catch enters no scope occurrence.

**The firing** (2026-12-23). A firing can remove the item of another queued firing, and then whatever only that other one would have removed must go as well, or it stays stale with nothing left to remove it. `Taken.covers` proves that it does: a firing withdraws whatever the firings it withdraws would have. `fired_leaves` is the consequence: after the popped firing's withdrawal every condition left is accurate, or doomed by a firing still queued whose item stands. Both take three facts about where items hang (`Hosts`): an occurrence that carries boundaries or arms has no condition of its own, none carries both, and the owner of a scope occurrence an interrupting Event Sub-Process start stands in owns no other. They were measured before they were proved (below): none is violated at 108,035 hosts and 3,163 such starts (537 admitted models, 288,571 states). The third was first stated of every occurrence, and all 314,191 owners seen agreed; read off the code it is false, since a Call owns its frame under `LocalValues.activityLocals` (`Feature.Work.enterInputs`) and its called root (`Feature.Work.Call.invoke`), and no model of the sample frames an Activity. The proof never needed the wider form. The same run saw 33,964 pairs where one open item's firing would withdraw another, but in none a third condition, so for the covering itself only the proof speaks.

`taken_upkept` is the same for a take's offer (`Hooks.evaluateTaken`), and `openRoot_listed` gives the instance's own start its empty beginning.

**Where `Hosts` comes from.** Its first two facts follow from one clause about where items hang (`HungOn`: a boundary on an occurrence of an element that carries boundaries, an arm on one of an Event-Based Gateway) and from unique identifiers: `HungOn.bare`, `HungOn.unmixed`. `hungOn` proves it of every well-formed state: `Laws.State.SiteFits` now says of a boundary's and an arm's host what its element declares (`Laws.State.HangsOn`), which the four `subscribe` fields of `SubscriptionsOps` ask of the host they already name and only `openHost` establishes. No field, contract premise or producer is new, and a commit's renaming keeps it, since it keeps a host's element. Hub census: four retyped fields, one producer, no finding. The third needs that an occurrence enters once, and now holds of every reached state: `Kernel/Proofs/Concurrency/Sole.lean`, `EntersOnce` (an occurrence owns, besides a Call's called root, at most one scope occurrence, of its own element), carried through every input (`step_once`) and every schedule (`reaches_once`), and `owner_sole`. `hosts_of` puts the three together, so `fired_leaves` rests on nothing measured.

**The contract change this took** (adopted after the hub census; an earlier note here rejected it). The entry hooks `enterActivity`, `enterEvent`, `enterSubProcess` and `enterBody` are now given that their occurrence owns no scope occurrence yet (`Laws.Flow.OwnsNone`), and `EntrySource` records it. The earlier note called that a premise about other features' producers. It is not: `Laws.Step.Keeps` already proved it for both callers, `Phases.unowned` at a begin and `Phases.ownsListed` behind `Step.releaseHeld`'s own check, and dropped it before the entry. Step owes it, of an occurrence Step has just begun, as it already owed `enterBody` that no body runs and `behaveActivity` that no called root is owned. Census: no new field, no new producer, no changed vacuity fact, nine retyped fields. **What it rules out**: a feature that enters two scope occurrences of its own for one owner would have to revisit `EntrySource`; PLAN names none.

**The firing functions** (2026-12-23). `trigger_left` reads every site of `Feature.Subscriptions.trigger`: a firing that succeeds queues at most one write, closes its item or not, removes what `withdrawal` names, and otherwise takes steps that touch no condition (`Inert`), the interrupting Event Sub-Process start that clears its scope occurrence included (`Inert.clears`). A Signal thrown with `camunda:async` removes nothing and opens a delivery job. `fired_settles` gives the conclusion of `fired_leaves` for the state such a firing leaves. `trigger_settles` joins the two, and `stands_flow` proves that the registered hook that stands a job only opens one.

**The whole unit.** `fireItem_upkept` states it for `Step.fireItem`, whichever hook it hands the item to, for a firing popped off the queue and for an input's own. An Activity's firing withdraws nothing (`withdrawal_activity`); a loop instance's local values are written at once, and the unit owes them to every condition that reads them (`writeOutputs_upkept`, which holds of every use of Data's writer whose writes are offered). A write that is not offered (`Writer.offered = false`, a worker's variables on a failure that keeps its task) is outside it.

**A correction on the way.** `DoomedHere` first accepted any queued firing. A Signal thrown with `camunda:async` is queued as a firing but withdraws nothing (`scheduleDelivery`), so an item only such a firing "doomed" would have stayed stale. It now names a Condition's firing, the only one a contest counts (`resolveContests`).

**The commit** (2026-12-23). `Moves` says that a state holds the scope occurrences of another under new keys, and what a scope occurrence shows and where an item's home lies move with them (`Moves.visible`, `Moves.home`). A commit is such a move (`compact_moves`, from laws the kernel already has), so `commit_accurate` holds: a commit keeps every condition accurate. It takes two premises beyond the kernel's own: an occurrence owns one scope occurrence at most besides a called root, which `Kernel/Proofs/Concurrency/Sole.lean` proves of every reached state, and no variable is transient, which is read off the sites (none hands a mark on, `Writer.transients`) and not proved.

**The third case** (2026-12-23, found by the external review). The firing theorems first took two cases, accurate or doomed. The case of the fifth step, a called process's condition before its start has evaluated it, was missing, so their premise was false at reached states: a Call opens the starts (`Feature.Work.Call.invoke`) a unit before the called start's begin evaluates them. `Unstarted` names that begin, so no other unevaluated item passes, and `Settled`, accurate or doomed or not started, is now the one definition every theorem uses, from the begin to the commit, where nothing is queued and only accurate is left (`Settled.quiet`). Checked literally on parallel looping Calls: 4 admitted models, 3,468 orders, 205,742 sightings accurate, 20,808 not started, none outside the three cases; 14,916 of the not started ones stand beside two offered units, so the two-case form fails there. The earlier models offered one unit at most. The case has both ends: `Upkept.called` proves that what a Call opens is not started and nothing else (`openStarts_added`), and `Settled.begins` that popping a begin leaves only the conditions of its own scope occurrence to be evaluated, which `root_settles` does for an instance's start. Between the two, the lemmas for one unit carry it: evaluations (`Excused.moved`), firings, Data's writer, openings (`Upkept.added`).

### The wiring, record by record

A field of an operations record says what one state operation keeps. Filling a record with the lane's invariant beside `WellFormed` (`Carried`) shows which fields say less than their caller knows; each such field stays a named premise, so the list is proved complete for the record and nothing is assumed silently.

| Record | Fields | Hold as they stand | Say too little |
|---|---|---|---|
| `FlowOps` (`flow_carried`) | 5 | 5 | none |
| `StartsOps` (`starts_carried`), `JoinOps` (`join_carried`) | 1, 10 | all | none |
| `WorkOps` (`work_carried`) | 29 | 25 | `write`: a queued write may be hidden or transient. `raise`: it takes the unoffered writes along (`State.carryUnoffered`). `bind`: any locals, though admitted ones are empty. `enter`: the scope occurrence becomes the home of what hangs on its owner, and the field does not say that nothing there is evaluated yet |
| `MultiInstanceOps` (`multiInstance_carried`) | 22 | 18 | `write` and `bind` as Work's; `enter`: as Work's where the body's own scope occurrence is entered, no premise for an instance's; `record`: that no occurrence owns an instance's scope occurrence, which `enterInstances` knows (it enters with `none`) and `Laws.State.Placed` does not say |
| `PropagationOps` (`propagation_carried`) | 21 | 15 | `write` and `carry` as Work's `write` and `raise`; `terminate`: see below. `failScope`, `disarm` and `rollBack` serve an Error exit's compensation and Cancel, which stage one excludes |

**A Terminate End clears with no firing queued.** It leaves the boundaries of the Sub-Process it empties, so a condition there that a firing inside excused would lose its excuse (`Carried.clearsQuiet` proves the clearing where no signal is queued). That state does not arise, and not because of admission: signal batches come before every token (`Step.enabledUnits`), and a Terminate End is reached by a token. At all 97,000 throws of two runs no signal was queued; the control, an Activity's begin, found queued ones 2,697 times. Models built for the bad state never showed it, the 68 that admission refuses included. So the fact is the scheduler's own (`TokenTaken` says it already) and has to reach `HookContract.arriveThrow`; Q3 does not come to depend on Q4's pairs. A throw begun by its own `asyncBefore` job comes by a signal instead, but a Terminate End cannot carry one: admission refuses it (`job.asynchronous.event`; a plain End with the mark is admitted).

**The four cures proposed, none made as proposed** (the walk below replaced this route, and the external review found two of them too weak):

| Field | What its caller knows of its own value |
|---|---|
| `write` (also in the Subscriptions, Propagation and Multi-Instance records and `Phases.queueWrite`) | the writer is not transient, and is offered or the profile makes a technical failure an incident |
| `bind` | the occurrence is of a looping Activity, and without input mappings the locals are empty |
| `raise` | what the raise takes along: nothing was written since the input state, or the profile or the element's error definitions say otherwise |
| `enter` | when an Activity is entered, nothing hangs on it: `Step.begin` has just begun it, and items hang only on begun occurrences |

`enter` is shared with Events, for which "nothing hangs on it" is **false**: a catch opens its item before its frame (`eventEntry`). Run on 619 models (32,845 orders): at 108,674 entries of Activities, Sub-Processes and loop bodies nothing hangs on the occurrence, at 4,155 of 30,055 entries of Events the Event's own item does, never an evaluated condition; as a control, 5,282 behaviours find an evaluated one. So Events get a field of their own without the premise, and the lane reads off admission that an Event enters no frame (`event.inputOutput`).

**The interruption is one step.** `Upkept.interrupts` proves withdrawing the host's boundaries and clearing inside together: whatever a firing that goes would have withdrawn, the interruption takes too (`Taken.covers`), so nothing is left excused by a firing that is gone. `enterSubProcess_carried` puts it in the hook's form. Its premises (nothing hangs on the begun occurrence, the start's reservation holds no item, the interrupted scope occurrence's owner owns no other) held at all 24,499 entries of the run above, 513 of them triggered starts.

Not every record can be filled, and not every one has to be. `ScopesOps.disarm` alone breaks the invariant: disarming a host may take a firing whose withdrawal also covers what lies inside the host, and only the clearing after it takes that out. Only the whole hook keeps the invariant, so the hook is what gets proved. `Proofs/Step/Contract.lean` does this for Multi-Instance and Compensation already (`MultiInstanceKeeps`, `CompensationKeeps`: "an invariant whose feature record is not filled proves them of the hooks directly"); the same shape for Scopes, Propagation and Subscriptions adds no obligation to any other invariant or feature.

What is left of the 52 hook proofs of `registered_contract_of`, by the record each uses today:

| Route | Hooks |
|---|---|
| Multi-Instance's record, once the premises are settled | `enterBody`, `behaveBody`, `completeBody`, `instanceCompleted`, `instanceEnded` |
| Work's, Flow's and Data's records, once the four premises are settled | `enterActivity`, `behaveActivity`, `completeCall`, `completeUserTask`, `updateUserTask`, `effectResult`, `retryIncident`, `cancelIncidentProcess`, `triggerActivity`, `enterEvent`, `arriveLink`, `outflow`, `standBefore`, `writeOutputs`, `removeVariables` |
| Single theorems exist, to be put in the hook's form | `evaluateBegun`, `evaluateTaken`, `evaluateRoot`, `openBegun`, `openRoot`, `openCatch`, `trigger`, `written` |
| Proved of the whole hook | `enterSubProcess` (`enterSubProcess_carried`), `behaveSubProcess`, `completeScope` (Scopes) |
| Propagation's record, once its premises are settled | `arriveThrow`, `raise` |
| To prove of the whole hook | `behaveCatch`, `setJobRetries`, `leave` (Subscriptions) |
| Small records, filled | `arriveStart` (Starts), `arriveGateway` (Join) |
| Not looked at yet | `openTimers`, `cancelled` |
| Closed by what admission refuses | `listen`, `take` (execution listeners); Compensation's five (`Absence.lean`) |
| No obligation on the state | `startValues`, `writeFrame`, `writtenFrame`, `delivered`, `select`, `processListen` |

**The wiring does not go through `HookContract`** (2026-12-23, a correction). The plan was to fill the contract with the lane's invariant. That cannot give the theorem, and I had not asked it to: `Carried` accepted any condition that is not evaluated yet, so at a unit's end it did not say that each one opened had been evaluated. The form that says it (nothing awaited) makes four of the contract's clauses false, each for a reason that is right for the contract:

| Clause | Why it is false for the strong form |
|---|---|
| `openBegun`, `openCatch`, `openRoot` | they leave conditions unevaluated; the begin evaluates them two stages later |
| `BodyPhases.unqueue` | the signal taken off may be the firing, or the called start's begin, that excuses a condition; the unit's body then settles it |
| `BodyPhases.offered` | it marks any number of writes offered, without saying that they were |
| every field, `∀ ctx` | an arbitrary context evaluates arbitrarily; the lane has one evaluator, and an admitted condition reads variables only (`orderInvariant` refuses JUEL, and Simple Boolean reads neither clock nor issuer) |

Widening the contract with a second invariant for the stretch between two stages would put the lane's order of stages into every invariant's contract. It is not needed. The lane walks each kind of unit itself (begin, completion, firing, the other signals, a token, an idle scope occurrence, an offered join, an input, the conclusion), from the inversions `Kernel.Laws.Step` already has, with `WellFormed` from the contract as it stands. `Carried` takes what it awaits as a parameter, and every record and hook proved so far holds for any choice of it, nothing included: the proofs only hand the clause on. So the work done stands; what is new is the walk. What the unit's kind says (a throw runs with no signal queued) is then a fact of the walk and no premise of the contract: that change is dropped.

**What the queues hold (2026-12-23).** The walk needs seven facts beside `WellFormed`. Its first version took them as a premise, `reached`, over every state of an arbitrary `base` that the contract keeps. The external review showed that premise false for every such `base`: `queueWrite` keeps `base` for any writer, so a state with an unoffered write queued is one of them. So `Lane.schedules`, `Lane.moves` and `Lane.settle` said nothing at `4310fcb0c`. The facts now travel in the walk itself, from the real entry through every step, and no field of the shared contract says them: that would be a promise about other features' producers, a hub.

| Fact | Used by | State |
|---|---|---|
| K: no queued begin names a Terminate End, by its element, its reservation or its inner start, and no job whose run begins its element (`Reruns`: before it, or a compensation handler's) stands at one | the throw's begin, whose clearing would otherwise remove the signal that excuses a condition | carried (`Sorts.signals`, `Sorts.stood`) |
| C: what a queued completion or cancellation names holds no item that withdraws, and no later opening takes its key (`Endable`) | the completion and the cancellation, also the one a unit runs within itself (`Lane.absorbs`) | carried. Each producer names what has begun, or the reservation of the item just fired, which that item held alone (`endable_fired`); firing needs no premise of its own |
| W: every queued write is one a stage offers (`Writer.offered`) | the write | carried |
| F: every queued firing is a Conditional's or a broadcast Signal's | the firing | carried |
| G: no queued token is a begin | the token | carried |
| J: on an Activity or a Scope a condition's item hangs as its boundary alone, and no boundary hangs on a held occurrence (`Sorts.unhung`) | the release of a held Activity or Scope: when it leaves the held entry, no condition hangs on it (`unhung_condition`) | carried. An entry is held only where nothing hangs yet, and a boundary opens only on an occurrence that is not held. The first form, over every occurrence of a loop's instance, stood in `Standing` and is deleted |
| S: a start's item is an Event Sub-Process's of the program (`Sorts.starts`), and a Conditional one is alone among the starts of its element in its scope occurrence (`Sorts.single`) | the called start's begin, which finds its starts by element (`Findable`, from `Sorts.findable` and `WellFormed.startsPlaced`) | carried. Said of every start it is false: a Timer start's next cycle opens beside its failed run's job (843 cases in a search), so it is said of Conditional starts, 151,604 checks without a violation; the control that drops the word Conditional fails |

`Sorts` states them; `Upkept` holds it inside a unit, `Rests` between two, and the commit hands it to the next input (`commit_sorts`).

**`reached` is gone (2026-12-23).** What a unit still reads of the state it starts from is `Standing`. The closure no longer asks it of an arbitrary `base`: it carries any invariant that its own steps keep and that gives `Standing` (`Extras`), each part proved of the hooks apart from the lane.

| Fact in `Standing` | From | State |
|---|---|---|
| the owner of a scope occurrence a start stands in owns no other (`owners`); an occurrence owns one uncalled scope occurrence at most (`once`) | `EntersOnce` (`Kernel/Proofs/Concurrency/Sole.lean`) | proved of every reached state |
| no queued Cancel raise, no queued compensation, no queued readiness | `Absence.Free`, `Excluded` (`Kernel/Proofs/Concurrency`) | proved of every reached state |
| where a Scope begins or is released, the owner of that scope occurrence owns no other (`begins`, `taken`, `released`: `ScopeAlone`) | `EntersOnce`, and that no work lies in a frame (`Kernel/Proofs/Concurrency/Unframed.lean`) | proved of every reached state |
| a held occurrence is begun (`held`) | `Kernel/Proofs/Concurrency/Held.lean` (`held_contract`), an obligation K5a had left to the registered hooks | proved of every reached state |

The third row replaces `SoleScopes`, that every uncalled scope occurrence is its owner's only one. **That was false**: a Call with inputs owns its frame and its called root, as the comment at `Taken.covers` already said. A theorem that assumes it says nothing of such a model. `standing_of` derives `Standing` from the invariants, and `beside_extras` gives the closure its instance for the registered hooks, with no premise left. The nesting of row P1 is not needed: that no work lies in a frame says enough.

What the walk still needs of admission for these facts: `Admits.unmarked`, no Terminate End stands as a job (`job.asynchronous.event`).

A release needs no further fact: an item of its own on a held Activity or Scope is ruled out by `WellFormed` (`scope_itemless`, `activity_conditionless`). A root start that stands as its job while a Conditional handler of the root is unevaluated would break the invariant between units; `tracks-c` refuses that shape since `db9fcc42d`, and this branch gets the refusal with the merge.

**Proved of the walk**: firing, completion with its continuations, commit, and the begin of an Activity, a Gateway, a Link, a start Event, a catch, a Scope, a loop body and a throw, joined in `begin_upkept`, the release of a held occurrence (`releaseHeld_upkept`), and the whole unit of a queued signal, whichever it is (`Lane.signal`): in stage one a raise only queues, drops held entries and marks the draft (`raise_untouched`). `Standing` lists what a unit reads of the state it starts from. On top of these: a token's arrival, an idle scope occurrence, an offered join and the end of any unit (`Lane.unit`), joined in one closure step (`Lane.step`); every input of a running instance (`Lane.input`) and a new instance's start (`Lane.began`); the induction along every schedule (`Lane.schedules`) and along `Step.settle` (`Lane.settle`); and the commit, which hands the next input a settled state and `Sorts` (`Lane.commits`). **The walk covers every step (2026-12-23), under `Extras` and the premises on admission** (`Admits`, `Raises`, `Idles`, `Concludes`, `Inputs`, `Roots`, and that no variable is transient). The premises are discharged from `admit` in `wired_input`. `Admits.unstood` speaks of the program's own called processes since the external review showed that it excluded a legal root start. `Inputs.timeless` is one of those: moving the clock changes no condition, since an admitted condition is a Simple Boolean, which reads variables alone. The hooks were proved directly; the ghost state planned earlier was not needed.

**The external review of the shared changes (2026-12-23, at `4ba036255`)** holds the package and separates it. Checked against the code; adopted:

| Change | Decision |
|---|---|
| `write`, the two `bind`s, `Placed` | shared narrowings, each in its owner's vocabulary: Work alone has the incident alternative, and its `localWrites` queues an unoffered write too (`Feature/Work.lean:672`); Work's bind needs the program's Activity, Multi-Instance's binds counters |
| `leave` | no contract premise. It disarms the host and can take the firing that excuses an item still inside. The walk of a completion carries an exception for exactly what its removal takes |
| `terminates`, a throw's quiet | no contract premise. The walk of the unit that reaches the Terminate branch; a queued begin of a Terminate End has to be excluded on reached states, from the concrete producers |
| `enter` | no premise "nothing hangs on it" for every opener: a release re-enters an Activity that is not fresh. The walk awaits the host's items there |
| `raise` | the outstanding writes at the call are empty; "unchanged since the input" is too weak |

Each cure has to be a fact the one caller knows of its own value; a fact about other features' producers would be a hub (form 4) and stops the design. The shared contract is changed once, after every record has been read this way.

**The searches behind this were blind.** No generated shape marks anything `asyncBefore`, and the schedule oracle's command search never runs a job.

