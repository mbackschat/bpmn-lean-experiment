# K5b stage one: budget draft (2026-12-23, fourth version)

**Provisional.** The first review (2026-12-22) found wrong dependencies and asked for two short trials before the owner decides. Both have run and are reviewed ([results](README.md#trials-t1-and-t2-2026-12-23)): T1 passes, and T2's open point, the mixed offer, has been proved since, failing offers included. The reviewer does not object to this version as provisional; the trials do not prove that the invariant is kept, nor any square of two units.

Stage one proves settle agreement (P6) for every admitted program under `orderInvariant` in which no element compensates (`Laws.Flow.Compensates`: a Compensation throw, a Cancel End, or any raise where the profile compensates on an Error exit). It covers successful and failing attempts alike. The premise stands in the theorem; admission stays as it is. Stage two, compensation and Cancel End, is **not priced** and not in any figure below.

Unit: raw agent wall-clock hours for work still to do.

## Before a decision: two trials

Results: T1's proofs took about 13 minutes, T2's about 40, the mixed offer the review asked for included. Two rows change: P1 6-15 to 3-10 h (the scope occurrences' half is proved, the work's half and the wiring are not) and P2 2-5 to 1-4 h (the search and the caught raise are proved). Q3 keeps its price, though part of it is proved, because the invariant's preservation is unmeasured. Q3 is not split: it takes only one unit's own facts, and that two units change different items is discharged in Q4. No other row was tested, and none is discounted for the trials' speed.

Each has a stop box of 3 h and stops at the first premise that belongs to another feature. Comparable K5b trials took 35 to 110 minutes.

| Trial | Question | Passes when |
|---|---|---|
| T1, placement | Can the frame carry the split of scope occurrences, and does the boundary a search finds still know its place? | The split survives `enterScope`, with the condition that the entered element is its owner's or its loop's; the owner's life, a raise caught by its host and one real search are covered. Negative controls: element `G` entered under `G` with owner `W` (`anchor23.bpmn`), and `G` entered below its own instance with the loop's body at the root as owner, are refused. |
| T2, accuracy | Is a stale Conditional item always withdrawn before anyone offers it a value? | Proved from S3's relation for both fixed pick policies, the default and `choose`, or the missing lemma is named; a fact needed from Q4 or Q9 splits Q3. One registered square of two writers of the same item closes, with a changed value; a stale item and a suppressed firing make it fail. |

They test the two assumptions most rows rest on. If T2 needs that units offered together are separate, Q3's last part moves behind Q4. Q2 and Q4 may then take only local laws of Q3 with their premises written out, and each premise is discharged on reachable states after its provider and before Q11; otherwise the table has a cycle.

## Total, for planning only

| Part | Low | Middle | High |
|---|---:|---:|---:|
| Proof rows | 101 | 196 | 291 |
| Rework reserve, 40-60% of the proof rows, a judgment | 40 | 98 | 175 |
| Landing rows | 19 | 41 | 62 |
| **Total** | **160** | **335** | **528** |

Critical path without the reserve: 83-241 h, through S1, S2, S3, Q3, Q2, Q13a, Q4, Q9, Q11, L5, L2, L6. More agents do not shorten it. Sums and path are calculated from the table. One obligation may move: that earlier signals leave a withdrawing fire effective is priced in Q3; if its proof needs hidden tails, it becomes its own row between Q9 and Q11, and the path grows.

## First release: 40-107 h, no reserve

**Approved by the owner on 2026-12-23, with a cap of 107 agent hours and a new price for the rest afterwards.** Started 2026-12-23. Hours spent are recorded here per row when it closes.

| Row | Closed | Spent, by commit times | Result |
|---|---|---:|---|
| S1 | 2026-12-23, corrected after its review and cleared by it | about 0.5 h | `Laws/Step/Opening.lean`, `Proofs/Concurrency/Agreement.lean`: `ClosuresAgree` is the goal; whole inputs and whole histories follow from it (proved) |
| S2 | 2026-12-23 | about 0.2 h | `Metered.lean`, `MeteredRuns.lean`, `Answers.lean`: `Step.step` answers exactly as the metered relation's own schedule (`step_answers`). `journal_count` is not needed: the statement contains the fuel claim, which Q11 must prove. `MeteredRuns.lean` leaves guard 6 and 9 findings to L2 |
| S3 | 2026-12-23 | about 0.4 h | `Schedules.lean`, `Contained.lean`, `Reduction.lean`: one schedule (`general`) contains the kernel's order and every order of the enabled units, under the contracts the hooks already keep, and its agreement alone gives the public statement (`closuresAgree_of_general`). What is left of stage one is `GeneralAgrees` |
| Q1 | 2026-12-23 | about 0.5 h | [INVENTORY.md](INVENTORY.md): stage one runs 15 kinds of unit, of 407 older obligations 226 are still needed and 70 undecided, and 111 older lemmas could be ported |
| N1 | 2026-12-23 | about 0.3 h with N2's reading | `Laws.Step.conclude_ready`, `Schedules.conclude_unready`: a readiness is queued only where its run stands. The frame `QueuedFrom` now keeps queued entries, not keys alone; no feature's proof changed |
| N2 | 2026-12-23 | about 0.3 h | `Absence.lean`, `Excluded.lean`: every input's opening state and every point any schedule reaches holds no compensation run, trigger, Cancel raise or readiness (`excluded_opening`, `excluded_reaches`) |
| P1, not closed | 2026-12-23 | about 1.2 h of agent time in two hand-backs | the level lane's 159 theorems and `LevelLane.nests`; open: the producers' ten premises, the record instances, and B and C of the README's P1 section |
| Q3, reopened | called closed by the root on 2026-12-24, reopened by the external review the same day; repaired, and cleared by the review at `986ba453a` | 26.3 h of clock time from 03:36 on 2026-12-23 to 05:50 on 2026-12-24, by commit times, pauses, reviews and the landings on `tracks-c` included; 20.4 h without the three gaps of more than an hour. The accuracy half took about 19 h of it, the footprint half about 7 h | both halves are proved, the second after a repair ([README](README.md#q3-what-is-proved-and-what-is-open-2026-12-24)): no condition is stale where two units are offered, along every schedule; and what each hook reads, writes and does when it fails, covered by Flow's accounts. The facts of the state each hook starts from were checked on runs and are owed by Q2; the link from a queued firing to its writer (`FinishDisarms`) is owed by Q4 |
| Outside the rows | 2026-12-23 | about 0.5 h, without its gate | a defect the review of S1 found in admission: a loop whose finish may end the boundary its own output fires is refused (`1341ed13b`) |

Rows Q1, S1, S2, S3, N1, N2, L1, P1, P2 and Q3, of which S1, S2, S3 and Q3 are the critical path's first 33-83 h. Q3 begins with its unmeasured part, that the relation keeps the accuracy invariant. The release ends when Q3 closes, at 107 h, or at a stop condition below, whichever comes first; then the rest is repriced from what was measured. **It ends with Q3's closing, which stood on 2026-12-24 after about 30 h of its 107 and was reopened by the external review an hour later; the repair counts against the same cap.** L1, P1 and P2 are not closed: Q3 turned out to need none of them whole (L1's lemmas were ported where a proof used them), and what is left of P1 and P2 is Q4's. Q4 and Q9, the other two rows that carry the risk, are not released: both need Q3, and neither has a finished comparison.

## The rest, repriced on 2026-12-24: withdrawn

**Withdrawn on 2026-12-24, hours after it was written, and never decided.** It rests on row R, the looser relation, which the external review refuted with two admitted programs ([footprint README](../k5b-footprint/README.md)). The relation that replaces it exchanges whole stretches of tokens and idle checks, so part of the old Q9 comes back and the figures for R, Q4 and every total below are too low. The recommendation also left out L4, which Q2 needs. A new price follows once that exchange is measured. The text below is kept for the record.

The first release closed its critical rows after about 30 h of its 107. The three measurements named for this price are taken ([footprint README](../k5b-footprint/README.md)). The figures below replace the rows of the same name in the table further down.

| Part, still to do | Low | Middle | High |
|---|---:|---:|---:|
| Proof rows | 64 | 135 | 206 |
| Landing rows, unchanged | 19 | 41 | 62 |
| **Without a reserve** | **83** | **175** | **268** |
| Rework reserve, 40-60% of the proof rows, a judgment | 26 | 67 | 123 |
| **Total** | **109** | **243** | **391** |

The same rows cost 64-199 h in the first table, so the measurements moved work between rows and did not make the rest cheaper.

| Row | Was | Is | Why |
|---|---:|---:|---|
| Q2 | 3.6-12.8 | 6.5-25 | Q3 left it more than was priced: about 30 facts of the state each hook starts from, and seven classes of unit with accounts of their own. A plain unit took about 8 minutes and a pair of them 3; the classes, `Step.begin` as the sequence of its hooks, and an end that queues signals (300-500 lines, estimated) are unmeasured |
| Q9 | 12-35 | gone | replaced by row R and a part of Q4 |
| R, new: the looser relation | | 5-16 | the rules for signals and tokens are proved (152 lines, a few minutes); the idle check's rule, a token beside a queued signal, the loop's finish and the join to the induction are unmeasured |
| Q4 | 15.5-48.5 | 19.5-61.5 | plus 3-10 for separating all active work of two strands and not only units offered together, and 1-3 for a loop's finish beside a firing. Its core, from admission to separate parts of the state, is still unmeasured |
| P1, P2 | 4-14 | 3-13 | what is left of them; Q4 needs both |

Unchanged: Q13a, S4, S5, Q5, Q12, Q6, Q7, Q10, Q13b, Q11.

**How far to trust it.** The closed rows cost 28.5 h against 35.5-91 h: the small ones about a quarter of their low end, Q3 its low end. Q3 is the only closed row of Q4's kind, and twelve of its premises proved false on the way. Q4 is the row most likely to break the plan, as the external review also said.

**Recommended second release: Q2, R, S4, P1, P2, Q13a and Q4, 39-133 h, with a cap of 90 h and no reserve.** R comes first, since Q4's statement depends on it, then one pair whose parts are separate by admission alone, as Q4's trial, before the rest of Q2 is filled. The remaining rows are repriced when Q4 closes. The stop conditions below stand. **This needs the owner's approval; nothing of it has begun beyond the measurements.**

## The external review's forecast (2026-12-23)

Remaining agent wall-clock hours at `40b413368`, low / middle / high. The reviewer calls every figure an unmeasured scenario, with low confidence in the numbers and moderate confidence in the order of the risks, and had seen the figures above.

| Work | Low | Middle | High |
|---|---:|---:|---:|
| Q3, without P1 | 10 | 23 | 45 |
| Q4 | 16 | 36 | 66 |
| Q9 | 9 | 22 | 44 |
| Other proof work, placement included | 16 | 42 | 90 |
| Landing, review and hosted work | 13 | 28 | 55 |
| Rework across rows | 8 | 25 | 60 |
| **Total remaining** | **72** | **176** | **360** |

It takes 335 h as a defensible downside, not as the expected value, expects Q4 to break the plan first, and advises against releasing the whole stage now. The release's limits stand: 107 h, no reserve, and the stop conditions below; nothing here extends them. The rest is repriced when Q3 closes, from three measurements the review names: a mixed offer of two units under the general schedule in both orders, a removal with a queued descendant, and a loop finish if one is reachable, each with the building of its premises and not only their use.

## Rows

"Measured" means a slice of the same kind of work was timed. Everything else is **unmeasured**.

| Row | Hours | Needs | What has to be true at the end | Basis |
|---|---:|---|---|---|
| Q1 | 1-3 | | an inventory: every unit kind, footprint and older obligation, kept or superseded | unmeasured |
| S1 | 3-12 | | the public statements on today's kernel, restricted to admitted `orderInvariant` attempts, for commit and failure | unmeasured |
| S2 | 1-4 | S1 | the capacity limits are part of the relation | measured in part; `journal_count` open |
| S3 | 2-6 | S1, S2 | the general relation admits exactly the steps the kernel takes (#415) | measured in part |
| S4 | 0.75-3 | S3 | the abstract induction, on its corrected domain | measured (abstract part) |
| S5 | 0.25-1.3 | S3, S4 | the commit does not see the order, retained records included | measured in part |
| N1 | 0.5-2 | S1 | no readiness is queued by a successful transfer, masked tails included | unmeasured |
| N2 | 1-3 | S3, N1 | the stage's exclusions hold from the opening through every prefix and stopped attempt, handler jobs and compensation continuations included | unmeasured; the absence of runs and triggers is proved (`Absence.lean`) |
| P1 | 3-10 | | the frame keeps the level of work and of scope occurrences, through removals and renaming | scope occurrences proved (T1), work and wiring unmeasured. `PlacedLane`, of the same shape, took 13.5 h between its first and last commit; that is a comparison of scale, neither effort nor an upper bound |
| P2 | 1-4 | P1, S3, N2 | placement holds on the relation, at real searches and openings | search and caught raise proved from P1's clauses (T1), openings unmeasured |
| Q3 | 27-61 | S3, L1 | every hook keeps its promises (the draft's `HookSound`: what it reads and writes, how it fails, and that Flow's accounts cover it) for the real lists of offers and listeners, and no pair of units meets a stale Conditional item | **closed 2026-12-24**, cleared by the external review: about 26 h before it, the two repairs not timed. The accuracy half took about 19 h, against 10-22 h in the first draft of this table; the footprint half about 7 h, against 12-27 h from a sample of 2026-12-21. Twelve premises of the footprint half were false at reached states and were found only after it was first called proved, five of them by two external reviews. The draft's idle clause and its placement clause are replaced, not proved ([README](../k5b-footprint/README.md)) |
| Q2 | 3.6-12.8 | Q3, L4, N2 | what each unit kind owes, with its cover | measured on 2 kinds; without the two compensation signals (`compensate`, `compensationReady`) |
| Q13a | 4-14 | S3, Q2 | an item that gets a new lineage parts from every other (`Birth.Valid.rerootParted`) | unmeasured; split from Q13 |
| Q4 | 15.5-48.5 | Q2, Q3, Q13a, P2, N2, S1 | units offered together touch separate parts of the state, and change different Conditional items | unmeasured |
| Q5 | 3.5-13.5 | Q2, S4, N2 | completions of one loop commute as a group, common tails included, under whatever key they run: an automatic loop is counted by idle checks, not by queued completions | measured at one witness, with queued completions; the idle checks' group is unmeasured. Without compensation's three-step square |
| Q12 | 3-9 | Q3 | the hook contracts carried over from K5a hold | measured on one contract |
| Q6 | 6-11.5 | S3, Q2, Q12 | a unit's whole step establishes what the next needs | measured on slices |
| Q7 | 1.5-5.7 | Q2, Q6 | a loop's own finish step commutes with other work; its survival links use one unit's cover, not Q4 | measured in part |
| Q9 | 12-35 | Q3, Q4 | a removal never takes work another pending batch queued, within one unit and for hidden tails too (#393) | unmeasured beyond the smallest remover; no credit for Cancel End |
| Q10 | 3-14 | Q4, S3 | no invariant check depends on the order | measured on three sites |
| Q13b | 6-12 | Q4, Q6 | K5a's other remainder | unmeasured |
| Q11 | 2-6 | all rows above | the main theorem for stage one | unmeasured |

| Landing row | Hours | Needs |
|---|---:|---|
| L1 port the older draft's surviving lemmas, before Q3's fills use them | 0.5-2 | Q1 |
| L4 `Compact` in `WellFormed` | 0.5-1.5 | |
| L5 split files at the line ceiling | 2-6 | L4, Q11 |
| L7 rebase upkeep | 1.5-4 | |
| L8 footprint and queuing guards | 1-4 | Q3 |
| L10 place `hostCatch?` | 0.25-1 | Q6 |
| L2 guard pass, after the last proof, port and split | 5-20 | Q11, L5, L10 |
| L3 witnesses as runner scenarios | 2-6 | Q11 |
| L9 audit against the statement constraints | 0.5-1.5 | Q11 |
| L6 combined review, corrections, hosted lanes | 6-16 | all other landing rows |

Before Q3's fills begin: the kernel's hook code is frozen and the behaviour-neutral Data gate is decided.

**An executable check changed after Q3's fills began (2026-12-23), so a stop condition was weighed.** Checking a premise of the accuracy proof exposed two units no proof case covers: two held occurrences of one handler, released by one write, were admitted although their order shows. That is the condition "a reachable pair of units fits no proof case". The pair is now refused, on `tracks-c` as well, so it is no longer reachable, and work went on. Admission changed, no hook did.

## What leaves the old Q4, and what does not

The baseline outside placement and compensation contexts was 18-54 h. Three items leave it, together 2.5-5.5 h: readiness without a trigger (0.5-2, to N1), `NestedKey` for the other scope-opening kinds (1-1.5, proved: every phase and writer keeps the row), and queued occurrences naming issued scope occurrences (1-2, `PlacedLane.issued` holds it). What stays: the ghost with `Kept`, `CalledOnce` (called names are unique, which `CalledBinds` does not say), exposure, held entries and releases, and the removal of attached items.

## What stage one does not remove

- **Retained records stay.** A program that only declares handlers retains records, a retained group record among them, without any run (`retained25.bpmn`, admitted, nothing compensates; no runtime group context is entered). `completed`, `retainedIn`, their removal, order and renaming stay in Q3, Q4, Q5 and S5. Only their use by a later compensation goes.
- **Cancelling stays.** Only the Cancel End is unreachable; `.cancel` of an occurrence is ordinary work.
- Q8, readiness against a handler's begin, goes once N1 and N2 hold.

## What the evidence says about the figures

- **Unit prices have run high.** In stage C every measured item took 3-27% of its raw price; K5a took about 11 h of wall clock against 26-38 active hours; K5b's own single lemmas took 5-40% of theirs ([PLAN](../../docs/PLAN.md#landed-stages)). The rows take no discount for it, because those items had their premises.
- **Wrong premises are the real cost.** Whole remainders grew two- to threefold once their premises were examined, and placement statements were refuted repeatedly from 2026-12-20 to 2026-12-22 ([ledger](../../docs/kernel/k5b/REVIEW-MISSES-LEDGER.md)).
- **Three rows carry the risk:** Q3, Q4 and Q9. None has a finished comparison.

## Stop and reprice when

- a trial fails, or needs a fact about another feature's producers (hub census first);
- a row passes its high end;
- a reachable pair of units fits no proof case;
- executable hook code has to change after Q3's fills began.

## Not in the figure

- Stage two, with six open points in the [README](README.md).
- Q10b, the discharge of invariant checks no other unit can influence: 8-32 h, its own row after K5b.
- Kernel changes that should wait until after K5b, since each breaks the footprints it touches: #337, #383, and the after-K5b rows of the task list.
