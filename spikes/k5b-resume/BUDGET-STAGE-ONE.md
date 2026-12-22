# K5b stage one: budget draft for review (2026-12-22)

**Not approved and not yet reviewed.** It replaces every earlier K5b figure once the reviewer has challenged it and the owner has decided.

Stage one proves settle agreement (P6) for every admitted program in which no element compensates (`Laws.Flow.Compensates`: a Compensation throw, a Cancel End, or any raise where the profile compensates on an Error exit). The premise stands in the theorem; admission stays as it is. Stage two, compensation and Cancel, is **not priced** and not in any figure below.

Unit: raw agent wall-clock hours for work still to do.

## Total

| Part | Low | Middle | High |
|---|---:|---:|---:|
| Proof rows | 104 | 200 | 295 |
| Rework reserve, 40-60% of the proof rows | 42 | 100 | 177 |
| Landing rows | 19 | 41 | 62 |
| **Total** | **165** | **340** | **534** |

- **Critical path**, without the reserve: 72-202 h through Q1, Q3, Q2, Q4, Q9, Q11, L2, L6. More agents do not shorten it.
- With the first review's reserve of 25-40% the total is 149-475 h, middle 305 h. This draft takes the later, higher one.
- Sums and path are calculated from the table, not added by hand.

## Rows

"Measured" means a slice of the same kind of work was timed. "Compared" means a finished piece of the same shape was timed. Everything else is **unmeasured**.

| Row | Hours | Needs | What has to be true at the end | Basis | Change for stage one |
|---|---:|---|---|---|---|
| Q1 | 1-3 | | every unit kind, footprint and older obligation is on one list, kept or superseded | unmeasured | none |
| S1 | 3-12 | | the public statements are restated on today's kernel | unmeasured | carries the premise |
| S2 | 1-4 | S1 | the capacity limits are part of the relation | measured in part; `journal_count` open | none |
| S3 | 2-6 | S1, S2, Q1 | the relation admits exactly the steps the kernel takes (#415) | measured in part | none |
| S4 | 0.75-3 | S3 | the abstract induction, on its corrected domain | measured (abstract part) | none |
| S5 | 0.25-1.3 | S3, S4 | the commit does not see the order | measured in part | none |
| P | 8-20 | | work lies in the scope occurrence its element belongs to | compared with `PlacedLane` (at most 13.5 h elapsed; effort unknown). Its additions are unmeasured: the source for flow-continued work, two producers in Propagation, the inner start, `CalledBinds` | replaces the placement and field rows of the old Q4 (10.3-24.5 h) |
| N | 1.5-5 | S1, S3 | no readiness is queued, and the run's opening gives the premises | unmeasured; the absence of compensation is proved (`Absence.lean`) | new |
| Q3 | 27-61 | Q1 | every hook keeps its promises for the real lists of offers and listeners, stale Conditional items included | measured in part; the accuracy invariant's general proof (10-22 h of it) is unmeasured | no credit taken for compensation's hooks |
| Q2 | 3.4-12.3 | Q3, L4 | what each unit kind owes, with its cover | measured on 2 of about 20 kinds | three compensation kinds fewer |
| Q4 | 15.5-48.5 | Q2, Q3, P, S1 | units offered together touch separate parts of the state | unmeasured | without placement, compensation contexts and readiness |
| Q5 | 3.5-13.5 | Q2, S4 | completions of one loop commute as a group | measured at one witness | without compensation's three-step square |
| Q12 | 2.5-7.5 | Q3 | the hook contracts carried over from K5a hold | measured on one contract | without the readiness contract |
| Q6 | 6-11.5 | S3, Q2, Q12 | a unit's whole step establishes what the next needs | measured on slices | none |
| Q7 | 1.5-5.7 | Q2, Q6 | a loop's own finish step commutes with other work | measured in part | none |
| Q9 | 12-35 | Q3, Q4 | a removal never takes work another pending batch queued (#393) | unmeasured beyond the smallest remover | Cancel is out; no credit taken |
| Q10 | 3-14 | Q4, S3 | no invariant check depends on the order | measured on three sites | none |
| Q13 | 10-26 | Q4, Q6 | K5a's remainder, `rerootParted` among it | unmeasured | none |
| Q8 | 0 | | compensation readiness against a handler's begin | | stage two |
| Q11 | 2-6 | all rows above | the main theorem for stage one | unmeasured | none |

| Landing row | Hours | Needs |
|---|---:|---|
| L1 port the older draft's surviving lemmas | 0.5-2 | Q1 |
| L4 `Compact` in `WellFormed` | 0.5-1.5 | |
| L5 split files at the line ceiling | 2-6 | L4, Q3 |
| L7 rebase upkeep | 1.5-4 | |
| L8 footprint and queuing guards | 1-4 | Q3 |
| L10 place `hostCatch?` | 0.25-1 | Q6 |
| L2 guard pass over the proofs | 5-20 | Q11 |
| L3 witnesses as runner scenarios | 2-6 | Q11 |
| L9 audit against the statement constraints | 0.5-1.5 | Q11 |
| L6 combined review, corrections, hosted lanes | 6-16 | all landing rows |

## What the evidence says about the figures

- **Unit prices have run high.** In stage C every measured item took 3-27% of its raw price; K5a took about 11 h of wall clock against 26-38 active hours; K5b's own single lemmas took 5-40% of theirs ([PLAN](../../docs/PLAN.md#landed-stages)). The rows take no discount for it, because those items had their premises.
- **Wrong premises are the real cost.** Whole remainders grew two- to threefold once their premises were examined. Placement statements were refuted repeatedly from 2026-12-20 to 2026-12-22, by reviews and by our own tests ([ledger](../../docs/kernel/k5b/REVIEW-MISSES-LEDGER.md)). The reserve is for this and is a judgment, not a measurement.
- **Three rows carry the risk:** Q3 (27-61 h), Q4 (15.5-48.5 h) and Q9 (12-35 h). None has a finished comparison.

## Recommendation

Approve the first part only: **Q1, S1-S5, P, N, L4, Q3 and Q12, 48-124 h, with the reserve 66-199 h, middle 129 h.** Then reprice.

- It ends the two largest unknowns that need no other row: placement and hook soundness. Q4 and Q9 rest on both.
- Its results stay useful if a later row fails: stated relations, a placement invariant, one soundness law per hook.
- Approving the whole figure now would approve Q4 and Q9 on guesses.

Order inside it: P first, since its design is settled and it is the only row with a comparison; then Q3, beginning with the two concurrent writers of one Conditional item, the case that refuted its last design.

## Stop and reprice when

- a row passes its high end;
- a proof needs a fact about another feature's producers (hub census first);
- a reachable pair of units fits no proof case;
- executable hook code has to change after Q3's fills began.

## Not in the figure

- Stage two: compensation and Cancel, with six open points in the [README](README.md).
- Q10b, the discharge of invariant checks no other unit can influence: 8-32 h, its own row after K5b.
- Kernel changes that should wait until after K5b, since each breaks the footprints it touches: #337, #383, and the after-K5b rows of the task list.
