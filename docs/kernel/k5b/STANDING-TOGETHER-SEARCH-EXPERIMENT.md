# K5b search: what stands together between two steps (2027-01-01)

Question: does a statement about the **places** of pending work, instead of its history, survive at the models where the statements about merging lines of work fell (PF61, PF66 and PF67 of the [findings ledger](PILOT-FINDINGS-LEDGER.md))? This was a search on the TypeScript kernel under profile `bpmn-2.0.2`. It contains no Lean and proves nothing. The [opening record](README.md) owns K5b's status; [the second step](#the-second-step) ended without a proof, and none follows before the first release.

Marks: **measured** is read from hosted run 53061320173 or 53066672030, or from a short local run where the line says so. **Judged** is the author's reading. Unmarked figures are measured in the second hosted run. The scripts were written for this one task and are not retained in the repository, so this page describes what they held.

## Result

- **The statement was not refuted.** No accepted model broke it between two steps, in any order tried.
- **A proof needs a stronger form of it.** That form, below, was not refuted either.
- **No accepted model had two results.** 35,924 accepted generated models, drawn from 18,113 seeds, were run in ten orders each and compared by content. Another 13 models did not end within 600 steps and were not compared.
- **The bar for covered models is not met** (judged; see [the bar](#the-bar-for-covered-models)).

## The statement

A level is one scope occurrence. Its *tenants* are:

| Tenant | Place |
|---|---|
| a begun occurrence that is neither parked nor leaving | its element |
| an arrival parked at a join | its flow |
| a queued token | its flow |
| a queued begin that has reserved no occurrence | its element |

An occurrence is *leaving* when its cancellation is queued, or a completion that takes no flow. **Written form:** any two tenants of one level stand on places that `Beside` allows ([`Concurrent.lean`](../../../Kernel/Laws/Flow/Concurrent.lean)). Without the clause about leaving it is false: two arrivals of one join that is firing stand on places outside the table.

**Repaired form, which a proof by steps needs** (judged). The written form does not say where the token of a fired boundary Event comes from. In each of the two long family searches, over 800 models had a step whose new token had no origin among the tenants. The repaired form adds three things:

1. What is queued to occur is a tenant. So is an occurrence whose begin or completion is queued and that has not begun.
2. A boundary Event stands at the flows that leave it, not at the Event.
3. The host of an interrupting boundary Event is leaving as soon as the Event is queued to occur.

With all three, every new tenant of a level that already stood was at most two steps of `Beside` away from an old one, or came from the entry of an Event Sub-Process, in every run. Without the third the form is false: 137, 132 and 5 models of the family searches and one scenario broke it.

Two parts of the first draft are not needed. The draft excused two instances of one loop, but each instance has its own scope occurrence, so that case never arose. The rule that puts two tokens on one flow after a fired boundary Event follows from the other rules on the models tried.

## Shapes searched

Every state between two steps was held to both forms.

| Shapes | Accepted models | Covered |
|---|---|---|
| Named small models: those at which earlier statements fell, and the process level, Calls, Event-Based Gateways, jobs, loops, direct arrivals at a join | 36, in 150 orders each | 35 |
| The repository's accepted any-order scenarios | 147 scenarios, 85 models, in 24 orders each | see the bar |
| A User Task leading to splits, joins and loops, beside catches its throws resume | 7,916 | 7,916 |
| Sub-Processes left and entered again in one closure | 4,167 | 3,813 |
| One join ready in two occurrences of its holder | 2,950 | 2,724 |
| Random structured programs over every mechanism that queues | 4,345 | 3,707 |

The families of the [hosted schedule search](../../../packages/differential/test/schedule-oracle-families.ts), accepted models without a compensation throw, covered in brackets: `generated` 6,941 (6,260), `exits` 1,169 (821), `rests` 826 (826), `merges` 760 (690), `occurrences` 575 (490), `results` 574 (454), `contested` 544 (255), `instances` 398 (166), `opened` 240 (240), `rounds` 96 (96). That is 12,123 models, 10,298 covered.

**Planted faults came first.** One by one, each needed rule of `Beside` and each clause of the statement was left out, a wrong token was put into a run, and each rule of the moving table was left out. The check found every one of them on an accepted model.

## Shapes not searched

- **No accepted model in the class:** the families `chains`, `outliving`, `readiness`, `records` and `runs`. They draw compensation, and a model that throws one lies outside the statement. For `undone` and `standing` the log does not show the counts.
- **Refused by admission:** a boundary Event without an outgoing flow, in the four shapes tried.
- **In no scenario:** a parallel loop whose body splits and joins, and one Signal that resumes two catches. Only the small models and the generators have them.
- **Not separated:** Inclusive joins lie outside the class but are counted among the generated models.
- **Only sampled:** the orders of each model. No count here is a count of all orders.

## What can move together

To exchange two steps, a proof needs the pairs of units that can be under way in one closure. The search derived this *moving table* from the model alone, without history, and called a model *covered* when no pair in it conflicts by what one step of each reads and writes.

- **The table was complete** (no pair due together was missing) for the named models, the scenarios and the four generators of this search.
- **It was not complete for the families.** At least 172 and 157 models, of about 6,000 in each long search, had a pair it did not tell.
- **Two rules were missing.** First, a Conditional Event Sub-Process of the process itself may start as the instance starts, if its condition already holds. Second, a handler that interrupts one instance of a loop ends the work of that instance only. With both rules the list was empty for 31 models, among them five that had entries before, and for 167 more with a loop (measured, local). **No wide run has the two rules.**
- **No missing rule needed history** (judged from the causes read). That the table can always be told without it is not shown.
- **Conflicts between units really due together** occurred in 3 random structured programs and in at least 53 and 38 family models, with one result each. In the three random programs and three family models run again, all 278 pairs lay in two instances of one loop (measured, local). One further random program and the remaining family models were not examined.

## The bar for covered models

The bar was set before the search: at least 90 % of the accepted any-order scenarios. The *first reading* of the table lets a host that is being interrupted complete beside the boundary Event that interrupts it. The *second reading* leaves that out, since no run does it; it was introduced after first results were seen, so both are given.

| Counted | Second reading | First reading |
|---|---|---|
| all scenarios, as the bar was written | 136 of 147 (92.5 %) | 128 of 147 (87.1 %) |
| in the class: no compensation throw, no Inclusive join | 94 of 105 (89.5 %) | 90 of 105 (85.7 %) |
| in the class, with two units that can be under way together | 27 of 38 (71 %) | 23 of 38 (61 %) |
| the same, as different models | 18 of 20 (90 %) | 14 of 20 (70 %) |

**Verdict (judged): not met.** The first line passes only by the second reading, and 86 of its 147 scenarios never have two units under way together. The eleven uncovered scenarios are two models, both written to provoke a contest between conditions. All figures are upper limits, since the two missing rules can only add conflicts.

## Two traps of this search

- **Comparing raw maps.** One content has several trees, so a comparison of the raw variable store reported 18 accepted models with two results. By data, by journal and by encoded state each had one. The same false alarm stands in PF65. Compare as the hosted search does ([`keysOfView`](../../../packages/differential/test/schedule-oracle.ts)).
- **Counting runs made while drawing.** Some generators run the kernel to choose their inputs, before admission is known. A listener on every step counts those runs under the name of the model before. Switch it off while a model is drawn.

## The second step

The owner allowed one more hour the same day. Hosted run 53137463729 drew 34,369 fresh accepted models; these figures are measured there, the causes are judged.

- **No accepted model had two results.** One model did not end, and 63 ran in one order only.
- **The bar is missed.** 1,070 of 1,329 models of the fresh set are covered, 80.5 % where 90 % were needed, and 27 of the 38 scenarios. The rule about how work moves was also broken by a process that is called from two places.
- **"Covered" says less than it seemed.** The search compared the table of what may be due together with the runs by element names. In the named small models another pair had the same names for 98 % of the exact pairs, so a missing pair could go unseen. The figures are an upper limit of what a proof would reach. That no model had two results does not use the table and stands.
- **Most of the gap is caution.** The usual case is a condition that already holds when its Sub-Process starts: the table pairs its boundary Event with the first step inside. The engine never offers both, because every notice, such as a firing Event or a cancellation, is finished before an ordinary step moves. So "any order" means any order the engine permits; with the other order the open work would be the same and the history would not.
- **Still open for a proof:** two instances of one parallel loop, a sequential loop that writes what other work reads, a process called from two places, and a statement that a join finds every required arrival of one scope occurrence once.
