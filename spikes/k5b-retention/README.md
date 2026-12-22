# K5b spike: where a compensation record is kept, and what a throw sees

[Retention.lean](Retention.lean) states two facts and proves that together they give the corrected `Laws.Flow.HandlersOf`. Neither fact is proved of the kernel yet.

- **R** (`Placed`): a retained record is an instance's record in its Multi-Instance body's scope occurrence, or was handed up to a level its scope occurrence holds, at a process level to that of the occurrence's own process.
- **V** (`Seen`): a scope occurrence a throw sees is no body's, and every level it holds is the throw's level or an Event Sub-Process passed on the way out to it, with only Event Sub-Processes inside it. It was false while a Compensation Event Sub-Process could handle the Scope beside it (fourth external review, `order.bpmn`), which admission now refuses.
- **`taken_handlersOf`**: R and V, with facts of the program alone (`Listed`), give `HandlersOf` for every record a run takes from a scope occurrence its throw sees. Axioms: `propext`, `Classical.choice`, `Quot.sound`.

The TypeScript files are the searches, run from the session scratchpad on the compiled kernel; their paths are absolute and local. `check.ts` tests R at every hook boundary and V at every Compensation dispatch; it does not test the records a record keeps as children. `contain.ts` compares the compiled handler table with the runs, `lost.ts` asks what is queued with a `.compensate`, under random orders, `adm.ts` lists the admission verdicts of one kernel build and `dep.ts` compares committed results across orders. `gen3.py` to `gen7.py` build the models.

Run: `./scripts/lake.sh env lean spikes/k5b-retention/Retention.lean`.

## Restated on 2026-12-22 after the fourth external review

- **What a boundary's handler leaves in its context is allowed there (`HandlerContext`).** Between `Hooks.completed` and `Hooks.handlerCompleted` the handler's own record (the review's `inside.bpmn`), or records of work inside it (`inner-work.bpmn`), stand in the unowned context at no level of the program. No throw sees that context, because the scope occurrence the handler owns ends the walk first, so V says so and no argument about timing is needed. A Compensation Event Sub-Process marked `isForCompensation` is none of these: a throw in it does see its context (`marked.bpmn`, the review's).
- **A body scope is named by the occurrence owning it (`BodyScope`), not by its run.** `State.clearInside` drops the run of the scope occurrence it keeps, but not the records retained there. Three callers keep the cleared scope: a Terminate End, a Cancel and an Error exit.
- **Open, for V:** no occurrence stands directly in a body scope. No law says it: `Laws.State.LiesIn.inside` reads only the holder's element, which a body scope and its instances' scopes share. It held at every state of the searches.
- **Why the first search missed this:** the former `retain.ts` counted any record whose subject is its holder's element as a loop body's, so it accepted what the Lean statement refuses. `check.ts` replaces it and `see2.ts`: each function in it is the Lean definition of its name, it gives one verdict, and it admits the program exactly as the reader made it. `WITHOUT=context` and `WITHOUT=mark` must make it fail. No generated model had a handler with structure of its own either; `gen7.py` builds them.
- **Results of `check.ts` (2026-12-22):** no violation in 1,803 admitted program variants, with about 936,000 record sightings and 5,217 scope occurrences seen by a throw. The scripts' paths point into the session scratch folder.
