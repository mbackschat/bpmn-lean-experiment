# K5b spike: where a compensation record is kept, and what a throw sees

[Retention.lean](Retention.lean) states two facts and proves that together they give the corrected `Laws.Flow.HandlersOf`. Neither fact is proved of the kernel yet.

- **R** (`Placed`): a retained record is an instance's record in its Multi-Instance body's scope occurrence, or was handed up to a level its scope occurrence holds, at a process level to that of the occurrence's own process.
- **V** (`Seen`): a scope occurrence a throw sees is no body's, and every level it holds is the throw's level or an Event Sub-Process passed on the way out to it, with only Event Sub-Processes inside it. It was false while a Compensation Event Sub-Process could handle the Scope beside it (fourth external review, `order.bpmn`), which admission now refuses.
- **`taken_handlersOf`**: R and V, with facts of the program alone (`Listed`), give `HandlersOf` for every record a run takes from a scope occurrence its throw sees. Axioms: `propext`, `Classical.choice`, `Quot.sound`.

The TypeScript files are the searches, run from the session scratchpad on the compiled kernel; their paths are absolute and local. `retain.ts` tests R and the same fact for kept children at every hook call, `see2.ts` tests V at every `compensate` call, and `contain.ts` tests the compiled checker's own handler table against every run. `lost.ts` asks what is queued with a `.compensate`, under random orders; `adm.ts` lists admission verdicts of one kernel build and `dep.ts` compares committed results across orders. `gen3.py` to `gen6.py` build the models.

Run: `./scripts/lake.sh env lean spikes/k5b-retention/Retention.lean`.
