# Trial 2: a reservation's placement through Compensation

Question (task #422): if every reservation still to be made is placed where its element's work may lie, does that survive a caught Cancel's way through Compensation, on the facts the contracts already carry? A new premise on Compensation's records would be a hub.

Elaborate from the repository root: `./scripts/lake.sh env lean spikes/k5b-resume/Resume.lean` (base `e9b445d3b`, trial 1). No kernel file changes; no `sorry`; axioms propext, Classical.choice, Quot.sound.

## Proved

- `PendingPlaced` states the clause over the three forms a reservation waits in: a queued `occur`, a queued compensation's resume and a stored run's resume. It implies the clause `ScopePlaced.occurs` that stands today (`PendingPlaced.occurs`).
- `stored`: from a queued compensation to the stored run, `Laws.Compensation.ResumeQueued` suffices.
- `resumed`: from the run's end to the emitted `occur`, `Laws.Flow.ResumedBy` suffices.
- `boundary_lies`: a boundary lies in the scope occurrence around its host's, given that the host's element lies there directly.

So Compensation's contracts gain nothing.

## Not proved

- The clause's preservation by the other writers of the three forms, `storeRun` and the removals among them, and by the commit's renaming.
- The producer. `PropagationOps.rollBack` says that a scope occurrence with that parent and that owner stands, not that it was entered for the element whose boundary fires. Propagation reads that itself (`boundariesOf ctx element` in `searchScopes`), so the premise is its own.
- `boundary_lies` excludes three cases by premise. `self` (the host's scope occurrence under one of its own element): a loop instance offers no boundaries (`role == .multiInstanceInstance` in `searchScopes`), and a handler has none (`compensation.handlerBoundary`), but that these are the only two cases needs the clause by continuation. `called`: the constructor asks for an element, so a called process's boundary is not covered (known, repaired on `spike/k5b-f2`). `below`: `NestedKey` admits it for a scope occurrence, although only an unbegun start reservation needs it.

## Next

A clause by continuation on `ScopePlaced`: a begun occurrence that continues by its flows lies directly, never as `self` or `below`. It must hold of a queued request before it is taken. It is substituted into every law field at a reached state before it is proposed.
