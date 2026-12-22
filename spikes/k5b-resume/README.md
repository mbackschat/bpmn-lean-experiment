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
- The producer. Since `b609b001c`, `PropagationOps.rollBack` says which scope occurrence offers the boundary (`OffersBoundary`): entered for the element that declares it, and ordinary in the state searched. Propagation proves it in its own search. That an ordinary one does not lie as `self` still needs the clause below.
- `boundary_lies` excludes three cases by premise. `self` (the host's scope occurrence under one of its own element): a loop instance offers no boundaries (`role == .multiInstanceInstance` in `searchScopes`), and a handler has none (`compensation.handlerBoundary`), but that these are the only two cases needs the clause by continuation. `called`: the constructor asks for an element, so a called process's boundary is not covered (known, repaired on `spike/k5b-f2`). `below`: `NestedKey` admits it for a scope occurrence, although only an unbegun start reservation needs it.

## What the narrowed fields still leave open

Each argument a field's statement leaves free, varied by hand (C15), at `b609b001c`:

| Field | Tied to the call | Still free, and what it allows |
|---|---|---|
| `outflow` | the continuation is `.flow`; the source has the same id, element, scope and continuation | the source's second arm takes any queued `occur` of that element and scope, so a `held` with a made-up one admits an instance's record in its iteration; the clause on pending reservations must exclude `self` |
| `outflow` | as above | an unbegun reservation of a triggered start continues by its flows and stands one level above them, so a clause about begun occurrences alone misses it |
| `openBegun` | the host stands and has begun; what it may open (`Opens`) | nothing found |
| `behaveSubProcess` | the occurrence stands, is of the element role and entered the scope occurrence | `entry.inner` names a reservation of any element: `InnerPlaced` gives its scope occurrence, not its start, so the begin it queues may name another element's reservation. Its one producer is `Subscriptions.fireEventStart`, whose item is that start (`StartsPlaced`) |
| `rollBack` | the host offers the boundary, ordinary in the state searched | the state searched is any that keeps the invariant with the same scope occurrences, so the invariant itself must rule out an ordinary host that lies as `self` |

## Next

The clause that rules out `self` is stated over records, not over `scopeRole`: `MultiInstance.enterInstances` enters the iterations before `setRun` lists them, so between the two an iteration's role reads ordinary, and a clause over the role is false of `MultiInstanceOps.enter`. Candidate: a scope occurrence lies in its parent as the parent's own element only if no occurrence owns it (an iteration, a handler's context) or its owner continues into a body or a compensation run. The same for occurrences and pending reservations: one that continues by its flows never lies as `self`. It is substituted into every law field at a reached state before it is proposed.
