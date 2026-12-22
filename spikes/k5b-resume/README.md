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

- `Edge.ordinary` is `EnteredUnder` unchanged, outside a group's context. `edged_of_nested` gives every edge from today's `NestedKey` when no group stands.
- `Edge.handler` says that a throw lies in the parent scope occurrence, or inside its element, that may begin the handler (`HandlersOf`). It names no run, so it still holds once the run is gone.
- `Edge.taken`, `member` and `nested` place a group's context, its members' and the groups in it.

Checked on every state the hooks see (1,892 generated program variants; 2,787 corpus programs, with `interruptedScopeEnd = completed` as a second variant): every scope occurrence below another has its edge, and no occurrence, queued begin or queued token lies in a group's context. 57,805 sightings of a handler's context are placed by its throw alone, where the old row is false. Three controls fail. A first run failed on nested loops because the checker took a loop's inner group for an iteration: an iteration stands under the scope occurrence its body owns, an inner group under an unowned one.

Open, and not to be counted as done:

1. The edge's introduction at `beginHandler`: that the throw may begin the selected handler (V for an actual selection) and that it lies there.
2. **No work in a group's context.** `Edge.ordinary` and the bridge ask it of the parent. `Anchored` does not give it, since the context's own element and its members anchor there. If it takes a premise on every field that places work, it is the hub again. It is the fact `compensation-context-left-busy` rests on (class X).
3. That no removal is anchored at a group's context (`apart`): a premise of the theorem, neither proved nor run.
4. Preservation of the edges by removal, renaming and entry.

## Next

1. Stage one of K5b under the premise that no element of the program compensates (`∀ element ∈ program.elements, ¬ Compensates program element`), stated in the theorem, admission unchanged. The row takes the edges from the start with no group standing. The review's first stop comes first: that no run, handler continuation, handler job, queued compensation or pending resume arises, from the actual dispatch and not from the program alone. Settle keeps completions, retention and their order: records are retained without any throw.
2. Stage two: the four open points above. The implication for an actual selection has three cases first: a passed Event Sub-Process with a handler of its own, a restored child (`marked.bpmn`) and a loop's group (`case-esp.bpmn`).
