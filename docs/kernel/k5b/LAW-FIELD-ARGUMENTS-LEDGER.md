# Law fields that leave an argument open

A law field that quantifies over an argument Step's dispatch fixes claims more than the kernel needs, and can be false (hub class H4). The second external review (2026-12-22) refuted several such fields by substitution at reached states. This ledger holds the census of every field and the decision per group; [the K5b record](README.md) holds the plan.

**Scope and method (2026-12-22, commit `c96c89804`).** All 240 fields of `HookContract` and the twelve feature operation records. Each argument is pinned by a premise, only constrained by one, or free, and each one not pinned is traced to its executable call sites. The two known cases, `arriveThrow` and `PropagationOps.compensate`, were both found. The count is broad: 228 fields have an argument that is not pinned, since membership in a state collection only constrains; 127 have one the executable derives. The census left out `ctx`, which every hook field quantifies over; the fourth external review (2026-12-22) showed that this hides a gap, below.

**Decision.** A field takes what Step's dispatch selects, as a premise about the program and the occurrence, never as a runtime check. Neighbouring fields already do (`behaveActivity`, `openTimers`: `(ctx.program.element? occurrence.element).bind (·.activity?) = some (header, payload)`), and Step supplies it from its own lookup, so no other feature owes anything.

## `HookContract`

| Fields | Open argument | Decision |
|---|---|---|
| `arriveStart`, `enterActivity`, `enterSubProcess`, `behaveSubProcess`, `enterEvent`, `arriveThrow`, `arriveLink`, `completeScope`, `completeCall`, `completeBody` | the element's `header`, `payload`, `envelope`, `loop` or, in `arriveThrow`, the throw its role selects | the lookup premise of the element's kind |
| `openCatch` | `subscription`: the premise says only that the element catches | the premise names the element's own subscription |
| `enterBody`, `behaveBody` | `envelope`; `loop` is pinned | none needed: the hooks ignore the envelope |
| `arriveGateway` | `header`, `payload` | none yet: `Laws.Flow.GatewayOf` ties them to the occurrence's element or its parked wait's target |
| `instanceCompleted`, `instanceEnded` | `body` | the premise `occurrence.continuation = .multiInstance body` |
| `openBegun`, `evaluateBegun`, `evaluateTaken`, `behaveActivity`, `cancelled`, `processListen` | `boundaries`, `opened`, `writes`, `inputs`, `occurrence`, `event` | open: one by one, where the placement invariant needs them; `openBegun` does (reason C's fills), and so does `behaveSubProcess` |

`instanceCompleted` covers only `.counted`. That is no gap: Step also calls it with `.interrupted` but discards that result's state (`Step.continueAfter`).

### The context's own functions

`ctx` carries functions Step chooses, and no premise says which, so a hook law also speaks of contexts Step never builds. The fourth external review (2026-12-22) broke a K5b fact at a reached state twice by substituting one, every premise of the field holding: with `ctx.eventStart` a `compensate` call took a process-level record below a Transaction (visibility, V), and with `ctx.scopeRole` a loop instance's completion left its record in its iteration scope (retention, R).

Decided: a query that is one function of the state or the IL is no context field. `scopeRole` is now such a function (`Kernel.scopeRole`), so nothing can be substituted and no law needs a premise for it. `visibleScopes` asks `eventStart` only whether a Scope is an Event Sub-Process, which `ScopeKind.start?` answers from the IL; it changes when V needs it, and the other readers keep the query, since the registry corrects a Compensation start's interrupting flag. Rejected: a coherence premise on the hook laws. Step could supply it (`Laws.Step.inputCtx_queries`), but `Proofs.MultiInstance.Awaited.continues_retained` and three more proof files apply the laws at any context and would owe it too.

### Fields whose caller picks the scope

`openBegun` and `behaveSubProcess` take a scope occurrence their premises let be a loop's body scope (fourth external review, 2026-12-22, by substitution). Step can supply the exclusion, since `Step.entryOf` reaches `scopeEntry` only where `bodyLoop?` finds no loop; excluding body scopes everywhere stays open, since other features place work too.

`standBefore` takes any element and any standing scope occurrence, and needs no premise for that: `Feature.Flow.openJob` refuses an element the scope occurrence does not declare (`job-unplaced`), and `Laws.Flow.standBefore_keeps` hands the declaration a successful call shows to `FlowOps.openBefore`. The root first called the placement invariant broken there, from the contract alone and without reading the function; the review corrected it. The declaration gives neither the Call a called root is bound to nor the exclusion of body scopes. Its call sites are seven: three in Step, one in Subscriptions for a marked Event Sub-Process, one each in Subscriptions and Propagation for a boundary's job, and `Registry.standCalled` for a called process's start; admission refuses the last three today (`job.asynchronous.boundary`, `job.asynchronous.calledStart`).

### Where a stored compensation record comes from

`CompensationOps.store` and `RunsOps.store` say it with `RecordFrom`, which admits any scope occurrence linked to the one the record was held in. That is wider than retention (R) allows, so R cannot be an invariant of those records as they stand. Decided: no change to them. R is proved over the registered functions by an induction of its own beside `Laws.Compensation.runs_keep` (branch `spike/k5b-retention2`, `spikes/k5b-retention`, 2026-12-22), and only the premises of `Hooks.completed` still speak of placement. Visibility (V) needs the same placement fact, so both are priced once, with the placement row (Q4).

## Feature operation records

The 105 fields with a derivable argument split by what the argument can change. The split is by argument name and not yet checked field by field.

| Group | Arguments | Decision |
|---|---|---|
| Place work | `element`, `scope`, `leave`, `incoming`, `home`, `target`, `activity`, `parent`, `context`, queued requests | restate where the field breaks the placement invariant at a reached state, tested by substitution (C15); `PropagationOps.compensate` first |
| Carry data | `facts`, `locals`, `variables`, `writes`, `rule`, `status`, `le`, priorities and due times | leave open: the placement invariant reads none of them |
| Carry data, with exceptions | `detail` | leave open where it is only data; a job's phase and a timer's recurrence place items (`ItemsSited`), and the fields that write them already say so |
| Undecided, missed by the first version of this table | `raised`, `definition`, `run`, `body`, `trigger`, and the copied occurrence of `outflow` | each needs a decision: `PropagationOps.raise` permits any raised value, and `RaisesFrom` does not tie its choice to the raise's kind, so nothing yet says where a Cancel came from; `WorkOps.enterCalled` leaves `definition` free, which `declaredAt` reads |
