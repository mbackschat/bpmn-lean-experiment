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

`ctx` carries functions Step chooses, and no premise says which. On an admitted program and one reached state, the review replaced only `ctx.eventStart` with a function that calls a Transaction an Event Sub-Process: the same `compensate` call then took a process-level record and queued its handler below the Transaction. Every premise of the field still held. So visibility (V) needs a coherence premise for `eventStart` and `scopeRole`. Step owns `scopeRole` and takes `eventStart` from the registry; whether stating it there costs no other feature anything is open.

### Fields whose caller picks the scope

`openBegun` and `behaveSubProcess` take a scope occurrence their premises let be a loop's body scope (fourth external review, 2026-12-22, by substitution). Step can supply the exclusion, since `Step.entryOf` reaches `scopeEntry` only where `bodyLoop?` finds no loop; excluding body scopes everywhere stays open, since other features place work too.

`standBefore` takes any element and any standing scope occurrence, and needs no premise for that: `Feature.Flow.openJob` refuses an element the scope occurrence does not declare (`job-unplaced`), and `Laws.Flow.standBefore_keeps` hands the declaration a successful call shows to `FlowOps.openBefore`. The root first called the placement invariant broken there, from the contract alone and without reading the function; the review corrected it. The declaration gives neither the Call a called root is bound to nor the exclusion of body scopes. Its call sites are seven: three in Step, one in Subscriptions for a marked Event Sub-Process, one each in Subscriptions and Propagation for a boundary's job, and `Registry.standCalled` for a called process's start; admission refuses the last three today (`job.asynchronous.boundary`, `job.asynchronous.calledStart`).

## Feature operation records

The 105 fields with a derivable argument split by what the argument can change. The split is by argument name and not yet checked field by field.

| Group | Arguments | Decision |
|---|---|---|
| Place work | `element`, `scope`, `leave`, `incoming`, `home`, `target`, `activity`, `parent`, `context`, queued requests | restate where the field breaks the placement invariant at a reached state, tested by substitution (C15); `PropagationOps.compensate` first |
| Carry data | `facts`, `locals`, `variables`, `writes`, `rule`, `status`, `le`, priorities and due times | leave open: the placement invariant reads none of them |
| Carry data, with exceptions | `detail` | leave open where it is only data; a job's phase and a timer's recurrence place items (`ItemsSited`), and the fields that write them already say so |
| Undecided, missed by the first version of this table | `raised`, `definition`, `run`, `body`, `trigger`, and the copied occurrence of `outflow` | each needs a decision: `PropagationOps.raise` permits any raised value, and `RaisesFrom` does not tie its choice to the raise's kind, so nothing yet says where a Cancel came from; `WorkOps.enterCalled` leaves `definition` free, which `declaredAt` reads |
