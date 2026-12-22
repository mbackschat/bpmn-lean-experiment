# Law fields that leave an argument open

A law field that quantifies over an argument Step's dispatch fixes claims more than the kernel needs, and can be false (hub class H4). The second external review (2026-12-22) refuted several such fields by substitution at reached states. This ledger holds the census of every field and the decision per group; [the K5b record](README.md) holds the plan.

**Scope and method (2026-12-22, commit `c96c89804`).** All 240 fields of `HookContract` and the twelve feature operation records. Each argument is pinned by a premise, only constrained by one, or free, and each one not pinned is traced to its executable call sites. The two known cases, `arriveThrow` and `PropagationOps.compensate`, were both found. The count is broad: 228 fields have an argument that is not pinned, since membership in a state collection only constrains; 127 have one the executable derives.

**Decision.** A field takes what Step's dispatch selects, as a premise about the program and the occurrence, never as a runtime check. Neighbouring fields already do (`behaveActivity`, `openTimers`: `(ctx.program.element? occurrence.element).bind (·.activity?) = some (header, payload)`), and Step supplies it from its own lookup, so no other feature owes anything.

## `HookContract`

| Fields | Open argument | Decision |
|---|---|---|
| `arriveStart`, `enterActivity`, `enterSubProcess`, `behaveSubProcess`, `enterEvent`, `arriveThrow`, `arriveLink`, `completeScope`, `completeCall`, `completeBody` | the element's `header`, `payload`, `envelope`, `loop` or, in `arriveThrow`, the throw its role selects | the lookup premise of the element's kind |
| `openCatch` | `subscription`: the premise says only that the element catches | the premise names the element's own subscription |
| `enterBody`, `behaveBody` | `envelope`; `loop` is pinned | none needed: the hooks ignore the envelope |
| `arriveGateway` | `header`, `payload` | none yet: `Laws.Flow.GatewayOf` ties them to the occurrence's element or its parked wait's target |
| `instanceCompleted`, `instanceEnded` | `body` | the premise `occurrence.continuation = .multiInstance body` |
| `openBegun`, `evaluateBegun`, `evaluateTaken`, `behaveActivity`, `cancelled`, `processListen` | `boundaries`, `opened`, `writes`, `inputs`, `occurrence`, `event` | open: one by one, where the placement invariant needs them; `openBegun` does (reason C's fills) |

`instanceCompleted` covers only `.counted`. That is no gap: Step also calls it with `.interrupted` but discards that result's state (`Step.continueAfter`).

## Feature operation records

The 105 fields with a derivable argument split by what the argument can change. The split is by argument name and not yet checked field by field.

| Group | Arguments | Decision |
|---|---|---|
| Place work | `element`, `scope`, `leave`, `incoming`, `home`, `target`, `activity`, `parent`, `context`, queued requests | restate where the field breaks the placement invariant at a reached state, tested by substitution (C15); `PropagationOps.compensate` first |
| Carry data | `detail`, `facts`, `locals`, `variables`, `writes`, `rule`, `status`, `le`, priorities and due times | leave open: the placement invariant reads none of them |
