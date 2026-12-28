# Effect handlers

`@bpmn-lean/effect-handlers` is all that a handler's author imports of the engine. A handler does the work of a Service Task: it is asked for one run of it and answers what happened.

**Not published, and not to be published yet.** The package is private because the form of a request is still open ([below](#what-is-still-open)). It is also only two doors into [`@bpmn-lean/temporal-host`](../temporal-host/package.json), so whoever installed it today would install the whole engine with it. Both must be settled first ([ARC-017](../../docs/ARCHITECTURE.md#architecture-decision-register)).

## The two entries

| Entry | For | Holds | Reaches |
|---|---|---|---|
| `@bpmn-lean/effect-handlers` | the handlers and their tests | the request, the context, the answers and the number of errors a run may have | neither Temporal, Node nor the kernel |
| `@bpmn-lean/effect-handlers/temporal` | the main module of the process that serves them | `createHandlerWorker` | Temporal, but not the engine's Workflows, population or Scripts |

The package depends on the host and never the other way round. A package that depends on it is handler code: it may import nothing else of the engine and no file outside itself. [`temporal-package-boundary.ts`](../../scripts/temporal-package-boundary.ts) checks all of this.

## Writing a handler

The [example Worker](../../examples/effect-worker/README.md) is a whole process to copy. What a handler may count on, how often it is called again and what its errors lead to is in [errors a handler throws](../../docs/TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#errors-a-handler-throws).

- **Use the context you are given.** `idempotencyKey`, `heartbeat`, `heartbeatDetails` and `cancellationSignal` of `EffectContext` are the promised way. Temporal's own `Context.current()` works inside a handler too, for its logger or for a library that heartbeats by itself, but it is Temporal's contract and not this one's.
- **Treat `idempotencyKey` as an opaque text.** It is the same whenever one run of the step is called again, and another one for the next run.

## What is still open

These parts of the contract will change, and a change replaces them without a transition:

1. **Which variables a handler is given, and when they are read.** Today `arguments` holds the inputs the model declares, read when the step opens. [Intended](../../docs/PLAN.md) is every variable the step sees (O-A2-1), perhaps only those the handler declares, and perhaps read when its run begins. The properties of an external task do not reach a handler yet, so a model that has any is refused.
2. **How a run is told from the one before it.** Today `failures` counts the incidents of the step; a number of the run may take its place.
3. **How the idempotency key is made.** Only that it is opaque and stable is promised. A Worker in another language therefore cannot make it yet.
4. **What an answer may write.** Today a success may set only the outputs the model declares. Intended is any variable, perhaps only declared ones, and more kinds of values.

Settled are `occurrence`, `protocol` and `operation` of a request, and the four kinds of answer.
