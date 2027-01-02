# Effect handlers

`@bpmn-lean/effect-handlers` is all that a handler's author imports of the engine. A handler does the work of a Service Task: it is asked for one run of it and answers what happened.

**Not published, and not to be published yet.** The package is private because the form of a request is still open ([below](#what-is-still-open)). It is also only two doors into [`@bpmn-lean/temporal-host`](../temporal-host/package.json), so whoever installed it today would install the whole engine with it. Both must be settled first ([ARC-017](../../docs/ARCHITECTURE.md#architecture-decision-register)).

## The two entries

| Entry | For | Holds | Reaches |
|---|---|---|---|
| `@bpmn-lean/effect-handlers` | the handlers and their tests | the request, the context, the answers and the number of errors a run may have | neither Temporal, Node's modules nor the kernel |
| `@bpmn-lean/effect-handlers/temporal` | the main module of the process that serves them | `createHandlerWorker` | Temporal, and the whole kernel, which checks the answers; none of the engine's Workflows or Scripts |

The package depends on the host, never the other way round. A package that depends on it is handler code, which imports nothing else of the engine and no file outside itself. [`temporal-package-boundary.ts`](../../scripts/temporal-package-boundary.ts) checks the manifests, where each entry points, and the imports that name a package or a relative path. It does not see a global such as `process`, an absolute path or a specifier put together at run time.

## Writing a handler

**The model needs a CIB profile, such as `cibseven-2.2.0`,** if it reaches the handler by a topic. The BPMN profile `bpmn-2.0.2` refuses every external task (`work.service.unboundImplementation`).

The [example Worker](../../examples/effect-worker/README.md) is a whole process to start from.

**Give an outside system a business key, never the `idempotencyKey`.** The key is the same only while one run of the step is called again. After five errors, or once an operator has repaired an incident, the next run has another one. A bank that had already charged the card would take that run for a new order and charge again. So hand it something from the request that names this one payment. An order's number does so only if an order is paid once: a deposit and a remainder, or two shops with the same numbers, need more. **The other system must also know the reference for as long as an incident may lie unrepaired;** if it forgets sooner, ask it first whether the payment was made. The `idempotencyKey` is good for what may happen again with the next run, such as finding the calls of one run in a log or keeping an intermediate result for them.

**A call has 30 seconds, or the `timeoutMs` you register the handler with:**

```ts
{ protocol: externalTask, operation: "print-report", handler: printReport, timeoutMs: 600_000 }
```

It is a whole number of milliseconds from a second to a day. A changed one holds as soon as you restart your Worker, also for the next call of a step that is open already. When the time is over, `cancellationSignal` aborts and the handler is called again, without an error counted.

**A handler may be called again beside itself.** The Worker cannot end your code, so a call whose time is over may still be running when the next one begins. The same happens to a handler that holds its thread for more than about a minute, whatever its `timeoutMs`, and to every call under way when the connection to Temporal breaks for that long: the Worker seems lost then.

**Run a long calculation in a `worker_threads` thread or in a process of its own.** One thread serves all handlers of your program. While one of them calculates without a pause, none of the others goes on, and nobody tells Temporal that the program still lives. After about 60 seconds Temporal takes all its calls for lost and makes them again. The calculation then begins anew each time, for ever, and its answer no longer counts.

**Write a line to your log when a call begins and one when it ends,** with the instance and the step, which `occurrence` names. A program that hangs or is ended writes nothing afterwards. The Incidents page then tells every step whose calls were lost with it and cannot tell which of them stopped it. It is one of those that began and did not end.

**Do not let one call last for hours.** A busy instance may have to wait for it before it starts any other step, and its callers may be refused meanwhile. Start the long work with a short call, and let a Message tell the process that it is done.

### What it answers

| Answer | What follows |
|---|---|
| `success` | The step ends, and its `outputs` are written |
| `businessFailure` with a `code` | An Error, which the model can catch with a boundary Event. **Under the CIB profiles one that nothing catches ends its path without a word** ([CIB-INT-0013](../../docs/CIB-BPMN-RELATION-REGISTER.md#cib-int-0013--an-error-that-no-catcher-takes-ends-only-its-throwing-path)); under the standards profile it ends the instance |
| `technicalFailure` | This run has failed. Under the CIB profiles the next one follows at once, or when the model's retry cycle says; after the last, the third without a cycle, an incident opens. Under the standards profile the step is held |
| `unsupported` with a `code` | The step is [held](../../docs/TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#held-steps) until an operator releases it |
| an error thrown | The handler is called again, after 1, 2, 4 and 8 seconds. The fifth error of one run is its `technicalFailure` ([more](../../docs/TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#errors-a-handler-throws)) |

### The form of a value

A variable names its kind, in `arguments` as in `outputs`:

```ts
{ kind: EffectResultKind.Success, outputs: [{ name: "receipt", value: { kind: "string", value: "R-1" } }] }
```

- `string`, `boolean` and `integer` have a `value` of that type. `{ kind: "null" }` has none, and 12.34 is `{ kind: "decimal", coefficient: "1234", scale: 2 }`. Doubles, dates, lists and maps have forms of their own (`valueKinds` in [`value.ts`](../kernel/src/il/codec/value.ts)).
- **A bare value is refused,** such as `"R-1"`, `3` or `null`, and so is `{ type: "string", value: "R-1" }` or an `integer` of 3.5. The step is then held at once, without another call. The Worker's log and Temporal show why: `malformed-effect-result: effect outputs: [0]: String expected` where the `kind` is missing.
- **An output of an external task that has the name of one of the task's own inputs is lost.** It overwrites the input, which ends with the task, and the process keeps its old value; nothing reports it. So give the output another name: read `amount` and answer `chargedAmount`. This is CIB's rule ([CIB-EXT-0066](../../docs/CIB-BPMN-RELATION-REGISTER.md#cib-ext-0066--an-external-task-workers-report-beyond-its-outputs)).

### Heartbeats, cancellation and Temporal

- **Use the context you are given.** `heartbeat`, `heartbeatDetails` and `cancellationSignal` of `EffectContext` are the promised way. Temporal's own `Context.current()` works inside a handler too, for its logger or for a library that heartbeats by itself, but it is Temporal's contract and not this one's. When your handler's time is over, its `cancellationDetails()` says nothing, and requests by Temporal's own client in it go on; a pause breaks those off.
- **After an error the next call reads the last details. After a lost Worker they may be 50 seconds old,** since the Worker sends them no more often, and the next call comes about a minute after the last ones arrived. Details are JSON of at most 64 KiB. If no Worker takes the next call for ten minutes or an hour, the step [gives its slot back](../../docs/TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#slots-for-service-steps) and is called later without details, so a handler must be able to start from nothing. **A handler that has left details and then never answers is called for ever:** a return would lose them, so its step keeps one of the 32 places the instance has for service steps, and holds the instance back when that has to go on in a new Run. So count your calls in the details too, and answer `technicalFailure` when there were too many. The idempotency key and the count of its errors stay, but Temporal's own attempt number begins at 1 again, so a first attempt there is not always a first call.
- **A Worker told to stop aborts `cancellationSignal` at once.** Do not hand it to a request that writes: every deployment would break such a request off, with its outcome unknown. An answer still counts then.
- **A pause of the step's Activity in Temporal is not told to a call under way.** It finishes as ever, and its answer or error counts; only the next call waits. But nor does it hear then that its step is withdrawn or its Worker stops, only that its time is over.
- **An error that no repetition can cure, or one that names its own pause,** is Temporal's `ApplicationFailure` (`nonRetryable`, `nextRetryDelay`). This package does not export it. Add `@temporalio/activity` to your own package, in the version the [host](../temporal-host/package.json) has.
- **Return the answer.** A handler that leaves it to something outside (`CompleteAsyncError`) is refused, and its step is held.

### A secured server

`createHandlerWorker` takes `address`, which is `host:port` without `https://`, and `tls`: `null` for a connection in the clear, or the files of a CA, a client certificate and an API key, by path. `readTemporalTls(process.env, "BPMN_TEMPORAL_")` reads it from [the settings every process here has](../../docs/ARCHITECTURE.md#the-connection-to-temporal), as the [example](../../examples/effect-worker/src/main.ts) does. What cannot work is a `TemporalSettingsError`, whose message holds no secret and no path. A new certificate or key needs a new process.

### When a handler is never called

A misspelt topic, protocol, operation or engine Task Queue is no error anywhere, nor is the Namespace of another engine: the process serves a queue that nobody fills, and the step waits. Only a Namespace that does not exist stops the process at its start. The engine cannot tell this from a Worker that has not started yet. [Untaken steps](../../docs/TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#untaken-steps) shows which steps wait so.

## What is still open

These parts will change, and a change replaces them without a transition:

1. **Which variables a handler is given, and when they are read.** Today `arguments` holds the inputs the model declares, read when the step opens. [Intended](../../docs/PLAN.md) is every variable the step sees (O-A2-1), perhaps only those the handler declares, and perhaps read when its run begins. The properties of an external task do not reach a handler yet, so a model that has any is refused.
2. **How a run is told from the one before it.** Today `failures` counts the incidents of the step; a number of the run may take its place.
3. **How the idempotency key is made.** Only that it is opaque and stable within a run is promised. A Worker in another language therefore cannot make it yet.
4. **What an answer may write.** Today each output of an external task becomes a variable of the process, whether the model declares it or not, unless [an input of the task has its name](#the-form-of-a-value). A handler may have to declare what it writes, and an undeclared one would then be refused.

Settled are `occurrence`, `protocol` and `operation` of a request, and the four kinds of answer.
