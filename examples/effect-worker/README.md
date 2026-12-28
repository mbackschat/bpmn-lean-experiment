# Example: a Worker with two handlers

A process of its own that does the work of two external tasks, `print-report` and `charge-card`. It imports only [`@bpmn-lean/effect-handlers`](../../packages/effect-handlers/README.md), whose README says what a handler may count on.

- [`src/handlers.ts`](src/handlers.ts) holds the handlers. `print-report` sends a heartbeat after every page and fails once on purpose; the next call goes on with the page after. `charge-card` answers a declined card as a business failure, which the model catches as an Error, and a charged one with its receipt.
- **`charge-card` gives the bank the order's number, not the idempotency key.** The key changes with the next run of the step, after five errors or a repaired incident, and the bank would then charge a second time.
- [`src/main.ts`](src/main.ts) reads the settings and serves the handlers.

## Start it

It needs an engine whose Temporal server it can reach. The evaluation distribution keeps its server to itself, so [`compose.temporal-port.yaml`](compose.temporal-port.yaml) opens the port to this computer. With Docker and the [contributor setup](../../docs/CONTRIBUTOR-SETUP-GUIDE.md), from the root of the repository:

```sh
docker compose -f compose.yaml -f examples/effect-worker/compose.temporal-port.yaml up --build --wait
./scripts/pnpm.sh --filter @bpmn-lean/example-effect-worker... run build
BPMN_TEMPORAL_ADDRESS=127.0.0.1:7233 BPMN_TEMPORAL_NAMESPACE=default BPMN_TEMPORAL_TASK_QUEUE=bpmn-semantic \
  BPMN_WORKER_IDENTITY=example-worker node examples/effect-worker/dist/main.js
```

A model reaches a handler by its topic. These two tasks belong in a process with the text variables `order` and `card`:

```xml
<bpmn:serviceTask id="Report" camunda:type="external" camunda:topic="print-report"/>
<bpmn:serviceTask id="Charge" camunda:type="external" camunda:topic="charge-card">
  <bpmn:extensionElements><camunda:inputOutput>
    <camunda:inputParameter name="order">${order}</camunda:inputParameter>
    <camunda:inputParameter name="card">${card}</camunda:inputParameter>
  </camunda:inputOutput></bpmn:extensionElements>
</bpmn:serviceTask>
```

A step that came before the process waits until it is there. So does one whose topic is misspelt, or a process with the wrong Task Queue: nothing reports either. The connection has neither TLS nor credentials.

## Stop it

SIGINT and SIGTERM end it. It takes no further call, aborts the `cancellationSignal` of the calls under way and waits for them, without a limit. A handler that never returns keeps the process alive, so whatever stops it, such as a container's supervisor, needs a time after which it kills it. The step is then called again once the attempt's time is over.

## Copy it

Inside this repository, copy the directory to another one under `examples/`, give its `package.json` a name of its own and run `./scripts/pnpm.sh install`. **It cannot be built anywhere else yet,** because the package it depends on is not published. Once it is, a copy outside also needs that dependency's version in place of `workspace:*`, and `typescript` and `@types/node` of its own, which come from the root of the repository here.

[`example-worker.test.ts`](../../packages/temporal-host/test/example-worker.test.ts) calls the handlers without Temporal, and [`example-worker.temporal-test.ts`](../../packages/temporal-host/test/example-worker.temporal-test.ts) runs `dist/main.js` against a server.
