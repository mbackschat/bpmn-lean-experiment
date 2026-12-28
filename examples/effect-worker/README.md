# Example: a Worker with two handlers

A process of its own that does the work of two external tasks, `print-report` and `charge-card`. Copy this directory to begin a Worker of your own. It imports only [`@bpmn-lean/effect-handlers`](../../packages/effect-handlers/README.md), which is not published yet and says there what will still change.

- [`src/handlers.ts`](src/handlers.ts) holds the handlers. `print-report` sends a heartbeat after every page and fails once on purpose; the next call goes on with the page after. `charge-card` answers a declined card as a business failure, which the model catches as an Error.
- [`src/main.ts`](src/main.ts) reads the settings and serves them until it gets SIGINT or SIGTERM.

## Start it

It needs a running engine that serves the same Task Queue. From the root of the repository:

```sh
./scripts/pnpm.sh --filter @bpmn-lean/example-effect-worker... run build
BPMN_TEMPORAL_ADDRESS=127.0.0.1:7233 BPMN_TEMPORAL_NAMESPACE=default BPMN_TEMPORAL_TASK_QUEUE=bpmn-semantic \
  BPMN_WORKER_IDENTITY=example-worker node examples/effect-worker/dist/main.js
```

A model reaches a handler by its topic:

```xml
<bpmn:serviceTask id="Report" camunda:type="external" camunda:topic="print-report"/>
```

The engine finds the process by itself, and a step that came before it waits until it is there. The connection has neither TLS nor credentials, as in the evaluation distribution.

[`example-worker.test.ts`](../../packages/temporal-host/test/example-worker.test.ts) calls the handlers without Temporal, and [`example-worker.temporal-test.ts`](../../packages/temporal-host/test/example-worker.temporal-test.ts) runs the process against a server.
