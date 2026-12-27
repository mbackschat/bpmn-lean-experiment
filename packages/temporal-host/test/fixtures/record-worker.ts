/**
 * A Worker in a process of its own that kills itself, without a word to the server, at one moment of a rollover:
 * `beforeSending` as it encodes a Run's record, so that the completion with the continuation is never sent; `afterClosing`
 * as it decodes the argument of the next Run, whose first Workflow Task it then holds. `never` serves on.
 */
import { NativeConnection, Worker } from "@temporalio/worker";

import { createHostActivities, loadWorkflowBundle } from "@bpmn-lean/temporal-host/worker";

const [address, namespace, taskQueue, dies] = process.argv.slice(2);
if (address === undefined || namespace === undefined || taskQueue === undefined || dies === undefined) throw new Error("usage: address namespace queue moment");
// It ends by itself, whatever becomes of its parent.
setTimeout(() => { process.exit(3); }, 120_000).unref();

const seen = (payloads: readonly { readonly data?: Uint8Array | null }[], mark: string): boolean =>
  payloads.some(({ data }) => data != null && Buffer.from(data).subarray(0, 200).includes(mark));
const connection = await NativeConnection.connect({ address });
const worker = await Worker.create({
  connection, namespace, taskQueue, workflowBundle: await loadWorkflowBundle(),
  activities: { ...createHostActivities({ effects: async () => { throw new Error("no effect runs"); }, scriptTimeoutMs: 1_000 }) },
  dataConverter: { payloadCodecs: [{
    encode: async (payloads) => {
      if (dies === "beforeSending" && seen(payloads, "\"publicationRecord\"")) process.kill(process.pid, "SIGKILL");
      return payloads;
    },
    decode: async (payloads) => {
      if (dies === "afterClosing" && seen(payloads, "\"kind\":\"continue\"")) process.kill(process.pid, "SIGKILL");
      return payloads;
    },
  }] },
});
console.log("serving");
await worker.run();
