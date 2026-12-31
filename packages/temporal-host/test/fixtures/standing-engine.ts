/**
 * An engine Worker in a process of its own, for a test that lets one stand: told "stand", its main thread waits and does nothing else,
 * while the SDK's core goes on in threads of its own. It ends by itself, whether it stands or not, and its processes for Scripts with it.
 */
import { NativeConnection } from "@temporalio/worker";

import { createHostWorker } from "@bpmn-lean/temporal-host/worker";

const [address, namespace, taskQueue, identity, endsAfterMs] = process.argv.slice(2) as [string, string, string, string, string];
const end = Number(endsAfterMs);
setTimeout(() => { process.exit(0); }, end);

const connection = await NativeConnection.connect({ address });
const worker = await createHostWorker({ connection, namespace, taskQueue, identity, effects: [], scriptTimeoutMs: 1_000 });
void worker.run();
process.on("message", (word) => {
  if (word !== "stand") return;
  process.send!("stands", () => {
    // No timer fires from here on.
    Atomics.wait(new Int32Array(new SharedArrayBuffer(4)), 0, 0, Math.max(0, end - performance.now()));
    process.exit(0);
  });
});
process.send!("serves");
