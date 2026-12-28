/**
 * A process of its own whose admission thread fills a heap of 32 MB. It prints what the admission came to and which limit its
 * threads really get, which only a process still alive can do.
 */
import { Worker } from "node:worker_threads";

const { AdmissionService, admissionLimits } =
  await import(new URL("../../dist/admission-service.js", import.meta.url).href) as typeof import("../../src/admission-service.ts");

const heapMb = 32;
const limit = await new Promise((resolve, reject) => {
  new Worker("require('node:worker_threads').parentPort.postMessage(require('node:v8').getHeapStatistics().heap_size_limit)",
    { eval: true, resourceLimits: { maxOldGenerationSizeMb: heapMb } }).once("message", resolve).once("error", reject);
});
const service = new AdmissionService({ ...admissionLimits, heapMb }, new URL("./admission-threads/filling-thread.ts", import.meta.url));
const verdict = await service.admit({}, 30_000, () => undefined);
console.log(JSON.stringify({ limit, unfinished: typeof verdict === "object" && "unfinished" in verdict ? verdict.unfinished.constructor.name : verdict }));
