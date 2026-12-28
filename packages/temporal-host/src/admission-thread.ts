/**
 * The thread kernel admission runs in, and the one place that calls it for whoever serves callers (`admissionReachFindings` in
 * `scripts/kernel-guards-admission.ts`): no part of a program bounds what its admission costs, so whoever waits for one must
 * be able to end it. A program arrives as JSON text. An exception ends the thread, which its service reads as no verdict.
 */
import { parentPort } from "node:worker_threads";

import { decodeProgram } from "@bpmn-lean/kernel";
import { admitAll, type AdmissionReport } from "@bpmn-lean/kernel/admission";

/** What admission says of a program, or that the codec cannot read it. */
export type AdmissionAnswer = AdmissionReport | "undecodable";

if (parentPort === null) throw new Error("the admission thread needs a parent port");
const port = parentPort;

port.on("message", (program: string) => {
  const decoded = decodeProgram(JSON.parse(program));
  port.postMessage((decoded.ok ? admitAll(decoded.value) : "undecodable") satisfies AdmissionAnswer);
});
