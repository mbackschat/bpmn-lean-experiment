/**
 * The process kernel admission runs in, and the one place that calls it for whoever serves callers (`admissionReachFindings` in
 * `scripts/kernel-guards-admission.ts`): no part of a program bounds what its admission costs, so whoever waits for one must
 * be able to end it. A program arrives as JSON text.
 */
// guard-exception(13): the source is a constant of this file, which no part of a model or a request ever reaches, and only such a script can be ended by time.
import { Script } from "node:vm";

import { decodeProgram } from "@bpmn-lean/kernel";
import { admitAll, type AdmissionReport } from "@bpmn-lean/kernel/admission";

import { beginHelper, tellOwner } from "./helper-entry.js";

/** What admission says of a program, or that the codec cannot read it. */
export type AdmissionAnswer = AdmissionReport | "undecodable";

/** `limitMs` ends an admission whose owner is gone without having ended this process; the owner itself ends one far earlier. */
export type AdmissionOrder = Readonly<{ program: string; limitMs: number }>;

export type AdmissionReply = Readonly<{ answer: AdmissionAnswer }> | Readonly<{ fault: Readonly<{ name: string; message: string; stack?: string | undefined }> }>;

let ordered = "";

function answerOrdered(): AdmissionAnswer {
  const decoded = decodeProgram(JSON.parse(ordered));
  return decoded.ok ? admitAll(decoded.value) : "undecodable";
}

// Only a script of `node:vm` has a time limit, which holds for what it calls as well.
const limited = new Script("answerOrdered()");
Object.assign(globalThis, { answerOrdered });

beginHelper();
process.on("message", ({ program, limitMs }: AdmissionOrder) => {
  ordered = program;
  let reply: AdmissionReply;
  try {
    reply = { answer: limited.runInThisContext({ timeout: limitMs }) as AdmissionAnswer };
  } catch (error) {
    const { name, message, stack } = error instanceof Error ? error : new Error(String(error));
    reply = { fault: { name, message, stack } };
  }
  tellOwner(reply);
});
