/**
 * V8 fails a check of its own in the first `times` processes that are given the program, with a `gate` once that file exists;
 * the one after them does what `then` says.
 */
import { appendFileSync, existsSync, readFileSync } from "node:fs";
import { setTimeout as pause } from "node:timers/promises";

import type { AdmissionOrder, AdmissionReply } from "../../../src/admission-process.ts";
import { failV8Check, fillHeap } from "../v8-check-failure.ts";

export type Checking = Readonly<{ log: string; name: string; times: number; gate?: string; then: "answer" | "both" | "exit" | "fault" | "memory" | "nothing" }>;

process.on("message", async ({ program }: AdmissionOrder) => {
  const { log, name, times, gate, then } = JSON.parse(program) as Checking;
  appendFileSync(log, `${name}\n`);
  const given = readFileSync(log, "utf8").split("\n").filter((line) => line === name).length;
  if (given <= times) {
    for (let polls = 0; gate !== undefined && !existsSync(gate) && polls < 6_000; polls += 1) await pause(5);
    return failV8Check();
  }
  switch (then) {
    case "answer": process.send?.({ answer: { refusals: [], skipped: [] } } satisfies AdmissionReply); break;
    case "both": failV8Check({ memory: true }); break;
    case "exit": process.exit(3); break;
    case "fault": process.send?.({ fault: { name: "RangeError", message: "Maximum call stack size exceeded" } } satisfies AdmissionReply); break;
    case "memory": fillHeap(); break;
    case "nothing": break;
  }
});
