/**
 * V8 fails a check of its own in the first `times` processes that are given the program, with a `gate` once that file exists;
 * the one after them does what `then` says. With `stays` none of them is gone by itself after V8's words.
 */
import { appendFileSync, existsSync, readFileSync } from "node:fs";
import { setTimeout as pause } from "node:timers/promises";

import type { AdmissionOrder, AdmissionReply } from "../../../src/admission-process.ts";
import { failV8Check, fillHeap, type Staying } from "../v8-check-failure.ts";

export type Checking = Readonly<{ log: string; name: string; times: number; gate?: string; stays?: NonNullable<Staying["stays"]>; then: "answer" | "both" | "exit" | "fault" | "memory" | "nothing" }>;

process.on("message", async ({ program }: AdmissionOrder) => {
  const { log, name, times, gate, stays, then } = JSON.parse(program) as Checking;
  appendFileSync(log, `${name}\n`);
  const given = readFileSync(log, "utf8").split("\n").filter((line) => line === name).length;
  if (given <= times) {
    for (let polls = 0; gate !== undefined && !existsSync(gate) && polls < 6_000; polls += 1) await pause(5);
    return failV8Check({ stays });
  }
  switch (then) {
    case "answer": process.send?.({ answer: { refusals: [], skipped: [] } } satisfies AdmissionReply); break;
    case "both": failV8Check({ memory: true, stays }); break;
    case "exit": process.exit(3); break;
    case "fault": process.send?.({ fault: { name: "RangeError", message: "Maximum call stack size exceeded" } } satisfies AdmissionReply); break;
    case "memory": fillHeap({ stays }); break;
    case "nothing": break;
  }
});
