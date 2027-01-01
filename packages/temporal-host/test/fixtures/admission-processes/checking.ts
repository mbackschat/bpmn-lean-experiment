/** V8 fails a check of its own in the first `times` processes that are given the program; the one after them does what `then` says. */
import { appendFileSync, readFileSync } from "node:fs";

import type { AdmissionOrder, AdmissionReply } from "../../../src/admission-process.ts";
import { failV8Check } from "../v8-check-failure.ts";

export type Checking = Readonly<{ log: string; name: string; times: number; then: "answer" | "both" | "exit" | "fault" | "fill" }>;

process.on("message", ({ program }: AdmissionOrder) => {
  const { log, name, times, then } = JSON.parse(program) as Checking;
  appendFileSync(log, `${name}\n`);
  const given = readFileSync(log, "utf8").split("\n").filter((line) => line === name).length;
  if (given <= times) return failV8Check();
  switch (then) {
    case "answer": process.send?.({ answer: { refusals: [], skipped: [] } } satisfies AdmissionReply); break;
    case "both": failV8Check({ memory: true }); break;
    case "exit": process.exit(3); break;
    case "fault": process.send?.({ fault: { name: "RangeError", message: "Maximum call stack size exceeded" } } satisfies AdmissionReply); break;
    case "fill": for (const kept: object[] = [];;) kept.push({ kept: kept.length });
  }
});
