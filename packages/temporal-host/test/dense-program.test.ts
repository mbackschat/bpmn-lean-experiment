/**
 * What a Workflow computes over a program whose admission takes 40 s of processor time: 28 Parallel Gateways with a Sequence
 * Flow to every later one. No Workflow admits (`run-verdict.ts`), so what else it does with a whole program has to stay
 * far below the 5 s after which the SDK ends its code. The bound leaves a hosted runner twenty times what each took here
 * at most (76 ms, the first step; 2026-12-28).
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { meshed } from "./fixtures/programs.ts";

const { kernelPort } = await import(new URL("../dist/kernel-port.js", import.meta.url).href) as typeof import("../src/kernel-port.ts");
const { populationPort } = await import(new URL("../dist/population-port.js", import.meta.url).href) as typeof import("../src/population-port.ts");

const boundMs = 1_500;

/** What `work` answers, in at most `boundMs` of this process's processor time. */
function quick<T>(context: { diagnostic(message: string): void }, what: string, work: () => T): T {
  const before = process.cpuUsage();
  const answer = work();
  const { user, system } = process.cpuUsage(before);
  const took = Math.round((user + system) / 1_000);
  context.diagnostic(`${what} ${String(took)} ms`);
  assert.ok(took < boundMs, `${what} took ${String(took)} ms`);
  return answer;
}

test("a Workflow reads, summarizes and starts a dense program within a small part of its time", async (context) => {
  const json = await meshed(28, "Dense");
  const program = quick(context, "decode", () => kernelPort.decodeProgram(json));
  quick(context, "requirements", () => kernelPort.requirements(program));
  quick(context, "deployment summary", () => populationPort.deploymentSummary(program));
  const { input } = kernelPort.decodeStimulus({ kind: "start", commandId: "start", instanceId: "I", variables: [], at: 0 });
  const stepped = quick(context, "first step", () => kernelPort.step(program, null, input));
  assert.ok(stepped.committed);
  assert.deepEqual(kernelPort.hostView(program, stepped.state).openWaits.map(({ id }) => id.elementId), ["Task"]);
});
