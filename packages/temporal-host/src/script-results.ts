/**
 * A scenario with its Script Tasks' recorded results, the differential's single source of a Script's result
 * ([script semantics](../../../docs/kernel/semantics/SCRIPT-SEMANTICS-SPEC.md#witness-plan)): Lean never evaluates
 * JavaScript, so the host evaluator computes each result once and every kernel target takes it as the same input.
 *
 * The run follows the kernel runner's rule: an input that commits opens the next, a rejected one that is not last is
 * passed over, and any other outcome ends it. After each committed input, every open Script effect the scenario has
 * not yet been answered for (by occurrence, failure count and retries left) is evaluated over what the host hands it of
 * its committed arguments (`script-variables.ts`), and its result becomes an `effectResult` input right after, named
 * `script-result:<element>:<activation>:<failures>:<retries>`, so a result opening another Script, or a failed run
 * leaving the Script for its next run, is answered in turn. Inputs after the run ends are kept as written.
 */
import { MessageChannel, Worker, receiveMessageOnPort } from "node:worker_threads";

import { admittingPort } from "./admitting-port.js";
import { hostWork, WorkKind, type ScriptRequest } from "./host-machine.js";
import { kernelPort } from "./kernel-port.js";
import { EffectResultKind, type JsonValue, type ScriptResult } from "./port.js";
import type { ScriptOptions } from "./script-handler.js";
import type { RecordedOrder } from "./script-results-thread.js";
import { scriptRequest } from "./script-variables.js";

type Stimulus = { readonly [key: string]: JsonValue };

function outcomeJson(result: ScriptResult): JsonValue {
  switch (result.kind) {
    case EffectResultKind.Success:
      return { kind: "success", outputs: result.outputs.map(({ name, value }) => ({ name, value })) };
    case EffectResultKind.BusinessFailure:
      return { kind: "businessFailure", code: result.code, message: result.message, outputs: result.outputs.map(({ name, value }) => ({ name, value })) };
    case EffectResultKind.TechnicalFailure:
      return { kind: "technicalFailure", ...("scriptFailure" in result ? { message: result.scriptFailure } : {}) };
    case EffectResultKind.Unsupported:
      return { kind: "unsupported", code: result.code };
  }
}

/** Longer than the thread takes to begin and to answer beside the Script's own limit. */
const threadMs = 30_000;

let thread: Worker | undefined;

/** The Script's result, for which this thread stands still: the callers' own runs are synchronous. */
function evaluated(request: ScriptRequest, options: ScriptOptions): ScriptResult {
  thread ??= new Worker(new URL("./script-results-thread.js", import.meta.url));
  thread.unref();
  const { port1, port2 } = new MessageChannel();
  const sent = new Int32Array(new SharedArrayBuffer(4));
  thread.postMessage({ request, options, answer: port2, sent } satisfies RecordedOrder, [port2]);
  Atomics.wait(sent, 0, 0, options.timeoutMs + threadMs);
  const reply = receiveMessageOnPort(port1)?.message as { readonly result: ScriptResult } | { readonly fault: unknown } | undefined;
  port1.close();
  if (reply === undefined) throw new Error("the thread of the recorded Scripts gave no answer");
  if ("fault" in reply) throw reply.fault;
  return reply.result;
}

/** The scenario with each Script's result inserted; one whose run opens no Script effect keeps its inputs. */
export function withScriptResults(programJson: JsonValue, scenarioJson: JsonValue, options: ScriptOptions): JsonValue {
  const program = kernelPort.decodeProgram(programJson);
  const scenario = scenarioJson as { readonly stimuli: readonly Stimulus[] };
  const pending = [...scenario.stimuli];
  const stimuli: Stimulus[] = [];
  const answered = new Set<string>();
  let state: Parameters<typeof kernelPort.encodeState>[0] | null = null;
  let running = admittingPort.admit(program) === null;
  while (pending.length > 0) {
    const stimulus = pending.shift()!;
    stimuli.push(stimulus);
    if (!running) continue;
    const step = kernelPort.step(program, state, kernelPort.decodeStimulus(stimulus).input);
    if (!step.committed) {
      running = step.rejected && pending.length > 0;
      continue;
    }
    state = step.state;
    const results: Stimulus[] = [];
    for (const wait of kernelPort.hostView(program, state).openWaits) {
      const work = hostWork(wait);
      if (work?.kind !== WorkKind.Effect) continue;
      const { effect } = work;
      const script = kernelPort.scriptOf(program, wait);
      if (script === null) continue;
      const run = `${String(effect.failures)}:${String(effect.retries)}`;
      const commandId = `script-result:${wait.id.elementId}:${String(wait.id.activation)}:${run}`;
      const key = JSON.stringify([wait.id.processInstanceId, commandId]);
      if (answered.has(key)) continue;
      answered.add(key);
      const result = evaluated(scriptRequest({ key: commandId, occurrence: wait.id, script }, effect.arguments), options);
      results.push({
        kind: "effectResult", commandId,
        occurrence: { processInstanceId: wait.id.processInstanceId, elementId: wait.id.elementId, activation: wait.id.activation },
        outcome: outcomeJson(result),
      });
    }
    pending.unshift(...results);
  }
  return { ...scenario, stimuli } as JsonValue;
}
