/** The Activity that has a Script evaluated in a process of its own (`script-processes.ts`), and what an end of that process means. */
import { ApplicationFailure, CancelledFailure, Context } from "@temporalio/activity";

import { scriptReportMs } from "./activity-retry.js";
import { accepted } from "./effect-activities.js";
import { attemptBeatMs } from "./handler-contract.js";
import type { ScriptRequest } from "./host-machine.js";
import { isCount, isRecord } from "./population-attempt.js";
import { EffectResultKind, ScriptFailure, type ScriptResult } from "./port.js";
import { ScriptBroken, ScriptNotBegun, ScriptProcessLost, scriptProcesses, type ScriptProcesses, type ScriptTimes } from "./script-processes.js";

/**
 * How many processes a Script may lose (`ScriptProcessLost`). The operating system ends one for its own lack of memory,
 * which the next attempt may not meet, and as well for a Script whose typed arrays caused that lack, which every attempt would.
 */
export const lostProcessBudget = 3;

/**
 * How long a Script goes on once its Worker was told to stop: less than the 10 s after which Docker ends a container that has no
 * `stop_grace_period`, as the Worker's has none in `compose.yaml`. Then another Worker evaluates it anew.
 */
export const stoppingScriptMs = 8_000;

/**
 * The times of one attempt. The Script's limit ends before the attempt's time does: a result that comes later is dropped,
 * and every attempt would evaluate the Script again to the same end. `longestScriptMs` keeps within an Activity's usual
 * time; this holds where somebody shortened the time of one in Temporal, and leaves at least half of it to the Script.
 * The limit counts from the Script's own begin. An attempt that can no longer give it in full does not begin it,
 * for its end would look like the Script's own.
 */
function timesOf(scriptTimeoutMs: number, attemptMs: number): Pick<ScriptTimes, "timeoutMs" | "beginWithinMs" | "overrunMs"> {
  const longest = Math.ceil(Math.max(attemptMs - scriptReportMs, attemptMs / 2));
  const spare = attemptMs - longest;
  const timeoutMs = Math.min(scriptTimeoutMs, longest);
  return { timeoutMs, beginWithinMs: attemptMs - timeoutMs - spare / 2, overrunMs: spare / 4 };
}

/** What the log says of a Script whose process went on after it failed. */
function evaluated(failure: ScriptFailure, timeoutMs: number): string {
  if (failure === ScriptFailure.Time) return `it did not end at its limit of ${String(timeoutMs)} ms`;
  return failure === ScriptFailure.Name ? "the instance has a variable named undefined, NaN or Infinity" : "it threw an error";
}

/** What a Script's attempts hand on in their heartbeat details, as those of a handler do (`handler-errors.ts`). */
interface ScriptRecord {
  readonly lostProcesses: number;
}
const lostBefore = (found: unknown): number => isRecord(found) && isCount(found["lostProcesses"]) ? found["lostProcesses"] : 0;

export function createScriptActivity(scriptTimeoutMs: number, processes: ScriptProcesses = scriptProcesses, stoppingMs = stoppingScriptMs): { readonly evaluateScript: (request: ScriptRequest) => Promise<ScriptResult> } {
  return {
    evaluateScript: async (request) => {
      const context = Context.current();
      const { cancellationSignal, info: { startToCloseTimeoutMs } } = context;
      let record: ScriptRecord = { lostProcesses: lostBefore(context.info.heartbeatDetails) };
      const over = new AbortController();
      const waiting = new AbortController();
      let stopping: ReturnType<typeof setTimeout> | undefined;
      const cancelled = (): void => {
        const reason = cancellationSignal.reason as CancelledFailure;
        // A pause only keeps the next attempt from being offered (`handler-errors.ts`).
        if (reason.message === "PAUSED") return;
        if (reason.message !== "WORKER_SHUTDOWN") return over.abort(reason);
        const stopped = ApplicationFailure.retryable("the Worker stopped before the Script ended", "WorkerStopped");
        waiting.abort(stopped);
        stopping = setTimeout(() => { over.abort(stopped); }, stoppingMs);
      };
      if (cancellationSignal.aborted) cancelled();
      else cancellationSignal.addEventListener("abort", cancelled, { once: true });
      // The answer to a heartbeat tells of a cancellation.
      const beat = setInterval(() => { context.heartbeat(record); }, attemptBeatMs);
      // Temporal takes a returned failure for a success, so only this line tells it in the log. It has no word of the Script's.
      const logged = (code: ScriptFailure, message: string): void => {
        context.log.warn(`a Script failed: ${message}`, { elementId: request.occurrence.elementId, code });
      };
      const technicalFailure = (scriptFailure: ScriptFailure, message: string): ScriptResult => {
        logged(scriptFailure, message);
        return { kind: EffectResultKind.TechnicalFailure, scriptFailure };
      };
      try {
        const times = timesOf(scriptTimeoutMs, startToCloseTimeoutMs);
        const result = accepted(await processes.evaluate(request, { ...times, signal: over.signal, waitSignal: waiting.signal }), true);
        if ("scriptFailure" in result) {
          logged(result.scriptFailure, evaluated(result.scriptFailure, times.timeoutMs));
        }
        return result;
      } catch (error) {
        if (error instanceof ScriptBroken) return technicalFailure(error.failure, error.message);
        if (error instanceof ScriptProcessLost) {
          record = { lostProcesses: record.lostProcesses + 1 };
          if (record.lostProcesses >= lostProcessBudget) return technicalFailure(ScriptFailure.Lost, `it lost its process ${String(record.lostProcesses)} times, at last so: ${error.message}`);
          context.heartbeat(record);
          throw error;
        }
        if (error instanceof ApplicationFailure || error instanceof CancelledFailure || error instanceof ScriptNotBegun) throw error;
        // The evaluation depends on its request alone, so an attempt after one that could not evaluate it at all, for its language
        // or for a fault of the host, would end the same, and nobody would see an endless one. The Workflow holds the step.
        const { message, name } = error instanceof Error ? error : new Error(String(error));
        throw ApplicationFailure.nonRetryable(message, name);
      } finally {
        clearInterval(beat);
        clearTimeout(stopping);
        cancellationSignal.removeEventListener("abort", cancelled);
      }
    },
  };
}
