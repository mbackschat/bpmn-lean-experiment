/**
 * Preloaded with `--import`, so that it also stands in the SDK's thread for Workflows. There it adds up the entries into
 * Workflow code that belong to a replay, and writes one line to `REPLAY_RECORD` once the replayed Run goes on with something
 * new, or is followed by another Run before it got there.
 */
import { appendFileSync } from "node:fs";
import vm from "node:vm";
import { isMainThread } from "node:worker_threads";

interface Replay { readonly runId: string; readonly from: number; entries: number; activations: number; ms: number; cpuMs: number; longest: number }
interface Activation { readonly runId: string; readonly isReplaying: boolean }

const record = process.env["REPLAY_RECORD"];
if (!isMainThread && record !== undefined) {
  const original = vm.Script.prototype.runInContext;
  let replay: Replay | null = null;
  const write = ({ runId, from, entries, activations, ms, cpuMs, longest }: Replay, caughtUp: boolean): void => {
    appendFileSync(record, `${JSON.stringify({ runId, caughtUp, wallMs: Math.round(performance.now() - from), entries, activations,
      ms: Math.round(ms), cpuMs: Math.round(cpuMs), longestMs: Math.round(longest) })}\n`);
  };
  vm.Script.prototype.runInContext = function (this: vm.Script, context: vm.Context, options?: vm.RunningScriptInNewContextOptions): unknown {
    // What the SDK calls in the Workflow's context: the holder, the name and the arguments (1.27.0, `reusable-vm.js`).
    const call = context["__temporal_args"] as readonly [unknown, string, readonly unknown[]] | undefined;
    if (call === undefined) return original.call(this, context, options);
    if (call[1] === "activate") {
      const { runId, isReplaying } = call[2][0] as Activation;
      if (replay !== null && (runId !== replay.runId || !isReplaying)) {
        write(replay, runId === replay.runId);
        replay = null;
      }
      if (isReplaying) {
        replay ??= { runId, from: performance.now(), entries: 0, activations: 0, ms: 0, cpuMs: 0, longest: 0 };
        replay.activations += 1;
      }
    }
    if (replay === null) return original.call(this, context, options);
    const [cpu, at] = [process.threadCpuUsage(), performance.now()];
    try {
      return original.call(this, context, options);
    } finally {
      const [ms, used] = [performance.now() - at, process.threadCpuUsage(cpu)];
      replay.entries += 1;
      replay.ms += ms;
      replay.cpuMs += (used.user + used.system) / 1_000;
      replay.longest = Math.max(replay.longest, ms);
    }
  };
}
