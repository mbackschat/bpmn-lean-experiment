/** PROBE, never merged: what the steps of a Worker do, kind by kind, told every quarter of a minute in one line that begins with `STEPS`. */
import type { GateEvent } from "./rebuild-gate.js";

/** One kind of Workflow in one span; `Ms` are sums. */
interface Kind {
  /** Activations, of which a step has at least one, those that only repeat a history, and those with a question, which the core marks as repetitions as well. */
  turns: number; replayed: number; asked: number;
  /** From an activation to its answer, so its wait for the Workflow thread and its work; the longest as well. */
  turnMs: number; longestMs: number;
  /** From the moment the server handed the step over to the first activation that is no repetition, and to its answer. */
  waitedMs: number; heldMs: number; oldestMs: number; lives: number;
  /** Runs built from their history, and by gate: those that waited, had a turn, were given back, and turns that took longer than a step may. */
  rebuilt: number; rebuildMs: number;
  readonly gate: Partial<Record<GateEvent, number>>;
  /** Why the core let go of a Run, by the SDK's number. */
  readonly dropped: Record<string, number>;
}
const empty = (): Kind => ({ turns: 0, replayed: 0, asked: 0, turnMs: 0, longestMs: 0, waitedMs: 0, heldMs: 0, oldestMs: 0, lives: 0, rebuilt: 0, rebuildMs: 0, gate: {}, dropped: {} });
/** The SDK's `EvictionReason` (1.27.0, `workflow_activation.proto`). */
const reasons: Readonly<Record<number, string>> = { 1: "cache full", 2: "cache miss", 3: "nondeterminism", 4: "step failed", 6: "too late", 7: "something came", 8: "fatal", 9: "history", 10: "ended" };
const spanMs = 15_000;

/** The steps of one Worker; without `INTAKE_TELLS` it does nothing. */
export class StepMinutes {
  readonly #kinds = new Map<string, Kind>();
  readonly #types = new Map<string, string>();
  readonly #line = new Set<string>();
  readonly #rebuilt = new Set<string>();
  #longestLine = 0;
  #under = 0;
  #most = 0;
  readonly isOn = process.env["INTAKE_TELLS"] === "1";
  constructor(name: string, stopping: AbortSignal) {
    if (!this.isOn) return;
    const timer = setInterval(() => { this.#tell(name); }, spanMs);
    timer.unref();
    stopping.addEventListener("abort", () => { clearInterval(timer); this.#tell(name); }, { once: true });
  }
  #of(runId: string): Kind {
    const type = this.#types.get(runId) ?? "unknown";
    const kind = this.#kinds.get(type) ?? empty();
    this.#kinds.set(type, kind);
    return kind;
  }
  #tell(name: string): void {
    console.log(`STEPS ${JSON.stringify({ worker: name, atMs: Date.now(), turnsAtOnce: this.#most, line: this.#longestLine, kinds: Object.fromEntries([...this.#kinds].map(([type, kind]) => [type, Object.fromEntries(Object.entries(kind).map(([field, value]) => [field, typeof value === "number" ? Math.round(value) : value]))])) })}`);
    this.#kinds.clear();
    [this.#most, this.#longestLine] = [this.#under, this.#line.size];
  }
  names(runId: string, type: string): void { if (this.isOn) this.#types.set(runId, type); }
  /** `startedMs` is when the server handed the step over, by its clock on the same machine. */
  async turn<T>(runId: string, is: "step" | "repetition" | "question", startedMs: number | null, work: () => Promise<T>): Promise<T> {
    if (!this.isOn) return await work();
    const fromMs = performance.now();
    const beganMs = Date.now();
    this.#under += 1;
    this.#most = Math.max(this.#most, this.#under);
    try { return await work(); } finally {
      this.#under -= 1;
      const kind = this.#of(runId);
      const tookMs = performance.now() - fromMs;
      kind.turns += 1;
      kind.turnMs += tookMs;
      kind.longestMs = Math.max(kind.longestMs, tookMs);
      if (is === "question") kind.asked += 1;
      else if (is === "repetition") kind.replayed += 1;
      else if (startedMs !== null) {
        kind.lives += 1;
        kind.waitedMs += beganMs - startedMs;
        const heldMs = Date.now() - startedMs;
        kind.heldMs += heldMs;
        kind.oldestMs = Math.max(kind.oldestMs, heldMs);
      }
    }
  }
  passes(runId: string, event: GateEvent, waits: boolean): void {
    if (!this.isOn) return;
    const { gate } = this.#of(runId);
    gate[event] = (gate[event] ?? 0) + 1;
    if (waits) { this.#line.add(runId); this.#rebuilt.delete(runId); } else this.#line.delete(runId);
    this.#longestLine = Math.max(this.#longestLine, this.#line.size);
  }
  rebuilt(runId: string, ms: number): void { if (!this.isOn || this.#rebuilt.has(runId)) return; this.#rebuilt.add(runId); const kind = this.#of(runId); kind.rebuilt += 1; kind.rebuildMs += ms; }
  dropped(runId: string, reason: number | null | undefined): void {
    if (!this.isOn) return;
    const { dropped } = this.#of(runId);
    const why = reasons[reason ?? 0] ?? String(reason);
    dropped[why] = (dropped[why] ?? 0) + 1;
    this.#types.delete(runId);
    this.#rebuilt.delete(runId);
  }
}
