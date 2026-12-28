/** Small Workflows of the history-wait trial: they show what the server does with an ask, apart from the host, which has none yet. */
import { condition, continueAsNew, defineSignal, proxyActivities, setHandler, sleep, upsertMemo, workflowInfo } from "@temporalio/workflow";

export type IntakeActivities = { store(request: Readonly<{ revision: number; ms: number }>): Promise<number> };

const intake = (queue: string, startToCloseTimeout: number) => proxyActivities<IntakeActivities>({
  taskQueue: queue, startToCloseTimeout, retry: { initialInterval: 200, backoffCoefficient: 1 },
});

export type AskInput = Readonly<{ queue: string; startToCloseMs: number; leaveAfterMs: number | null; run: number }>;

/** Asks once and returns the answer; with `leaveAfterMs` its first Run continues as new while the ask is open, and the next returns. */
export async function asker({ queue, startToCloseMs, leaveAfterMs, run }: AskInput): Promise<number> {
  if (run > 1) return -1;
  const answer = intake(queue, startToCloseMs).store({ revision: 7, ms: 0 });
  if (leaveAfterMs === null) return answer;
  answer.catch(() => undefined);
  await sleep(leaveAfterMs);
  return continueAsNew<typeof asker>({ queue, startToCloseMs, leaveAfterMs, run: run + 1 });
}

export type LeavingReport = Readonly<{ tries: number; head: number; events: number; tookMs: number; left: boolean }>;
export type LeavingInput = Readonly<{
  queue: string;
  everyMs: number;
  askMs: number;
  /** Whether a Timer that fires while an ask is open waits for its answer, as its due time lets the next Run fire it as well. */
  holds: boolean;
  forMs: number;
  told: LeavingReport | null;
}>;

/**
 * The turn of a due Run: its Timer moves the head every `everyMs`, it asks for the head, and leaves when the answer still
 * names the head. The next Run returns how that went; a Run that found no turn within `forMs` returns it itself.
 */
export async function leaving(input: LeavingInput): Promise<LeavingReport> {
  if (input.told !== null) return input.told;
  const from = Date.now();
  let head = 0;
  let asking = false;
  let over = false;
  const timers = async (): Promise<void> => {
    for (let due = from + input.everyMs; !over; due += input.everyMs) {
      await sleep(Math.max(1, due - Date.now()));
      if (input.holds) await condition(() => !asking || over);
      if (!over) head += 1;
    }
  };
  timers().catch(() => undefined);
  await condition(() => head >= 3);
  const { store } = intake(input.queue, 30_000);
  for (let tries = 1; ; tries += 1) {
    asking = true;
    const revision = await store({ revision: head, ms: input.askMs });
    asking = false;
    const report = { tries, head, events: workflowInfo().historyLength, tookMs: Date.now() - from, left: revision === head };
    if (report.left) {
      over = true;
      return continueAsNew<typeof leaving>({ ...input, told: report });
    }
    if (report.tookMs > input.forMs) return report;
  }
}

export const goOn = defineSignal("goOn");

/** Writes a memo in its first Run and none in its second; each Run waits for `goOn`. */
export async function noted(run: number): Promise<void> {
  let told = false;
  setHandler(goOn, () => { told = true; });
  if (run === 1) upsertMemo({ waitingSince: "first" });
  await condition(() => told);
  if (run === 1) await continueAsNew<typeof noted>(2);
}
