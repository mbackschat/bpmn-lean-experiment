import { timerReadIntervals } from "@bpmn-lean/platform-definitions";
import type { DefinitionTimerStartService, DueTimerProcesses } from "@bpmn-lean/platform-definitions";

import type { CloseableResource } from "./runtime.js";

/** The pause between two rounds, and how long after its beginning a round takes up no further process. */
const pauseMs = 10_000;
const roundMs = 10_000;

/**
 * How many processes one round takes up, those with an unconfirmed timer first and then those whose timer was read longest ago. A timer that nobody changes is thus read again
 * within the five minutes of `timerReadIntervals` for up to 1,500 of them, where the engine answers in a tenth of a second; for more,
 * the time between two readings grows with their number, and only one that failed may be left out.
 */
const processesInOneRound = 100;

/**
 * How long a process rests whose timers could not be settled: this long after the first failure and twice as long after each further one,
 * but no longer than a timer waits for its reading. A question that no Worker answers can take a whole round, so such a process also
 * comes after all the others, however long they have waited.
 */
const restMs = 60_000;
const longestRestMs = timerReadIntervals.otherwiseMs;

type TimerRoundsOptions = Readonly<{
  timers: Pick<DefinitionTimerStartService, "settle">;
  due: DueTimerProcesses;
  reportFailure: (error: unknown) => void;
  now?: () => number;
  wait?: (run: () => void, ms: number) => ReturnType<typeof setTimeout>;
}>;

/**
 * Local mode's orders to the engine's timers and readings of them, beside the server from its start on; in shared mode the recovery
 * Workers do both. Closing it lets no further process begin and waits for the running one.
 */
export function startTimerRounds({ timers, due, reportFailure, now = Date.now, wait = setTimeout }: TimerRoundsOptions): CloseableResource {
  let closed = false;
  let timer: ReturnType<typeof setTimeout> | undefined;
  const failed = new Map<string, Readonly<{ restMs: number; untilMs: number }>>();
  const round = async (): Promise<void> => {
    const beganMs = now();
    const listed = await due.listDue(beganMs, processesInOneRound + failed.size);
    const rested = listed.filter((processId) => (failed.get(processId)?.untilMs ?? Infinity) <= beganMs);
    for (const processId of [...listed.filter((one) => !failed.has(one)), ...rested].slice(0, processesInOneRound)) {
      if (closed || now() >= beganMs + roundMs) return;
      try {
        await timers.settle(processId);
        failed.delete(processId);
      } catch (error: unknown) {
        reportFailure(error);
        const before = failed.get(processId);
        const nextMs = before === undefined ? restMs : Math.min(2 * before.restMs, longestRestMs);
        failed.set(processId, { restMs: nextMs, untilMs: now() + nextMs });
      }
    }
  };
  const begin = async (): Promise<void> => {
    await round().catch(reportFailure);
    if (!closed) timer = wait(() => { running = begin(); }, pauseMs);
  };
  let running = begin();
  return { close: async () => {
    closed = true;
    clearTimeout(timer);
    await running;
  } };
}
