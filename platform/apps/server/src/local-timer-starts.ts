import type { DefinitionTimerStartService, DueTimerProcesses } from "@bpmn-lean/platform-definitions";

import type { CloseableResource } from "./runtime.js";

/** The pause between two rounds, and how long after its beginning a round takes up no further process. */
const pauseMs = 10_000;
const roundMs = 10_000;

/**
 * How many processes one round takes up, those whose timer was read longest ago first. A timer that nobody changes is thus read again
 * within the five minutes of `timerReadIntervals` for up to 1,500 of them, where the engine answers in a tenth of a second; for more,
 * the time between two readings grows with their number, and no timer is left out.
 */
const processesInOneRound = 100;

/** How long a process rests whose timers could not be settled, so that a few the engine cannot answer for do not hold up the others. */
const restMs = 60_000;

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
  const restingUntil = new Map<string, number>();
  const round = async (): Promise<void> => {
    const beganMs = now();
    for (const [processId, untilMs] of restingUntil) if (untilMs <= beganMs) restingUntil.delete(processId);
    const listed = await due.listDue(beganMs, processesInOneRound + restingUntil.size);
    for (const processId of listed.filter((one) => !restingUntil.has(one)).slice(0, processesInOneRound)) {
      if (closed || now() >= beganMs + roundMs) return;
      try {
        await timers.settle(processId);
      } catch (error: unknown) {
        reportFailure(error);
        restingUntil.set(processId, now() + restMs);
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
