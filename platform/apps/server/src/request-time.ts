import { AsyncLocalStorage } from "node:async_hooks";

import type { InPersonsTime } from "@bpmn-lean/platform-contracts";

/**
 * The part of a request's time after which its person is told what is known by then, so that a route still has time to say it. Of 30 seconds
 * these are 24, and not the five of a list: a Run of 13,000 Events took the engine 11.7 s to build up again (TEMPORAL-PROCESS-LIFECYCLE-SPEC), and
 * a shorter limit would refuse its page at each first try.
 */
export const engineShare = 0.8;

/** One request, with the moment until when its person waits for the engine, `Infinity` once it has its answer. */
export type WaitingRequest = { untilMs: number };

/**
 * Knows of whatever the server does for which person's request that is, and until when that person waits. It holds too for work that a
 * request left running, which has no limit any more once the request is answered.
 */
export class RequestTime {
  readonly #requests = new AsyncLocalStorage<WaitingRequest>();

  /** Does `work` for `request`, whose time its owner moves on while the request is still being sent, and ends with its answer. */
  within<Answer>(request: WaitingRequest, work: () => Answer): Answer {
    return this.#requests.run(request, work);
  }

  readonly inPersonsTime: InPersonsTime = async (work, late) => {
    const leftMs = (this.#requests.getStore()?.untilMs ?? Infinity) - performance.now();
    const going = work(Date.now() + leftMs);
    if (leftMs === Infinity) return await going;
    let timer: ReturnType<typeof setTimeout> | undefined;
    const over = new Promise<typeof isLate>((resolve) => { timer = setTimeout(() => { resolve(isLate); }, Math.max(0, leftMs)); });
    try {
      const first = await Promise.race([going, over]);
      return first === isLate ? late() : first;
    } finally {
      clearTimeout(timer);
    }
  };
}

const isLate = Symbol("late");
