/**
 * Tells a Temporal that is away from one that is slow, for a question that has no answer yet. The question itself cannot: a
 * Query waits for a Worker, and that of a closed Run takes up to 13.4 s (`earlier-runs.ts`), while the SDK sets no deadline
 * and repeats an unreachable server's request ten times over about 19 s (SDK 1.27.0, `grpc-retry.js`; measured 2026-12-31). So the
 * server is asked a second one, which it answers by itself and at once, and only its silence to both ends the first.
 */
import { isGrpcServiceError, type Client } from "@temporalio/client";

import { Reading, sendingBefore, sendingFor, sendingForAll, sendingOnce } from "./send-limit.js";

export interface WatchTimes {
  /** How long a question goes unanswered before the server is looked for, and again after each look that found it. */
  readonly quietMs: number;
  /** The pause before the next look where nobody could be reached. The SDK's own repeats would go on after the question is over. */
  readonly againMs: number;
  /** How long a server that gives no sign keeps a person waiting. */
  readonly awayMs: number;
}

const watchTimes: WatchTimes = { quietMs: 2_000, againMs: 500, awayMs: 5_000 };

enum Found {
  /** It answered, a refusal included. */
  There,
  /** It took the request and gave no answer for `awayMs` less `quietMs`. */
  Silent,
  /** The connection could not reach it, which may be over at once. */
  Unreachable,
}

/** The gRPC statuses DEADLINE_EXCEEDED and UNAVAILABLE ([status codes](https://grpc.github.io/grpc/core/md_doc_statuscodes.html)); every other one is the server's. */
const foundByCode: Readonly<Record<number, Found>> = { 4: Found.Silent, 14: Found.Unreachable };

/** What Temporal was asked may still arrive. */
export class TemporalAwayError extends Error {
  override readonly name = "TemporalAwayError";

  constructor() {
    super("Temporal is away: it cannot be reached, or takes requests and answers none");
  }
}

export class ServerWatch {
  #look: Promise<Found> | null = null;

  constructor(private readonly client: Client, private readonly times: WatchTimes = watchTimes) {}

  /**
   * What `ask` answers, however many requests and however long that takes, as long as the server is there. It only reads: once
   * it is given up the request under way may go on until the connection ends it.
   */
  async whileThere<T>(ask: () => Promise<T>): Promise<T> {
    const { quietMs, againMs, awayMs } = this.times;
    const reading = new Reading(awayMs);
    let timer: NodeJS.Timeout | undefined;
    const gone = new Promise<never>((_resolve, reject) => {
      const after = (ms: number, then: () => void): void => {
        timer = setTimeout(then, ms);
        // The question under way is what keeps a process alive.
        timer.unref();
      };
      const lookIn = (ms: number): void => { after(ms, () => { void this.#lookForServer().then(judge); }); };
      const judge = (found: Found): void => {
        if (reading.over) return;
        if (found === Found.There) {
          reading.answered();
          lookIn(quietMs);
          return;
        }
        // A request of the reading may have been answered since the look began, which may also have begun for another reader.
        const leftMs = reading.awayFromEpochMs - Date.now();
        const quietLeftMs = leftMs - (awayMs - quietMs);
        if (leftMs <= 0) reject(new TemporalAwayError());
        else if (found === Found.Unreachable) lookIn(Math.min(againMs, leftMs));
        else if (quietLeftMs > 0) lookIn(quietLeftMs);
        else after(leftMs, () => { judge(found); });
      };
      lookIn(quietMs);
    });
    try {
      return await Promise.race([sendingFor(reading, ask), gone]);
    } finally {
      reading.over = true;
      clearTimeout(timer);
    }
  }

  /** Any number of callers share one look. */
  #lookForServer(): Promise<Found> {
    const { quietMs, awayMs } = this.times;
    return this.#look ??= sendingForAll(async () => {
      try {
        await sendingOnce(() => sendingBefore(Date.now() + awayMs - quietMs, () => this.client.workflowService.getSystemInfo({})));
        return Found.There;
      } catch (error) {
        return isGrpcServiceError(error) ? foundByCode[error.code] ?? Found.There : Found.There;
      } finally {
        this.#look = null;
      }
    });
  }
}
