import type { RecoveryHandlerContext } from "./recovery-contracts.js";

/** The share of an attempt's remaining time an engine may use for its answer; the rest is for writing down its silence. */
const answerShare = 0.75;

/**
 * Asks an engine inside one recovery attempt and rejects when it stays silent for too long.
 *
 * An engine without a Worker never answers. An attempt that ran out with it would leave no record and be retried at the
 * family's shortest delay; as a lost answer the item is `Undecided` and backs off, and a later attempt gets the first
 * answer, since the engine keeps it for the repeated request.
 */
export async function answerWithinAttempt<Answer>(
  ask: () => Promise<Answer>,
  { deadlineEpochMs }: Pick<RecoveryHandlerContext, "deadlineEpochMs">,
): Promise<Answer> {
  let timer: ReturnType<typeof setTimeout> | undefined;
  const silent = new Promise<never>((_resolve, reject) => {
    timer = setTimeout(
      () => reject(new Error("the engine did not answer in time")),
      Math.max(0, (deadlineEpochMs - Date.now()) * answerShare),
    );
  });
  try {
    return await Promise.race([ask(), silent]);
  } finally {
    clearTimeout(timer);
  }
}
