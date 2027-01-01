import type { RecoveryHandlerContext } from "./recovery-contracts.js";

/** The share of an attempt's remaining time an engine may use for its answer; the rest is for writing down its silence. */
const answerShare = 0.75;

/**
 * Asks an engine inside one recovery attempt and rejects when it stays silent for too long.
 *
 * An engine without a Worker never answers. An attempt that ran out with it would leave no record; as a lost answer the item
 * is `Undecided` with what is to be written of it, and a later attempt gets the first answer, since the engine keeps it for
 * the repeated request.
 *
 * The rejection stops nothing that `ask` has under way, and the next attempt may settle the item meanwhile. So `ask` is
 * told when the wait ends, and from then on sends no request that changes anything; an attempt that is over already asks
 * nothing at all. What was sent before cannot be taken back, and a later attempt has to reckon with it.
 */
export async function answerWithinAttempt<Answer>(
  ask: (waitsUntilEpochMs: number) => Promise<Answer>,
  { deadlineEpochMs, endQuestion }: Pick<RecoveryHandlerContext, "deadlineEpochMs" | "endQuestion">,
): Promise<Answer> {
  const now = Date.now();
  if (now >= deadlineEpochMs) throw new Error("the attempt has no time left to ask the engine");
  const waitMs = Math.ceil((deadlineEpochMs - now) * answerShare);
  let timer: ReturnType<typeof setTimeout> | undefined;
  const silent = new Promise<never>((_resolve, reject) => {
    const end = () => { reject(new Error("the engine did not answer in time")); };
    timer = setTimeout(end, waitMs);
    if (endQuestion?.aborted === true) end();
    endQuestion?.addEventListener("abort", end, { once: true });
  });
  try {
    return await Promise.race([ask(now + waitMs), silent]);
  } finally {
    clearTimeout(timer);
  }
}
