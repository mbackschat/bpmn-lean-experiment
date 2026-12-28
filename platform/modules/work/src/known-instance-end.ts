import type { KnownInstanceEnds } from "./work-contracts.js";

/** The port gave no answer in time, which tells nothing of the instance. */
export class KnownEndSilenceError extends Error {
  constructor() {
    super("nobody told in time whether the end of the instance is known");
    this.name = "KnownEndSilenceError";
  }
}

/** Rejects with the port's own failure, or with {@link KnownEndSilenceError} after `limitMs`. */
export async function askForKnownEnd(ends: KnownInstanceEnds, processInstanceId: string, limitMs: number): Promise<boolean> {
  let timer: ReturnType<typeof setTimeout> | undefined;
  const silent = new Promise<never>((_resolve, reject) => {
    timer = setTimeout(() => reject(new KnownEndSilenceError()), limitMs);
  });
  try {
    return await Promise.race([ends.hasKnownEnd(processInstanceId), silent]);
  } finally {
    clearTimeout(timer);
  }
}
