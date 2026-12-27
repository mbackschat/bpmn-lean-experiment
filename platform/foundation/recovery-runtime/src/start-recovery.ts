export type StartRecoveryOptions = Readonly<{
  /** Told why one item could not be recovered, also after the wait ended; the item stays as it is stored. */
  reportFailure: (error: unknown) => void;
  answerWaitMs?: number;
}>;

/** An engine without a Worker answers nobody, and a start must not wait for one. */
const defaultAnswerWaitMs = 10_000;

/**
 * Recovers the open items of a local platform once, at its start. It asks for all of them at once, so that a silent
 * engine or a failing item holds up no other, and waits a bounded time; an answer that comes later is still recorded by
 * the running server.
 */
export async function recoverAtStart<Item>(
  items: readonly Item[],
  recover: (item: Item) => Promise<unknown>,
  { reportFailure, answerWaitMs = defaultAnswerWaitMs }: StartRecoveryOptions,
): Promise<void> {
  const recovered = Promise.all(items.map(async (item) => {
    try {
      await recover(item);
    } catch (error: unknown) {
      reportFailure(error);
    }
  }));
  let timer: ReturnType<typeof setTimeout> | undefined;
  const waited = new Promise<void>((resolve) => { timer = setTimeout(resolve, answerWaitMs); });
  try {
    await Promise.race([recovered, waited]);
  } finally {
    clearTimeout(timer);
  }
}

/** The items `decode` reads from `rows`; a row it cannot read is reported by itself and holds up no other. */
export function readableItems<Row, Item>(
  rows: Iterable<Row>,
  decode: (row: Row) => Item,
  reportUnreadable: (error: unknown) => void,
): readonly Item[] {
  const items: Item[] = [];
  for (const row of rows) {
    try {
      items.push(decode(row));
    } catch (error: unknown) {
      reportUnreadable(error);
    }
  }
  return items;
}
