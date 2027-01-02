import { recoveryBackoffMs } from "./recovery-backoff.js";

export type StartRecoveryOptions = Readonly<{
  /** Told why one item could not be recovered, also after the wait ended; the item stays as it is stored. */
  reportFailure: (error: unknown) => void;
  answerWaitMs?: number;
}>;

/**
 * When each item is due again that the rounds of a program without lease rows could not settle: after the first pause, then after twice
 * as long each time, up to the longest pause of the recovery Workers. It ends with the program, whose next start asks for all anew.
 */
export class GrowingPauses {
  readonly #items = new Map<string, Readonly<{ attempts: number; dueAtMs: number }>>();

  constructor(
    private readonly firstPauseMs: number,
    private readonly now: () => number = () => performance.now(),
  ) {}

  isDue(key: string): boolean {
    return (this.#items.get(key)?.dueAtMs ?? 0) <= this.now();
  }

  failed(key: string): void {
    const attempts = (this.#items.get(key)?.attempts ?? 0) + 1;
    this.#items.set(key, { attempts, dueAtMs: this.now() + recoveryBackoffMs(this.firstPauseMs, attempts) });
  }

  settled(key: string): void {
    this.#items.delete(key);
  }

  /** Forgets every item that is not in `open`, as one that something else settled. */
  keepOnly(open: ReadonlySet<string>): void {
    for (const key of this.#items.keys()) if (!open.has(key)) this.#items.delete(key);
  }
}

/** Of a round that others follow; without `pauses` every item is due. */
export type RoundOptions = StartRecoveryOptions & Readonly<{ pauses?: GrowingPauses }>;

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
