import { AsyncLocalStorage } from "node:async_hooks";

/** What a connection is taken for. */
export enum ConnectionUse {
  /** What somebody looks at, and whatever does not say what it is. */
  Look = "look",
  /** What one look reads for everybody. There is at most one of each at a time, and all others wait for it. */
  SharedReading = "sharedReading",
  /** What somebody does, and what the platform has to answer at any time. */
  Action = "action",
}

/** How many connections looks may have at the same time, and beside them what is read for everybody. All others are left to actions. */
export type ReadingPlaces = Readonly<{ looks: number; sharedReadings: number }>;

const uses = new AsyncLocalStorage<ConnectionUse>();

/** What a connection that is taken here would be for. */
export const connectionUse = (): ConnectionUse => uses.getStore() ?? ConnectionUse.Look;

/** Whatever `work` does, and what it leaves running, takes its connections for `use`. */
export function connectionsFor<Result>(use: ConnectionUse, work: () => Result): Result {
  return uses.run(use, work);
}

/** The same for what `read` reads for everybody. What an action needs to go on stays one of the action. */
export function readForEverybody<Result>(read: () => Result): Result {
  return connectionsFor(connectionUse() === ConnectionUse.Action ? ConnectionUse.Action : ConnectionUse.SharedReading, read);
}

/** A reading got no connection in time, since so many others were being read. Nothing was asked. */
export class NoConnectionFreeError extends Error {
  override readonly name = "NoConnectionFreeError";

  constructor(waitedMs: number) {
    super(`no connection was free for a reading within ${String(waitedMs)} ms`);
  }
}

/**
 * Keeps looks from taking every connection of a server, so that pages that ask by themselves again and again never take the place of a claim. It stands where a connection is
 * taken, and who does not say what for counts as a look (`ConnectionUse`): a new way of reading can be forgotten nowhere.
 */
export class ConnectionPlaces {
  readonly #lines: Readonly<Record<Exclude<ConnectionUse, ConnectionUse.Action>, Line>>;
  readonly #waitMs: number;

  constructor({ looks, sharedReadings }: ReadingPlaces, waitMs: number) {
    this.#lines = { [ConnectionUse.Look]: new Line(looks), [ConnectionUse.SharedReading]: new Line(sharedReadings) };
    this.#waitMs = waitMs;
  }

  /**
   * Does `run` with what `connect` gives, in the place of its use. A reading waits for both together no longer than `waitMs`. What takes a second connection meanwhile is
   * counted with the first one, or as many as there are places could each wait for another.
   */
  async within<Client, Result>(connect: () => Promise<Client>, giveBack: (client: Client) => void, run: (client: Client) => Promise<Result>): Promise<Result> {
    const use = connectionUse();
    if (use === ConnectionUse.Action) return await run(await connect());
    const line = this.#lines[use];
    const untilMs = performance.now() + this.#waitMs;
    await this.#inTime(line.enter(), untilMs, () => { line.leave(); });
    try {
      const client = await this.#inTime(connect(), untilMs, giveBack);
      return await connectionsFor(ConnectionUse.Action, async () => await run(client));
    } finally {
      line.leave();
    }
  }

  /** What `waited` gives until then. What it gives later goes to `giveBack`. */
  async #inTime<Value>(waited: Promise<Value>, untilMs: number, giveBack: (value: Value) => void): Promise<Value> {
    let [timer, isOver]: [ReturnType<typeof setTimeout> | undefined, boolean] = [undefined, false];
    const late = new Promise<never>((_, reject) => {
      timer = setTimeout(() => { isOver = true; reject(new NoConnectionFreeError(this.#waitMs)); }, Math.max(0, untilMs - performance.now()));
    });
    waited.then((value) => { if (isOver) giveBack(value); }, () => undefined);
    try {
      return await Promise.race([waited, late]);
    } finally {
      clearTimeout(timer);
    }
  }
}

/** So many at the same time, and the others in the order in which they came. */
class Line {
  #free: number;
  readonly #waiting: (() => void)[] = [];

  constructor(places: number) {
    this.#free = places;
  }

  async enter(): Promise<void> {
    if (this.#free > 0) {
      this.#free -= 1;
      return;
    }
    await new Promise<void>((resolve) => { this.#waiting.push(resolve); });
  }

  leave(): void {
    const next = this.#waiting.shift();
    if (next === undefined) this.#free += 1;
    else next();
  }
}
