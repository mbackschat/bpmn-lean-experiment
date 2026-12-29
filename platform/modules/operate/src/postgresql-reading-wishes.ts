import type { PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";

import { ExecutionPublicationProjectionStatus } from "./execution-publication-contracts.js";

export const readingWishesTable = "bpmn_platform.operate_reading_wishes";

/** How long a wish counts. Whoever still looks at the instance then wishes anew, and nothing is read for a page that was closed. */
export const readingWishLastsMs = 60_000;

/** How many wishes wait for their write at most. One that is left out is made again when its page asks again. */
const maximumWaitingWishes = 1_000;

/** The condition on the wishes of `alias` that count now. */
export const countingWishSql = (alias: string): string =>
  `${alias}.asked_at_epoch_ms > floor(extract(epoch FROM clock_timestamp()) * 1000)::bigint - ${String(readingWishLastsMs)}`;

/** What the statement that answers a read says of the instance beside its answer. */
export type InstanceOfRead = Readonly<{
  observation: unknown;
  /** The status of its execution, `null` where recovery never read it. */
  status: unknown;
  isUnknownToEngine: boolean;
  /** When the older of its two projections was seen whole, `null` where one was not. */
  observedAtEpochMs: number | null;
  /** When a reading of it was wished for last. */
  wishedAtEpochMs: number | null;
  nowEpochMs: number;
}>;

/**
 * Whether the read of an instance is to ask recovery for a new reading. It is asked for at half of the maximum age already, so
 * that a page which was available stays so. A wish that stands keeps its place, however often the page asks, and one that both
 * projections have fulfilled can be followed by another. No reading helps the page of an instance that is closed, released, ended
 * outside the engine or unknown to it, or whose history has a gap: recovery itself finds out when that changes.
 */
export function isReadingWanted(instance: InstanceOfRead, isAnswered: boolean, maxAgeMs: number): boolean {
  const { observation, status, isUnknownToEngine, observedAtEpochMs, wishedAtEpochMs, nowEpochMs } = instance;
  const canHelp = status === null || status === ExecutionPublicationProjectionStatus.Healthy || status === ExecutionPublicationProjectionStatus.Unavailable;
  if (observation === "closed" || isUnknownToEngine || !canHelp) return false;
  if (isAnswered && observedAtEpochMs !== null && nowEpochMs - observedAtEpochMs <= maxAgeMs / 2) return false;
  const stands = wishedAtEpochMs !== null && nowEpochMs - wishedAtEpochMs < readingWishLastsMs &&
    (observedAtEpochMs === null || wishedAtEpochMs > observedAtEpochMs);
  return !stands;
}

export type PostgresqlReadingWishesOptions = Readonly<{
  /** Caller-owned runtime. The wishes do not close it. */
  runtime: Pick<PostgresqlRuntime, "query">;
  reportFailure: (error: unknown) => void;
}>;

/**
 * Tells the recovery Workers which instances somebody looks at, through a table that every server writes and every Worker reads.
 *
 * No read waits for its wish: `ask` returns at once, one statement is under way at a time, so that wishes hold one connection at
 * most, and a failure is reported and forgotten, since the page asks again. Each write deletes the wishes that count no more, so the
 * table holds little more than those of the last minute, also while no Worker runs.
 */
export class PostgresqlReadingWishes {
  readonly #options: PostgresqlReadingWishesOptions;
  readonly #waiting = new Map<string, number>();
  #writing: Promise<void> | null = null;
  #isClosed = false;

  constructor(options: PostgresqlReadingWishesOptions) {
    this.#options = options;
  }

  /** Wishes for a reading of the instance that begins after `askedAtEpochMs`, a time of the database. */
  ask(processInstanceId: string, askedAtEpochMs: number): void {
    if (this.#isClosed || (this.#waiting.size >= maximumWaitingWishes && !this.#waiting.has(processInstanceId))) return;
    this.#waiting.set(processInstanceId, askedAtEpochMs);
    this.#writing ??= this.#writeWaiting().finally(() => { this.#writing = null; });
  }

  /** Takes no further wish, and ends once the statement under way has. */
  async close(): Promise<void> {
    this.#isClosed = true;
    this.#waiting.clear();
    await this.#writing;
  }

  async #writeWaiting(): Promise<void> {
    while (this.#waiting.size > 0) {
      const wishes = [...this.#waiting];
      this.#waiting.clear();
      try {
        await this.#write(wishes);
      } catch (error: unknown) {
        this.#options.reportFailure(error);
      }
    }
  }

  async #write(wishes: readonly (readonly [processInstanceId: string, askedAtEpochMs: number])[]): Promise<void> {
    // In one order, so that two servers which wish for the same instances never wait for each other in a circle.
    await this.#options.runtime.query({
      text: `
        INSERT INTO ${readingWishesTable} AS stored (process_instance_id, asked_at_epoch_ms)
        SELECT asked.process_instance_id, asked.at_epoch_ms
        FROM unnest($1::bytea[], $2::bigint[]) AS asked (process_instance_id, at_epoch_ms)
        ORDER BY asked.process_instance_id
        ON CONFLICT (process_instance_id) DO UPDATE SET asked_at_epoch_ms = excluded.asked_at_epoch_ms
        WHERE stored.asked_at_epoch_ms < excluded.asked_at_epoch_ms
      `,
      values: [wishes.map(([id]) => Buffer.from(id, "utf8")), wishes.map(([, askedAtEpochMs]) => askedAtEpochMs)],
    });
    await this.#options.runtime.query({
      text: `
        WITH passed AS MATERIALIZED (
          SELECT wish.process_instance_id FROM ${readingWishesTable} AS wish WHERE NOT (${countingWishSql("wish")})
          LIMIT ${String(maximumWaitingWishes)} FOR UPDATE SKIP LOCKED
        )
        DELETE FROM ${readingWishesTable} AS wish USING passed WHERE wish.process_instance_id = passed.process_instance_id
      `,
    });
  }
}
