import type { PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";

import { HeldReading } from "./held-reading.js";

/** The tables of one module: its registrations, and the row with how many there were ever and how many of the missing ones are dealt with. */
export type RegistrationCount = Readonly<{ registrations: string; control: string }>;

/** So many numbers are counted in one statement, which ends far within the time that a statement may take, however many instances there ever were. */
const countedAtOnce = 100_000;
/** For how long a count holds. Records are lost by a failing disk or a mistake, and not by work. */
const heldForMs = 600_000;

export type LostRecordsOptions = RegistrationCount & Readonly<{ runtime: Pick<PostgresqlRuntime, "query">; reportFailure: (error: unknown) => void; countedAtOnce?: number; now?: () => number }>;

/**
 * How many registrations are gone that nobody has deleted on purpose, for the lists, which lack what those instances have. Every look at them
 * would read all registrations there ever were for it, so a server counts them for itself, a part after the other, and again every ten minutes.
 */
export class LostRecords {
  readonly #count: HeldReading<number>;

  constructor(options: LostRecordsOptions) {
    this.#count = new HeldReading({ read: async () => await countLost(options), heldForMs, reportFailure: options.reportFailure, now: options.now });
  }

  /** The last count, `null` until the first one is through. */
  look(): number | null {
    return this.#count.look();
  }

  async settled(): Promise<void> {
    await this.#count.settled();
  }
}

/**
 * Whoever deletes registrations on purpose notes their number in the same transaction that marks them as deleted. Those of a deletion that runs
 * while this counts can be missing in its later parts alone, so the sum can lack some of them and is then too low, never too high.
 */
async function countLost({ runtime, registrations, control, countedAtOnce: atOnce = countedAtOnce }: LostRecordsOptions): Promise<number> {
  const controlSql = `SELECT population_head, settled_losses FROM ${control} WHERE singleton = true`;
  const { rows: [before] } = await runtime.query({ text: controlSql });
  const head = Number(before?.population_head ?? 0);
  let missing = 0;
  for (let from = 0; from < head; from += atOnce) {
    const through = Math.min(head, from + atOnce);
    // The row of a deleted instance stays for a while after it counts as settled. The states are named, as the index begins with them.
    const { rows: [part] } = await runtime.query({
      text: `
        SELECT count(*) AS registered FROM ${registrations}
        WHERE observation IN ('active', 'closed', 'indeterminate') AND population_ordinal > $1::bigint AND population_ordinal <= $2::bigint
      `,
      values: [from, through],
    });
    missing += through - from - Number(part!.registered);
  }
  const { rows: [after] } = missing === 0 ? { rows: [before] } : await runtime.query({ text: controlSql });
  return Math.max(0, missing - Number(after?.settled_losses ?? 0));
}
