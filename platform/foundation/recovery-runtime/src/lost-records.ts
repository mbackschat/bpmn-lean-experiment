import type { PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";

/** The tables of one module: its registrations, and the row with how many there were ever and how many of the missing ones are dealt with. */
export type RegistrationCount = Readonly<{ registrations: string; control: string }>;

/** So many numbers are counted in one statement, which ends far within the time that a statement may take, however many instances there ever were. */
const countedAtOnce = 100_000;
/** For how long a count holds. Records are lost by a failing disk or a mistake, and not by work. */
const heldForMs = 600_000;

/**
 * How many registrations are gone that nobody has deleted on purpose, for the lists, which lack what those instances have. Every look at them
 * would read all registrations there ever were for it, so a server counts them for itself, a part after the other, and again every ten minutes.
 */
export class LostRecords {
  #counted: Readonly<{ lost: number; untilMs: number }> | null = null;
  #counting: Promise<number> | null = null;

  constructor(private readonly options: RegistrationCount & Readonly<{ runtime: Pick<PostgresqlRuntime, "query">; countedAtOnce?: number; now?: () => number }>) {}

  /** The last count. Only the first one is waited for. */
  async read(): Promise<number> {
    const isOld = this.#counted === null || this.#now() >= this.#counted.untilMs;
    if (isOld) this.#counting ??= this.#count().finally(() => { this.#counting = null; });
    if (this.#counted === null) return await this.#counting!;
    // The next look begins a count again that failed, and until then the last one stands.
    this.#counting?.catch(() => undefined);
    return this.#counted.lost;
  }

  /**
   * Whoever deletes registrations on purpose notes their number in the same transaction. Those that are deleted while this counts are missing in
   * its later parts alone, so the sum can lack some of them and is then too low, never too high.
   */
  async #count(): Promise<number> {
    const { runtime, registrations, control, countedAtOnce: atOnce = countedAtOnce } = this.options;
    const controlSql = `SELECT population_head, settled_losses FROM ${control} WHERE singleton = true`;
    const { rows: [before] } = await runtime.query({ text: controlSql });
    const head = Number(before?.population_head ?? 0);
    let missing = 0;
    for (let from = 0; from < head; from += atOnce) {
      const through = Math.min(head, from + atOnce);
      const { rows: [part] } = await runtime.query({
        text: `SELECT count(*) AS registered FROM ${registrations} WHERE population_ordinal > $1::bigint AND population_ordinal <= $2::bigint`, values: [from, through],
      });
      missing += through - from - Number(part!.registered);
    }
    const { rows: [after] } = missing === 0 ? { rows: [before] } : await runtime.query({ text: controlSql });
    const lost = Math.max(0, missing - Number(after?.settled_losses ?? 0));
    this.#counted = { lost, untilMs: this.#now() + heldForMs };
    return lost;
  }

  #now(): number {
    return (this.options.now ?? (() => performance.now()))();
  }
}
