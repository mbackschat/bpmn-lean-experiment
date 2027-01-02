/**
 * What PostgreSQL's processes wait for, and who holds the row that numbers the recorded actions (`work_audit_source_head`). Whoever takes the next number waits for the transaction that has the last
 * one, until it is committed. So what that one is at whenever others wait for it is what the time of a number goes to.
 */
import type { PostgresqlQuery, PostgresqlRow } from "@bpmn-lean/platform-postgresql-runtime";

export type Process = Readonly<{ pid: number; application: string; state: string; waitsFor: string | null; statement: string; blockers: readonly number[] }>;
/** How often each was seen, the most frequent first. */
type Seen = readonly (readonly [what: string, times: number])[];
export type Waits = Readonly<{
  samples: number;
  /** In how many samples somebody waited for the row, and how many on average then. */ contended: number; waiting: number;
  /** What the holder of the row was at while others waited. */ holders: Seen;
  /** What all others were at, by the program that they work for. */ all: Seen;
  /** Why a sample could not be taken. */ failure: string | null;
}>;

const row = "work_audit_source_head";
const sampleSql = `
  SELECT pid, regexp_replace(application_name, '-[0-9]+$', '') AS application, state, CASE WHEN wait_event_type IS NOT NULL THEN wait_event_type || ':' || wait_event END AS waits_for,
    left(regexp_replace(query, '\\s+', ' ', 'g'), 400) AS statement, CASE WHEN wait_event_type = 'Lock' THEN pg_blocking_pids(pid) ELSE '{}' END AS blockers
  FROM pg_stat_activity WHERE datname = $1 AND backend_type = 'client backend' AND pid <> pg_backend_pid() AND state <> 'idle'
`;
/** An active process without a wait has a processor or stands ready for one, which PostgreSQL does not tell apart. */
const doing = ({ state, waitsFor }: Process): string => state.startsWith("idle in transaction") ? "waits for the next statement of its program" : waitsFor ?? "has a processor or stands ready for one";

/** Adds one sample: who holds the row that others wait for, and what everybody is at. */
export function holdersOfRow(processes: readonly Process[]): Readonly<{ holders: readonly Process[]; waiting: number }> {
  const byPid = new Map(processes.map((one) => [one.pid, one]));
  const waiting = processes.filter(({ waitsFor, statement }) => waitsFor?.startsWith("Lock:") === true && statement.includes(row));
  const holders = new Map<number, Process>();
  for (const one of waiting) {
    // The first of a queue waits for the holder, and the others for the first.
    const seen = new Set<number>();
    for (let next = [...one.blockers]; next.length > 0;) {
      const process = byPid.get(next.pop()!);
      if (process === undefined || seen.has(process.pid)) continue;
      seen.add(process.pid);
      if (process.waitsFor?.startsWith("Lock:") === true) next = [...next, ...process.blockers];
      else holders.set(process.pid, process);
    }
  }
  return { holders: [...holders.values()], waiting: waiting.length };
}

export class WaitSampler {
  readonly #query: (query: PostgresqlQuery) => Promise<Readonly<{ rows: readonly PostgresqlRow[] }>>;
  readonly #database: string;
  readonly #holders = new Map<string, number>();
  readonly #all = new Map<string, number>();
  #samples = 0;
  #contended = 0;
  #waiting = 0;
  #failure: string | null = null;
  #isOver = false;
  readonly #sampling: Promise<void>;

  constructor(query: (query: PostgresqlQuery) => Promise<Readonly<{ rows: readonly PostgresqlRow[] }>>, database: string, everyMs = 500) {
    [this.#query, this.#database] = [query, database];
    this.#sampling = (async () => {
      while (!this.#isOver) {
        const at = Date.now();
        await this.#sample().catch((error: unknown) => { this.#failure = String(error).slice(0, 300); });
        await new Promise((resolve) => { setTimeout(resolve, Math.max(1, at + everyMs - Date.now())); });
      }
    })();
  }

  async #sample(): Promise<void> {
    const { rows } = await this.#query({ text: sampleSql, values: [this.#database] });
    const processes = rows.map((one): Process => ({
      pid: Number(one.pid), application: String(one.application), state: String(one.state), waitsFor: one.waits_for === null ? null : String(one.waits_for), statement: String(one.statement).trim(), blockers: (one.blockers as readonly unknown[]).map(Number),
    }));
    this.#samples += 1;
    const add = (seen: Map<string, number>, what: string) => { seen.set(what, (seen.get(what) ?? 0) + 1); };
    for (const one of processes) add(this.#all, `${one.application} ${doing(one)}`);
    const { holders, waiting } = holdersOfRow(processes);
    if (waiting === 0) return;
    [this.#contended, this.#waiting] = [this.#contended + 1, this.#waiting + waiting];
    for (const one of holders) add(this.#holders, `${doing(one)} (${one.application}, ${one.statement.slice(0, 70)})`);
  }

  async stop(): Promise<Waits> {
    this.#isOver = true;
    await this.#sampling;
    const seen = (all: ReadonlyMap<string, number>): Seen => [...all].toSorted(([, one], [, other]) => other - one);
    return { samples: this.#samples, contended: this.#contended, waiting: this.#waiting / Math.max(1, this.#contended), holders: seen(this.#holders), all: seen(this.#all), failure: this.#failure };
  }
}
