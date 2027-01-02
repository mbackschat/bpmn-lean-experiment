/**
 * How long a list goes on waiting after the last answer, or after its questions when none has come. Shorter than the 7.5 s
 * a recovery attempt waits, because a person waits here, and counted from the last answer, so that an engine which is slow
 * but goes on answering is never cut off. The engine client sets no deadline of its own for a question.
 */
export const silenceLimitMs = 5_000;

/** The age from which on a local list says how old a reading is, as long as the delivered shared deployment permits. */
export const localReadingMaxAgeMs = 30_000;

/** Why a registration that was asked is missing from a read. Only the engine tells the last two. */
type AskedCause = "unanswered" | "unknown" | "unreadable";

/** Why an open registration is missing from a read. */
type UnreadCause = AskedCause | "notReadYet";

/** The answers that give no reading of an instance; every other status is a reading. */
type NoReading =
  | Readonly<{ status: "closed" | "unknown" | "unavailable" }>
  | Readonly<{ status: "unreadable"; cause: unknown }>;

type Failure<Registration> = Readonly<{ registration: Registration; cause: unknown }>;

export type OpenRegistrationsOptions<Registration, Observation extends Readonly<{ status: string }>> = Readonly<{
  /** The most registrations that one read asks the engine for. */
  limit: number;
  /** What tells one registration from every other. */
  key(registration: Registration): string;
  /** At most `count` registrations that are not closed, in one fixed order, from the one behind `after` on. */
  list(count: number, after?: Registration): Promise<readonly Registration[]>;
  observe(registration: Registration): Promise<Observation | NoReading>;
  /** Keeps what a question showed: `indeterminate` when it gave no reading. */
  record(registration: Registration, observation: "active" | "closed" | "indeterminate"): Promise<void>;
  /** Told once when an instance begins to be unread by an unreadable answer or a failed question, not with every read. */
  reportFailure(registration: Registration, cause: unknown): void;
}>;

/**
 * The last readings of the open instances with their times, and the ones that could not be read; or nothing at all, with the
 * first failure of this read, while the engine answers for none and nothing is known from before.
 */
export type OpenRegistrationsRead<Registration, Observation> =
  | Readonly<{
      complete: true;
      readings: readonly Readonly<{ registration: Registration; observed: Exclude<Observation, NoReading>; readEpochMs: number }>[];
      unread: readonly Readonly<{ registration: Registration; cause: UnreadCause; sinceEpochMs: number }>[];
    }>
  | Readonly<{ complete: false; failure?: Failure<Registration> }>;

type Mark = Readonly<{ cause: AskedCause; sinceEpochMs: number }>;

type Known<Observation> = Readonly<{
  /** In which read the instance was asked last, so that every one has its turn. */
  askedIn: number;
  reading: Readonly<{ observed: Exclude<Observation, NoReading>; readEpochMs: number }> | null;
  mark: Mark | null;
}>;

const pageSize = 1_000;

/**
 * What a local list tells of every registration that is not closed. Each read asks at most `limit` of them, all at the same
 * time, so that silent instances cost it one wait together: those never asked first, then those asked longest ago. Up to
 * `limit` open instances a list is therefore as new as the look at it. Above, it goes on with the last readings of the
 * others, and one that no read has come to is told as not read yet.
 *
 * Only the engine tells that an instance has ended, so a list may show an entry of one that ended after its reading.
 *
 * Where nobody answers, a read tells the last readings again, because that is no news of any instance. The readings, the
 * turn and the time since when an instance is unread live in memory: after a restart they are gathered anew, and nothing
 * else is lost.
 */
export class OpenRegistrations<Registration, Observation extends Readonly<{ status: string }>> {
  readonly #options: OpenRegistrationsOptions<Registration, Observation>;
  readonly #known = new Map<string, Known<Observation>>();
  #reads = 0;

  constructor(options: OpenRegistrationsOptions<Registration, Observation>) {
    this.#options = options;
  }

  async read(): Promise<OpenRegistrationsRead<Registration, Observation>> {
    const { limit, key, observe, record, reportFailure } = this.#options;
    const open = await this.#listAll();
    const askedIn = (registration: Registration) => this.#known.get(key(registration))?.askedIn ?? 0;
    const asked = open.toSorted((left, right) => askedIn(left) - askedIn(right)).slice(0, limit);
    this.#reads += 1;
    const now = this.#reads;
    // Noted before anybody is asked, so that a read beside this one asks others.
    for (const id of asked.map(key)) this.#known.set(id, { reading: null, mark: null, ...this.#known.get(id), askedIn: now });
    const replies = await askWhileAnswered(asked, observe);
    const isAnswered = asked.length === 0 || replies.some((reply) => {
      const missing = missingBecause(reply);
      return missing === null || missing === "unreadable";
    });
    const closed = new Set<string>();
    let first: Failure<Registration> | undefined;
    for (const [index, registration] of asked.entries()) {
      const reply = replies[index]!;
      const id = key(registration);
      const missing = missingBecause(reply);
      if (missing === null) {
        const { observed } = reply as Readonly<{ observed: Observation | NoReading }>;
        if (observed.status === "closed") closed.add(id);
        await record(registration, observed.status === "closed" ? "closed" : "active");
        this.#known.set(id, { askedIn: now, mark: null, reading: { observed: observed as Exclude<Observation, NoReading>, readEpochMs: Date.now() } });
        continue;
      }
      await record(registration, "indeterminate");
      const earlier = this.#known.get(id);
      const cause = missing === "unanswered" ? earlier?.mark?.cause ?? missing : missing;
      this.#known.set(id, {
        askedIn: now,
        // Beside others that answer it is the instance that is silent, and its last reading is no longer told.
        reading: isAnswered ? null : earlier?.reading ?? null,
        mark: { cause, sinceEpochMs: earlier?.mark?.sinceEpochMs ?? Date.now() },
      });
      const failure = failureOf(reply);
      if (failure === null) continue;
      first ??= { registration, cause: failure.cause };
      if (!earlier?.mark || (missing === "unreadable" && earlier.mark.cause !== "unreadable")) reportFailure(registration, failure.cause);
    }
    const remaining = open.filter((registration) => !closed.has(key(registration)));
    const kept = new Set(remaining.map(key));
    for (const id of this.#known.keys()) if (!kept.has(id)) this.#known.delete(id);
    return this.#tell(remaining, isAnswered, first);
  }

  async #listAll(): Promise<readonly Registration[]> {
    const open: Registration[] = [];
    for (;;) {
      const page = await this.#options.list(pageSize, open.at(-1));
      open.push(...page);
      if (page.length < pageSize) return open;
    }
  }

  #tell(
    open: readonly Registration[],
    isAnswered: boolean,
    failure: Failure<Registration> | undefined,
  ): OpenRegistrationsRead<Registration, Observation> {
    const readings: { registration: Registration; observed: Exclude<Observation, NoReading>; readEpochMs: number }[] = [];
    const unread: { registration: Registration; cause: UnreadCause; sinceEpochMs: number }[] = [];
    for (const registration of open) {
      const item = this.#known.get(this.#options.key(registration));
      if (item?.reading) readings.push({ registration, ...item.reading });
      else unread.push({ registration, ...item?.mark ?? { cause: "notReadYet", sinceEpochMs: Date.now() } });
    }
    if (!isAnswered && readings.length === 0) return { complete: false, ...failure === undefined ? {} : { failure } };
    return { complete: true, readings, unread };
  }
}

/** `null` stands for silence. */
type Reply<Observed> = Readonly<{ observed: Observed }> | Readonly<{ failed: unknown }> | null;

/** Asks all at the same time and ends when all have answered, or nobody has for the silence limit. Later answers are dropped. */
async function askWhileAnswered<Registration, Observed>(
  registrations: readonly Registration[],
  ask: (registration: Registration) => Promise<Observed>,
): Promise<readonly Reply<Observed>[]> {
  if (registrations.length === 0) return [];
  return await new Promise((resolve) => {
    const replies: Reply<Observed>[] = registrations.map(() => null);
    let waiting = registrations.length;
    const end = () => { resolve([...replies]); };
    let timer = setTimeout(end, silenceLimitMs);
    const settle = (index: number, reply: Reply<Observed>) => {
      replies[index] = reply;
      waiting -= 1;
      clearTimeout(timer);
      if (waiting === 0) end();
      else timer = setTimeout(end, silenceLimitMs);
    };
    for (const [index, registration] of registrations.entries()) {
      ask(registration).then((observed) => { settle(index, { observed }); }, (failed: unknown) => { settle(index, { failed }); });
    }
  });
}

/** What one instance answers alone, and `null` for silence, which ends as early as for a whole list. A failure is thrown. */
export async function answerOrSilence<Answer>(ask: () => Promise<Answer>): Promise<Answer | null> {
  const [reply] = await askWhileAnswered([null], ask);
  if (reply === undefined || reply === null) return null;
  if ("failed" in reply) throw reply.failed;
  return reply.observed;
}

function missingBecause(reply: Reply<Readonly<{ status: string }>>): AskedCause | null {
  if (reply === null || "failed" in reply) return "unanswered";
  switch (reply.observed.status) {
    case "unavailable":
      return "unanswered";
    case "unknown":
    case "unreadable":
      return reply.observed.status;
    default:
      return null;
  }
}

function failureOf(reply: Reply<Readonly<{ status: string; cause?: unknown }>>): Readonly<{ cause: unknown }> | null {
  if (reply === null) return null;
  if ("failed" in reply) return { cause: reply.failed };
  return reply.observed.status === "unreadable" ? { cause: reply.observed.cause } : null;
}
