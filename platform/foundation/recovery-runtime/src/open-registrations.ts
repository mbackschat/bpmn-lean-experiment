/**
 * How long a list goes on waiting after the last answer, or after its questions when none has come. Shorter than the 7.5 s
 * a recovery attempt waits, because a person waits here, and counted from the last answer, so that an engine which is slow
 * but goes on answering is never cut off. The engine client sets no deadline of its own for a question.
 */
export const silenceLimitMs = 5_000;

/** Why an open registration is missing from a read. Only the engine tells the last two. */
type UnreadCause = "unanswered" | "unknown" | "unreadable";

/** The answers that give no reading of an instance; every other status is a reading. */
type NoReading =
  | Readonly<{ status: "closed" | "unknown" | "unavailable" }>
  | Readonly<{ status: "unreadable"; cause: unknown }>;

type Failure<Registration> = Readonly<{ registration: Registration; cause: unknown }>;

export type OpenRegistrationsOptions<Registration, Observation extends Readonly<{ status: string }>> = Readonly<{
  /** The most registrations that are not closed a complete list may cover. */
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
 * The readings of the open instances and the ones that could not be read; or no list at all, with the first failure of this
 * read: because there are more open instances than `exceededLimit`, or because the engine answered for none it was asked for.
 * Without an answer nobody knows how many of them have ended, so that is told as the engine's silence and not as the limit.
 * One silent instance can end a read above the ceiling before anyone answered, so an answer to the read before counts too.
 */
export type OpenRegistrationsRead<Registration, Observation> =
  | Readonly<{
      complete: true;
      readings: readonly Readonly<{ registration: Registration; observed: Exclude<Observation, NoReading> }>[];
      unread: readonly Readonly<{ registration: Registration; cause: UnreadCause; sinceEpochMs: number }>[];
    }>
  | Readonly<{ complete: false; exceededLimit?: number; failure?: Failure<Registration> }>;

/**
 * What a local list has to cover: every registration that is not closed, each asked once and all at the same time, so that
 * silent instances cost a list one wait together.
 *
 * Only the engine tells that an instance has ended, so a list that asked nobody while it is above its ceiling would stay
 * there for good. Above the ceiling each read therefore asks the registrations in turn whether they have ended, and goes
 * on where the last read stopped. It asks no more of them than a complete list may cover, and no further one once an
 * instance does not answer, so that a silent engine costs a read one wait and not one for each instance.
 *
 * The turn, whether the last read was answered, and the time since when an instance is unread live in memory: a restart
 * delays a recovery, can make the first read above the ceiling name no limit, begins the time anew, and loses nothing else.
 */
export class OpenRegistrations<Registration, Observation extends Readonly<{ status: string }>> {
  readonly #options: OpenRegistrationsOptions<Registration, Observation>;
  #last: Registration | undefined;
  #answered = false;
  #marks: ReadonlyMap<string, Readonly<{ cause: UnreadCause; sinceEpochMs: number }>> = new Map();

  constructor(options: OpenRegistrationsOptions<Registration, Observation>) {
    this.#options = options;
  }

  async read(): Promise<OpenRegistrationsRead<Registration, Observation>> {
    const answeredBefore = this.#answered;
    const open = await this.#withinCeiling();
    if ("registrations" in open) {
      const read = await this.#readAll(open.registrations);
      this.#answered = read.complete;
      return read;
    }
    this.#answered = open.answered;
    return {
      complete: false,
      ...open.answered || answeredBefore ? { exceededLimit: this.#options.limit } : {},
      ...open.failure === undefined ? {} : { failure: open.failure },
    };
  }

  async #readAll(registrations: readonly Registration[]): Promise<OpenRegistrationsRead<Registration, Observation>> {
    const { key, observe, record, reportFailure } = this.#options;
    const replies = await askWhileAnswered(registrations, observe);
    const readings: { registration: Registration; observed: Exclude<Observation, NoReading> }[] = [];
    const unread: { registration: Registration; cause: UnreadCause; sinceEpochMs: number }[] = [];
    const marks = new Map<string, Readonly<{ cause: UnreadCause; sinceEpochMs: number }>>();
    let answered = registrations.length === 0;
    let first: Failure<Registration> | undefined;
    for (const [index, registration] of registrations.entries()) {
      const reply = replies[index]!;
      const missing = missingBecause(reply);
      if (missing === null || missing === "unreadable") answered = true;
      if (missing === null) {
        const { observed } = reply as Readonly<{ observed: Observation | NoReading }>;
        const closed = observed.status === "closed";
        await record(registration, closed ? "closed" : "active");
        if (!closed) readings.push({ registration, observed: observed as Exclude<Observation, NoReading> });
        continue;
      }
      await record(registration, "indeterminate");
      const earlier = this.#marks.get(key(registration));
      const cause = missing === "unanswered" ? earlier?.cause ?? missing : missing;
      const mark = { cause, sinceEpochMs: earlier?.sinceEpochMs ?? Date.now() };
      marks.set(key(registration), mark);
      unread.push({ registration, ...mark });
      const failure = failureOf(reply);
      if (failure === null) continue;
      first ??= { registration, cause: failure.cause };
      if (earlier === undefined || (missing === "unreadable" && earlier.cause !== "unreadable")) reportFailure(registration, failure.cause);
    }
    this.#marks = marks;
    if (!answered) return { complete: false, ...first === undefined ? {} : { failure: first } };
    return { complete: true, readings, unread };
  }

  async #withinCeiling(): Promise<
    Readonly<{ registrations: readonly Registration[] }> | Readonly<{ answered: boolean; failure: Failure<Registration> | undefined }>
  > {
    const { limit, list, observe, record } = this.#options;
    const within = async () => {
      const registrations = await list(limit + 1);
      return registrations.length <= limit ? { registrations } : null;
    };
    const open = await within();
    if (open !== null) return open;
    const behind = await list(limit, this.#last);
    const turn = behind.length === limit ? behind : [...behind, ...await list(limit - behind.length)];
    let answered = false;
    let failure: Failure<Registration> | undefined;
    for (const registration of turn) {
      this.#last = registration;
      const [reply] = await askWhileAnswered([registration], observe);
      const failed = failureOf(reply!);
      if (failed !== null) failure ??= { registration, cause: failed.cause };
      const missing = missingBecause(reply!);
      if (missing === "unanswered") return { answered, failure };
      if (missing !== "unknown") answered = true;
      if (missing !== null || (reply as Readonly<{ observed: Observation | NoReading }>).observed.status !== "closed") continue;
      await record(registration, "closed");
      const remaining = await within();
      if (remaining !== null) return remaining;
    }
    return { answered, failure };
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

function missingBecause(reply: Reply<Readonly<{ status: string }>>): UnreadCause | null {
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
