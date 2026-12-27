export type OpenRegistrationsOptions<Registration> = Readonly<{
  /** The most registrations that are not closed a complete list may cover. */
  limit: number;
  /** At most `count` registrations that are not closed, in one fixed order, from the one behind `after` on. */
  list(count: number, after?: Registration): Promise<readonly Registration[]>;
  observe(registration: Registration): Promise<Readonly<{ status: string }>>;
  recordClosed(registration: Registration): Promise<void>;
}>;

/**
 * The registrations a local list has to cover: every one that is not closed.
 *
 * Only the engine tells that an instance has ended, so a list that asked nobody while it is above its ceiling would stay
 * there for good. Above the ceiling each read therefore asks the registrations in turn whether they have ended, and goes
 * on where the last read stopped. It asks no more of them than a complete list may cover, and no further one once an
 * instance does not answer, so that a silent engine costs a read one wait and not one for each instance.
 *
 * The turn lives in memory: after a restart it begins at the front, which delays a recovery and loses nothing.
 */
export class OpenRegistrations<Registration> {
  readonly #options: OpenRegistrationsOptions<Registration>;
  #last: Registration | undefined;

  constructor(options: OpenRegistrationsOptions<Registration>) {
    this.#options = options;
  }

  /** The registrations to cover, or `null` while there are more than the ceiling allows. */
  async read(): Promise<readonly Registration[] | null> {
    const { limit, list, observe, recordClosed } = this.#options;
    const within = async () => {
      const open = await list(limit + 1);
      return open.length <= limit ? open : null;
    };
    const open = await within();
    if (open !== null) return open;
    const behind = await list(limit, this.#last);
    const turn = behind.length === limit ? behind : [...behind, ...await list(limit - behind.length)];
    for (const registration of turn) {
      this.#last = registration;
      // The complete list reports what fails to be read; here a failure only decides nothing about an end.
      const { status } = await observe(registration).catch(() => ({ status: "unavailable" }));
      if (status === "unavailable") return null;
      if (status !== "closed") continue;
      await recordClosed(registration);
      const remaining = await within();
      if (remaining !== null) return remaining;
    }
    return null;
  }
}
