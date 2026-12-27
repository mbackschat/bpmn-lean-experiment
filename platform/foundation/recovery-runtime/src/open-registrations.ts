export type OpenRegistrationsOptions<Registration> = Readonly<{
  /** The most registrations that are not closed a complete list may cover. */
  limit: number;
  /** At most `count` registrations that are not closed, in one fixed order, from the one behind `after` on. */
  list(count: number, after?: Registration): Promise<readonly Registration[]>;
  /** `cause` is given with the status `unreadable`. */
  observe(registration: Registration): Promise<Readonly<{ status: string; cause?: unknown }>>;
  recordClosed(registration: Registration): Promise<void>;
}>;

/** The registrations to cover; or, while there are more than the ceiling allows, the first answer of this read nobody could read. */
export type OpenRegistrationsRead<Registration> =
  | Readonly<{ complete: true; registrations: readonly Registration[] }>
  | Readonly<{ complete: false; unread?: Readonly<{ registration: Registration; cause: unknown }> }>;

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

  async read(): Promise<OpenRegistrationsRead<Registration>> {
    const { limit, list, observe, recordClosed } = this.#options;
    const within = async () => {
      const open = await list(limit + 1);
      return open.length <= limit ? { complete: true, registrations: open } as const : null;
    };
    const open = await within();
    if (open !== null) return open;
    const behind = await list(limit, this.#last);
    const turn = behind.length === limit ? behind : [...behind, ...await list(limit - behind.length)];
    let unread: Readonly<{ registration: Registration; cause: unknown }> | undefined;
    const above = () => ({ complete: false, ...unread === undefined ? {} : { unread } }) as const;
    for (const registration of turn) {
      this.#last = registration;
      let observed;
      try {
        observed = await observe(registration);
      } catch (cause) {
        unread ??= { registration, cause };
        return above();
      }
      if (observed.status === "unavailable") return above();
      if (observed.status === "unreadable") unread ??= { registration, cause: observed.cause };
      if (observed.status !== "closed") continue;
      await recordClosed(registration);
      const remaining = await within();
      if (remaining !== null) return remaining;
    }
    return above();
  }
}
