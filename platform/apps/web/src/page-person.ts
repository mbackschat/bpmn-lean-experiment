/** Why the platform takes nothing from this page, as the last answer told it. */
export const SignInHindranceKind = {
  /** Nobody is signed in any more. */
  Ended: "ended",
  /** Somebody else is signed in than the page was opened for. */
  OtherPerson: "otherPerson",
  /** The gateway does not name the person so that the platform can read it. */
  NotNamed: "notNamed",
} as const;

export type SignInHindrance = Readonly<
  | { kind: typeof SignInHindranceKind.Ended }
  | { kind: typeof SignInHindranceKind.OtherPerson; person: string }
  | { kind: typeof SignInHindranceKind.NotNamed; message: string }
>;

/** The platform took nothing of a request because of who is signed in or not; its message says so to the person. Of an earlier sending of the same it says nothing. */
export class NotAdmittedError extends Error {
  constructor(message: string) {
    super(message);
    this.name = "NotAdmittedError";
  }
}

/** The same object until something of it changes. Persons have the form of `personHeaderValue`, and `person` is `null` before the first answer. */
export type PagePersonState = Readonly<{ person: string | null; hindrance: SignInHindrance | null }>;

/**
 * For whom this page was opened, as the first answer named them, and what the later answers say of the sign-in. Everything on the
 * page was read, and everything in its forms typed, for that one person, so the person never changes while the page is open.
 */
export class PagePerson {
  #state: PagePersonState = { person: null, hindrance: null };
  readonly #watchers = new Set<() => void>();

  readonly state = (): PagePersonState => this.#state;

  readonly watch = (changed: () => void): (() => void) => {
    this.#watchers.add(changed);
    return () => { this.#watchers.delete(changed); };
  };

  /** An answer was made for `person`. */
  named(person: string): void {
    const opened = this.#state.person ?? person;
    this.#become(opened, person === opened ? null : { kind: SignInHindranceKind.OtherPerson, person });
  }

  /** An answer was made for nobody. */
  hindered(hindrance: SignInHindrance): void {
    this.#become(this.#state.person, hindrance);
  }

  #become(person: string | null, hindrance: SignInHindrance | null): void {
    if (person === this.#state.person && JSON.stringify(hindrance) === JSON.stringify(this.#state.hindrance)) return;
    this.#state = { person, hindrance };
    for (const changed of this.#watchers) changed();
  }
}

/** The one person of this page. */
export const pagePerson = new PagePerson();
