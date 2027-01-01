import type { SignInKind } from "@bpmn-lean/platform-contracts";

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

/** For the `catch` of a sending: no answer came back, which `unanswered` tells, unless the page knows that the platform took nothing. */
export const unlessNotAdmitted = (unanswered: (cause: unknown) => Error) => (cause: unknown): never => {
  throw cause instanceof NotAdmittedError ? cause : unanswered(cause);
};

/**
 * The same object until something of it changes. Persons have the form of `personHeaderValue`, and `person` is `null` before the first
 * answer. `signIn` is how people sign in, `null` until the platform has said so. `isBack` says that a hindrance has gone.
 */
export type PagePersonState = Readonly<{ person: string | null; signIn: SignInKind | null; hindrance: SignInHindrance | null; isBack: boolean }>;

/**
 * For whom this page was opened, as the first answer named them, and what the later answers say of the sign-in. Everything on the
 * page was read, and everything in its forms typed, for that one person, so the person never changes while the page is open.
 */
export class PagePerson {
  #state: PagePersonState = { person: null, signIn: null, hindrance: null, isBack: false };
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

  /** The platform said how people sign in. */
  signsIn(signIn: SignInKind): void {
    this.#become(this.#state.person, this.#state.hindrance, signIn);
  }

  #become(person: string | null, hindrance: SignInHindrance | null, signIn = this.#state.signIn): void {
    const state = { person, signIn, hindrance, isBack: hindrance === null && (this.#state.hindrance !== null || this.#state.isBack) };
    if (JSON.stringify(state) === JSON.stringify(this.#state)) return;
    this.#state = state;
    for (const changed of this.#watchers) changed();
  }
}

/** The one person of this page. */
export const pagePerson = new PagePerson();
