/** A field of the browser, as far as it is asked here. */
type Field = EventTarget & Readonly<{ value: string; type: string; checked?: boolean; isConnected: boolean; closest: (selector: string) => Element | null }>;

const isField = (target: EventTarget | null): target is Field => target !== null && "value" in target && "isConnected" in target;

const heldBy = ({ type, checked, value }: Field): string => type === "radio" || type === "checkbox" ? String(checked) : value;

/**
 * What was typed or chosen in the fields of this page and not sent, which is lost when the page goes.
 *
 * The fields of the browser tell of every entry themselves, so a form needs to do nothing to be heard. One whose fields only choose
 * what the page shows, as a search does, says so with `data-only-shows`. One that stays on the page after it was sent tells so by
 * `sending`, or the page asks about what is not lost.
 */
export class TypedEntries {
  /** What each field held when the person came to it. */
  readonly #before = new WeakMap<Field, string>();
  /** The fields that were entered since, with the number of the last entry. */
  readonly #typed = new Map<Field, Readonly<{ before: string | undefined; entry: number }>>();
  #entries = 0;

  /** Hears the entries on their way down to the field, which nothing on the page can keep from it. */
  listen(page: Pick<EventTarget, "addEventListener">): void {
    page.addEventListener("focusin", ({ target }) => { if (isField(target)) this.#before.set(target, heldBy(target)); }, true);
    page.addEventListener("input", ({ target }) => {
      if (!isField(target) || target.closest("[data-only-shows]") !== null) return;
      this.#forgetGone();
      this.#typed.set(target, { before: (this.#typed.get(target) ?? { before: this.#before.get(target) }).before, entry: this.#entries += 1 });
    }, true);
  }

  isOpen(): boolean {
    this.#forgetGone();
    return [...this.#typed].some(([field, { before }]) => heldBy(field) !== before);
  }

  /** Notes what the form around `inside` is sent with, for the answer that took it to call. What was typed since then stays open. */
  sending(inside: Element | null): () => void {
    const form = inside?.closest("form, section");
    const sent = [...this.#typed].filter(([field]) => form?.contains(field as EventTarget as Node)).map(([field, { entry }]) => ({ field, entry, held: heldBy(field) }));
    return () => {
      for (const { field, entry, held } of sent) {
        this.#before.set(field, held);
        const typed = this.#typed.get(field);
        if (typed?.entry === entry) this.#typed.delete(field);
        else if (typed !== undefined) this.#typed.set(field, { ...typed, before: held });
      }
    };
  }

  #forgetGone(): void {
    for (const field of this.#typed.keys()) if (!field.isConnected) this.#typed.delete(field);
  }
}

/** The entries of this page. */
export const typedEntries = new TypedEntries();

/** Whether the browser asks before the page goes: for an action of `retained`, whose outcome only this page can still learn, or for an entry. */
export const mayLoseSomething = (retained: Readonly<Record<string, string>>): boolean => Object.keys(retained).length > 0 || typedEntries.isOpen();
