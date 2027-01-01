/** A field of the browser, as far as it is asked here. */
type Field = EventTarget & Readonly<{ value: string; type: string; name: string; form: Readonly<{ elements: Iterable<unknown> }> | null; checked?: boolean; isConnected: boolean; closest: (selector: string) => Element | null }>;

const isField = (target: EventTarget | null): target is Field => target !== null && "value" in target && "isConnected" in target;

/** The fields that choose one value between them, as those for yes and for no do. One outside of a form stands alone. */
const groupOf = (field: Field): readonly Field[] => {
  const group = [...field.form?.elements ?? []].filter((other) => (other as Field).type === "radio" && (other as Field).name === field.name) as readonly Field[];
  return group.length === 0 ? [field] : group;
};

/** The field that stands for an entry into `field`: the first of its group. */
const entryOf = (field: Field): Field => field.type === "radio" ? groupOf(field)[0]! : field;

const heldBy = (field: Field): string => {
  switch (field.type) {
    case "radio": return String(groupOf(field).findIndex(({ checked }) => checked));
    case "checkbox": return String(field.checked);
    default: return field.value;
  }
};

type Entry = Readonly<{ before: string | undefined; entry: number }>;
const isOpenEntry = ([field, { before }]: readonly [Field, Entry]): boolean => heldBy(field) !== before;

/**
 * What was typed or chosen in the fields of this page and not sent, which is lost when the page goes, or the part of it that the field stands in.
 *
 * The fields of the browser tell of every entry themselves, so a form needs to do nothing to be heard. One whose fields only choose
 * what the page shows, as a search does, says so with `data-only-shows`. One that stays on the page after it was sent tells so by
 * `sending`, or the page asks about what is not lost.
 */
export class TypedEntries {
  /** What each field held when the person came to it. */
  readonly #before = new WeakMap<Field, string>();
  /** The fields that were entered since, with the number of the last entry. */
  readonly #typed = new Map<Field, Entry>();
  #entries = 0;

  /** Hears the entries on their way down to the field, which nothing on the page can keep from it. */
  listen(page: Pick<EventTarget, "addEventListener">): void {
    page.addEventListener("focusin", ({ target }) => {
      if (!isField(target)) return;
      this.#before.set(entryOf(target), heldBy(target));
      // The library moves a choice by the arrow keys without an `input`, but always with the focus, so from here on the group is compared.
      if (target.type === "radio") this.#entered(target);
    }, true);
    page.addEventListener("input", ({ target }) => { if (isField(target)) this.#entered(target); }, true);
  }

  #entered(target: Field): void {
    if (target.closest("[data-only-shows]") !== null) return;
    this.#forgetGone();
    const field = entryOf(target);
    this.#typed.set(field, { before: (this.#typed.get(field) ?? { before: this.#before.get(field) }).before, entry: this.#entries += 1 });
  }

  isOpen(): boolean {
    this.#forgetGone();
    return [...this.#typed].some(isOpenEntry);
  }

  /**
   * Forgets the entries of the fields that `isGoing` names, so that nobody is asked about them again. While one of them is open it does so
   * only if `mayGo` allows it, and tells whether it did.
   */
  giveUp(isGoing: (field: Pick<Element, "closest">) => boolean, mayGo: () => boolean): boolean {
    this.#forgetGone();
    const going = [...this.#typed].filter(([field]) => isGoing(field));
    if (going.some(isOpenEntry) && !mayGo()) return false;
    for (const [field] of going) this.#typed.delete(field);
    return true;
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
