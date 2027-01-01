import { validateDefinitionSearch, validateOperationsSearch, validateWorkSearch, versionFormKey } from "./navigation/route-search.ts";
import { typedEntries } from "./typed-entries.ts";
import type { TypedEntries } from "./typed-entries.ts";

/** What becomes of a move to another address inside the page. */
export const Leaving = {
  Goes: "goes",
  /** An action whose outcome only this page can still learn holds it. */
  Unresolved: "unresolved",
  /** The person chose to stay with what was typed. */
  Stays: "stays",
} as const;
export type Leaving = typeof Leaving[keyof typeof Leaving];

type Move = Readonly<{
  action: "PUSH" | "REPLACE" | "BACK" | "FORWARD" | "GO";
  next: Readonly<{ pathname: string; search: Record<string, unknown> }>;
  /** The selected items that an open action holds, by their part of the page. */
  retained: Readonly<Partial<Record<"work" | "definitions" | "operations", string>>>;
  entries?: TypedEntries;
  ask?: () => boolean;
}>;

/**
 * Asks before a move takes typed entries away, in the browser's own dialog as before the page goes: it is answered before anything else
 * happens, so no second move can come in between. The page's own moves, as after a completed task, replace the address, and are not asked
 * about.
 */
export function leavingFor({
  action, next: { pathname, search }, retained, entries = typedEntries,
  ask = () => window.confirm("You entered something here that was not sent. If you go on, it is lost. Go on?"),
}: Move): Leaving {
  let isHeld = false;
  /** Whether the part of the page that a field stands in shows something else after the move, or is gone. */
  let isGivenUp = (_field: Pick<Element, "closest">): boolean => false;
  switch (pathname) {
    case "/work": {
      const { task } = validateWorkSearch(search);
      isHeld = retained.work !== undefined && task !== retained.work;
      isGivenUp = showsAnother("data-form-of-task", task);
      break;
    }
    case "/operations": isHeld = retained.operations !== undefined && validateOperationsSearch(search).incident !== retained.operations; break;
    case "/definitions": {
      const { model, process, version } = validateDefinitionSearch(search);
      isHeld = retained.definitions !== undefined && model !== retained.definitions;
      isGivenUp = showsAnother("data-form-of-version", versionFormKey(process, version));
      break;
    }
    case "/about": break;
    default:
      isHeld = Object.keys(retained).length > 0;
      isGivenUp = () => true;
  }
  if (isHeld) return Leaving.Unresolved;
  return entries.giveUp(isGivenUp, () => action === "REPLACE" || ask()) ? Leaving.Goes : Leaving.Stays;
}

/**
 * How a part of the page moves to another address of its own. While another part is shown, the router hears nothing of it, and the part keeps the
 * address for the next time that it is shown. Nobody is asked then, as it is the page's own move, as after a task that was completed meanwhile.
 * The entries that it leaves behind are given up with it: React draws a hidden part anew only once nothing else is to do, and until then the
 * way back to it would ask about them.
 */
export function ownMoves<Search extends Record<string, unknown>>({ pathname, shownPath, show, keep, entries = typedEntries }: Readonly<{
  pathname: "/work" | "/definitions" | "/operations";
  shownPath: () => string;
  show: (search: Search, replace: boolean) => void;
  keep: (search: Search) => void;
  entries?: TypedEntries;
}>): (search: Search, replace?: boolean) => void {
  return (search, replace = false) => {
    if (shownPath() === pathname) show(search, replace);
    else {
      leavingFor({ action: "REPLACE", next: { pathname, search }, retained: {}, entries });
      keep(search);
    }
  };
}

const showsAnother = (attribute: string, next: string | undefined) => (field: Pick<Element, "closest">): boolean => {
  const part = field.closest(`[${attribute}]`);
  return part !== null && part.getAttribute(attribute) !== next;
};
