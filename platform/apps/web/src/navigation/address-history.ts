import { createHashHistory } from "@tanstack/react-router";
import type { RouterHistory } from "@tanstack/react-router";

/**
 * The router's history, which also knows the place of an address that a person types.
 *
 * The browser gives such an entry no state, and TanStack's history 1.162.5 takes its place for the first of the tab. So it walks the wrong way,
 * or nowhere, when it puts the page back before an address that was held, and swallows the next "Back". Here the entry gets its place
 * before the router hears of it.
 */
export function createAddressHistory(page: Window = window): RouterHistory {
  // The router replaces this function by one that counts as a move of its own, which would ask nobody.
  const replaceState = page.history.replaceState.bind(page.history);
  page.addEventListener("popstate", (event) => {
    if (page.history.state !== null) return;
    const { href, state } = history.location;
    if (new URL(history.createHref(href), page.location.href).href === page.location.href) {
      // The browser writes the same address over its entry, and the page shows it already.
      replaceState(state, "");
      event.stopImmediatePropagation();
      return;
    }
    const key = Math.random().toString(36).slice(2);
    replaceState({ __TSR_index: state.__TSR_index + 1, __TSR_key: key, key }, "");
  });
  const history = createHashHistory({ window: page });
  return history;
}
