/**
 * The delivered sizes of the current lists. No number of open instances and no number of entries takes a list away: it shows
 * `shownEntries` of a kind and counts the rest, and in local mode one look asks the engine for `askedInstances` of them.
 */
export const currentListSizes = { askedInstances: 100, shownEntries: 500 } as const;
