/**
 * The delivered sizes of the current lists. No number of open instances and no number of entries takes a list away: it shows
 * `shownEntries` of a kind and counts the rest, and in local mode one look asks the engine for `askedInstances` of them. Of
 * the instances that could not be read it names `namedInstances` and counts the rest.
 */
export const currentListSizes = { askedInstances: 100, shownEntries: 500, namedInstances: 100 } as const;
