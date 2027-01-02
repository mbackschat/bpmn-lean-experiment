/**
 * The delivered sizes of the current lists. No number of open instances and no number of entries takes a list away. The list of incidents shows
 * `shownEntries` of a kind and counts the rest. A list of tasks comes in pages of `shownTasks` and is counted up to `countedTasks`, since
 * counting several hundred thousand for each look costs more than the page. In local mode one look asks the engine for `askedInstances`
 * open instances. Of the instances that a list lacks for one reason, or that were read long ago, a number above `countedInstances` says only that there are more. Of the instances that could not be read a list names `namedInstances` and counts the rest.
 */
export const currentListSizes = { askedInstances: 100, shownEntries: 500, shownTasks: 100, countedTasks: 1_000, countedInstances: 1_000, namedInstances: 100 } as const;
