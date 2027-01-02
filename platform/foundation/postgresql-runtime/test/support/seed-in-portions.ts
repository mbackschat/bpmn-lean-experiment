/** How many rows one statement of a preparation writes at most. */
const portionRows = 5_000;

/**
 * Prepares the rows numbered `first` to `last` with one statement for each portion of them. The time limit of a statement is what the
 * product promises for its own, and a slow computer needs longer to write 50,000 rows at once. `rowsEach` says how many rows a number
 * stands for. `insert` must copy from a row it names, since the portions before it stand in the same table.
 */
export async function seedInPortions(
  { first, last, rowsEach = 1 }: Readonly<{ first: number; last: number; rowsEach?: number }>, insert: (first: number, last: number) => Promise<unknown>,
): Promise<void> {
  const step = Math.max(1, Math.floor(portionRows / rowsEach));
  for (let from = first; from <= last; from += step) await insert(from, Math.min(from + step - 1, last));
}
