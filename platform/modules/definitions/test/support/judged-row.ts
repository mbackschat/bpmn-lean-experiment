import assert from "node:assert/strict";

/** The row as a process that read it in `state` still holds it, whatever became of its state since. */
export async function judgedIn<Row extends Readonly<{ state: string }>>(state: Row["state"], stored: Promise<Row | null>): Promise<Row> {
  const row = await stored;
  assert(row !== null, "the row to judge must be stored");
  return { ...row, state };
}
