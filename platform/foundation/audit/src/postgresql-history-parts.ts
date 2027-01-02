import { sqlStateOf } from "@bpmn-lean/platform-postgresql-runtime";

/** Whether `error` is PostgreSQL's answer that it cannot read what is stored: damaged pages (class XX) or a disk that fails (class 58). */
export function isUnreadableRecord(error: unknown): boolean {
  return /^(?:XX|58)/u.test(sqlStateOf(error) ?? "");
}

/** The numbers from `from` to `to`, with what was found there or with the answer of the database that it cannot read them. */
export type RefusedPart = Readonly<{ from: number; to: number; isRead: false; refusal: unknown }>;
export type ReadPart<Found> = Readonly<{ from: number; to: number; isRead: true; found: Found }> | RefusedPart;

/**
 * Halves what the database refuses to read, so that one damaged page of a table hides nothing that lies beside it. `mayNarrow` is asked at each
 * refusal; where it says no, or no more than `enough` numbers are left, they come as they are.
 */
export type Narrowing = Readonly<{ mayNarrow: () => boolean; enough?: number; isDescending?: boolean }>;

/** What `read` finds from `first` to `last`, in one part where the database can read all of it. The parts come in their order, or from the last one on if `isDescending`. */
export async function* readableParts<Found>(
  first: number, last: number, { mayNarrow, enough = 1, isDescending = false }: Narrowing, read: (from: number, to: number) => Promise<Found>,
): AsyncGenerator<ReadPart<Found>> {
  const open: (readonly [number, number])[] = [[first, last]];
  for (let next = open.pop(); next !== undefined; next = open.pop()) {
    const [from, to] = next;
    const part = await readPart(from, to, read);
    if (part.isRead || to - from < enough || !mayNarrow()) {
      yield part;
      continue;
    }
    const middle = Math.floor((from + to) / 2);
    const halves = [[from, middle], [middle + 1, to]] as const;
    open.push(...(isDescending ? halves : halves.toReversed()));
  }
}

async function readPart<Found>(from: number, to: number, read: (from: number, to: number) => Promise<Found>): Promise<ReadPart<Found>> {
  try {
    return { from, to, isRead: true, found: await read(from, to) };
  } catch (error: unknown) {
    if (!isUnreadableRecord(error)) throw error;
    return { from, to, isRead: false, refusal: error };
  }
}

/** The numbers of a part that the database cannot read. Where there are more than `atMost`, they were not narrowed down, and nobody knows which of them it is. */
export function refusedNumbers({ from, to, refusal }: RefusedPart, atMost: number): readonly number[] {
  if (to - from >= atMost) throw refusal;
  return Array.from({ length: to - from + 1 }, (_, index) => from + index);
}

/** Says yes `most` times, and no more once `performance.now()` is past `untilMs`. `goesOn` throws where nobody waits any more. */
export function upToRefusals(most: number, goesOn: () => void, untilMs = Infinity): () => boolean {
  let left = most;
  return () => {
    goesOn();
    left -= 1;
    return left >= 0 && performance.now() < untilMs;
  };
}
