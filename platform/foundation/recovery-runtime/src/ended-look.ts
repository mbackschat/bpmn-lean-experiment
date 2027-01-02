import type { InstanceLookOptions } from "./instance-look.js";
import type { RecoveryCause } from "./recovery-contracts.js";

/** So far each question looks back behind the last one, as Temporal writes its list behind the instances and its clock is another one. */
const listedWithinMs = 30_000;

/** So long before its attempt ends a page is given up, as one of a whole look is. */
const storesWithinMs = 1_000;

export interface EndedLookRepository {
  /** Up to when it was asked what has ended, when the last whole look began, `null` for what never was, and what time it is, all by the clock of the store. */
  read(): Promise<Readonly<{ askedToEpochMs: number | null; lookBeganAtEpochMs: number | null; nowEpochMs: number }>>;
  /** Has each of these instances read now of which no reading told the end. */
  readNow(processInstanceIds: readonly string[]): Promise<void>;
  /** Stores up to when it was asked now, unless another one did since `after`. */
  write(after: number | null, askedToEpochMs: number): Promise<void>;
}

export type EndedLookOptions = Readonly<{
  repository: EndedLookRepository;
  /** One page of the instances that Temporal closed at `sinceEpochMs` or later, the first with `null`, asked for with one request. */
  listEnded: (sinceEpochMs: number, page: string | null, endsEpochMs: number) => Promise<Readonly<{ instances: readonly Readonly<{ processInstanceId: string }>[]; next: string | null }>>;
}> & Required<Pick<InstanceLookOptions, "turn" | "isRefusal">>;

type Question = Readonly<{ after: number | null; beganAtEpochMs: number; sinceEpochMs: number; page: string | null }>;

/**
 * Asks Temporal between two whole looks what has ended, so that nobody waits for an end as long as a whole look takes. It only has those
 * instances read now: the engine says itself whether one has ended, and that one is gone only a whole look tells. So whatever this
 * leaves out, as an entry that the list got late, the next whole look finds, and what it finds too much costs a reading.
 *
 * A question begins where the last one or the last whole look did, so a Worker that stood still leaves nothing out. What waits here for the
 * next attempt is lost with the process, and the question then begins anew.
 */
export class EndedLookService {
  #question: Question | null = null;

  constructor(private readonly options: EndedLookOptions) {}

  /** Asks for pages until half of the attempt's time is over. */
  async step(deadlineEpochMs: number): Promise<RecoveryCause> {
    const { repository, listEnded, turn, isRefusal } = this.options;
    const { askedToEpochMs: after, lookBeganAtEpochMs, nowEpochMs } = await repository.read();
    if (this.#question === null || this.#question.after !== after) {
      // Before the first whole look nothing was read that could have ended since.
      const from = after === null && lookBeganAtEpochMs === null ? nowEpochMs : Math.min(nowEpochMs, Math.max(after ?? 0, lookBeganAtEpochMs ?? 0));
      this.#question = { after, beganAtEpochMs: nowEpochMs, sinceEpochMs: Math.max(0, from - listedWithinMs), page: null };
    }
    const sendBeforeEpochMs = Date.now() + Math.max(0, (deadlineEpochMs - Date.now()) / 2);
    while (Date.now() < sendBeforeEpochMs) {
      const question: Question = this.#question;
      if (!await turn(sendBeforeEpochMs) || this.#question !== question) return null;
      let answer;
      try {
        answer = await listEnded(question.sinceEpochMs, question.page, Math.max(sendBeforeEpochMs, deadlineEpochMs - storesWithinMs));
      } catch (error: unknown) {
        // The place in the list may be one that Temporal no longer knows.
        if (this.#question === question && !isRefusal(error)) this.#question = null;
        return { error };
      }
      if (answer.instances.length > 0) await repository.readNow(answer.instances.map(({ processInstanceId }) => processInstanceId));
      // An attempt that ran out may have gone on beside this one.
      if (this.#question !== question) return null;
      if (answer.next === null) {
        await repository.write(after, question.beganAtEpochMs);
        this.#question = null;
        return null;
      }
      this.#question = { ...question, page: answer.next };
    }
    return null;
  }
}
