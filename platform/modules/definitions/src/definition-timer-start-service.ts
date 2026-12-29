import { DiagnosedFailure, FailureDiagnosis, TimerStartSetter, maximumListedTimerStarts, publicationDefinition } from "@bpmn-lean/platform-contracts";
import type { PublicTimerStart, TimerStartListResponse, TimerStartSchedule, TimerStartWish } from "@bpmn-lean/platform-contracts";
import type { DefinitionTimerHost } from "@bpmn-lean/platform-engine-gateway";

import type { DefinitionReference, DefinitionRepository } from "./contracts.js";
import type {
  DefinitionTimerStartRepository, NewTimerStart, ProcessTimerStarts, StartByHand, StoredTimerStart, TimerStartChange, TimerStartChangeOutcome, TimerStartMark,
} from "./definition-timer-start-contracts.js";
import { answered, hasEnded, heldAsBefore, markedTimer, needsNewAttention, nextOrder, toPublicTimerStart } from "./definition-timer-start-rules.js";

type DefinitionTimerStartServiceOptions = Readonly<{
  repository: DefinitionTimerStartRepository;
  definitions: Pick<DefinitionRepository, "get">;
  host: DefinitionTimerHost;
  now: () => number;
  /** What the installation wants of the timer of a process deployed for the first time without a choice. */
  defaultWish: TimerStartWish;
  /** Told why an order did not reach the engine, whose timer stays pending and is ordered again, and once of each reason why a timer started nothing. */
  reportFailure: (error: unknown) => void;
}>;

/** The outcome of a change with the timer as it stands now. */
export type TimerStartChanged =
  | Exclude<TimerStartChangeOutcome, { kind: "changed" }>
  | Readonly<{ kind: "changed"; timer: PublicTimerStart; alsoHeld: readonly number[] }>;

export type TimerStartMarked =
  | Readonly<{ kind: "marked"; timer: PublicTimerStart }>
  | Readonly<{ kind: "notFound" }>
  /** The timer does not tell so many dates for this reason, as after it began anew. */
  | Readonly<{ kind: "otherCount" }>;

/** How often a mark is made on the row as somebody else wrote it meanwhile. */
const marksInOneRequest = 4;

/** How often one timer is ordered in one pass: more only when somebody else changes it in the engine at the same time. */
const ordersInOnePass = 4;

/**
 * Carries what is wanted of the timers of the stored versions to the engine and reads what they do there. The wish is stored first, with
 * the version or by an operator, so any server and any recovery Worker can carry it on; all of them may do so at the same time.
 */
export class DefinitionTimerStartService {
  constructor(private readonly options: DefinitionTimerStartServiceOptions) {}

  /** What a version deployed now with this choice is stored with. */
  ofNewVersion(choice: TimerStartWish | null, schedule: TimerStartSchedule | null, afterLoss = false): NewTimerStart {
    return { choice, schedule, afterLoss, fallback: this.options.defaultWish, atEpochMs: this.options.now() };
  }

  /**
   * Follows a registration at once and tells the version's timer, `null` for a version without one. The version is deployed whether or
   * not the engine takes the order for its timer now.
   */
  async followRegistration(reference: DefinitionReference): Promise<PublicTimerStart | null> {
    await this.#settleOrReport(reference.processId);
    return await this.#told(reference);
  }

  async change(change: Omit<TimerStartChange, "atEpochMs">): Promise<TimerStartChanged> {
    const { repository, now } = this.options;
    const outcome = await repository.change({ ...change, atEpochMs: now() });
    if (outcome.kind !== "changed") return outcome;
    await this.#settleOrReport(change.reference.processId);
    const timer = await this.#told(change.reference);
    return timer === null ? { kind: "notFound" } : { kind: "changed", timer, alsoHeld: outcome.alsoHeld };
  }

  /** Marks what a timer did not start as done, up to the count that the actor saw. It asks the engine nothing. */
  async markDone(reference: DefinitionReference, mark: Omit<TimerStartMark, "atEpochMs">): Promise<TimerStartMarked> {
    const { now, repository } = this.options;
    for (let tries = 0; tries < marksInOneRequest; tries += 1) {
      const { timers } = await repository.ofProcess(reference.processId);
      const read = timers.find((timer) => timer.reference.version === reference.version);
      if (read === undefined) return { kind: "notFound" };
      const next = markedTimer(read, { ...mark, atEpochMs: now() });
      if (next === null) return { kind: "otherCount" };
      if (next === read || await repository.replace(read, next)) return { kind: "marked", timer: toPublicTimerStart(next, now()) };
    }
    throw new Error("the timer of a definition version was written at every attempt to mark it");
  }

  /** Keeps who starts an instance by hand of a version that a timer starts as well. */
  async recordStartByHand(start: Omit<StartByHand, "atEpochMs">): Promise<void> {
    await this.options.repository.recordStartByHand({ ...start, atEpochMs: this.options.now() });
  }

  async list(): Promise<TimerStartListResponse> {
    const timers = await this.options.repository.list(maximumListedTimerStarts + 1);
    const nowEpochMs = this.options.now();
    return {
      timerStarts: timers.slice(0, maximumListedTimerStarts).map((timer) => toPublicTimerStart(timer, nowEpochMs)),
      more: timers.length > maximumListedTimerStarts,
    };
  }

  async #told({ processId, version }: DefinitionReference): Promise<PublicTimerStart | null> {
    const { timers } = await this.options.repository.ofProcess(processId);
    const timer = timers.find(({ reference }) => reference.version === version);
    return timer === undefined ? null : toPublicTimerStart(timer, this.options.now());
  }

  /**
   * Brings the timers of one process to what is wanted, the running version's first and then the end of those it replaced. A version that
   * waits for the engine or was refused leaves the timer of the running one alone. It throws when the engine cannot be asked.
   */
  async settle(processId: string): Promise<void> {
    const stored = await this.options.repository.ofProcess(processId);
    if (stored.running === null) return;
    const running = stored.timers.find(({ reference }) => reference.version === stored.running);
    if (running !== undefined && !hasEnded(running)) {
      const timer = await this.#asBefore(running, stored);
      if (timer !== null) await this.#carry(timer, false);
    }
    for (const timer of stored.timers) {
      if (timer.reference.version < stored.running && !hasEnded(timer)) await this.#carry(timer, true);
    }
  }

  async #settleOrReport(processId: string): Promise<void> {
    try {
      await this.settle(processId);
    } catch (error: unknown) {
      this.options.reportFailure(error);
    }
  }

  /**
   * A timer whose `active` was taken over is not begun before the engine told the timer it was taken over from, which an operator may
   * hold although these records do not know it (`heldAsBefore`). `null` when somebody wrote the row meanwhile.
   */
  async #asBefore(timer: StoredTimerStart, { timers }: ProcessTimerStarts): Promise<StoredTimerStart | null> {
    const { host, now, repository } = this.options;
    if (timer.engine !== null || timer.beginsHeld) return timer;
    let taker = timer;
    while (taker.setBy === TimerStartSetter.Inherited) {
      const before = timers.findLast(({ reference }) => reference.version < taker.reference.version);
      if (before === undefined || hasEnded(before)) return timer;
      const answer = await host.read(await this.#identity(before.reference), before.startEventId);
      if (answer.kind === "known") {
        const next = heldAsBefore(timer, before, answer, now());
        if (next === timer) return timer;
        return await repository.replace(timer, next) ? { ...next, writes: timer.writes + 1 } : null;
      }
      // Its own timer never began, as when both versions waited for the engine; it was taken over from the version before it.
      taker = before;
    }
    return timer;
  }

  async #carry(stored: StoredTimerStart, isSuperseded: boolean): Promise<void> {
    const { host, now, repository } = this.options;
    const definition = await this.#identity(stored.reference);
    let timer = stored;
    for (let orders = 0; orders < ordersInOnePass; orders += 1) {
      const next = nextOrder(timer, isSuperseded);
      const order = next === "read" ? null : next;
      const answer = order === null
        ? await host.read(definition, timer.startEventId)
        : await host.order(definition, timer.startEventId, order);
      const answeredTimer = answered(timer, order, answer, now());
      if (!await repository.replace(timer, answeredTimer)) return;
      if (needsNewAttention(timer, answeredTimer)) this.options.reportFailure(new DiagnosedFailure(FailureDiagnosis.TimerStartMissed));
      timer = { ...answeredTimer, writes: timer.writes + 1 };
      if (nextOrder(timer, isSuperseded) === null) return;
    }
    throw new Error("the engine's timer of a definition version changed at every order");
  }

  async #identity(reference: DefinitionReference) {
    const definition = await this.options.definitions.get(reference);
    if (definition === null) throw new TypeError("a stored timer belongs to no stored definition version");
    return publicationDefinition(definition);
  }
}
