import {
  DiagnosedFailure, FailureDiagnosis, TimerStartEngineLack, TimerStartSetter, TimerStartState, TimerStartWish, maximumListedTimerStarts, publicationDefinition,
} from "@bpmn-lean/platform-contracts";
import type { PublicTimerStart, TimerStartListResponse, TimerStartSchedule } from "@bpmn-lean/platform-contracts";
import type { DefinitionTimerHost, DefinitionTimerOrder } from "@bpmn-lean/platform-engine-gateway";

import type { DefinitionReference, DefinitionRepository } from "./contracts.js";
import { countingDamaged } from "./damaged-entries.js";
import type {
  DefinitionTimerStartRepository, NewTimerStart, ProcessTimerStarts, StartByHand, StoredTimerStart, TimerStartChange, TimerStartChangeOutcome, TimerStartMark,
} from "./definition-timer-start-contracts.js";
import {
  DefinitionTimerRejectedError, answered, hasEnded, heldAfterLoss, heldByEngine, isHeldIn, isKnownLoss, markedTimer, needsNewAttention, nextOrder, standingIn,
  toPublicTimerStart, wasReplacedByOrder, withoutActors,
} from "./definition-timer-start-rules.js";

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
   * Follows a registration at once and tells whoever deployed the version of its timer, `null` for a version without one. The version is
   * deployed whether or not the engine takes the order for its timer now.
   */
  async followRegistration(reference: DefinitionReference): Promise<PublicTimerStart | null> {
    await this.#settleOrReport(reference.processId);
    const timer = await this.get(reference);
    return timer === null ? null : withoutActors(timer);
  }

  /** The timer of a stored version that the engine did not refuse, `null` where there is none. */
  async get(reference: DefinitionReference): Promise<PublicTimerStart | null> {
    const timer = await this.#stored(reference);
    return timer === undefined ? null : toPublicTimerStart(timer, this.options.now());
  }

  /** The timer of one version, which those of others that cannot be read say nothing about; the list of all timers and each pass over them tell of those. */
  async #stored({ processId, version }: DefinitionReference): Promise<StoredTimerStart | undefined> {
    const { timers } = await this.options.repository.ofProcess(processId, (damaged) => {
      if (damaged.entry?.version === undefined || damaged.entry.version === version) throw damaged;
    });
    return timers.find(({ reference }) => reference.version === version);
  }

  async change(change: Omit<TimerStartChange, "atEpochMs">): Promise<TimerStartChanged> {
    const { repository, now } = this.options;
    let outcome = await repository.change({ ...change, atEpochMs: now() });
    if (outcome.kind === "ended") {
      // An engine that was put back to an older state may run it again.
      await this.#settleOrReport(change.reference.processId);
      outcome = await repository.change({ ...change, atEpochMs: now() });
    }
    if (outcome.kind !== "changed") return outcome;
    await this.#settleOrReport(change.reference.processId);
    const timer = await this.get(change.reference);
    return timer === null ? { kind: "notFound" } : { kind: "changed", timer, alsoHeld: outcome.alsoHeld };
  }

  /** Marks what a timer did not start as done, up to the count that the actor saw. It asks the engine nothing. */
  async markDone(reference: DefinitionReference, mark: Omit<TimerStartMark, "atEpochMs">): Promise<TimerStartMarked> {
    const { now, repository } = this.options;
    for (let tries = 0; tries < marksInOneRequest; tries += 1) {
      const read = await this.#stored(reference);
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
    const { readable: timers, unnamed } = await countingDamaged(this.options.reportFailure,
      async (passOver) => await this.options.repository.list(maximumListedTimerStarts + 1, passOver));
    const nowEpochMs = this.options.now();
    return {
      timerStarts: timers.slice(0, maximumListedTimerStarts).map((timer) => toPublicTimerStart(timer, nowEpochMs)),
      more: timers.length + unnamed > maximumListedTimerStarts,
      ...unnamed === 0 ? {} : { unnamed },
    };
  }

  /**
   * Brings the timers of one process to what is wanted, the running version's first and then the end of those it replaced. A version that
   * waits for the engine or was refused leaves the timer of the running one alone. It throws when the engine cannot be asked, and when it
   * lacks the running version, whose earlier ones then start nothing either. A timer that cannot be read stops the pass: what it was held or
   * replaced by decides about the others.
   */
  async settle(processId: string): Promise<void> {
    const stored = await this.options.repository.ofProcess(processId);
    if (stored.running === null) return;
    const running = stored.timers.find(({ reference }) => reference.version === stored.running);
    const earlier = stored.timers.filter(({ reference }) => stored.running !== null && reference.version < stored.running);
    if (running !== undefined) {
      try {
        const timer = await this.#asBefore(running, stored);
        if (timer !== null) await this.#carry(timer, false);
      } catch (error: unknown) {
        if (error instanceof DefinitionTimerRejectedError) {
          try {
            await this.#holdNewest(earlier);
          } catch (standInError: unknown) {
            // The caller is told this one, and the loss counts as known from now on.
            if (!isKnownLoss(error)) this.options.reportFailure(error);
            throw standInError;
          }
        }
        throw error;
      }
    }
    // Nobody asks the engine of a running version without a Timer start, so the newest timer before it that the engine knows shows that it
    // was put back: that one may run again whatever these records say of its end.
    let isFound = running !== undefined;
    for (const timer of earlier.toReversed()) {
      if (isFound && hasEnded(timer)) continue;
      const isKnown = await this.#carry(timer, true);
      isFound ||= isKnown;
    }
  }

  /**
   * Holds the timer that an engine without the running version has of the newest earlier one, which runs there whatever these records say
   * of it. It is asked at every reading for as long as the engine lacks the running version, since it can be put back again.
   */
  async #holdNewest(earlier: readonly StoredTimerStart[]): Promise<void> {
    for (const timer of earlier.toReversed()) if (await this.#standIn(timer)) return;
  }

  /** `false` where the engine lacks this version as well. */
  async #standIn(stored: StoredTimerStart): Promise<boolean> {
    const { host, now, repository } = this.options;
    const definition = await this.#identity(stored.reference);
    let timer = stored;
    let order: DefinitionTimerOrder | null = null;
    for (let orders = 0; orders < ordersInOnePass; orders += 1) {
      const answer = order === null ? await host.read(definition, timer.startEventId) : await host.order(definition, timer.startEventId, order);
      const next = standingIn(timer, answer, now());
      if (!await repository.replace(timer, next)) return true;
      if (answer.kind === "rejected") return false;
      if (next.engine?.state !== TimerStartState.Active) return true;
      timer = { ...next, writes: timer.writes + 1 };
      order = { state: TimerStartWish.Held, revision: next.engine.revision };
    }
    throw new Error("the engine's timer of an earlier definition version changed at every order");
  }

  async #settleOrReport(processId: string): Promise<void> {
    try {
      await this.settle(processId);
    } catch (error: unknown) {
      if (!isKnownLoss(error)) this.options.reportFailure(error);
    }
  }

  /**
   * A timer whose `active` was taken over is not begun before the engine told the timer it was taken over from, which an operator may
   * hold although these records do not know it (`isHeldIn`). Where that one was replaced and no stored version did it, the platform lost
   * the version that did, whose state nobody knows. `null` when somebody wrote the row meanwhile.
   */
  async #asBefore(timer: StoredTimerStart, { replaced, timers }: ProcessTimerStarts): Promise<StoredTimerStart | null> {
    const { host, now } = this.options;
    if (timer.engine !== null || timer.beginsHeld) return timer;
    let taker = timer;
    while (taker.setBy === TimerStartSetter.Inherited) {
      const before = timers.findLast(({ reference }) => reference.version < taker.reference.version);
      if (before === undefined) return timer;
      if (hasEnded(before)) return before.wanted === TimerStartWish.Held ? await this.#held(timer, heldByEngine) : timer;
      const answer = await host.read(await this.#identity(before.reference), before.startEventId);
      if (answer.kind === "known") {
        if (before.reference.version === replaced && wasReplacedByOrder(answer.timer, before)) return await this.#held(timer, heldAfterLoss);
        return isHeldIn(answer.timer, before, now()) ? await this.#held(timer, heldByEngine) : timer;
      }
      // Its own timer never began, as when both versions waited for the engine; it was taken over from the version before it.
      taker = before;
    }
    return timer;
  }

  async #held(timer: StoredTimerStart, held: typeof heldByEngine): Promise<StoredTimerStart | null> {
    const next = held(timer, this.options.now());
    return await this.options.repository.replace(timer, next) ? { ...next, writes: timer.writes + 1 } : null;
  }

  /** `false` where the engine lacks the version of a superseded timer; a running one that it lacks is thrown. */
  async #carry(stored: StoredTimerStart, isSuperseded: boolean): Promise<boolean> {
    const { host, now, repository } = this.options;
    const definition = await this.#identity(stored.reference);
    let timer = stored;
    for (let orders = 0; orders < ordersInOnePass; orders += 1) {
      const next = nextOrder(timer, isSuperseded);
      const order = next === "read" ? null : next;
      const answer = order === null
        ? await host.read(definition, timer.startEventId)
        : await host.order(definition, timer.startEventId, order);
      const answeredTimer = answered(timer, order, answer, now(), isSuperseded);
      const isWritten = await repository.replace(timer, answeredTimer);
      if (answer.kind === "rejected" && !isSuperseded) {
        throw new DefinitionTimerRejectedError(timer.reference, answer.code, timer.engineLacks === TimerStartEngineLack.Version);
      }
      const isKnown = answer.kind !== "rejected";
      if (!isWritten) return isKnown;
      if (needsNewAttention(timer, answeredTimer)) this.options.reportFailure(new DiagnosedFailure(FailureDiagnosis.TimerStartMissed));
      timer = { ...answeredTimer, writes: timer.writes + 1 };
      if (nextOrder(timer, isSuperseded) === null) return isKnown;
    }
    throw new Error("the engine's timer of a definition version changed at every order");
  }

  async #identity(reference: DefinitionReference) {
    const definition = await this.options.definitions.get(reference);
    if (definition === null) throw new TypeError("a stored timer belongs to no stored definition version");
    return publicationDefinition(definition);
  }
}
