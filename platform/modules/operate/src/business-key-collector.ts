import { decodeFlowNodeOccurrencePublicationResult, FlowNodeOccurrencePublicationResultKind } from "@bpmn-lean/platform-contracts";
import type { FlowNodeOccurrencePublicationResult } from "@bpmn-lean/platform-contracts";
import { answerOrSilence } from "@bpmn-lean/platform-recovery-runtime";

import { businessKeysOf } from "./business-keys.js";
import type { StoredBusinessKey } from "./business-keys.js";
import { occurrenceIdentityFromRegistration } from "./flow-node-occurrence-projection.js";
import type { FlowNodeOccurrenceGateway } from "./flow-node-occurrence-projection.js";
import type { OperateProcessRegistration } from "./incident-contracts.js";

/** How often local mode asks for the business keys of the open instances: as often as it looks for what the engine began by itself. */
export const businessKeyRoundEveryMs = 30_000;

/** How many instances one round asks for, how many at a time, and how many pages of 100 batches it reads of one. */
const askedPerRound = 100;
const askedAtOnce = 10;
const pagesPerInstance = 10;

type BusinessKeyCollectorOptions = Readonly<{
  repository: Readonly<{
    newestOrdinal(): number;
    /** The registrations that are not closed, and the closed ones behind `ordinal`, in their order. */
    listOpenOrBegunAfter(ordinal: number): readonly OperateProcessRegistration[];
    keepBusinessKeys(keys: readonly StoredBusinessKey[]): void;
  }>;
  gateway: FlowNodeOccurrenceGateway;
  /** The stored bytes of a model; `null` where they are missing. */
  source(sha256: string): Promise<Uint8Array | null>;
  /** Told once of an instance whose steps do not follow the contract, which is asked for no more. */
  reportFailure(error: unknown): void;
}>;

type Known = {
  registration: OperateProcessRegistration;
  isOpen: boolean;
  /** The revision up to which its steps were looked through. */
  through: number;
  askedIn: number;
  /** Whether nothing more is to be learnt of it, however long it stays open. */
  isDone: boolean;
};

/**
 * Reads from the engine the business keys of the instances that the open ones call, for local mode, where no recovery Worker reads
 * their steps. So a key is in the lists without anybody opening the instance, which only somebody who knows it already could do. It
 * keeps the keys and nothing else: no history is stored, and no instance is marked. How far it looked lies in memory, so a server that
 * starts again looks through the steps of the open instances once more.
 *
 * A round asks for at most 100 instances, those longest without a turn first, and with nothing new it asks each once. Only an instance
 * whose model has a Call Activity is asked for again and again; any other until its steps were read once, for the key it was started
 * with, which the registration may lack. One that ended since the last round is read to its end.
 */
export class BusinessKeyCollector {
  readonly #options: BusinessKeyCollectorOptions;
  readonly #known = new Map<string, Known>();
  /** Whether a model calls others, by its digest. */
  readonly #calling = new Map<string, boolean>();
  #seenTo: number;
  #rounds = 0;

  constructor(options: BusinessKeyCollectorOptions) {
    this.#options = options;
    this.#seenTo = options.repository.newestOrdinal();
  }

  /** Ends early once `isClosing` says so, or where the engine answers for none of those asked together. */
  async round(isClosing: () => boolean): Promise<void> {
    this.#rounds += 1;
    this.#look();
    const asked = [...this.#known.values()].filter(({ isDone }) => !isDone)
      .toSorted((left, right) => left.askedIn - right.askedIn).slice(0, askedPerRound);
    for (let from = 0; from < asked.length && !isClosing(); from += askedAtOnce) {
      const answered = await Promise.all(asked.slice(from, from + askedAtOnce).map(async (known) => await this.#read(known)));
      if (!answered.includes(true)) return;
    }
  }

  #look(): void {
    for (const known of this.#known.values()) known.isOpen = false;
    for (const registration of this.#options.repository.listOpenOrBegunAfter(this.#seenTo)) {
      const { processInstanceId } = registration.instance;
      const known = this.#known.get(processInstanceId) ?? { registration, isOpen: false, through: 0, askedIn: 0, isDone: false };
      known.isOpen = registration.observation !== "closed";
      this.#known.set(processInstanceId, known);
      this.#seenTo = Math.max(this.#seenTo, registration.ordinal);
    }
    for (const [id, { isOpen, isDone }] of this.#known) if (isDone && !isOpen) this.#known.delete(id);
  }

  /** Whether the engine answered. */
  async #read(known: Known): Promise<boolean> {
    known.askedIn = this.#rounds;
    const { registration } = known;
    const identity = occurrenceIdentityFromRegistration(registration);
    for (let page = 0; page < pagesPerInstance; page += 1) {
      const request = { ...identity, afterRevision: known.through, limit: 100 };
      let answer: unknown;
      try {
        answer = await answerOrSilence(async () => await this.#options.gateway.observe({ locator: registration.locator, ...request }));
      } catch {
        // The gateway tells why the engine did not answer.
        return page > 0;
      }
      if (answer === null) return page > 0;
      let result: FlowNodeOccurrencePublicationResult;
      try {
        result = decodeFlowNodeOccurrencePublicationResult(answer, request);
      } catch (error: unknown) {
        known.isDone = true;
        this.#options.reportFailure(error);
        return true;
      }
      switch (result.kind) {
        case FlowNodeOccurrencePublicationResultKind.Available:
          this.#options.repository.keepBusinessKeys(businessKeysOf(identity, result.page.batches));
          known.through = result.page.pageThroughRevision;
          if (known.through === result.page.headRevision) {
            known.isDone = !known.isOpen || !await this.#callsOthers(registration.instance.definition.source.sha256);
            return true;
          }
          break;
        case FlowNodeOccurrencePublicationResultKind.Gap:
          known.through = result.retainedAfterRevision;
          break;
        case FlowNodeOccurrencePublicationResultKind.Unavailable:
          if (result.stopped === undefined) return page > 0;
          known.isDone = true;
          return true;
        case FlowNodeOccurrencePublicationResultKind.NotFound:
        case FlowNodeOccurrencePublicationResultKind.IntegrityFailure:
          known.isDone = true;
          return true;
      }
    }
    return true;
  }

  /** Whether the bytes name the element at all, in UTF-8 or UTF-16: a comment counts too, and so does a model that cannot be read. */
  async #callsOthers(sha256: string): Promise<boolean> {
    const known = this.#calling.get(sha256);
    if (known !== undefined) return known;
    let bytes: Uint8Array | null;
    try {
      bytes = await this.#options.source(sha256);
    } catch {
      return true;
    }
    if (bytes === null) return true;
    const calls = Buffer.from(bytes.filter((byte) => byte !== 0)).includes("callActivity");
    this.#calling.set(sha256, calls);
    return calls;
  }
}
