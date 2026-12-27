/**
 * The order in which the population ingress brings one chain's registrations to its registry shard
 * ([population ingress](../../../docs/kernel/ARCHITECTURE-SPEC.md#population-ingress)). A registration comes on two ways:
 * in a chain's answer to a delivery or a start (`Told`), and from the chain itself, which makes the same one again since an
 * ingress may never collect the answer. Those ways overtake each other: an answer collected late would put back the addresses
 * an ended instance has withdrawn, which nothing would ever remove. So a chain's registrations go to the shard one at a
 * time, in the order taken, and one no newer than the last taken is given that one's verdict and goes nowhere.
 */
import type { IdentifiedRegistration, NamedRegistration } from "./population-contract.js";

interface Taken {
  readonly id: string;
  readonly revision: number;
  /** Whether it removes the chain, which a refused instance does at the revision it registered. */
  readonly removes: boolean;
  /** The shard's refusal, `null` once it holds the registration. */
  readonly refused: Promise<string | null>;
  /** Whether the ingress keeps it once its shard answered. */
  readonly kept: boolean;
  settled: boolean;
}

export class RegistrationOrder {
  /** The last registration taken of each chain, the chains in the order of theirs. */
  private readonly last = new Map<string, Taken>();

  /**
   * `apply` brings a registration to its shard. The verdicts on the newest `kept` registrations handed over, or of the
   * chain `reached` names, are kept for the Run: that is each instance of the item in flight.
   */
  constructor(private readonly apply: (registration: IdentifiedRegistration["registration"]) => Promise<string | null>,
    private readonly reached: () => string | null, private readonly kept: number) {}

  /** The verdict on `registration`: its shard's, or that of the last one taken of its chain if that is no older. */
  take({ id, registration }: IdentifiedRegistration, handedOver: boolean): Promise<string | null> {
    const { workflowId, revision } = registration;
    const removes = registration.addresses.length === 0;
    const last = this.last.get(workflowId);
    if (last !== undefined && (last.revision > revision || last.revision === revision && (last.removes || !removes))) return last.refused;
    // Whatever became of the one before, this one replaces it.
    const refused = last === undefined ? this.apply(registration)
      : last.refused.then(() => undefined, () => undefined).then(() => this.apply(registration));
    const taken: Taken = { id, revision, removes, refused, settled: false, kept: handedOver || last?.kept === true || this.reached() === workflowId };
    this.last.delete(workflowId);
    this.last.set(workflowId, taken);
    const settle = (): void => {
      taken.settled = true;
      if (!taken.kept && this.last.get(workflowId) === taken) this.last.delete(workflowId);
    };
    refused.then(settle, settle);
    for (const [chain, { settled }] of this.last) {
      if (this.last.size <= this.kept) break;
      if (settled) this.last.delete(chain);
    }
    return refused;
  }

  /** The verdict on the registration named, or on a newer one of its chain; `null` when the ingress holds neither. */
  verdict({ workflowId, id, revision }: NamedRegistration): Promise<string | null> | null {
    const last = this.last.get(workflowId);
    return last !== undefined && (last.id === id || last.revision > revision) ? last.refused : null;
  }
}
