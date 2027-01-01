/**
 * The order in which the population ingress brings one chain's registrations to its registry shard
 * ([population ingress](../../../docs/kernel/ARCHITECTURE-SPEC.md#population-ingress)). A registration comes on two ways:
 * in a chain's answer to a delivery or a start (`Told`), and from the chain itself, which makes the same one again since an
 * ingress may never collect the answer. Those ways overtake each other: an answer collected late would put back the addresses
 * an ended instance has withdrawn, which nothing would ever remove. So a chain's registrations go to the shard one at a
 * time, in the order taken; the last one taken again is given its verdict, and an earlier one goes nowhere and is told that
 * it was superseded.
 */
import type { IdentifiedRegistration, NamedRegistration } from "./population-contract.js";
import type { RegistrationVerdict } from "./population-registry.js";

interface Taken {
  readonly id: string;
  readonly revision: number;
  /** Whether it removes the chain, which a refused instance does at the revision it registered. */
  readonly removes: boolean;
  /** What the shard said of it, and since then whether a later one was taken. */
  readonly verdict: Promise<RegistrationVerdict>;
  /** Whether the ingress keeps it once its shard answered. */
  readonly kept: boolean;
  settled: boolean;
  replaced: boolean;
}

const superseded: RegistrationVerdict = { kind: "superseded" };
/** What `taken` is told now: a refusal stands, and success only while it is the last of its chain. */
const told = async (taken: Taken): Promise<RegistrationVerdict> => {
  const verdict = await taken.verdict;
  return verdict.kind === "current" && taken.replaced ? superseded : verdict;
};

export class RegistrationOrder {
  /** The last registration taken of each chain, the chains in the order of theirs. */
  private readonly last = new Map<string, Taken>();

  /**
   * `apply` brings a registration to its shard. The verdicts on the newest `kept` registrations handed over, or of the
   * chain `reached` names, are kept for the Run: that is each instance of the item in flight.
   */
  constructor(private readonly apply: (registration: IdentifiedRegistration["registration"]) => Promise<RegistrationVerdict>,
    private readonly reached: () => string | null, private readonly kept: number) {}

  /** The verdict on `registration`, for one superseded once its shard has the later one. */
  async take({ id, registration }: IdentifiedRegistration, handedOver: boolean): Promise<RegistrationVerdict> {
    const { workflowId, revision } = registration;
    const removes = registration.addresses.length === 0;
    const last = this.last.get(workflowId);
    if (last?.id === id) return told(last);
    if (last !== undefined && (last.revision > revision || last.revision === revision && (last.removes || !removes))) {
      await last.verdict;
      return superseded;
    }
    if (last !== undefined) last.replaced = true;
    // Whatever became of the one before, this one replaces it.
    const verdict = last === undefined ? this.apply(registration)
      : last.verdict.then(() => undefined, () => undefined).then(() => this.apply(registration));
    const taken: Taken = { id, revision, removes, verdict, settled: false, replaced: false, kept: handedOver || last?.kept === true || this.reached() === workflowId };
    this.last.delete(workflowId);
    this.last.set(workflowId, taken);
    const settle = (): void => {
      taken.settled = true;
      if (!taken.kept && this.last.get(workflowId) === taken) this.last.delete(workflowId);
    };
    verdict.then(settle, settle);
    for (const [chain, { settled }] of this.last) {
      if (this.last.size <= this.kept) break;
      if (settled) this.last.delete(chain);
    }
    return told(taken);
  }

  /**
   * The verdict on the registration named; `null` when the ingress holds neither it nor a later one of its chain. Some only ask
   * whether there is one and wait for nothing. Cancelling the ingress rejects it for them too, and of a rejection that nobody
   * handles the SDK fails the Workflow Task (1.27.0, `vm-shared.js`).
   */
  verdict({ workflowId, id, revision }: Pick<NamedRegistration, "id" | "workflowId" | "revision">): Promise<RegistrationVerdict> | null {
    const last = this.last.get(workflowId);
    if (last?.id === id) {
      const verdict = told(last);
      verdict.catch(() => undefined);
      return verdict;
    }
    return last !== undefined && last.revision > revision ? Promise.resolve(superseded) : null;
  }
}
