/**
 * A chain's bookkeeping of the hand-offs it offers the population ingress within one Run
 * ([population ingress](../../../docs/kernel/ARCHITECTURE-SPEC.md#population-ingress)). An emit is answered once the
 * ingress accepted it, which the chain carries (`UnsettledEmit.accepted`), or deferred it in this Run, which it keeps in
 * memory only: a deferral belongs to the ingress Run that made it, and the chain's next Run offers the emit again, which
 * the ingress answers alike. An ingress Run that ends tells the chain so (`handedBack`), but it waits for no chain that
 * does not hear it: so while a deferral stands the chain offers the first of its emits again by a Timer of its own
 * (`firstAgain`). Before that ingress Run ended Temporal answers such an offer with the deferral it has recorded under the
 * offer's Update ID, which costs the ingress nothing, and the others wait there as well. An offer names the Run at which
 * the others wait (`waitingAt`), and the next Run refuses it, so a later Signal is never taken before those, and the chain
 * offers it all of them. The emit barrier waits for answers, never for acceptance, so
 * no Update of the chain waits on room at the ingress; the ingress keeps arrival order across chains, so each chain's
 * emits stay in commit order.
 */
import { assertNever } from "./host-machine.js";
import type { EmitVerdict, EmitWake, UnsettledEmit } from "./population-contract.js";

export interface Offers {
  /** The emits the ingress deferred in this Run, by the revision their commit reached. */
  readonly deferred: readonly number[];
  /** The ingress Run that deferred them; an offer made meanwhile names it (`EmitOffer.behind`). */
  readonly at: string | null;
  /** The ingress Run that last handed deferred emits back: a deferral it answered is void, even one arriving later. */
  readonly handedBack: string | null;
}

export const noOffers: Offers = { deferred: [], at: null, handedBack: null };

/** The emits to offer, in commit order: neither accepted nor deferred in this Run. */
export function dueOffers(emits: readonly UnsettledEmit[], offers: Offers): readonly UnsettledEmit[] {
  return emits.filter((emit) => !emit.accepted && !offers.deferred.includes(emit.revision));
}

/**
 * The pauses before a chain offers its first deferred emit again by itself: the first, and the longest they double to,
 * which is a day in a Run whose history is `spent` (`historySpent`). Service work keeps such a Run from ending, for however
 * long, and Temporal would end it at 51,200 Events.
 */
export const offerPauseMs = { first: 60_000, longest: 300_000, spent: 86_400_000 } as const;
/**
 * After how many of its own Timers a Run counts one as progress and may end (`chainRolloverDue`): each writes about thirteen
 * Events, so a Run beyond its budget as it begins still lasts more than half a day. A Timer in a spent history (`historySpent`)
 * counts at once, since a chain that offers many emits to one ingress Run after the other writes more; one round of
 * offers never spends it, however many emits the chain carries (`ended-debt.test.ts`).
 */
export const timersPerRun = 200;

/** Whether an emit still owed is deferred, so that the chain is to offer it again. */
export function awaitsRoom(emits: readonly UnsettledEmit[], offers: Offers): boolean {
  return emits.some((emit) => !emit.accepted && offers.deferred.includes(emit.revision));
}

/** The offers once the first of the deferred `emits` is to be offered again, which shows whether they still wait where they did. */
export function firstAgain(emits: readonly UnsettledEmit[], offers: Offers): Offers {
  const first = emits.find((emit) => !emit.accepted && offers.deferred.includes(emit.revision));
  return { ...offers, deferred: offers.deferred.filter((held) => held !== first?.revision) };
}

/** The offers once every deferred emit is to be offered again, since another ingress Run took over. */
export function offeredAgain(offers: Offers): Offers {
  return { ...offers, deferred: [], at: null };
}

/** The ingress Run at which emits of the chain still owed wait, `null` for none: a Run that holds none of them takes no other. */
export function waitingAt(emits: readonly UnsettledEmit[], offers: Offers): string | null {
  return awaitsRoom(emits, offers) ? offers.at : null;
}

/** Whether the ingress answered every emit committed so far: the emit barrier. */
export function allAnswered(emits: readonly UnsettledEmit[], offers: Offers): boolean {
  return dueOffers(emits, offers).length === 0;
}

/** The emits and offers once the ingress answered the offer of the emit of `revision` with `verdict`. */
export function offered(emits: readonly UnsettledEmit[], offers: Offers, revision: number, verdict: EmitVerdict):
  { readonly emits: readonly UnsettledEmit[]; readonly offers: Offers } {
  // A wake or the emit's settlement may have answered it while the offer was in flight.
  if (!emits.some((emit) => emit.revision === revision && !emit.accepted)) return { emits, offers };
  switch (verdict.kind) {
    case "accepted":
      return {
        emits: emits.map((emit) => emit.revision === revision ? { ...emit, accepted: true } : emit),
        offers: { ...offers, deferred: offers.deferred.filter((held) => held !== revision) },
      };
    case "deferred":
      // A Run that handed its deferred emits back holds this one no more; the next Run is offered it.
      if (verdict.run === offers.handedBack || offers.deferred.includes(revision)) return { emits, offers };
      return { emits, offers: { ...offers, deferred: [...offers.deferred, revision], at: verdict.run } };
    case "earlierFirst":
      return { emits, offers: offeredAgain(offers) };
  }
  return assertNever(verdict);
}

/** The offers once ingress Run `wake.run` handed back the deferred emits it names. */
export function handedBack(offers: Offers, wake: EmitWake): Offers {
  return { ...offers, handedBack: wake.run, deferred: offers.deferred.filter((held) => !wake.revisions.includes(held)) };
}
