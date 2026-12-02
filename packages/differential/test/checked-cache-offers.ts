/**
 * The checked-cache build's offer queue: `reofferIndexed`, its offer at each quiescent point checked against `reoffer`'s
 * (`quiescent`). The other value exports of the kernel's `step/offer-queue.js` are re-exported by name, so a new one
 * fails the load instead of going missing.
 */
import type * as OfferQueue from "../../kernel/src/step/offer-queue.ts";
import type * as Offer from "../../kernel/src/step/offer.ts";
import { quiescent } from "./checked-cache-observe.ts";

const kernelUrl = import.meta.resolve("@bpmn-lean/kernel");
const real = await import(new URL("./step/offer-queue.js", kernelUrl).href) as typeof OfferQueue;
const offer = await import(new URL("./step/offer.js", kernelUrl).href) as typeof Offer;

export const { offerQueueMarkReported, offerQueuePending } = real;

export const reofferIndexed: typeof real.reofferIndexed = (hooks, ctx, log, state, queue) => {
  const read = real.reofferIndexed(hooks, ctx, log, state, queue);
  quiescent(read[0], () => offer.reoffer(hooks, ctx, state));
  return read;
};
