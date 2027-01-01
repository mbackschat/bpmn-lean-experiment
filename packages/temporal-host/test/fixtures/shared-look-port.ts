/** A question for several Messages at once, and the population port that answers it. */
import type { JsonValue, MessageScan, Wire } from "../../src/port.ts";

/** Messages that differ in their criteria alone: `of` is one of them without criteria, payload and variables, which a look does not read. */
export type Listed = { readonly of: { readonly [member: string]: JsonValue }; readonly criteria: readonly JsonValue[] };

export const isListed = (publication: JsonValue): publication is Listed =>
  publication !== null && typeof publication === "object" && !Array.isArray(publication) && "of" in publication;

interface Answering {
  readonly messageReceivers: (program: never, state: never, publication: Wire) => MessageScan;
}

/** `port` that also answers a list: each receiver as `[[place, target], channel]`. A refusal refuses the whole list, which the trial takes for a failure. */
export function listing<Port extends Answering>(port: Port): Port {
  const messageReceivers = (program: never, state: never, publication: Wire): MessageScan => {
    if (!isListed(publication)) return port.messageReceivers(program, state, publication);
    const receivers: (readonly [Wire, Wire])[] = [];
    for (const [place, criteria] of publication.criteria.entries()) {
      const scan = port.messageReceivers(program, state, { ...publication.of, criteria });
      if (scan.kind === "refused") return scan;
      for (const [target, channel] of scan.receivers) receivers.push([[place, target], channel]);
    }
    return { kind: "receivers", receivers };
  };
  return { ...port, messageReceivers };
}
