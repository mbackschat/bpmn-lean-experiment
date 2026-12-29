import type { CommittedTransitionBatch, ExecutionPublicationPage } from "@bpmn-lean/platform-contracts";

import { current, identity } from "../execution-publication-fixture.ts";

const timer = "Timer_EveryMinute";
const gateway = "Gateway_Again";

/** The head after `inputs` inputs of a Timer in a loop: the first arms it, and each later one fires it, passes a gateway and arms it anew. */
export function headAfter(inputs: number): number {
  return 3 * inputs - 2;
}

/** The page with the one input that follows `inputs` others. */
export function nextPage(inputs: number): ExecutionPublicationPage {
  const from = headAfter(inputs);
  const batch: CommittedTransitionBatch = {
    commandId: `timer:${identity.processInstanceId}/${timer}/${String(inputs)}`, fromRevision: from, throughRevision: from + 3,
    transitions: [
      { revision: from + 1, role: { kind: "input", input: "timerFire" }, element: timer, sourceType: "intermediateCatchEvent" },
      { revision: from + 2, role: { kind: "arrive", flow: "Flow_Timer_Gateway" }, element: gateway, sourceType: "exclusiveGateway" },
      { revision: from + 3, role: { kind: "arrive", flow: "Flow_Gateway_Timer" }, element: timer, sourceType: "intermediateCatchEvent" },
    ],
  };
  return { ...identity, requestedAfterRevision: from, pageThroughRevision: from + 3, headRevision: from + 3, batches: [batch], current: current(from + 3) };
}
