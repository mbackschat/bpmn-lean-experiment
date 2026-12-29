import type { CommittedTransitionBatch, ExecutionPublicationPage, FlowNodeOccurrenceBatch, FlowNodeOccurrencePage } from "@bpmn-lean/platform-contracts";
import type { ExecutionPublicationProjectionImage, FlowNodeOccurrenceProjectionImage } from "@bpmn-lean/platform-operate";

import { current, identity } from "../execution-publication-fixture.ts";

const { processInstanceId } = identity;
const occurrence = (elementId: string, activation: number) => ({ processInstanceId, elementId, activation, role: "element" } as const);
const timer = "Timer_EveryMinute";
const gateway = "Gateway_Again";

/** One input: a Timer in a loop fires, the token passes a gateway, and the Timer is armed anew. The first input arms it. */
function inputOf(index: number): Readonly<{ execution: CommittedTransitionBatch; occurrences: FlowNodeOccurrenceBatch }> {
  if (index === 0) {
    const batch = { commandId: `start:${processInstanceId}`, fromRevision: 0, throughRevision: 1 };
    return {
      execution: { ...batch, transitions: [{ revision: 1, role: { kind: "input", input: "start" }, element: timer, sourceType: "intermediateCatchEvent" }] },
      occurrences: { ...batch, transitions: [{ revision: 1, started: [{ occurrence: occurrence(timer, 1), parent: null, sourceType: "intermediateCatchEvent" }], ended: [] }] },
    };
  }
  const from = 3 * index - 2;
  const batch = { commandId: `timer:${processInstanceId}/${timer}/${String(index)}`, fromRevision: from, throughRevision: from + 3 };
  return {
    execution: { ...batch, transitions: [
      { revision: from + 1, role: { kind: "input", input: "timerFire" }, element: timer, sourceType: "intermediateCatchEvent" },
      { revision: from + 2, role: { kind: "arrive", flow: "Flow_Timer_Gateway" }, element: gateway, sourceType: "exclusiveGateway" },
      { revision: from + 3, role: { kind: "arrive", flow: "Flow_Gateway_Timer" }, element: timer, sourceType: "intermediateCatchEvent" },
    ] },
    occurrences: { ...batch, transitions: [
      { revision: from + 1, started: [], ended: [{ occurrence: occurrence(timer, index), terminal: "completed" }] },
      { revision: from + 2, started: [{ occurrence: occurrence(gateway, index), parent: null, sourceType: "exclusiveGateway" }], ended: [{ occurrence: occurrence(gateway, index), terminal: "completed" }] },
      { revision: from + 3, started: [{ occurrence: occurrence(timer, index + 1), parent: null, sourceType: "intermediateCatchEvent" }], ended: [] },
    ] },
  };
}

/** What is stored after `inputs` inputs, and the two pages with the next one. */
export function timerCycles(inputs: number): Readonly<{
  execution: ExecutionPublicationProjectionImage; occurrences: FlowNodeOccurrenceProjectionImage;
  nextExecution: ExecutionPublicationPage; nextOccurrences: FlowNodeOccurrencePage;
}> {
  const all = Array.from({ length: inputs }, (_, index) => inputOf(index));
  const head = all.at(-1)!.execution.throughRevision;
  const ended = new Map<string, "completed">();
  for (const { occurrences } of all) for (const { ended: ends } of occurrences.transitions) for (const { occurrence: { elementId, activation } } of ends) ended.set(`${elementId}/${String(activation)}`, "completed");
  const stored = { identity, headRevision: head, producerHeadRevision: head };
  const next = inputOf(inputs);
  const page = { ...identity, requestedAfterRevision: head, pageThroughRevision: next.execution.throughRevision, headRevision: next.execution.throughRevision };
  return {
    execution: { ...stored, status: "healthy" as ExecutionPublicationProjectionImage["status"], batches: all.map(({ execution }) => execution), gaps: [], current: current(head) },
    occurrences: {
      ...stored, status: "healthy" as FlowNodeOccurrenceProjectionImage["status"], batches: all.map(({ occurrences }) => occurrences),
      occurrences: all.flatMap(({ occurrences }) => occurrences.transitions.flatMap(({ revision, started }) => started.map((begun, startIndex) => ({
        occurrence: begun.occurrence, startRevision: revision, startIndex, sourceType: begun.sourceType,
        terminal: ended.get(`${begun.occurrence.elementId}/${String(begun.occurrence.activation)}`) ?? null,
      })))),
    },
    nextExecution: { ...page, batches: [next.execution], current: current(page.headRevision) },
    nextOccurrences: { ...page, batches: [next.occurrences] },
  };
}
