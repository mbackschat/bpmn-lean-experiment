import {
  applyExecutionPublicationPage,
  createEmptyExecutionPublicationProjection,
  withExecutionHistoryGap,
} from "@bpmn-lean/platform-operate";
import type { ExecutionPublicationProjectionImage, FlowNodeOccurrenceProjectionImage } from "@bpmn-lean/platform-operate";
import type { CommittedTransitionBatch, ExecutionPublicationPage, FlowNodeOccurrenceBatch, FlowNodeOccurrencePage } from "@bpmn-lean/platform-contracts";

import { current, identity } from "./execution-publication-fixture.ts";

const timer = (activation: number) => ({ processInstanceId: identity.processInstanceId, elementId: "Timer_1", activation, role: "element" } as const);

/** The step from `index` to `index + 1` of a Timer in a loop: it fires and is armed anew. */
export function executionBatch(index: number): CommittedTransitionBatch {
  return {
    commandId: `command-${String(index)}`, fromRevision: index, throughRevision: index + 1,
    transitions: [{ revision: index + 1, role: { kind: "input", input: index === 0 ? "start" : "timerFire" }, element: "Timer_1", sourceType: "intermediateCatchEvent" }],
  };
}

function occurrenceBatch(index: number): FlowNodeOccurrenceBatch {
  return {
    commandId: `command-${String(index)}`, fromRevision: index, throughRevision: index + 1,
    transitions: [{
      revision: index + 1,
      started: [{ occurrence: timer(index + 1), parent: null, sourceType: "intermediateCatchEvent" }],
      ended: index === 0 ? [] : [{ occurrence: timer(index), terminal: "completed" }],
    }],
  };
}

const steps = <Batch>(count: number, of: (index: number) => Batch): Batch[] => Array.from({ length: count }, (_, index) => of(index));

/** A history of `length` steps whose batches and gaps `choose(n)`, a number below `n`, puts together: read page by page, as it was stored. */
export function pagedExecution(length: number, choose: (below: number) => number): ExecutionPublicationProjectionImage {
  let image = createEmptyExecutionPublicationProjection(identity);
  while (image.headRevision < length) {
    const after = image.headRevision;
    if (after > 0 && choose(4) === 0) {
      image = withExecutionHistoryGap(image, { afterRevision: after, throughRevision: after + 1 + choose(3), noticedAtEpochMs: 5_000 });
      continue;
    }
    const batches = Array.from({ length: 1 + choose(3) }, (_, index) => executionBatch(after + index));
    const through = after + batches.length;
    const headRevision = Math.max(image.producerHeadRevision ?? 0, through + choose(2) * choose(3));
    image = applyExecutionPublicationPage(image, {
      ...identity, requestedAfterRevision: after, pageThroughRevision: through, headRevision, batches,
      current: headRevision === through ? current(through) : null,
    });
  }
  return image;
}

/** What is stored of an instance after `count` steps, made without the reading that a test judges. */
export function longExecution(count: number): ExecutionPublicationProjectionImage {
  return {
    identity, status: "healthy" as ExecutionPublicationProjectionImage["status"], headRevision: count, producerHeadRevision: count,
    batches: steps(count, executionBatch), gaps: [], current: current(count),
  };
}

export function longOccurrences(count: number): FlowNodeOccurrenceProjectionImage {
  return {
    identity, status: "healthy" as FlowNodeOccurrenceProjectionImage["status"], headRevision: count, producerHeadRevision: count,
    batches: steps(count, occurrenceBatch),
    occurrences: steps(count, (index) => ({
      occurrence: timer(index + 1), startRevision: index + 1, startIndex: 0, sourceType: "intermediateCatchEvent",
      terminal: index === count - 1 ? null : "completed",
    })),
  };
}

/** The same steps as the engine publishes them, one to a page. */
export function longPages(count: number): Readonly<{ execution: readonly ExecutionPublicationPage[]; occurrences: readonly FlowNodeOccurrencePage[] }> {
  const page = (index: number) => ({ ...identity, requestedAfterRevision: index, pageThroughRevision: index + 1, headRevision: count });
  return {
    execution: steps(count, (index) => ({ ...page(index), batches: [executionBatch(index)], current: index === count - 1 ? current(count) : null })),
    occurrences: steps(count, (index) => ({ ...page(index), batches: [occurrenceBatch(index)] })),
  };
}
