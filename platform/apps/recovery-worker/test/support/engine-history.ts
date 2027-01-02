/** The history that an engine of a test publishes of an instance: a Timer in a loop, which every batch fires and arms anew. Each third batch belongs to the input of the one before it. */
import type { ExecutionPublicationResult, FlowNodeOccurrencePublicationResult } from "@bpmn-lean/platform-contracts";
import { publicationIdentityForPublicProcessInstance } from "@bpmn-lean/platform-contracts";

import { processPublication } from "../../../../modules/operate/test/support/process-instance-repository-contract.ts";

/**
 * What the engine tells of a history: `complete`; `late`, of which it has only what follows the step after the first; `paused` while it does not
 * read an earlier part, and `unreadSteps` while it does not read the steps alone; `endedOutside` for one that somebody ended in
 * Temporal and that can be read no more; `broken` for one that contradicts itself, and `brokenSteps` for one whose steps alone do; `openAfterEnd` for one that
 * begins one more step as the instance ends, and never ends it.
 */
export type EngineHistory = "complete" | "late" | "paused" | "unreadSteps" | "endedOutside" | "broken" | "brokenSteps" | "openAfterEnd";

export type HistoryAnswer = Readonly<{ revision: number | null; execution: ExecutionPublicationResult; occurrences: FlowNodeOccurrencePublicationResult }>;

/** What the engine answers of an instance that made `steps` steps and then ended, or not. */
export function historyAnswer(
  processInstanceId: string, steps: number, hasEnded: boolean, history: EngineHistory, { afterRevision, limit }: Readonly<{ afterRevision: number; limit: number }>,
): HistoryAnswer {
  const revision = steps + (hasEnded ? 1 : 0);
  const paused = { kind: "unavailable", paused: true } as const;
  const endedOutside = { kind: "unavailable", stopped: "endedOutsideEngine" } as const;
  if (history === "endedOutside") return { revision, execution: endedOutside, occurrences: endedOutside };
  if (history === "paused") return { revision, execution: paused, occurrences: paused };
  if (history === "late" && afterRevision < 2) {
    const gap = { kind: "gap", retainedAfterRevision: 2, early: true } as const;
    return { revision, execution: gap, occurrences: gap };
  }
  const identity = publicationIdentityForPublicProcessInstance(processPublication(processInstanceId).instance);
  const timer = (activation: number) => ({ processInstanceId, elementId: "Timer_1", activation, role: "element" }) as const;
  const from = Array.from({ length: Math.max(0, Math.min(limit, revision - afterRevision)) }, (_, index) => afterRevision + index);
  const page = { ...identity, requestedAfterRevision: afterRevision, pageThroughRevision: afterRevision + from.length, headRevision: revision };
  const goesOn = (index: number): boolean => index % 3 === 2;
  const batch = (index: number) => ({ commandId: `command-${String(goesOn(index) ? index - 1 : index)}`, fromRevision: index, throughRevision: index + 1 });
  const status = hasEnded ? "completed" : "running";
  const broken = { kind: "integrityFailure" } as const;
  return {
    revision,
    execution: history === "broken" ? broken : {
      kind: "available",
      page: {
        ...page,
        batches: from.map((index) => ({
          ...batch(index), transitions: [{ revision: index + 1, role: goesOn(index) ? { kind: "arrive", flow: "Flow_Again" } : { kind: "input", input: index === 0 ? "start" : "timerFire" }, element: "Timer_1", sourceType: "intermediateCatchEvent" }],
        })),
        current: page.pageThroughRevision < revision ? null
          : { revision, state: { kind: "state", instanceId: processInstanceId, status, logicalTimeMs: 0, variables: [], scopes: [], openWaits: [] } },
      },
    },
    occurrences: history === "unreadSteps" ? paused : history === "broken" || history === "brokenSteps" ? broken : {
      kind: "available",
      page: {
        ...page,
        batches: from.map((index) => ({
          ...batch(index),
          transitions: [{
            revision: index + 1, started: index === steps && history !== "openAfterEnd" ? [] : [{ occurrence: timer(index + 1), parent: null, sourceType: "intermediateCatchEvent" }],
            ended: index === 0 ? [] : [{ occurrence: timer(index), terminal: "completed" }],
          }],
        })),
      },
    },
  };
}
