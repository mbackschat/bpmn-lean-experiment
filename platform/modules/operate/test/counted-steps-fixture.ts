import type { ExecutionPublicationPage, FlowNodeOccurrenceKey, FlowNodeOccurrencePage } from "@bpmn-lean/platform-contracts";

import { current, identity } from "./execution-publication-fixture.ts";

const step = (elementId: string, activation = 1, change: Partial<FlowNodeOccurrenceKey> = {}): FlowNodeOccurrenceKey =>
  ({ processInstanceId: identity.processInstanceId, elementId, activation, role: "element", ...change });
const start = (occurrence: FlowNodeOccurrenceKey) => ({ occurrence, parent: null, sourceType: "userTask" });
const input = (index: number) => ({ commandId: `command-${String(index)}`, fromRevision: index, throughRevision: index + 1 });

/** Ids whose stored text looks like the members that the database counts by, and ids that a database's collation orders otherwise than the stored count. */
const [like, liker] = ['"terminal":"completed"}', 'x","activation":7,"role":"element"}'];
const [body, called] = [step("a", 1, { role: "multiInstanceBody" }), step("a", 1, { processInstanceId: "called" })];

/** An instance with steps of each role and each end, of a called process too, in two inputs. */
export const countedExecution: ExecutionPublicationPage = {
  ...identity, requestedAfterRevision: 0, pageThroughRevision: 2, headRevision: 2, current: current(2),
  batches: [0, 1].map((index) => ({
    ...input(index), transitions: [{ revision: index + 1, role: { kind: "input", input: index === 0 ? "start" : "timerFire" }, element: "a", sourceType: "userTask" }],
  })),
};

export const countedOccurrences: readonly FlowNodeOccurrencePage[] = [
  {
    ...input(0), transitions: [{ revision: 1, started: [step("a"), step("B"), step("ä"), step(like), step(liker), step("\u0000"), body, called].map(start), ended: [] }],
  },
  {
    ...input(1), transitions: [{
      revision: 2, started: [step("a", 2), step("a", 3)].map(start), ended: [
        { occurrence: step("a"), terminal: "completed" as const }, { occurrence: step("a", 3), terminal: "cancelled" as const },
        { occurrence: step("B"), terminal: "completed" as const }, { occurrence: step(like), terminal: "cancelled" as const },
        { occurrence: step(liker), terminal: "completed" as const }, { occurrence: called, terminal: "completed" as const },
      ],
    }],
  },
].map((batch) => ({ ...identity, requestedAfterRevision: batch.fromRevision, pageThroughRevision: batch.throughRevision, headRevision: 2, batches: [batch] }));

/**
 * What is stored of that instance. A change of this text is a change of what is counted: it needs a migration that deletes the stored
 * contributions that are not final (`stepContribution`), since recovery carries them on.
 */
export const countedText = String.raw`{"headRevision":2,"final":false,"stopped":null,"steps":[["\u0000",1,0,0],["\"terminal\":\"completed\"}",0,0,1],["B",0,1,0],["a",1,1,1],["x\",\"activation\":7,\"role\":\"element\"}",0,1,0],["ä",1,0,0]]}`;
