/**
 * That the mark of a chain tells every change of what a reader is told of it: one that has not moved says that nothing else has.
 *
 * It says nothing of how a mark is written: the memory host has no Workflow Tasks and the stand-in for Temporal writes its marks itself, so
 * a mark that the server refuses shows only in the SDK's own runtime (`change-mark.test.ts`).
 */
import assert from "node:assert/strict";
import { inspect, isDeepStrictEqual } from "node:util";

import type { ProcessHost } from "../../src/process-port.ts";

const shortly = { depth: 1, breakLength: Infinity, maxStringLength: 200, maxArrayLength: 5 } as const;

type Readable = Pick<ProcessHost, "describe" | "observation" | "hostView" | "publication">;
type Reading = Readonly<{ mark: string | null; told: unknown }>;

/** All that a reader of the lists and of the histories asks a host for. A chain without a committed start answers no question. */
async function readingOf(host: Readable, workflowId: string): Promise<Reading | null> {
  const description = await host.describe(workflowId);
  if (description === null) return null;
  const { mark, ...described } = description;
  const answers = await Promise.all([host.observation(workflowId), host.hostView(workflowId), host.publication(workflowId, 0)]).catch(() => null);
  return { mark, told: { described, answers } };
}

/** Where the two values differ first, with both of them there, or `null` where they are equal. */
function firstDifference(earlier: unknown, now: unknown, path: string): string | null {
  if (isDeepStrictEqual(earlier, now)) return null;
  if (typeof earlier === "object" && typeof now === "object" && earlier !== null && now !== null) {
    for (const key of new Set([...Object.keys(earlier), ...Object.keys(now)])) {
      const within = firstDifference(Reflect.get(earlier, key), Reflect.get(now, key), `${path}.${key}`);
      if (within !== null) return within;
    }
  }
  return `${path}: ${inspect(earlier, shortly)} became ${inspect(now, shortly)}`;
}

/** Remembers the reading of each chain it is asked to look at, and compares the next one of that chain with it. */
export class UnmovedMarks {
  readonly #host: Readable;
  readonly #last = new Map<string, Reading>();
  /** How many looks found a mark that had moved, and how many one that had not. */
  readonly looks = { moved: 0, unmoved: 0 };

  constructor(host: Readable) {
    this.#host = host;
  }

  async look(workflowId: string): Promise<void> {
    const now = await readingOf(this.#host, workflowId);
    const earlier = this.#last.get(workflowId);
    if (now === null) return;
    this.#last.set(workflowId, now);
    if (earlier === undefined || earlier.mark !== now.mark) {
      this.looks.moved += 1;
      return;
    }
    this.looks.unmoved += 1;
    // What is told can hold thousands of values, of which an assertion of equality would print all.
    assert.equal(firstDifference(earlier.told, now.told, "told"), null, `the mark of ${workflowId} stands, but what is told of the chain changed`);
  }
}
