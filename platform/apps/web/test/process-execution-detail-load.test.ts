import assert from "node:assert/strict";
import test from "node:test";

import type { ExecutionPublicationExport, PublicProcessInstanceIdentity } from "@bpmn-lean/platform-contracts";

import { ProcessExecutionApiError, ProcessExecutionProtocolError, ProcessExecutionUnavailableError } from "../src/process-execution-api.ts";
import type { ProcessExecutionApi } from "../src/process-execution-api.ts";
import { failedLoad, ProcessExecutionDetailLoader, ProcessExecutionDetailLoadKind, rereadDelay } from "../src/process-execution-detail-load.ts";
import type { ProcessExecutionDetailSelection } from "../src/process-execution-detail-load.ts";

const instance = { processInstanceId: "instance", definition: { processId: "Process" } } as unknown as PublicProcessInstanceIdentity;

function publicationAt(revision: number, status = "running"): ExecutionPublicationExport {
  return { current: { revision, state: { status } } } as unknown as ExecutionPublicationExport;
}

/** Answers each read with the next of `answers`, an error thrown. */
function answering(...answers: ReadonlyArray<ExecutionPublicationExport | Error>): ProcessExecutionApi {
  const left = [...answers];
  return {
    getComplete: async () => {
      const answer = left.shift();
      if (answer === undefined) throw new Error("read once too often");
      if (answer instanceof Error) throw answer;
      return answer;
    },
    getExport: async () => { throw new Error("no export here"); },
    invalidate: () => undefined,
  };
}

/** Loads the instance and reads again as often as the page would, up to `reads` reads. */
async function shown(api: ProcessExecutionApi, reads: number, polled = false): Promise<readonly ProcessExecutionDetailSelection[]> {
  const loader = new ProcessExecutionDetailLoader();
  const states: ProcessExecutionDetailSelection[] = [];
  await loader.load(instance, api, (state) => { states.push(state); });
  for (let read = 1; read < reads; read += 1) {
    const last = states.at(-1) ?? null;
    if (last === null || last.kind === ProcessExecutionDetailLoadKind.Pending || rereadDelay(last, polled) === null) break;
    await loader.refresh(last, api, (state) => { states.push(state); });
  }
  return states;
}

test("a publication unavailable at the moment is read again until it is there, without a loading state in between", async () => {
  const unavailable = new ProcessExecutionUnavailableError();
  const states = await shown(answering(unavailable, unavailable, publicationAt(3)), 5);
  assert.deepEqual(states.map((state) => state?.kind), ["pending", "failed", "failed", "current"]);
});

test("a publication that becomes unavailable while the page polls is read again", async () => {
  const states = await shown(answering(publicationAt(1), new ProcessExecutionUnavailableError(), publicationAt(2, "completed")), 5, true);
  assert.deepEqual(states.map((state) => state?.kind), ["pending", "current", "failed", "current"]);
});

test("every other failure stands until the reader asks again", async () => {
  for (const cause of [new ProcessExecutionApiError(404, "notFound", "gone"), new ProcessExecutionApiError(500, "internalFailure", "broken"),
    new ProcessExecutionProtocolError("damaged"), new TypeError("fetch failed")]) {
    assert.equal(rereadDelay(failedLoad(instance, cause), true), null, cause.message);
    assert.deepEqual((await shown(answering(cause), 3)).map((state) => state?.kind), ["pending", "failed"], cause.message);
  }
});

test("a reread keeps the selected instance's own object, by which the page knows not to take the focus again", async () => {
  const states = await shown(answering(new ProcessExecutionUnavailableError(), new ProcessExecutionUnavailableError()), 2);
  assert.deepEqual(states.map((state) => state?.kind === ProcessExecutionDetailLoadKind.Failed && state.requested === instance), [false, true, true]);
});

test("a published head that falls back between two reads is a lasting failure", async () => {
  const last = (await shown(answering(publicationAt(2), publicationAt(1)), 3, true)).at(-1) ?? null;
  assert.equal(last?.kind, ProcessExecutionDetailLoadKind.Failed);
  assert.equal(rereadDelay(last, true), null);
});

test("only a running instance of a polled page is read again once it is shown", () => {
  const current = (publication: ExecutionPublicationExport) => ({ kind: ProcessExecutionDetailLoadKind.Current, instance, publication });
  assert.equal(rereadDelay(current(publicationAt(1)), true), 500);
  assert.equal(rereadDelay(current(publicationAt(1)), false), null);
  assert.equal(rereadDelay(current(publicationAt(1, "completed")), true), null);
  assert.equal(rereadDelay({ kind: ProcessExecutionDetailLoadKind.Pending, requested: instance }, true), null);
  assert.equal(rereadDelay(null, true), null);
});
