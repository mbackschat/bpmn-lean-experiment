import assert from "node:assert/strict";
import test, { mock } from "node:test";

import { ExecutionPublicationUnavailableMessage, LocalExecutionHistoryTooLongMessage } from "@bpmn-lean/platform-contracts";
import type { PublicProcessInstanceIdentity } from "@bpmn-lean/platform-contracts";

import { ProcessExecutionApiClient, ProcessExecutionApiError, ProcessExecutionForeignAnswerError, ProcessExecutionProtocolError, ProcessExecutionSupersededError, ProcessExecutionUnavailableError } from "../src/process-execution-api.ts";
import type { ProcessExecutionApi, ShownExecution } from "../src/process-execution-api.ts";
import { failedLoad, ProcessExecutionDetailLoader, ProcessExecutionDetailLoadKind, rereadDelay } from "../src/process-execution-detail-load.ts";
import type { ProcessExecutionDetailSelection } from "../src/process-execution-detail-load.ts";
import type { ProcessInstanceExecutionDetailBoundaryProps } from "../src/process-instance-execution-detail.tsx";

// Chance makes a pause longer, which `read-again.test.ts` holds.
mock.method(Math, "random", () => 0);

const instance = { processInstanceId: "instance", definition: { processId: "Process" } } as unknown as PublicProcessInstanceIdentity;

function publicationAt(revision: number, status = "running"): ShownExecution {
  return { current: { revision, state: { status } } } as unknown as ShownExecution;
}

const selected: PublicProcessInstanceIdentity = { processInstanceId: "instance", definition: {
  processId: "Process", version: 1, semanticProfile: "profile", sourceOverlay: null, startCapabilities: { messageStarts: [], timerStarts: [] },
  source: { kind: "bpmnSource", id: "source", sha256: "a".repeat(64), byteLength: 1, declaredEncoding: "UTF-8", decodedAs: "UTF-8" },
} };

const current = (publication: ShownExecution) => ({ kind: ProcessExecutionDetailLoadKind.Current, instance, publication, answeredAtMs: 0, unanswered: 0, why: null, isBroken: false });

/** Answers each read with the next of `answers`, an error thrown. */
function answering(...answers: ReadonlyArray<ShownExecution | Error>): ProcessExecutionApi {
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

/** What a reading ends with that got no answer about the instance: the server is away, does not speak, is started anew behind a proxy, or has none at the moment. */
const noAnswers = [new TypeError("fetch failed"), new Error("The server has not answered for 45 seconds."), new ProcessExecutionForeignAnswerError("<html>502</html>"),
  new ProcessExecutionApiError(500, "internalFailure", "broken"), new ProcessExecutionUnavailableError()];

test("a reading that the page made by itself and that got no answer leaves the shown state with its age, and is tried again until one comes", async () => {
  const age = { oldestEpochMs: 1, ageMs: 360_000, freshForMs: -330_000, cameAt: { steadyMs: 0, dateMs: 0 } };
  const old = { ...publicationAt(1), age };
  for (const cause of noAnswers) {
    const states = await shown(answering(old, cause, cause, cause, publicationAt(2)), 9);
    assert.deepEqual(states.map((state) => state?.kind), ["pending", "current", "current", "current", "current", "current"], cause.message);
    const kept = states.slice(1, 5).map((state) => state?.kind === ProcessExecutionDetailLoadKind.Current ? [state.publication === old, state.instance === instance, state.unanswered] : null);
    assert.deepEqual(kept, [0, 1, 2, 3].map((unanswered) => [true, true, unanswered]), cause.message);
    const delays = cause instanceof ProcessExecutionApiError ? [30_000, 30_000, 30_000] : [2_000, 4_000, 8_000];
    assert.deepEqual(states.slice(1).map((state) => rereadDelay(state, false)), [5_000, ...delays, null], cause.message);
  }
});

test("the reason that the server gives for having nothing newer stays beside the state for as long as it is the last word", async () => {
  const why = "This Process instance has ended, and the platform has not read the end of each of its steps yet.";
  const states = await shown(answering(publicationAt(1), new ProcessExecutionUnavailableError(why), new TypeError("fetch failed"), new ProcessExecutionUnavailableError(why),
    new ProcessExecutionUnavailableError(), new ProcessExecutionUnavailableError(why), publicationAt(2)), 7, true);
  assert.deepEqual(states.map((state) => state?.kind === ProcessExecutionDetailLoadKind.Current ? state.why : state?.kind), ["pending", null, why, null, why, null, why, null]);
});

test("an answer takes the shown state away, also after readings without one", async () => {
  for (const cause of [new ProcessExecutionApiError(404, "notFound", "gone"), new ProcessExecutionProtocolError("damaged"), new ProcessExecutionUnavailableError(LocalExecutionHistoryTooLongMessage)]) {
    const states = await shown(answering(publicationAt(1), new TypeError("fetch failed"), cause), 9, true);
    assert.deepEqual(states.map((state) => state?.kind), ["pending", "current", "current", "failed"], cause.message);
    assert.equal(rereadDelay(states.at(-1) ?? null, true), null, cause.message);
  }
});

test("an error page of a proxy, as while the server is started anew, is no answer, and the platform's own refusal is one", async () => {
  const answered = async (status: number, body: string, type: string): Promise<unknown> =>
    await new ProcessExecutionApiClient("https://platform.example", async () => new Response(body, { status, headers: { "content-type": type } })).getComplete(selected).catch((cause: unknown) => cause);
  for (const status of [404, 502, 503]) assert.ok(await answered(status, "<html>away</html>", "text/html") instanceof ProcessExecutionForeignAnswerError, String(status));
  const refused = await answered(404, JSON.stringify({ error: { code: "notFound", message: "Not found." } }), "application/json");
  assert.ok(refused instanceof ProcessExecutionApiError, String(refused));
});

test("an answer that breaks off is none, and only one that came in full and is no JSON breaks the contract", async () => {
  const shownState = { ...current({ ...publicationAt(1), headRevision: 1, batches: [], gaps: [] } as unknown as ShownExecution), instance: selected };
  const answered = async (body: BodyInit, status = 200): Promise<ProcessExecutionDetailSelection> => {
    const states: ProcessExecutionDetailSelection[] = [];
    const api = new ProcessExecutionApiClient("https://platform.example", async () => new Response(body, { status, headers: { "content-type": "application/json" } }));
    await new ProcessExecutionDetailLoader().refresh(shownState, api, (state) => { states.push(state); });
    return states.at(-1) ?? null;
  };
  const brokenOff = (): ReadableStream<Uint8Array> => {
    let sent = false;
    return new ReadableStream({
      pull(controller) {
        if (sent) controller.error(new TypeError("terminated"));
        else controller.enqueue(new TextEncoder().encode("{\"headRevision\":"));
        sent = true;
      },
    });
  };
  for (const status of [200, 404]) {
    const kept = await answered(brokenOff(), status);
    assert.equal(kept?.kind, ProcessExecutionDetailLoadKind.Current, String(status));
    assert.equal(rereadDelay(kept, false), 2_000);
  }
  const damaged = await answered("{\"headRevision\":");
  assert.equal(damaged?.kind, ProcessExecutionDetailLoadKind.Failed);
  assert.equal(rereadDelay(damaged, false), null);
});

test("an internal failure, which the server logs each time, is asked about only every thirty seconds, also where nothing is shown yet", async () => {
  const broken = new ProcessExecutionApiError(500, "internalFailure", "broken");
  const states = await shown(answering(broken, new ProcessExecutionUnavailableError(), publicationAt(1)), 3);
  assert.deepEqual(states.slice(1).map((state) => rereadDelay(state, false)), [30_000, 4_000, null]);
});

test("a history too long for local mode is not read again by the page itself, since it only grows", async () => {
  const tooLong = new ProcessExecutionUnavailableError(LocalExecutionHistoryTooLongMessage);
  assert.equal(rereadDelay(failedLoad(instance, tooLong, { asked: true }), true), null);
  assert.deepEqual((await shown(answering(tooLong), 3)).map((state) => state?.kind), ["pending", "failed"]);
});

test("where nothing is shown yet, a reading without an answer is tried again too, and an answer stands until the reader asks again", async () => {
  for (const cause of noAnswers) assert.deepEqual((await shown(answering(cause, cause, publicationAt(1)), 5)).map((state) => state?.kind), ["pending", "failed", "failed", "current"], cause.message);
  for (const cause of [new ProcessExecutionApiError(404, "notFound", "gone"), new ProcessExecutionProtocolError("damaged")]) {
    assert.equal(rereadDelay(failedLoad(instance, cause, { asked: true }), true), null, cause.message);
    assert.deepEqual((await shown(answering(cause), 3)).map((state) => state?.kind), ["pending", "failed"], cause.message);
  }
});

test("a reread keeps the selected instance's own object, by which the page knows not to take the focus again", async () => {
  const states = await shown(answering(new ProcessExecutionUnavailableError(), new ProcessExecutionUnavailableError()), 2);
  assert.deepEqual(states.map((state) => state?.kind === ProcessExecutionDetailLoadKind.Failed && state.requested === instance), [false, true, true]);
});

test("a published head that falls back between two reads is a lasting failure, also across reads that failed for a moment", async () => {
  const unavailable = new ProcessExecutionUnavailableError();
  for (const between of [[], [unavailable], [unavailable, unavailable]]) {
    const last = (await shown(answering(publicationAt(2), ...between, publicationAt(1)), 6, true)).at(-1) ?? null;
    assert.equal(last?.kind, ProcessExecutionDetailLoadKind.Failed);
    assert.equal(rereadDelay(last, true), null);
  }
});

test("reads that keep failing come ever less often, at last every eight seconds, so that none misses a reading for as long as it is current", async () => {
  const states = await shown(answering(...Array.from({ length: 8 }, () => new ProcessExecutionUnavailableError())), 8);
  assert.deepEqual(states.slice(1).map((state) => rereadDelay(state, true)), [2_000, 4_000, 8_000, 8_000, 8_000, 8_000, 8_000, 8_000]);
  const recovered = await shown(answering(new ProcessExecutionUnavailableError(), publicationAt(1), new ProcessExecutionUnavailableError()), 3, true);
  assert.equal(rereadDelay(recovered.at(-1) ?? null, true), 2_000);
  const ended = await shown(answering(publicationAt(1, "completed")), 1);
  const over = ended.at(-1);
  assert.ok(over?.kind === ProcessExecutionDetailLoadKind.Current);
  assert.equal(rereadDelay({ ...over, unanswered: 1 }, true), null, "nothing follows an end");
});

test("only a failure that answers the reader's own request is told as asked for, by which the page knows whose focus to take", async () => {
  const asked = (states: readonly ProcessExecutionDetailSelection[]) =>
    states.flatMap((state) => state?.kind === ProcessExecutionDetailLoadKind.Failed ? [state.asked] : []);
  const unavailable = new ProcessExecutionUnavailableError();
  assert.deepEqual(asked(await shown(answering(unavailable, unavailable), 2)), [true, true]);
  assert.deepEqual(asked(await shown(answering(publicationAt(1), unavailable, new ProcessExecutionApiError(404, "notFound", "gone")), 3, true)), [false]);
});

test("a read under way says nothing any more once the page shows another failure", async () => {
  const loader = new ProcessExecutionDetailLoader();
  const states: ProcessExecutionDetailSelection[] = [];
  const answer = Promise.withResolvers<ShownExecution>();
  const api = { ...answering(), getComplete: () => answer.promise };
  const reading = loader.refresh({ ...current(publicationAt(1)) }, api, (state) => { states.push(state); });
  loader.invalidate(api);
  answer.reject(new ProcessExecutionSupersededError());
  await reading;
  assert.deepEqual(states, []);
});

/** All the page can do with the API, which the type check compares: it has no way to end the reading of its loader. */
const reachOfPage: Readonly<Record<keyof ProcessInstanceExecutionDetailBoundaryProps["api"], true>> = { getExport: true };

test("the end of the page's download leaves the reading of the instance alone, and leaving the page ends it", async () => {
  const asked: PromiseWithResolvers<Response>[] = [];
  const api = new ProcessExecutionApiClient("https://platform.example", () => {
    const answer = Promise.withResolvers<Response>();
    asked.push(answer);
    return answer.promise;
  });
  const loader = new ProcessExecutionDetailLoader();
  const states: ProcessExecutionDetailSelection[] = [];
  const publish = (state: ProcessExecutionDetailSelection): void => { states.push(state); };
  const unavailable = () => Response.json({ error: { code: "executionPublicationUnavailable", message: ExecutionPublicationUnavailableMessage } }, { status: 503 });
  const reading = loader.load(selected, api, publish);
  assert.deepEqual(Object.keys(reachOfPage), ["getExport"]);
  const download = api.getExport(selected);
  void download.catch(() => undefined);
  asked[1]!.reject(new TypeError("the download was given up"));
  await assert.rejects(download);
  asked[0]!.resolve(unavailable());
  await reading;
  const last = states.at(-1) ?? null;
  assert.deepEqual(states.map((state) => state?.kind), ["pending", "failed"]);
  assert.notEqual(rereadDelay(last, false), null, "the page reads again by itself");

  if (last?.kind !== ProcessExecutionDetailLoadKind.Failed) assert.fail("the reading did not fail");
  states.length = 0;
  const left = loader.refresh(last, api, publish);
  loader.clear(api, publish);
  asked[2]!.resolve(unavailable());
  await left;
  assert.deepEqual(states, [null]);
});

test("a page that got an old state reads it again by itself, polled or not, until it is fresh or known to be over", () => {
  const came = (freshForMs: number, status = "running") =>
    current({ ...publicationAt(1, status), age: { oldestEpochMs: 1, ageMs: 30_000 - freshForMs, freshForMs, cameAt: { steadyMs: 0, dateMs: 0 } } });
  assert.deepEqual([rereadDelay(came(-330_000), false), rereadDelay(came(-330_000), true)], [5_000, 5_000]);
  assert.deepEqual([rereadDelay(came(20_000), false), rereadDelay(came(20_000), true)], [null, 500]);
  assert.equal(rereadDelay(came(-330_000, "completed"), false), null);
  assert.equal(rereadDelay(came(-86_400_000), false), 30_000, "what has been old for long may stay so, as where Temporal deleted the instance");
});

test("only a running instance of a polled page is read again once it is shown", () => {
  assert.equal(rereadDelay(current(publicationAt(1)), true), 500);
  assert.equal(rereadDelay(current(publicationAt(1)), false), null);
  assert.equal(rereadDelay(current(publicationAt(1, "completed")), true), null);
  const left = publicationAt(1);
  assert.equal(rereadDelay(current({ ...left, current: { ...left.current, released: true } }), true), null, "nothing of a released instance changes any more");
  assert.equal(rereadDelay({ kind: ProcessExecutionDetailLoadKind.Pending, requested: instance }, true), null);
  assert.equal(rereadDelay(null, true), null);
});
