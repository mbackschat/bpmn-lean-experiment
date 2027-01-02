import assert from "node:assert/strict";
import test from "node:test";

import {
  executionPublicationExportFormat,
  projectionFreshnessResponseHeaders,
  publicationIdentityForPublicProcessInstance,
  serializeExecutionPublicationExport,
} from "@bpmn-lean/platform-contracts";
import type {
  CommittedTransitionBatch,
  CurrentCommittedExecution,
  ExecutionHistoryGap,
  PublicCommittedExecution,
  PublicExecutionPublicationPage,
  PublicProcessInstanceIdentity,
} from "@bpmn-lean/platform-contracts";

import {
  ProcessExecutionApiClient,
  ProcessExecutionApiError,
  ProcessExecutionForeignAnswerError,
  ProcessExecutionIncompleteDownloadError,
  ProcessExecutionProtocolError,
  ProcessExecutionSupersededError,
  ProcessExecutionUnavailableError,
} from "../src/process-execution-api.ts";
import { ProcessExecutionDetailLoader, ProcessExecutionDetailLoadKind } from "../src/process-execution-detail-load.ts";
import type { ProcessExecutionDetailSelection } from "../src/process-execution-detail-load.ts";

const definition = {
  processId: "Process_1",
  version: 1,
  source: {
    kind: "bpmnSource",
    id: "source-publication",
    sha256: "a".repeat(64),
    byteLength: 512,
    declaredEncoding: "UTF-8",
    decodedAs: "UTF-8",
  },
  semanticProfile: "profile-publication",
  sourceOverlay: null,
  startCapabilities: { messageStarts: [], timerStarts: [] },
} as const;

const instance = {
  processInstanceId: "Instance_1",
  definition,
} as const satisfies PublicProcessInstanceIdentity;

const identity = publicationIdentityForPublicProcessInstance(instance);

const startBatch = {
  commandId: "command-start",
  fromRevision: 0,
  throughRevision: 2,
  transitions: [{
    revision: 1,
    role: { kind: "input", input: "start" },
    element: "StartEvent_1",
    sourceType: "startEvent",
  }, {
    revision: 2,
    role: { kind: "arrive", flow: "Flow_1" },
    element: "Task_1",
    sourceType: "userTask",
  }],
} as const satisfies CommittedTransitionBatch;

const completeBatch = {
  commandId: "command-complete",
  fromRevision: 2,
  throughRevision: 3,
  transitions: [{
    revision: 3,
    role: { kind: "input", input: "command" },
    element: "Task_1",
    sourceType: "userTask",
  }],
} as const satisfies CommittedTransitionBatch;

const current = currentAt(2);

function currentAt(revision: number): CurrentCommittedExecution {
  return {
    revision,
    state: {
      kind: "state",
      instanceId: instance.processInstanceId,
      status: "running",
      logicalTimeMs: 0,
      variables: [],
      scopes: [],
      openWaits: [{
        id: { processInstanceId: instance.processInstanceId, elementId: "Task_1", activation: 1 },
        definition: null,
        input: "command",
        detail: { kind: "userTask" },
      }],
    },
  };
}

function page(): PublicExecutionPublicationPage {
  return {
    ...identity,
    requestedAfterRevision: 0,
    pageThroughRevision: 2,
    headRevision: 2,
    batches: [startBatch],
    gaps: [],
    current,
  };
}

/** The head page as read while a new input committed between the publication read and the state read. */
function movedHeadPage(): PublicExecutionPublicationPage {
  return { ...page(), current: null };
}

function jsonResponse(value: unknown, status = 200): Response {
  return new Response(JSON.stringify(value), {
    status,
    headers: { "content-type": "application/json; charset=utf-8" },
  });
}

test("reads one complete publication only from contiguous HTTP pages", async () => {
  const requests: string[] = [];
  const api = new ProcessExecutionApiClient("https://platform.test/ignored", async (input) => {
    requests.push(String(input));
    return jsonResponse(page());
  });

  const result = await api.getComplete(instance);

  assert.equal(result.format, "bpmn-lean.execution-publication");
  assert.equal(result.headRevision, 2);
  assert.equal(result.current.revision, 2);
  assert.deepEqual(result.batches, [startBatch]);
  assert.deepEqual(requests, [
    "https://platform.test/api/v1/process-instances/Instance_1/execution?afterRevision=0&limit=100",
  ]);
});

test("a server that says how fresh its reading is follows its instances by itself, and one in local mode says nothing", async () => {
  for (const [headers, inLocalMode] of [[{}, true], [projectionFreshnessResponseHeaders({ observedAfterEpochMs: 1, nowEpochMs: 1, maxAgeMs: 1_000 }), false]] as const) {
    const api = new ProcessExecutionApiClient("https://platform.test", async () => Response.json(page(), { headers }));
    const shown = await api.getComplete(instance);
    assert.deepEqual([shown.inLocalMode, shown.age?.freshForMs], [inLocalMode, inLocalMode ? undefined : 1_000]);
  }
});

test("re-reads the moved head from the same cursor without repeating its batches", async () => {
  const requests: string[] = [];
  const responses = [
    movedHeadPage(),
    {
      ...page(),
      pageThroughRevision: 3,
      headRevision: 3,
      batches: [startBatch, completeBatch],
      current: currentAt(3),
    },
  ];
  const api = new ProcessExecutionApiClient("https://platform.test", async (input) => {
    requests.push(new URL(String(input)).search);
    return jsonResponse(responses[requests.length - 1]);
  });

  const result = await api.getComplete(instance);

  assert.deepEqual(result.batches, [startBatch, completeBatch]);
  assert.equal(result.current.revision, 3);
  assert.deepEqual(requests, ["?afterRevision=0&limit=100", "?afterRevision=0&limit=100"]);
});

test("collects what is missing from every page, where a page may hold nothing else", async () => {
  const first = { afterRevision: 0, throughRevision: 2, noticedAtEpochMs: 1_000 };
  const last = { afterRevision: 3, throughRevision: 9, noticedAtEpochMs: 2_000, early: true };
  const responses = [
    { ...page(), batches: [], gaps: [first], headRevision: 9, current: null },
    { ...page(), requestedAfterRevision: 2, pageThroughRevision: 9, headRevision: 9, batches: [completeBatch], gaps: [last], current: currentAt(9) },
  ];
  const requests: string[] = [];
  const api = new ProcessExecutionApiClient("https://platform.test", async (input) => {
    requests.push(new URL(String(input)).search);
    return jsonResponse(responses[requests.length - 1]);
  });
  const result = await api.getComplete(instance);
  assert.deepEqual([result.batches, result.gaps, result.headRevision], [[completeBatch], [first, last], 9]);
  assert.deepEqual(requests, ["?afterRevision=0&limit=100", "?afterRevision=2&limit=100"]);
});

test("reports the publication unavailable when the head keeps moving past the re-read bound", async () => {
  let calls = 0;
  const api = new ProcessExecutionApiClient("https://platform.test", async () => {
    calls += 1;
    return jsonResponse(movedHeadPage());
  });

  await assert.rejects(api.getComplete(instance), ProcessExecutionUnavailableError);
  assert.equal(calls, 3);
});

test("rejects private or duplicate fields and inconsistent transition records", async () => {
  const sourceTypeWithoutElement = structuredClone(page()) as any;
  sourceTypeWithoutElement.batches[0].transitions[1].element = null;
  const cases = [
    JSON.stringify(sourceTypeWithoutElement),
    JSON.stringify({
      ...page(),
      current: {
        ...current,
        state: { ...current.state, workflowId: "private-workflow" },
      },
    }),
    JSON.stringify(page()).replace(
      '"elementId":"Task_1"',
      '"elementId":"Task_1","elementId":"Private_Task"',
    ),
  ];

  for (const body of cases) {
    const api = new ProcessExecutionApiClient("https://platform.test", async () => new Response(body, {
      status: 200,
      headers: { "content-type": "application/json" },
    }));
    await assert.rejects(api.getComplete(instance), ProcessExecutionProtocolError);
  }
});

test("treats a gapped 503 as one fail-closed unavailable outcome", async () => {
  const api = new ProcessExecutionApiClient("https://platform.test", async () => jsonResponse({
    error: {
      code: "executionPublicationUnavailable",
      message: "The committed execution publication is unavailable.",
    },
  }, 503));

  await assert.rejects(
    api.getComplete(instance),
    (error: unknown) => error instanceof ProcessExecutionUnavailableError &&
      error.message === "The committed execution publication is unavailable.",
  );
});

test("tells the reason that the server gives for an unavailable publication", async () => {
  const message = "The platform has not read the whole history of this Process instance yet.";
  const api = new ProcessExecutionApiClient("https://platform.test", async () => jsonResponse({ error: { code: "executionPublicationUnavailable", message } }, 503));
  for (const read of [api.getComplete(instance), api.getExport(instance)]) {
    await assert.rejects(read, (error: unknown) => error instanceof ProcessExecutionUnavailableError && error.message === message);
  }
});

const exportHeaders = { "content-type": "application/json; charset=utf-8", "content-disposition": 'attachment; filename="execution-Instance_1.json"' };

/** How a whole file of `Instance_1` ends, with whatever stands before it here. */
const wholeEnd = '"headRevision":2,"processInstanceId":"Instance_1"}';

test("an export is saved as it arrived, since the server checked each part of the history that it sent", async () => {
  const sent = `{ "as": "sent", ${wholeEnd}`;
  const api = new ProcessExecutionApiClient("https://platform.test", async () =>
    new Response(sent, { status: 200, headers: { ...exportHeaders, "content-length": String(sent.length) } }));

  const download = await api.getExport(instance);

  assert.equal(download.filename, "execution-Instance_1.json");
  assert.equal(await download.file.text(), sent);
});

test("an export that did not arrive whole is no file", async () => {
  const answering = (answer: () => Response) => new ProcessExecutionApiClient("https://platform.test", async () => answer()).getExport(instance);
  const brokenOff = () => new Response(new ReadableStream({ start: (controller) => { controller.error(new TypeError("terminated")); } }), { headers: exportHeaders });
  const short = () => new Response(`{${wholeEnd}`, { headers: { ...exportHeaders, "content-length": "200" } });
  for (const answer of [brokenOff, short]) await assert.rejects(answering(answer), ProcessExecutionIncompleteDownloadError);

  // A proxy may drop the length and end the answer by closing the connection. Only the end of the file tells then.
  for (const cut of [
    "",
    '{"batches":[',
    // Each occurrence of the instance ends as the file does, but for the head revision before it.
    '{"batches":[{"id":{"activation":1,"elementId":"Task_1","processInstanceId":"Instance_1"}',
    '{"batches":[],"headRevision":2,"processInstanceId":"Instance_2"}',
  ]) {
    for (const headers of [exportHeaders, { ...exportHeaders, "content-encoding": "gzip" }]) {
      await assert.rejects(answering(() => new Response(cut, { headers })), ProcessExecutionIncompleteDownloadError, cut);
    }
  }

  // Behind a compressing proxy the length is that of what was sent, and the browser hands over what that held.
  const unpacked = await answering(() => new Response(`{${wholeEnd}`, { headers: { ...exportHeaders, "content-encoding": "gzip", "content-length": "22" } }));
  assert.equal(await unpacked.file.text(), `{${wholeEnd}`);
});

test("a download that its owner ends is ended at the server too, before the answer's head and within its body", async (t) => {
  t.mock.timers.enable({ apis: ["setTimeout"] });
  let answered: Response | null = null;
  let asked: AbortSignal | null | undefined;
  t.mock.method(globalThis, "fetch", async (_input: unknown, init: RequestInit) => {
    asked = init.signal;
    return answered ?? await new Promise<Response>((_resolve, reject) => { asked!.addEventListener("abort", () => { reject(asked!.reason); }); });
  });
  for (const body of [null, new ReadableStream<Uint8Array>()]) {
    answered = body === null ? null : new Response(body, { headers: exportHeaders });
    const owner = new AbortController();
    // The client fetches as the shipped page does, through its one way to the server.
    const download = new ProcessExecutionApiClient("https://platform.test").getExport(instance, owner.signal);
    await new Promise(setImmediate);
    owner.abort();
    assert.equal(asked?.aborted, true);
    await assert.rejects(download, (error: Error) => (body === null ? error : error.cause) === owner.signal.reason);
  }
});

test("a delayed response cannot satisfy a superseded complete-history request", async () => {
  const first = Promise.withResolvers<Response>();
  let call = 0;
  const api = new ProcessExecutionApiClient("https://platform.test", async () => {
    call += 1;
    return call === 1 ? await first.promise : jsonResponse(page());
  });
  const abandoned = api.getComplete(instance);
  api.invalidate();
  const currentRequest = api.getComplete(instance);
  first.resolve(jsonResponse(page()));

  await assert.rejects(abandoned, ProcessExecutionSupersededError);
  assert.equal((await currentRequest).headRevision, 2);
});

function exportResponse(): Response {
  const bytes = serializeExecutionPublicationExport({
    format: executionPublicationExportFormat,
    ...identity,
    headRevision: 2,
    batches: [startBatch],
    gaps: [],
    current,
  }, identity);
  const body = new ArrayBuffer(bytes.byteLength);
  new Uint8Array(body).set(bytes);
  return new Response(body, { headers: {
    "content-type": "application/json",
    "content-disposition": 'attachment; filename="execution-Instance_1.json"',
  } });
}

for (const firstKind of ["publication", "export"] as const) {
  test(`concurrent publication and export succeed when ${firstKind} starts first`, async () => {
    const publicationResponse = Promise.withResolvers<Response>();
    const downloadResponse = Promise.withResolvers<Response>();
    const api = new ProcessExecutionApiClient("https://platform.test", async (input) =>
      new URL(String(input)).pathname.endsWith("/export")
        ? downloadResponse.promise : publicationResponse.promise);
    const publication = firstKind === "publication" ? api.getComplete(instance) : null;
    const download = api.getExport(instance);
    const results = Promise.all([publication ?? api.getComplete(instance), download]);
    downloadResponse.resolve(exportResponse());
    publicationResponse.resolve(jsonResponse(page()));
    const [snapshot, exported] = await results;
    assert.equal(snapshot.headRevision, 2);
    assert.equal(exported.filename, "execution-Instance_1.json");
    assert.equal(await exported.file.text(), await exportResponse().text());
  });
}

for (const kind of ["publication", "export"] as const) {
  test(`a newer ${kind} request supersedes only the previous request of its kind`, async () => {
    const first = Promise.withResolvers<Response>();
    let calls = 0;
    const response = () => kind === "publication" ? jsonResponse(page()) : exportResponse();
    const api = new ProcessExecutionApiClient("https://platform.test", async () =>
      ++calls === 1 ? first.promise : response());
    const read = () => kind === "publication" ? api.getComplete(instance) : api.getExport(instance);
    const rejected = assert.rejects(read(), ProcessExecutionSupersededError);
    const currentRequest = read();
    first.resolve(response());
    await rejected;
    await currentRequest;
  });
}

test("invalidating the selected instance supersedes both publication and export requests", async () => {
  const publicationResponse = Promise.withResolvers<Response>();
  const downloadResponse = Promise.withResolvers<Response>();
  const api = new ProcessExecutionApiClient("https://platform.test", async (input) =>
    new URL(String(input)).pathname.endsWith("/export")
      ? downloadResponse.promise : publicationResponse.promise);
  const publicationRejected = assert.rejects(api.getComplete(instance), ProcessExecutionSupersededError);
  const downloadRejected = assert.rejects(api.getExport(instance), ProcessExecutionSupersededError);
  api.invalidate();
  publicationResponse.resolve(jsonResponse(page()));
  downloadResponse.resolve(exportResponse());
  await Promise.all([publicationRejected, downloadRejected]);
});

/** What a server retains of the instance. */
type Retained = Readonly<{
  batches: readonly CommittedTransitionBatch[];
  gaps: readonly ExecutionHistoryGap[];
  current: PublicCommittedExecution;
}>;

const recordAt = (revision: number) => ({ ...completeBatch.transitions[0], revision });

/** One batch for each revision after `from` up to `through`. */
function steps(from: number, through: number): CommittedTransitionBatch[] {
  return Array.from({ length: through - from }, (_, index): CommittedTransitionBatch => ({
    commandId: `command-${String(from + index)}`,
    fromRevision: from + index,
    throughRevision: from + index + 1,
    transitions: [recordAt(from + index + 1)],
  }));
}

function historyOf(head: number): Retained {
  return { batches: steps(0, head), gaps: [], current: currentAt(head) };
}

/**
 * Answers as the server does: a cursor is the head or where a batch or a gap begins, any other is refused, and a page holds what
 * follows its cursor. Where nothing is `retained` the publication is unavailable. `asked` gets the cursor of each request.
 */
function historyClient(retained: () => Retained | null, asked: number[]): ProcessExecutionApiClient {
  return new ProcessExecutionApiClient("https://platform.test", async (input) => {
    const query = new URL(String(input)).searchParams;
    const after = Number(query.get("afterRevision"));
    asked.push(after);
    const history = retained();
    if (history === null) return jsonResponse({ error: { code: "executionPublicationUnavailable", message: "not now" } }, 503);
    const { batches, gaps, current } = history;
    const head = current.revision;
    if (after !== head && !batches.some(({ fromRevision }) => fromRevision === after) && !gaps.some(({ afterRevision }) => afterRevision === after)) {
      return jsonResponse({ error: { code: "invalidRequest", message: "The execution publication request is invalid." } }, 400);
    }
    const sent = batches.filter(({ fromRevision }) => fromRevision >= after).slice(0, Number(query.get("limit")));
    const passed: ExecutionHistoryGap[] = [];
    let through = after;
    const pass = (): void => {
      for (const gap of gaps.filter(({ afterRevision }) => afterRevision === through)) {
        passed.push(gap);
        through = gap.throughRevision;
      }
    };
    pass();
    for (const batch of sent) {
      through = batch.throughRevision;
      pass();
    }
    return jsonResponse({
      ...identity, requestedAfterRevision: after, pageThroughRevision: through, headRevision: head, batches: sent, gaps: passed,
      current: through === head ? current : null,
    });
  });
}

test("reading again asks from the head that the page holds, so that an instance at rest costs one request however long its history", async () => {
  const asked: number[] = [];
  const api = historyClient(() => historyOf(250), asked);
  const first = await api.getComplete(instance);
  assert.deepEqual(asked.splice(0), [0, 100, 200]);
  assert.deepEqual(await api.getComplete(instance, first), first);
  assert.deepEqual(asked, [250]);
});

test("what is read on is what a full loading answers: the new batches, a gap from the held head on and the new state", async () => {
  let retained = historyOf(250);
  const asked: number[] = [];
  const api = historyClient(() => retained, asked);
  const first = await api.getComplete(instance);
  retained = {
    batches: [...retained.batches, ...steps(260, 420)],
    gaps: [{ afterRevision: 250, throughRevision: 260, noticedAtEpochMs: 1_000 }],
    current: { ...currentAt(420), released: true },
  };
  asked.length = 0;
  const again = await api.getComplete(instance, first);
  assert.deepEqual(asked, [250, 360]);
  assert.deepEqual(again, await api.getComplete(instance));
  assert.deepEqual([first.batches.length, first.gaps.length, again.batches.length], [250, 0, 410], "what was held is left as it was");
});

test("where the server's history does not go on from what the page holds, everything is loaded anew, once", async () => {
  const split: CommittedTransitionBatch = { ...steps(249, 250)[0]!, throughRevision: 251, transitions: [recordAt(250), recordAt(251)] };
  for (const [name, later, cursors] of [
    ["a head that went back", historyOf(120), [250, 0, 100]],
    ["a gap that begins before the held head", {
      batches: [...steps(0, 200), ...steps(300, 320)], gaps: [{ afterRevision: 200, throughRevision: 300, noticedAtEpochMs: 1_000 }], current: currentAt(320),
    }, [250, 0, 100, 300]],
    ["a batch that holds the held head", { batches: [...steps(0, 249), split], gaps: [], current: currentAt(251) }, [250, 0, 100, 200]],
  ] as const) {
    let retained = historyOf(250);
    const asked: number[] = [];
    const api = historyClient(() => retained, asked);
    const first = await api.getComplete(instance);
    retained = later;
    asked.length = 0;
    const again = await api.getComplete(instance, first);
    assert.deepEqual(asked, cursors, name);
    assert.deepEqual(again, await api.getComplete(instance), name);
  }
});

test("what is held of another instance is not read on", async () => {
  const asked: number[] = [];
  const api = historyClient(() => historyOf(2), asked);
  const first = await api.getComplete(instance);
  asked.length = 0;
  await api.getComplete(instance, { ...first, processInstanceId: "Instance_2" });
  assert.deepEqual(asked, [0]);
});

test("an answer that is refused from the start too is told, and one that says unavailable is not asked for anew", async () => {
  const first = await historyClient(() => historyOf(250), []).getComplete(instance);
  for (const [status, code, failure, cursors] of [
    [400, "invalidRequest", ProcessExecutionApiError, [250, 0]],
    [503, "executionPublicationUnavailable", ProcessExecutionUnavailableError, [250]],
  ] as const) {
    const asked: number[] = [];
    const api = new ProcessExecutionApiClient("https://platform.test", async (input) => {
      asked.push(Number(new URL(String(input)).searchParams.get("afterRevision")));
      return jsonResponse({ error: { code, message: "not now" } }, status);
    });
    await assert.rejects(api.getComplete(instance, first), failure);
    assert.deepEqual(asked, cursors, code);
  }
});

test("the error page of a proxy is not asked about again from the start, since it says nothing of the cursor", async () => {
  const first = await historyClient(() => historyOf(250), []).getComplete(instance);
  const asked: number[] = [];
  const api = new ProcessExecutionApiClient("https://platform.test", async (input) => {
    asked.push(Number(new URL(String(input)).searchParams.get("afterRevision")));
    return new Response("<html>502</html>", { status: 502, headers: { "content-type": "text/html" } });
  });
  await assert.rejects(api.getComplete(instance, first), ProcessExecutionForeignAnswerError);
  assert.deepEqual(asked, [250]);
});

test("the page's reading again asks from the head it shows, also after a reading that got no answer", async () => {
  let retained: Retained | null = historyOf(150);
  const asked: number[] = [];
  const api = historyClient(() => retained, asked);
  const loader = new ProcessExecutionDetailLoader();
  const states: Exclude<ProcessExecutionDetailSelection, null>[] = [];
  const publish = (state: ProcessExecutionDetailSelection): void => { if (state !== null) states.push(state); };
  const readAgain = async (history: Retained | null): Promise<void> => {
    retained = history;
    const last = states.at(-1)!;
    if (last.kind === ProcessExecutionDetailLoadKind.Pending) assert.fail("the first reading did not end");
    await loader.refresh(last, api, publish);
  };
  await loader.load(instance, api, publish);
  await readAgain(historyOf(150));
  await readAgain(null);
  await readAgain(historyOf(150));
  assert.deepEqual(states.map(({ kind }) => kind), ["pending", "current", "current", "current", "current"]);
  assert.deepEqual(asked, [0, 100, 150, 150, 150]);
});
