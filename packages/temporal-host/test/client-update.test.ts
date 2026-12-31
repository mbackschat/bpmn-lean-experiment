/**
 * What the client makes of a Run that does not find an Update (`WorkflowNotFoundError`), which SDK 1.27.0 raises for an
 * address it never held or no longer retains, for a Run that closed without the Update and for whoever waited while a Run
 * closed. The Temporal client here is a stub of the calls that tell them apart, so this runs without a server; the hosted
 * witnesses in `host.temporal-test.ts` hold the same verdicts against a real server.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { ApplicationFailure, ServiceError, WorkflowNotFoundError, WorkflowUpdateFailedError, type Client } from "@temporalio/client";

import type { HoldRelease } from "../src/host-contract.ts";
import type { JsonValue } from "../src/port.ts";
import { describes } from "./fixtures/described-chain.ts";

const { ProcessClient } = await import(new URL("../dist/client.js", import.meta.url).href) as
  typeof import("../src/client.ts");
const { ChainState } = await import(new URL("../dist/process-port.js", import.meta.url).href) as
  typeof import("../src/process-port.ts");
const { rejectionType } = await import(new URL("../dist/protocol.js", import.meta.url).href) as
  typeof import("../src/protocol.ts");
const { CapacityBound, capacityCode, instanceTaskTimeout } = await import(new URL("../dist/capacity.js", import.meta.url).href) as
  typeof import("../src/capacity.ts");
const { currentTransmissions } = await import(new URL("../dist/transmissions.js", import.meta.url).href) as
  typeof import("../src/transmissions.ts");
const { inputUpdateId } = await import(new URL("../dist/population-address.js", import.meta.url).href) as
  typeof import("../src/population-address.ts");
const { NotTakenError } = await import(new URL("../dist/not-taken.js", import.meta.url).href) as
  typeof import("../src/not-taken.ts");

type Description = Readonly<{ status: Readonly<{ name: string; code?: number }>; searchAttributes?: object }> | "not found" | Error;

/** A Temporal client whose every Update finds no Workflow to take it and whose `describe` answers `description`. */
function clientDescribing(description: Description): Client {
  const notFound = (workflowId: string) => new WorkflowNotFoundError("workflow not found", workflowId, undefined);
  const handle = (workflowId: string) => ({
    startUpdate: () => Promise.reject(notFound(workflowId)),
    getUpdateHandle: () => ({ result: () => Promise.reject(notFound(workflowId)) }),
    describe: () => description === "not found" ? Promise.reject(notFound(workflowId))
      : description instanceof Error ? Promise.reject(description)
      : Promise.resolve({ workflowId, type: "process", taskQueue: "queue", memo: undefined, searchAttributes: {}, runId: "W-run", raw: {}, ...description }),
  });
  return { ...describes(() => null), workflow: { getHandle: handle } } as unknown as Client;
}

const stimulus = { kind: "command", commandId: "c" };

test("an Update to an address Temporal cannot describe is workflow-unknown", async () => {
  const client = new ProcessClient(clientDescribing("not found"), "queue");
  assert.deepEqual(await client.command("W", stimulus), { outcome: "rejected", code: "workflow-unknown", revision: null });
});

// Only a completed task takes the mark away, so a chain that was ended keeps it, and nothing tries its step again.
test("a chain that the server marked is described as failing only while it runs", async () => {
  const failing = async (name: string, code: number) => (await new ProcessClient(clientDescribing({ status: { name, code },
    searchAttributes: { TemporalReportedProblems: ["category=WorkflowTaskFailed", "cause=WorkflowTaskFailedCauseWorkflowWorkerUnhandledFailure"] } }), "queue").describe("W"))?.failing;
  assert.deepEqual(await Promise.all([failing("RUNNING", 1), failing("TERMINATED", 5), failing("TIMED_OUT", 7)]), ["failed", null, null]);
});

test("a chain is described as ended outside only when Temporal says it was terminated, and a paused one still runs", async () => {
  const described = async (name: string, code: number) =>
    (await new ProcessClient(clientDescribing({ status: { name, code } }), "queue").describe("W"))?.chain;
  assert.deepEqual(await Promise.all([
    described("RUNNING", 1), described("PAUSED", 8), described("TERMINATED", 5),
    described("COMPLETED", 2), described("FAILED", 3), described("CANCELLED", 4), described("TIMED_OUT", 7),
  ]), [ChainState.Running, ChainState.Running, ChainState.EndedOutside,
    ChainState.Ended, ChainState.Ended, ChainState.Ended, ChainState.Ended]);
});

test("an Update to a Workflow Temporal still describes as closed is workflow-closed", async () => {
  const client = new ProcessClient(clientDescribing({ status: { name: "COMPLETED", code: 2 } }), "queue");
  assert.deepEqual(await client.command("W", stimulus), { outcome: "rejected", code: "workflow-closed", revision: null });
});

test("a describe that fails otherwise, or finds the address running, propagates instead of choosing a verdict", async () => {
  const unavailable = new Error("connection refused");
  await assert.rejects(new ProcessClient(clientDescribing(unavailable), "queue").command("W", stimulus), unavailable);
  await assert.rejects(new ProcessClient(clientDescribing({ status: { name: "RUNNING", code: 1 } }), "queue").command("W", stimulus),
    /is RUNNING/u);
});

type Transmissions = NonNullable<ReturnType<typeof currentTransmissions>>;
const codes = Object.values(CapacityBound).map(capacityCode);
/** A client whose Run refuses every Update with `code`; `transmitted` is what its connection records of the call. */
const refusing = (code: string, transmitted: (call: Transmissions) => void): Client => ({ workflow: { getHandle: () => ({
  describe: () => Promise.resolve({ runId: "W-run", raw: {} }),
  startUpdate: () => {
    transmitted(currentTransmissions()!);
    return Promise.reject(new WorkflowUpdateFailedError("Workflow Update failed",
      ApplicationFailure.create({ message: code, type: rejectionType, nonRetryable: true })));
  },
}) } }) as unknown as Client;

// A full fence opens again by itself, so its refusal says nothing about the command and no caller may record it.
test("a chain that could not take the Update at that moment is a not-taken error, and every other refusal a verdict", async () => {
  const thrown: string[] = [];
  for (const code of [...codes, "unknown-user-task"]) {
    const client = new ProcessClient(refusing(code, (call) => { call.seen(); }), "queue");
    for (const submit of ["command", "deliver", "timerFire", "effectResult"] as const) {
      const answer = await client[submit]("W", stimulus).catch((error: unknown) => error);
      if (answer instanceof NotTakenError) {
        assert.equal(answer.code, code);
        if (submit === "command") thrown.push(code);
      } else assert.deepEqual(answer, { outcome: "rejected", code, revision: null });
    }
  }
  assert.deepEqual(thrown, ["host.capacity.history", "host.capacity.updates", "host.capacity.updatesInFlight"]);
});

test("no refusal is a verdict once a transmission before it went unanswered, or where the connection records none", async () => {
  for (const code of [...codes, "unknown-user-task", "workflow-closed"]) {
    for (const [transmitted, told] of [
      [(call: Transmissions) => { call.seen(); call.unanswered(); }, /may still be taken/u],
      [() => undefined, /records no transmissions/u],
    ] as const) {
      await assert.rejects(new ProcessClient(refusing(code, transmitted), "queue").command("W", stimulus, "a name"),
        (error: Error) => !(error instanceof NotTakenError) && error.message.includes(code) && told.test(error.message));
    }
  }
});

const answered = { outcome: "committed", code: null, revision: 7 };
/** The server's own refusal of the 2,001st Update of a Run, which its Workflow hears nothing of. */
const spent = (transmitted: (call: Transmissions) => void) => () => {
  transmitted(currentTransmissions()!);
  const details = "The limit on the total number of distinct updates in this workflow has been reached (2000).";
  return Promise.reject(new ServiceError("Workflow Update failed", { cause: Object.assign(new Error(details), { code: 9, details, metadata: { get: () => [] } }) }));
};

test("a Run that has taken every Update the server lets it take is told as one that took this one not, unless an earlier transmission may still be taken", async () => {
  const taken = (transmitted: (call: Transmissions) => void) => chainOf({ status: "RUNNING", sent: spent(transmitted) }).command("a name");
  await assert.rejects(taken((call) => { call.seen(); }), (error: unknown) => error instanceof NotTakenError && error.code === "host.capacity.updates");
  await assert.rejects(taken((call) => { call.seen(); call.unanswered(); }), (error: Error) => !(error instanceof NotTakenError) && /may still be taken/u.test(error.message));
});

const notFound = (): WorkflowNotFoundError => new WorkflowNotFoundError("workflow execution already completed", "W", undefined);
const statusCodes = { RUNNING: 1, COMPLETED: 2, TERMINATED: 5, CONTINUED_AS_NEW: 6 } as const;
/** One Run of a chain: `sent` is what the call that sends the Update meets, `asked` what a later read of its outcome does. */
interface StubRun {
  readonly status: keyof typeof statusCodes;
  readonly first?: string;
  readonly sent?: () => Promise<unknown>;
  readonly asked?: () => Promise<unknown>;
  /** How often the Run is still described by its ID; without it, always. */
  readonly described?: number;
  /** How often the Run is described as running by its ID before it has `status`; without it, never. */
  readonly running?: number;
}

type Reads = Readonly<{
  /** What the chain's ledger answers for an input, as the one page of its text. */
  remembered?: () => Promise<unknown>;
  /** Met by each reading of the chain's current Run, before it is answered. */
  describing?: () => Promise<void>;
}>;

/** A client over the Runs of one chain, each of which is current until a call sent it an Update, and the Updates it was sent. */
const chainOf = (...runs: readonly StubRun[]) => chainRead({}, ...runs);
function chainRead({ remembered = () => Promise.reject(new Error("no Worker answers")), describing = () => Promise.resolve() }: Reads, ...runs: readonly StubRun[]) {
  const sent: string[] = [];
  const described = new Map<number, number>();
  let current = 0;
  const description = (index: number) => {
    const { status, first = "run-0" } = runs[index]!;
    return Promise.resolve({ runId: `run-${String(index)}`, status: { name: status, code: statusCodes[status] }, raw: { workflowExecutionInfo: { firstRunId: first } } });
  };
  const missing = () => Promise.reject(notFound());
  const client = { ...describes(() => null), workflow: { getHandle: (_workflowId: string, runId?: string) => {
    const index = runId === undefined ? current : Number(runId.slice("run-".length));
    const run = runs[index]!;
    return {
      describe: async () => {
        if (runId === undefined) {
          await describing();
          return description(current);
        }
        const times = (described.get(index) ?? 0) + 1;
        described.set(index, times);
        if (times <= (run.running ?? 0)) return { status: { name: "RUNNING", code: statusCodes.RUNNING } };
        return times > (run.described ?? Infinity) ? missing() : description(index);
      },
      startUpdate: async (_update: unknown, { updateId, waitForStage }: { readonly updateId: string; readonly waitForStage: string }) => {
        assert.equal(waitForStage, "ACCEPTED");
        assert.notEqual(runId, undefined, "an input names the Run it is sent to");
        sent.push(`${runId!} ${updateId}`);
        current = Math.min(index + 1, runs.length - 1);
        return (run.sent ?? missing)();
      },
      getUpdateHandle: () => ({ result: run.asked ?? missing }),
      query: async () => {
        const text = JSON.stringify(await remembered());
        return { text, length: text.length, digest: "one page", from: 0 };
      },
    };
  } } } as unknown as Client;
  return { sent, command: (updateId?: string, sendBeforeEpochMs?: number) =>
    new ProcessClient(client, "queue").command("W", stimulus, updateId, sendBeforeEpochMs),
  release: (sendBeforeEpochMs = Infinity) => new ProcessClient(client, "queue").release("W", held, sendBeforeEpochMs) };
}
const held: HoldRelease = { life: "run-0", number: 3, occurrence: { processInstanceId: "I", elementId: "S", activation: 1 }, commandId: "r" };
const releaseName = inputUpdateId("releaseHold", held as unknown as JsonValue);
const taking = () => Promise.resolve({ result: () => Promise.resolve(answered) });

test("an input goes on to the next Run, under one Update ID, once the Run it was sent to closed without ever accepting it", async () => {
  for (const updateId of ["a name", undefined]) {
    const chain = chainOf({ status: "CONTINUED_AS_NEW" }, { status: "RUNNING", sent: taking });
    assert.deepEqual(await chain.command(updateId), answered);
    const [first, second, ...more] = chain.sent.map((line) => line.split(" ", 2) as [string, string]);
    assert.deepEqual([first![0], second![0], more], ["run-0", "run-1", []]);
    assert.equal(first![1], second![1]);
  }
});

test("a Run that did not find an input it had accepted is the one that answers it", async () => {
  const chain = chainOf({ status: "CONTINUED_AS_NEW", asked: () => Promise.resolve(answered) }, { status: "RUNNING", sent: taking });
  assert.deepEqual(await chain.command("a name"), answered);
  assert.equal(chain.sent.length, 1);
});

for (const [what, runs, told] of [
  ["accepted the input and closed without an answer", [{ status: "CONTINUED_AS_NEW", asked: () => Promise.reject(new WorkflowUpdateFailedError("closed", undefined)) }], /accepted an Update/u],
  ["accepted the input, whose outcome is found no more", [{ status: "RUNNING", sent: () => Promise.resolve({ result: () => Promise.reject(notFound()) }) }], /accepted the input/u],
  ["is removed before it is seen closed", [{ status: "CONTINUED_AS_NEW", described: 0 }], /already completed/u],
  ["is removed while it is asked again", [{ status: "CONTINUED_AS_NEW", described: 1 }], /removed the Run/u],
  ["cannot be asked again", [{ status: "CONTINUED_AS_NEW", asked: () => Promise.reject(new Error("connection refused")) }], /connection refused/u],
  ["was closed by a Reset", [{ status: "TERMINATED" }], /not the last one/u],
  ["belongs to a chain that gave way to another", [{ status: "CONTINUED_AS_NEW" }, { status: "RUNNING", first: "run-1", sent: taking }], /gave way/u],
] as const satisfies readonly (readonly [string, readonly StubRun[], RegExp])[]) {
  test(`an input whose Run ${what} has no verdict and is sent to no other Run`, async () => {
    const chain = chainOf(...runs, { status: "RUNNING", sent: taking });
    await assert.rejects(chain.command("a name"), (error: Error) => !(error instanceof NotTakenError) && told.test(error.message));
    assert.equal(chain.sent.length, 1);
  });
}

/** What a Run answers that is closing, or that continued as new without the Update (`runIsClosing`). */
const closing = (): Promise<never> => {
  const details = "workflow operation can not be applied because workflow is closing";
  const failure = Buffer.from("type.googleapis.com/temporal.api.errordetails.v1.ResourceExhaustedFailure");
  const detail = Buffer.concat([Buffer.of(10, failure.length), failure, Buffer.of(18, 4, 8, 5, 16, 1)]);
  const status = Buffer.concat([Buffer.of(8, 8, 26, detail.length), detail]);
  return Promise.reject(new ServiceError("Workflow Update failed", { cause: Object.assign(new Error(details), { code: 8, details, metadata: { get: () => [status] } }) }));
};
const inTurn = (...answers: readonly (() => Promise<unknown>)[]): (() => Promise<unknown>) => {
  let next = 0;
  return () => answers[Math.min(next++, answers.length - 1)]!();
};
const runsSent = (chain: ReturnType<typeof chainOf>): readonly string[] => chain.sent.map((line) => line.split(" ")[0]!);

for (const [what, asked] of [["and says so again", closing], ["and forgot it since", undefined]] as const) {
  test(`an input whose Run continued as new without it, ${what}, goes on to the next Run at once`, async (context) => {
    const waits = context.mock.method(globalThis, "setTimeout");
    const chain = chainOf({ status: "CONTINUED_AS_NEW", sent: closing, ...(asked === undefined ? {} : { asked }) }, { status: "RUNNING", sent: taking });
    assert.deepEqual(await chain.command("a name"), answered);
    assert.deepEqual([runsSent(chain), waits.mock.callCount()], [["run-0", "run-1"], 0]);
  });
}

test("an input that a closing Run had accepted from an earlier transmission is answered by that Run", async () => {
  const chain = chainOf({ status: "CONTINUED_AS_NEW", sent: closing, asked: () => Promise.resolve(answered) }, { status: "RUNNING", sent: taking });
  assert.deepEqual(await chain.command("a name"), answered);
  assert.deepEqual(runsSent(chain), ["run-0"]);
});

test("a Run that says it is closing and still runs is asked again, and no other Run while it does", async () => {
  const goesOn = chainOf({ status: "RUNNING", sent: inTurn(closing, taking) }, { status: "RUNNING", sent: taking });
  assert.deepEqual(await goesOn.command("a name"), answered);
  assert.deepEqual(goesOn.sent, ["run-0 a name", "run-0 a name"]);
  const closes = chainOf({ status: "CONTINUED_AS_NEW", running: 1, sent: closing, asked: closing }, { status: "RUNNING", sent: taking });
  assert.deepEqual(await closes.command("a name"), answered);
  assert.deepEqual(runsSent(closes), ["run-0", "run-0", "run-1"]);
});

test("a Run that says it is closing for longer than a Workflow Task lasts leaves the input in doubt, and no other Run is sent it", async (context) => {
  const waits: number[] = [];
  context.mock.method(globalThis, "setTimeout", (again: () => void, ms: number) => { waits.push(ms); queueMicrotask(again); });
  const chain = chainOf({ status: "RUNNING", sent: closing }, { status: "RUNNING", sent: taking });
  await assert.rejects(chain.command("a name"), (error: Error) => error instanceof ServiceError && !(error instanceof NotTakenError));
  assert.equal(chain.sent.length, waits.length + 1);
  assert.deepEqual([...new Set(runsSent(chain))], ["run-0"]);
  const waitedMs = waits.reduce((sum, ms) => sum + ms, 0);
  const taskMs = 1_000 * Number.parseInt(instanceTaskTimeout, 10);
  assert.ok(waitedMs > taskMs && waitedMs < taskMs + 5_000, String(waitedMs));
});

test("a closing Run is asked no more once the caller no longer waits", async () => {
  const chain = chainOf({ status: "RUNNING", sent: closing }, { status: "RUNNING", sent: taking });
  const began = Date.now();
  await assert.rejects(chain.command("a name", began + 50), /no longer waits/u);
  assert.ok(Date.now() - began < 1_000);
  assert.deepEqual([...new Set(runsSent(chain))], ["run-0"]);
});

test("an input three Runs continued as new without, each while it came, is not taken", async () => {
  const chain = chainOf(...Array.from({ length: 4 }, () => ({ status: "CONTINUED_AS_NEW", sent: closing, asked: closing }) as const));
  await assert.rejects(chain.command("a name"), (error: Error) => error instanceof NotTakenError && error.code === "host.chain.movedOn");
  assert.equal(chain.sent.length, 3);
});

test("an input three Runs closed without is not taken, by a code no refuser gives", async () => {
  const chain = chainOf(...Array.from({ length: 4 }, () => ({ status: "CONTINUED_AS_NEW" }) as const));
  await assert.rejects(chain.command("a name"), (error: Error) => error instanceof NotTakenError && error.code === "host.chain.movedOn");
  assert.equal(chain.sent.length, 3);
});

const contentName = inputUpdateId("command", stimulus);
const moving = (count: number, last: Partial<StubRun> = {}): readonly StubRun[] =>
  [...Array.from({ length: count }, () => ({ status: "CONTINUED_AS_NEW" }) as const), { status: "RUNNING", ...last }];

for (const [what, reads, last, holds] of [
  ["remembers its commit is an answer still owed", { remembered: () => Promise.resolve(answered) }, {},
    (error: Error) => !(error instanceof NotTakenError) && /committed and its answer is still owed/u.test(error.message)],
  ["remembers no commit is not taken", { remembered: () => Promise.resolve(null) }, {},
    (error: Error) => error instanceof NotTakenError && error.code === "host.chain.movedOn"],
  ["cannot be asked for its commit is in doubt", {}, {},
    (error: Error) => !(error instanceof NotTakenError) && /no Worker answers/u.test(error.message)],
  ["gave way to another one, which remembers no commit, is in doubt", { remembered: () => Promise.resolve(null) }, { first: "run-3" },
    (error: Error) => !(error instanceof NotTakenError) && /gave way/u.test(error.message)],
] as const satisfies readonly (readonly [string, Reads, Partial<StubRun>, (error: Error) => boolean])[]) {
  test(`an input three Runs closed without, whose chain ${what}`, async () => {
    const chain = chainRead(reads, ...moving(3, last));
    await assert.rejects(chain.command(contentName), holds);
    assert.equal(chain.sent.length, 3);
  });
}

test("a closed chain's remembered answer is told only while the same chain holds the address", async () => {
  const reads = { remembered: () => Promise.resolve(answered) };
  assert.deepEqual(await chainRead(reads, { status: "COMPLETED" }).command(contentName), answered);
  await assert.rejects(chainRead(reads, { status: "COMPLETED" }, { status: "RUNNING", first: "run-1" }).command(contentName), /gave way/u);
});

test("a call its caller gave up while the Run was looked up sends nothing, at first and between two Runs", async (context) => {
  for (const answeredLate of [1, 2]) {
    context.mock.timers.enable({ apis: ["Date"], now: 0 });
    let read = 0;
    const describing = () => {
      read += 1;
      if (read === answeredLate) context.mock.timers.setTime(100);
      return Promise.resolve();
    };
    const chain = chainRead({ describing }, ...moving(1, { sent: taking }));
    await assert.rejects(chain.command(contentName, 100), /no longer waits/u);
    assert.equal(chain.sent.length, answeredLate - 1);
    context.mock.timers.reset();
  }
});

const released = { kind: "released", commandId: "r", revision: 7 };
const answeringRelease = (answer: unknown) => () => Promise.resolve({ result: () => Promise.resolve(answer) });

test("a release takes the way of an input: to the Run it names, and on to the next one only once that closed without it", async () => {
  const over = { kind: "over", commandId: "r" };
  const chain = chainOf({ status: "CONTINUED_AS_NEW", running: 1, sent: closing, asked: closing }, { status: "RUNNING", sent: answeringRelease(over) });
  assert.deepEqual(await chain.release(), over);
  assert.deepEqual(chain.sent, ["run-0", "run-0", "run-1"].map((run) => `${run} ${releaseName}`), "a closing Run is asked again while it runs");
  const accepted = chainOf({ status: "CONTINUED_AS_NEW", sent: closing, asked: () => Promise.resolve(released) }, { status: "RUNNING", sent: answeringRelease(over) });
  assert.deepEqual(await accepted.release(), released, "the Run that had taken it answers it");
  assert.equal(accepted.sent.length, 1);
});

test("a release whose answer is lost is in doubt, never refused, and one its caller no longer waits for is not sent", async () => {
  const lost = chainOf({ status: "RUNNING", sent: () => Promise.reject(new Error("connection refused")) });
  await assert.rejects(lost.release(), /connection refused/u);
  const refused = (transmitted: (call: Transmissions) => void) => new ProcessClient(refusing("malformed-release", transmitted), "queue").release("W", held, Infinity);
  await assert.rejects(refused((call) => { call.seen(); call.unanswered(); }), /may still be taken/u);
  assert.deepEqual(await refused((call) => { call.seen(); }), { kind: "refused", code: "malformed-release" });
  const late = chainOf({ status: "RUNNING", sent: answeringRelease(released) });
  await assert.rejects(late.release(Date.now()), /no longer waits/u);
  assert.deepEqual(late.sent, []);
});

test("a release its chain remembers is answered from there, since its receipt promises no registration", async () => {
  const remembers = { remembered: () => Promise.resolve(answered) };
  assert.deepEqual(await chainRead(remembers, ...moving(3)).release(), released);
  assert.deepEqual(await chainRead(remembers, { status: "COMPLETED" }).release(), released);
  const forgets = { remembered: () => Promise.resolve(null) };
  assert.deepEqual(await chainRead(forgets, { status: "COMPLETED" }).release(), { kind: "refused", code: "workflow-closed" });
  await assert.rejects(chainRead(forgets, ...moving(3)).release(), (error: Error) => error instanceof NotTakenError && error.code === "host.chain.movedOn");
  const full = "host.capacity.updatesInFlight";
  const sent = () => {
    currentTransmissions()!.seen();
    return Promise.reject(new WorkflowUpdateFailedError("Workflow Update failed", ApplicationFailure.create({ message: full, type: rejectionType, nonRetryable: true })));
  };
  await assert.rejects(chainRead(forgets, { status: "RUNNING", sent }).release(), (error: Error) => error instanceof NotTakenError && error.code === full);
  assert.deepEqual(await chainRead(remembers, { status: "RUNNING", sent }).release(), released);
});
