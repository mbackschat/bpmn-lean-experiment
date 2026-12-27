/**
 * The client's verdict when Temporal answers an Update with `WorkflowNotFoundError`, which SDK 1.27.0 raises both for
 * an address it never held or no longer retains and for a Workflow that has closed. The client tells them apart by
 * describing the address. The Temporal client here is a stub of exactly those two calls, so this runs without a server;
 * the hosted witness in `host.temporal-test.ts` holds the same verdicts against a real server.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { ApplicationFailure, WorkflowNotFoundError, WorkflowUpdateFailedError, type Client } from "@temporalio/client";

const { ProcessClient } = await import(new URL("../dist/client.js", import.meta.url).href) as
  typeof import("../src/client.ts");
const { ChainState } = await import(new URL("../dist/process-port.js", import.meta.url).href) as
  typeof import("../src/process-port.ts");
const { rejectionType } = await import(new URL("../dist/protocol.js", import.meta.url).href) as
  typeof import("../src/protocol.ts");
const { CapacityBound, capacityCode } = await import(new URL("../dist/capacity.js", import.meta.url).href) as
  typeof import("../src/capacity.ts");
const { NotTakenError } = await import(new URL("../dist/not-taken.js", import.meta.url).href) as
  typeof import("../src/not-taken.ts");

type Description = Readonly<{ status: Readonly<{ name: string; code?: number }> }> | "not found" | Error;

/** A Temporal client whose every Update finds no Workflow to take it and whose `describe` answers `description`. */
function clientDescribing(description: Description): Client {
  const notFound = (workflowId: string) => new WorkflowNotFoundError("workflow not found", workflowId, undefined);
  const handle = (workflowId: string) => ({
    executeUpdate: () => Promise.reject(notFound(workflowId)),
    describe: () => description === "not found" ? Promise.reject(notFound(workflowId))
      : description instanceof Error ? Promise.reject(description)
      : Promise.resolve({ workflowId, type: "process", taskQueue: "queue", memo: undefined, runId: "W-run", raw: {}, ...description }),
  });
  return { workflow: { getHandle: handle } } as unknown as Client;
}

const stimulus = { kind: "command", commandId: "c" };

test("an Update to an address Temporal cannot describe is workflow-unknown", async () => {
  const client = new ProcessClient(clientDescribing("not found"), "queue");
  assert.deepEqual(await client.command("W", stimulus), { outcome: "rejected", code: "workflow-unknown", revision: null });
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
  const client = new ProcessClient(clientDescribing({ status: { name: "COMPLETED" } }), "queue");
  assert.deepEqual(await client.command("W", stimulus), { outcome: "rejected", code: "workflow-closed", revision: null });
});

test("a describe that fails otherwise, or finds the address running, propagates instead of choosing a verdict", async () => {
  const unavailable = new Error("connection refused");
  await assert.rejects(new ProcessClient(clientDescribing(unavailable), "queue").command("W", stimulus), unavailable);
  await assert.rejects(new ProcessClient(clientDescribing({ status: { name: "RUNNING" } }), "queue").command("W", stimulus),
    /running/u);
});

// A full fence opens again by itself, so its refusal says nothing about the command and no caller may record it.
test("a chain that could not take the Update at that moment is a not-taken error, and every other refusal a verdict", async () => {
  const refusing = (code: string): Client => ({ workflow: { getHandle: () => ({
    executeUpdate: () => Promise.reject(new WorkflowUpdateFailedError("Workflow Update failed",
      ApplicationFailure.create({ message: code, type: rejectionType, nonRetryable: true }))),
  }) } }) as unknown as Client;
  const codes = Object.values(CapacityBound).map(capacityCode);
  const thrown: string[] = [];
  for (const code of [...codes, "unknown-user-task"]) {
    const client = new ProcessClient(refusing(code), "queue");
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
