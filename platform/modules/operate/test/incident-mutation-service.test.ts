import assert from "node:assert/strict";
import { mkdtemp, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { DatabaseSync } from "node:sqlite";
import { test } from "node:test";
import { setTimeout as pause } from "node:timers/promises";

import {
  IncidentActionAuditOutboxService,
  IncidentAggregationService,
  IncidentMutationDeliveryMode,
  IncidentMutationService,
  IncidentSnapshotUnavailableError,
  SqliteIncidentActionRepository,
  SqliteProcessInstanceRepository,
} from "@bpmn-lean/platform-operate";
import type {
  IncidentActionRequest,
  IncidentAuditEvent,
  IncidentAuditOutboxItem,
} from "@bpmn-lean/platform-operate";
import type { PublicProcessInstanceIdentity } from "@bpmn-lean/platform-contracts";
import { decodeIncidentActionResult, withoutPerson } from "@bpmn-lean/platform-contracts";

for (const actionIndex of [0, 1] as const) {
  for (const matches of [true, false]) {
    for (const status of ["failed", "terminated"] as const) test(`ends an uncertain sending as unknown at a late ${status} closure for action ${actionIndex} with matching identity ${matches}`, async () => {
      await withStore(async ({ processRepository, actionRepository, databaseFile }) => {
        const published = incidentPublication("instance", true);
        const interaction = published.interactions[actionIndex]!;
        await processRepository.recordConfirmed(publication("instance"));
        const lost = gatewayFor([published], async () => { throw new Error("response lost"); });
        const initial = await service(processRepository, actionRepository, lost).submitAuthorized(
          { actorId: "operator" }, "late-action", interaction,
        );
        assert.equal(initial.kind === "result" && initial.result.state, "indeterminate");
        actionRepository.close();
        const reopened = new SqliteIncidentActionRepository(databaseFile);
        try {
          const gateway = gatewayFor([], async ({ stimulus }) => ({
            kind: "processClosed",
            commandId: stimulus.commandId,
            receipt: {
              processInstanceId: matches ? "instance" : "another-instance",
              status,
            },
          }));
          const result = await service(processRepository, reopened, gateway).submitAuthorized(
            { actorId: "operator" }, "late-action", interaction,
          );
          assert.equal(result.kind, "result");
          if (result.kind !== "result") assert.fail("expected retained action result");
          const expected = matches ? {
            state: "outcomeUnknown", actionId: "late-action", interaction,
          } : { state: "indeterminate", actionId: "late-action", interaction };
          assert.deepEqual(result.result, expected);
          assert.deepEqual((await reopened.get("late-action"))?.result, expected);
          assert.deepEqual(decodeIncidentActionResult(JSON.parse(JSON.stringify(result.result))), expected);
          assert.equal(gateway.observationCalls, 0);
          assert.equal(gateway.actionCalls.length, 1);
        } finally {
          reopened.close();
        }
      });
    });
  }
}

test("a Retry declined for a cancellation whose answer was lost has that one asked for again, and a later Retry is taken", async () => {
  await withStore(async ({ processRepository, actionRepository }) => {
    const published = incidentPublication("instance", true);
    await processRepository.recordConfirmed(publication("instance"));
    let isLost = true;
    const gateway = gatewayFor([published], async ({ stimulus }) => {
      if (isLost) throw new Error("the answer was lost");
      return { kind: "semantic", commandId: stimulus.commandId, outcome: "rejected", code: null };
    });
    const actions = service(processRepository, actionRepository, gateway);
    const [retry, cancel] = published.interactions;
    assert.ok(cancel !== undefined);
    const submit = (actionId: string, interaction: IncidentActionRequest) => actions.submitAuthorized({ actorId: "operator-a" }, actionId, interaction);
    const sent = () => gateway.actionCalls.map(({ stimulus }) => stimulus.commandId);
    const open = await submit("cancel", cancel);
    assert.equal(open.kind === "result" && open.result.state, "indeterminate");
    assert.deepEqual(sent(), ["cancel"]);
    isLost = false;
    assert.deepEqual(await submit("retry", retry), { kind: "cancelUnderway" });
    assert.equal(await actionRepository.get("retry"), null);
    // Nobody waits for what the declined Retry set going.
    for (let looks = 0; looks < 400 && (await actionRepository.get("cancel"))?.state !== "outcomeUnknown"; looks += 1) await pause(5);
    assert.deepEqual(sent(), ["cancel", "cancel"], "the Retry itself was not sent");
    assert.equal((await submit("retry", retry)).kind, "result");
    assert.deepEqual(sent(), ["cancel", "cancel", "retry"]);
  });
});

test("durably rejects changed nested content under one action ID and forbids another actor", async () => {
  await withStore(async ({ processRepository, actionRepository, databaseFile }) => {
    const published = incidentPublication("instance", true);
    await processRepository.recordConfirmed(publication("instance"));
    const gateway = gatewayFor([published], async ({ stimulus }) => ({
      kind: "semantic",
      commandId: stimulus.commandId,
      outcome: "committed",
      code: null,
    }));
    const first = service(processRepository, actionRepository, gateway);
    assert.equal(
      (await first.submitAuthorized({ actorId: "operator-a" }, "same-action", published.interactions[0])).kind,
      "result",
    );
    actionRepository.close();

    const reopened = new SqliteIncidentActionRepository(databaseFile);
    try {
      const afterRestart = service(processRepository, reopened, gateway);
      const changed: IncidentActionRequest = {
        kind: "retryIncident",
        incidentId: {
          effectId: {
            ...published.interactions[0].incidentId.effectId,
            elementId: "changed-task",
          },
          generation: 1,
        },
      };
      assert.deepEqual(
        await afterRestart.submitAuthorized({ actorId: "operator-a" }, "same-action", changed),
        { kind: "conflict" },
      );
      assert.deepEqual(
        await afterRestart.submitAuthorized({ actorId: "operator-b" }, "same-action", published.interactions[0]),
        { kind: "forbidden" },
      );
      assert.equal(gateway.actionCalls.length, 1);
    } finally {
      reopened.close();
    }
  });
});

test("an action on an incident that is absent from an incomplete snapshot is not known to conflict", async () => {
  await withStore(async ({ processRepository, actionRepository }) => {
    await processRepository.recordConfirmed(publication("instance"));
    const gateway = {
      ...gatewayFor([], async () => assert.fail("nothing is submitted")),
      observeIncidents: async () => ({ status: "unreadable", cause: new TypeError("damaged") }),
    };
    await assert.rejects(
      service(processRepository, actionRepository, gateway)
        .submitAuthorized({ actorId: "operator-a" }, "early-action", incidentPublication("instance", true).interactions[0]),
      IncidentSnapshotUnavailableError,
    );
    assert.equal(await actionRepository.get("early-action"), null);
  });
});

test("keeps distinct Retry and Cancel action IDs independent without a platform winner", async () => {
  await withStore(async ({ processRepository, actionRepository }) => {
    const published = incidentPublication("instance", true);
    await processRepository.recordConfirmed(publication("instance"));
    const gateway = gatewayFor([published], async ({ stimulus }) =>
      stimulus.kind === "retryIncident"
        ? { kind: "semantic", commandId: stimulus.commandId, outcome: "committed", code: null }
        : {
            kind: "processClosed",
            commandId: stimulus.commandId,
            receipt: {
              processInstanceId: "instance",
              status: "cancelled",
            },
          });
    const mutations = service(processRepository, actionRepository, gateway);

    const retry = await mutations.submitAuthorized(
      { actorId: "operator" },
      "retry-action",
      published.interactions[0],
    );
    const cancel = await mutations.submitAuthorized(
      { actorId: "operator" },
      "cancel-action",
      published.interactions[1]!,
    );

    assert.equal(retry.kind === "result" && retry.result.state, "committed");
    assert.deepEqual(cancel.kind === "result" && cancel.result, {
      state: "rejected",
      actionId: "cancel-action",
      interaction: published.interactions[1],
      engineResult: { kind: "processClosed", status: "cancelled" },
    });
    assert.deepEqual(
      gateway.actionCalls.map(({ stimulus }) => stimulus.kind),
      ["retryIncident", "cancelIncidentProcess"],
    );
  });
});

test("a local action goes to the engine once while the history's store fails, which is told, and its events arrive later", async () => {
  await withStore(async ({ processRepository, actionRepository }) => {
    const published = incidentPublication("instance", false);
    await processRepository.recordConfirmed(publication("instance"));
    const gateway = gatewayFor([published], async ({ stimulus }) => ({
      kind: "semantic",
      commandId: stimulus.commandId,
      outcome: "committed",
      code: null,
    }));
    const told: unknown[] = [];
    const failing = service(processRepository, actionRepository, gateway, {
      record: async () => { throw new Error("audit unavailable"); },
    }, IncidentMutationDeliveryMode.Immediate, (error) => { told.push(error); });

    const carriedOut = await failing.submitAuthorized({ actorId: "operator" }, "action", published.interactions[0]);
    assert.equal(carriedOut.kind === "result" && carriedOut.result.state, "committed");
    assert.deepEqual(told.map((error) => (error as Error).message), ["audit unavailable"], "one delivery for each action");
    assert.equal(gateway.actionCalls.length, 1);
    assert.equal((await actionRepository.listUndeliveredAuditEvents()).length, 2);

    const events: IncidentAuditEvent[] = [];
    const recovered = service(processRepository, actionRepository, gateway, {
      record: async ({ event }) => {
        events.push(structuredClone(event));
        return events.length;
      },
    });
    const result = await recovered.submitAuthorized(
      { actorId: "operator" },
      "action",
      published.interactions[0],
    );
    assert.equal(result.kind === "result" && result.result.state, "committed");
    assert.equal(gateway.actionCalls.length, 1);
    assert.deepEqual(events.map(({ outcome }) => outcome), ["reserved", "committed"]);
    assert.equal((await actionRepository.listUndeliveredAuditEvents()).length, 0);
  });
});

test("a local action goes to the engine beside an event that cannot be read, its own request too, and the delivery passes nothing over", async () => {
  await withStore(async ({ processRepository, actionRepository, databaseFile }) => {
    const published = incidentPublication("instance", true);
    await processRepository.recordConfirmed(publication("instance"));
    let answers = false;
    const gateway = gatewayFor([published], async ({ stimulus }) => {
      if (!answers) throw new Error("response lost");
      return { kind: "semantic", commandId: stimulus.commandId, outcome: "committed", code: null };
    });
    let delivered = 0;
    const mutations = service(processRepository, actionRepository, gateway, { record: async () => { delivered += 1; return delivered; } });
    const submit = async (actionId: string, interaction: IncidentActionRequest) => {
      const answer = await mutations.submitAuthorized({ actorId: "operator" }, actionId, interaction);
      return answer.kind === "result" ? answer.result.state : answer.kind;
    };
    assert.equal(await submit("first", published.interactions[0]), "indeterminate");
    const database = new DatabaseSync(databaseFile);
    database.exec("UPDATE incident_action_audit_outbox SET delivered = 0, event_json = '{' WHERE action_id = 'first' AND action_outcome = 'reserved'");
    database.close();
    [answers, delivered] = [true, 0];
    assert.equal(await submit("second", published.interactions[1]!), "committed");
    assert.equal(await submit("first", published.interactions[0]), "committed");
    assert.equal(delivered, 0);
  });
});

test("defers a new and retained shared action to background audit and recovery", async () => {
  await withStore(async ({ processRepository, actionRepository }) => {
    const published = incidentPublication("instance", false);
    await processRepository.recordConfirmed(publication("instance"));
    const gateway = gatewayFor([published], async () => {
      throw new Error("Product 1 must not run on the shared request path");
    });
    const mutations = service(
      processRepository,
      actionRepository,
      gateway,
      { record: async () => { throw new Error("audit delivery must be background"); } },
      IncidentMutationDeliveryMode.BackgroundRecovery,
    );

    const first = await mutations.submitAuthorized(
      { actorId: "operator" },
      "shared-action",
      published.interactions[0],
    );
    assert.deepEqual(first, {
      kind: "result",
      result: {
        state: "indeterminate",
        actionId: "shared-action",
        interaction: published.interactions[0],
      },
    });
    assert.equal(gateway.observationCalls, 1);
    assert.equal(gateway.actionCalls.length, 0);
    assert.equal((await actionRepository.listUndeliveredAuditEvents()).length, 1);

    assert.deepEqual(await mutations.submitAuthorized(
      { actorId: "operator" },
      "shared-action",
      published.interactions[0],
    ), first);
    assert.equal(gateway.observationCalls, 1);
    assert.equal(gateway.actionCalls.length, 0);
    assert.equal((await actionRepository.listUndeliveredAuditEvents()).length, 1);
  });
});

test("converges response loss and restart and coalesces one in-process same-action call", async () => {
  await withStore(async ({ processRepository, actionRepository, databaseFile }) => {
    const published = incidentPublication("instance", false);
    await processRepository.recordConfirmed(publication("instance"));
    const lost = gatewayFor([published], async () => { throw new Error("response lost"); });
    const told: unknown[] = [];
    const first = service(processRepository, actionRepository, lost, undefined, undefined, (error) => {
      told.push(error);
      throw new Error("no action may depend on its report");
    });
    const uncertain = await first.submitAuthorized(
      { actorId: "operator" },
      "action",
      published.interactions[0],
    );
    assert.equal(uncertain.kind === "result" && uncertain.result.state, "indeterminate");
    assert.deepEqual(told.map(String), ["Error: response lost"]);
    actionRepository.close();

    const reopened = new SqliteIncidentActionRepository(databaseFile);
    try {
      let release!: () => void;
      const gate = new Promise<void>((resolve) => { release = resolve; });
      const recoveredGateway = gatewayFor([published], async ({ stimulus }) => {
        await gate;
        return { kind: "semantic", commandId: stimulus.commandId, outcome: "committed", code: null };
      });
      const recovered = service(processRepository, reopened, recoveredGateway);
      const left = recovered.submitAuthorized(
        { actorId: "operator" },
        "action",
        published.interactions[0],
      );
      const right = recovered.submitAuthorized(
        { actorId: "operator" },
        "action",
        published.interactions[0],
      );
      await new Promise<void>((resolve) => setImmediate(resolve));
      assert.equal(recoveredGateway.actionCalls.length, 1);
      release();
      assert.deepEqual(await left, await right);
      assert.equal((await left).kind, "result");
    } finally {
      reopened.close();
    }
  });
});

const refusals = [
  ["a refused command", (commandId: string) => ({ kind: "semantic", commandId, outcome: "rejected", code: "incident-generation-stale" })],
  ["a closed instance", (commandId: string) => ({ kind: "processClosed", commandId, receipt: { processInstanceId: "instance", status: "completed" } })],
] as const;

for (const [what, refusal] of refusals) {
  test(`${what} is final for a first sending, two requests at once included, and tells nothing of an earlier uncertain one`, async () => {
    await withStore(async ({ processRepository, actionRepository }) => {
      const published = incidentPublication("instance", true);
      await processRepository.recordConfirmed(publication("instance"));
      const answers = new Map<string, readonly ("lost" | "refused")[]>([["first", ["refused"]], ["again", ["lost", "refused"]]]);
      const asked = new Map<string, number>();
      const gateway = gatewayFor([published], async ({ stimulus: { commandId } }) => {
        const call = asked.get(commandId) ?? 0;
        asked.set(commandId, call + 1);
        await new Promise((resolve) => setImmediate(resolve));
        if (answers.get(commandId)![call] === "lost") throw new Error("the answer was lost");
        return refusal(commandId);
      });
      const mutations = service(processRepository, actionRepository, gateway);
      const send = async (actionId: string) => {
        const answered = await mutations.submitAuthorized({ actorId: "operator" }, actionId, published.interactions[0]);
        return answered.kind === "result" ? answered.result.state : answered.kind;
      };
      assert.deepEqual(await Promise.all([send("first"), send("first")]), ["rejected", "rejected"]);
      assert.equal(asked.get("first"), 1);
      assert.equal(await send("again"), "indeterminate");
      assert.deepEqual(await Promise.all([send("again"), send("again")]), ["outcomeUnknown", "outcomeUnknown"]);
      assert.equal(await send("again"), "outcomeUnknown");
      assert.equal(asked.get("again"), 2, "a final outcome is not asked for again");
    });
  });

  test(`${what} tells nothing of a sending under way when the server ended`, async () => {
    await withStore(async ({ processRepository, actionRepository, databaseFile }) => {
      const published = incidentPublication("instance", true);
      await processRepository.recordConfirmed(publication("instance"));
      const sent = Promise.withResolvers<void>();
      const ended = service(processRepository, actionRepository, gatewayFor([published], () => {
        sent.resolve();
        return new Promise(() => undefined);
      }));
      void ended.submitAuthorized({ actorId: "operator" }, "interrupted", published.interactions[0]);
      await sent.promise;
      const reopened = new SqliteIncidentActionRepository(databaseFile);
      try {
        assert.equal((await reopened.get("interrupted"))?.state, "submitting");
        const restarted = service(processRepository, reopened, gatewayFor([], async ({ stimulus }) => refusal(stimulus.commandId)));
        assert.deepEqual(await restarted.reconcileRetained("interrupted"), {
          kind: "result",
          result: { state: "outcomeUnknown", actionId: "interrupted", interaction: published.interactions[0] },
        });
      } finally {
        reopened.close();
      }
    });
  });
}

test("a refused Cancel whose instance did not answer stays open, and the next look decides it", async () => {
  await withStore(async ({ processRepository, actionRepository }) => {
    const published = incidentPublication("instance", true);
    await processRepository.recordConfirmed(publication("instance"));
    let sent = 0;
    let isSilent = true;
    const gateway = gatewayFor([published], async ({ stimulus: { commandId } }) => {
      sent += 1;
      if (sent === 1) throw new Error("the answer was lost");
      return { kind: "semantic", commandId, outcome: "rejected", code: "incident-generation-stale" };
    });
    const first = gateway.observeIncidents;
    const look = async () => sent < 2 ? await first() : isSilent ? { status: "unavailable" } : { status: "observed", incidents: [], heldSteps: [], untakenSteps: { known: true, untaken: [] }, unsupportedIncidents: [] };
    const mutations = service(processRepository, actionRepository, { ...gateway, observeIncidents: look } as unknown as typeof gateway);
    const send = async () => {
      const answered = await mutations.submitAuthorized({ actorId: "operator" }, "cancel", published.interactions[1]!);
      return answered.kind === "result" ? answered.result.state : answered.kind;
    };
    assert.deepEqual([await send(), await send()], ["indeterminate", "indeterminate"]);
    isSilent = false;
    assert.deepEqual([await send(), await send()], ["rejected", "rejected"]);
    assert.equal(sent, 3, "the same command is sent again until the instance has answered, and not after that");
  });
});

test("a refused Cancel of an incident after an uncertain sending has cancelled nothing where the engine says that the instance runs on without that incident", async () => {
  const published = incidentPublication("instance", true);
  const later = structuredClone(published) as { incident: { id: { generation: number } } };
  later.incident.id.generation = 2;
  const observed = (incidents: readonly object[], unsupportedIncidents: readonly object[] = []) =>
    async () => ({ status: "observed", incidents, heldSteps: [], untakenSteps: { known: true, untaken: [] }, unsupportedIncidents });
  const effect = { processInstanceId: "instance", elementId: "ServiceTask" };
  const cases = [
    ["the step has no incident any more", 1, observed([]), "rejected"],
    ["the step has the incident still", 1, observed([published]), "outcomeUnknown"],
    ["an incident of the step cannot be presented", 1, observed([], [{ ...effect, reason: "job" }]), "outcomeUnknown"],
    ["the instance is over", 1, async () => ({ status: "closed" }), "outcomeUnknown"],
    ["the engine does not know the instance", 1, async () => ({ status: "unknown" }), "outcomeUnknown"],
    ["the answer cannot be read", 1, async () => ({ status: "observed" }), "outcomeUnknown"],
    ["the engine answers nothing", 1, async () => ({ status: "unavailable" }), "indeterminate"],
    ["the question fails", 1, async () => { throw new Error("lost"); }, "indeterminate"],
    ["it was a Retry, whose end the instance does not tell", 0, observed([]), "outcomeUnknown"],
  ] as const;
  for (const [what, kind, look, state] of cases) {
    await withStore(async ({ processRepository, actionRepository }) => {
      await processRepository.recordConfirmed(publication("instance"));
      let isSent = false;
      const gateway = gatewayFor([published], async ({ stimulus: { commandId } }) => {
        if (isSent) return { kind: "semantic", commandId, outcome: "rejected", code: "incident-generation-stale" };
        isSent = true;
        throw new Error("the answer was lost");
      });
      const first = gateway.observeIncidents;
      const mutations = service(processRepository, actionRepository, { ...gateway, observeIncidents: async () => isSent ? await look() : await first() } as unknown as typeof gateway);
      const send = async () => {
        const answered = await mutations.submitAuthorized({ actorId: "operator" }, "act", published.interactions[kind]!);
        return answered.kind === "result" ? answered.result.state : answered.kind;
      };
      assert.equal(await send(), "indeterminate", what);
      assert.equal(await send(), state, what);
      assert.equal(await send(), state, what);
    });
  }
});

test("maps only exact committed semantic results to committed and every uncertainty to indeterminate", async () => {
  await withStore(async ({ processRepository, actionRepository }) => {
    const published = incidentPublication("instance", false);
    await processRepository.recordConfirmed(publication("instance"));
    const outcomes = new Map<string, unknown>([
      ["committed", { kind: "semantic", commandId: "committed", outcome: "committed", code: null }],
      ["rolled", { kind: "semantic", commandId: "rolled", outcome: "rolledBack", code: "rolled-back" }],
      ["rejected", { kind: "semantic", commandId: "rejected", outcome: "rejected", code: "unknown-incident" }],
      ["failure", { kind: "semantic", commandId: "failure", outcome: "semanticFailure", code: null }],
      ["unsupported", { kind: "semantic", commandId: "unsupported", outcome: "unsupported", code: null }],
      ["uncoded", { kind: "semantic", commandId: "uncoded", outcome: "committed" }],
      ["closedUnreadable", {
        kind: "processClosed",
        commandId: "closedUnreadable",
        receipt: { processInstanceId: "instance", status: null },
      }],
      ["unknown", { kind: "processUnknown", commandId: "unknown", processInstanceId: "instance" }],
      ["mismatch", { kind: "semantic", commandId: "another-action", outcome: "committed", code: null }],
    ]);
    const gateway = gatewayFor([published], async ({ stimulus }) =>
      structuredClone(outcomes.get(stimulus.commandId))
    );
    const mutations = service(processRepository, actionRepository, gateway);
    const results = new Map<string, string>();
    for (const actionId of outcomes.keys()) {
      const result = await mutations.submitAuthorized(
        { actorId: "operator" },
        actionId,
        published.interactions[0],
      );
      if (result.kind !== "result") assert.fail(`unexpected ${result.kind}`);
      results.set(actionId, result.result.state);
    }
    assert.deepEqual(Object.fromEntries(results), {
      committed: "committed",
      rolled: "rejected",
      rejected: "rejected",
      failure: "rejected",
      unsupported: "rejected",
      uncoded: "indeterminate",
      closedUnreadable: "indeterminate",
      unknown: "indeterminate",
      mismatch: "indeterminate",
    });
  });
});

function service(
  processRepository: SqliteProcessInstanceRepository,
  actionRepository: SqliteIncidentActionRepository,
  gateway: Omit<ReturnType<typeof gatewayFor>, "observeIncidents"> & Readonly<{ observeIncidents: () => Promise<unknown> }>,
  sink = { record: async (_item: IncidentAuditOutboxItem) => 1 },
  deliveryMode: IncidentMutationDeliveryMode = IncidentMutationDeliveryMode.Immediate,
  reportFailure: (error: unknown) => void = () => undefined,
) {
  const timestampByOutcome = {
    reserved: "2026-08-14T00:00:00.001Z",
    committed: "2026-08-14T00:00:00.002Z",
    rejected: "2026-08-14T00:00:00.003Z",
    indeterminate: "2026-08-14T00:00:00.004Z",
    outcomeUnknown: "2026-08-14T00:00:00.005Z",
  } as const;
  return new IncidentMutationService({
    inPersonsTime: withoutPerson,
    reportFailure,
    aggregation: new IncidentAggregationService({ repository: processRepository, gateway, hasUnrecordedInstances: async () => false, reportUnread: () => undefined }),
    repository: actionRepository,
    gateway,
    outbox: new IncidentActionAuditOutboxService(actionRepository, sink),
    auditEvents: {
      create: (seed) => ({
        ...structuredClone(seed),
        eventId: `event-${seed.actionId}-${seed.outcome}`,
        recordedAt: timestampByOutcome[seed.outcome],
      }),
    },
    deliveryMode,
  });
}

function gatewayFor(
  incidents: ReadonlyArray<ReturnType<typeof incidentPublication>>,
  submit: (request: Readonly<{ stimulus: IncidentActionRequest & { commandId: string } }>) => Promise<unknown>,
) {
  const actionCalls: Array<Readonly<{ stimulus: IncidentActionRequest & { commandId: string } }>> = [];
  let observationCalls = 0;
  return {
    actionCalls,
    get observationCalls() {
      return observationCalls;
    },
    observeIncidents: async () => {
      observationCalls += 1;
      return { status: "observed", incidents: structuredClone(incidents), heldSteps: [], untakenSteps: { known: true, untaken: [] }, unsupportedIncidents: [] };
    },
    submitIncidentOperation: async (request: Readonly<{ stimulus: IncidentActionRequest & { commandId: string } }>) => {
      actionCalls.push(structuredClone(request));
      return submit(request);
    },
    releaseHeldStep: async () => assert.fail("an incident is no held step"),
    cancelInstance: async () => assert.fail("an incident is not cancelled as an instance"),
  };
}

function incidentPublication(processInstanceId: string, cancellable: boolean) {
  const effectId = { processInstanceId, elementId: "ServiceTask", activation: 1 } as const;
  const incidentId = { effectId, generation: 1 } as const;
  const retry = { kind: "retryIncident", incidentId } as const;
  const cancel = { kind: "cancelIncidentProcess", processInstanceId, incidentId } as const;
  return {
    incident: {
      kind: "effectExecutionFailed",
      id: incidentId,
      effect: {
        id: effectId,
        descriptor: { protocol: "demo", operation: "invoke" },
        withheldInputs: 0,
      },
    },
    interactions: cancellable ? [retry, cancel] as const : [retry] as const,
  };
}

function publication(processInstanceId: string) {
  return {
    instance: instance(processInstanceId),
    locator: `bpmn-process-work-v1:${processInstanceId}`,
  } as const;
}

function instance(processInstanceId: string): PublicProcessInstanceIdentity {
  return {
    processInstanceId,
    definition: {
      processId: "Process_Incident",
      version: 1,
      source: {
        kind: "bpmnSource",
        id: "source",
        sha256: "a".repeat(64),
        byteLength: 1,
        declaredEncoding: null,
        decodedAs: "UTF-8",
      },
      semanticProfile: "cibseven-incident",
      startCapabilities: { messageStarts: [], timerStarts: [] },
      sourceOverlay: null,
    },
  };
}

async function withStore(
  run: (stores: Readonly<{
    processRepository: SqliteProcessInstanceRepository;
    actionRepository: SqliteIncidentActionRepository;
    databaseFile: string;
  }>) => Promise<void>,
): Promise<void> {
  const root = await mkdtemp(join(tmpdir(), "bpmn-lean-incident-actions-"));
  const databaseFile = join(root, "operate.sqlite");
  const processRepository = new SqliteProcessInstanceRepository(databaseFile);
  const actionRepository = new SqliteIncidentActionRepository(databaseFile);
  try {
    await run({ processRepository, actionRepository, databaseFile });
  } finally {
    if (processRepository.isOpen) processRepository.close();
    if (actionRepository.isOpen) actionRepository.close();
    await rm(root, { recursive: true, force: true });
  }
}
