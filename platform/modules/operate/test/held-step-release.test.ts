/** The release of a held step as Operate records it: its row stands before anything is sent, and an answer says only what it proves. */
import assert from "node:assert/strict";
import { mkdtemp, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";

import {
  IncidentActionAuditOutboxService,
  IncidentAggregationService,
  IncidentMutationService,
  IncidentSnapshotUnavailableError,
  SqliteIncidentActionRepository,
  SqliteProcessInstanceRepository,
} from "@bpmn-lean/platform-operate";
import type { IncidentAuditEvent } from "@bpmn-lean/platform-operate";
import { decodeIncidentActionResult } from "@bpmn-lean/platform-contracts";
import type { HeldStep, PublicHeldStepId } from "@bpmn-lean/platform-contracts";

import { processPublication } from "./support/process-instance-repository-contract.ts";

const actor = { actorId: "operator" } as const;
const life = "life-1";

function heldStep(number: number, over: Partial<PublicHeldStepId["occurrence"]> = {}): HeldStep {
  return {
    id: { life, number, occurrence: { processInstanceId: "instance", elementId: "ServiceTask", activation: 1, ...over } },
    heldAt: "2026-12-28T00:00:00.000Z", reason: "answerTooLarge", received: "answer",
  };
}

const releaseOf = ({ id }: HeldStep) => ({ kind: "releaseHeldStep", heldStepId: id }) as const;

type Release = Readonly<{ locator: string; hostingProcessInstanceId: string; commandId: string; heldStepId: PublicHeldStepId }>;

/** Shows `held` as it stands at each reading, and answers each release by `answer`. */
function gatewayFor(shown: readonly HeldStep[], answer: (release: Release) => Promise<unknown>) {
  const releases: Release[] = [];
  return {
    releases,
    held: shown,
    observeIncidents: async function (): Promise<unknown> {
      return { status: "observed", incidents: [], unsupportedIncidents: [], heldSteps: structuredClone(this.held), untakenSteps: { known: true, untaken: [] } };
    },
    submitIncidentOperation: async () => assert.fail("a held step is no incident"),
    cancelInstance: async () => assert.fail("a release ends no instance"),
    releaseHeldStep: async (release: Release) => {
      releases.push(structuredClone(release));
      return await answer(release);
    },
  };
}

type Gateway = ReturnType<typeof gatewayFor>;
type Stores = Readonly<{ processes: SqliteProcessInstanceRepository; actions: SqliteIncidentActionRepository }>;

function service({ processes, actions }: Stores, gateway: Gateway, record: (event: IncidentAuditEvent) => void = () => undefined) {
  return new IncidentMutationService({
    reportFailure: () => undefined,
    aggregation: new IncidentAggregationService({ repository: processes, gateway, hasUnrecordedInstances: async () => false, reportUnread: () => undefined }),
    repository: actions,
    gateway,
    outbox: new IncidentActionAuditOutboxService(actions, { record: async ({ ordinal, event }) => { record(event); return ordinal; } }),
    auditEvents: {
      create: (seed) => ({ ...structuredClone(seed), eventId: `event-${seed.actionId}-${seed.outcome}`, recordedAt: "2026-12-28T00:00:00.001Z" }),
    },
  });
}

async function withStores(run: (stores: Stores) => Promise<void>): Promise<void> {
  const root = await mkdtemp(join(tmpdir(), "bpmn-lean-held-steps-"));
  const file = join(root, "operate.sqlite");
  const processes = new SqliteProcessInstanceRepository(file);
  const actions = new SqliteIncidentActionRepository(file);
  try {
    await processes.recordConfirmed(processPublication("instance", "Process_Held"));
    await run({ processes, actions });
  } finally {
    processes.close();
    actions.close();
    await rm(root, { recursive: true, force: true });
  }
}

test("a release is stored and audited before it is sent, and names its hold whole", async () => {
  await withStores(async (stores) => {
    const held = heldStep(3, { processInstanceId: "called-instance", role: "job" });
    const events: IncidentAuditEvent[] = [];
    const gateway = gatewayFor([held], async ({ commandId }) => {
      assert.equal((await stores.actions.get(commandId))?.state, "submitting");
      assert.deepEqual(events.map(({ outcome }) => outcome), ["reserved"]);
      return { kind: "released", commandId, revision: 7 };
    });
    const answered = await service(stores, gateway, (event) => { events.push(event); }).submitAuthorized(actor, "release", releaseOf(held));
    assert.deepEqual(answered, { kind: "result", result: { state: "committed", actionId: "release", interaction: releaseOf(held) } });
    const { locator, instance } = processPublication("instance", "Process_Held");
    assert.deepEqual(gateway.releases, [
      { locator, hostingProcessInstanceId: instance.processInstanceId, commandId: "release", heldStepId: held.id },
    ]);
    assert.deepEqual(events.map((event) => ({ ...event })), ["reserved", "committed"].map((outcome) => ({
      eventId: `event-release-${outcome}`, actorId: "operator", recordedAt: "2026-12-28T00:00:00.001Z", hostingProcessInstanceId: "instance",
      heldStepId: held.id, actionId: "release", actionKind: "releaseHeldStep", outcome,
    })));
    assert.deepEqual((await stores.actions.get("release"))?.binding, {
      actionId: "release", actorId: "operator", hostingInstance: instance, locator, interaction: releaseOf(held),
    });
  });
});

test("nothing is sent while the release's audit cannot be delivered", async () => {
  await withStores(async (stores) => {
    const held = heldStep(1);
    const gateway = gatewayFor([held], async () => assert.fail("nothing is sent"));
    const refusing = service(stores, gateway, () => { throw new Error("audit unavailable"); });
    await assert.rejects(refusing.submitAuthorized(actor, "release", releaseOf(held)), /audit unavailable/u);
    assert.equal((await stores.actions.get("release"))?.state, "reserved");
  });
});

test("an answer that proves nothing leaves the release open, and only one that proves a refusal ends it as refused", async () => {
  await withStores(async (stores) => {
    const held = heldStep(1);
    const over = { state: "rejected", engineResult: { kind: "heldStepOver" } };
    const open = { state: "indeterminate" };
    const answers: Readonly<Record<string, readonly [answer: (commandId: string) => unknown, stored: object]>> = {
      released: [(commandId) => ({ kind: "released", commandId, revision: null }), { state: "committed" }],
      over: [(commandId) => ({ kind: "over", commandId }), over],
      refused: [(commandId) => ({ kind: "refused", commandId, code: "host.capacity.stimulus" }),
        { state: "rejected", engineResult: { kind: "semantic", outcome: "rejected" } }],
      closed: [(commandId) => ({ kind: "processClosed", commandId, receipt: { processInstanceId: "instance", status: "completed" } }),
        { state: "rejected", engineResult: { kind: "processClosed", status: "completed" } }],
      closedElsewhere: [(commandId) => ({ kind: "processClosed", commandId, receipt: { processInstanceId: "another", status: "completed" } }), open],
      noRoom: [(commandId) => ({ kind: "notTaken", commandId, code: "host.capacity.updates" }), open],
      noInstance: [(commandId) => ({ kind: "processUnknown", commandId, processInstanceId: "instance" }), open],
      anotherCommand: [() => ({ kind: "over", commandId: "another" }), open],
      moreThanAsked: [(commandId) => ({ kind: "over", commandId, reason: "text" }), open],
      noKind: [() => null, open],
      lost: [() => { throw new Error("the answer was lost"); }, open],
    };
    const mutations = service(stores, gatewayFor([held], async ({ commandId }) => answers[commandId]![0](commandId)));
    for (const [actionId, [, stored]] of Object.entries(answers)) {
      const answered = await mutations.submitAuthorized(actor, actionId, releaseOf(held));
      const expected = { ...stored, actionId, interaction: releaseOf(held) };
      assert.deepEqual(answered, { kind: "result", result: expected }, actionId);
      assert.deepEqual((await stores.actions.get(actionId))?.result, expected, actionId);
      assert.deepEqual(decodeIncidentActionResult(expected), expected, actionId);
    }
  });
});

test("a hold that is over is told as refused only when no earlier sending of the release may have arrived", async () => {
  await withStores(async (stores) => {
    const held = heldStep(1);
    const states = async (gateway: Gateway, actionId: string) => {
      const answered = await service(stores, gateway).submitAuthorized(actor, actionId, releaseOf(held));
      return answered.kind === "result" ? answered.result.state : answered.kind;
    };
    const lost = gatewayFor([held], async () => { throw new Error("the answer was lost"); });
    const over = gatewayFor([held], async ({ commandId }) => ({ kind: "over", commandId }));
    assert.equal(await states(lost, "again"), "indeterminate");
    assert.equal(await states(over, "again"), "outcomeUnknown");
    assert.equal(await states(over, "again"), "outcomeUnknown");
    assert.equal(over.releases.length, 1, "an ended release is never sent again");
    assert.equal(await states(over, "once"), "rejected");
  });
});

test("after an unknown outcome the same hold takes a new release, and one that no longer stands takes none", async () => {
  await withStores(async (stores) => {
    const held = heldStep(1);
    let answer: (commandId: string) => unknown = () => { throw new Error("the answer was lost"); };
    const gateway = gatewayFor([held], async ({ commandId }) => answer(commandId));
    const mutations = service(stores, gateway);
    await mutations.submitAuthorized(actor, "first", releaseOf(held));
    answer = (commandId) => ({ kind: "over", commandId });
    const ended = await mutations.submitAuthorized(actor, "first", releaseOf(held));
    assert.equal(ended.kind === "result" && ended.result.state, "outcomeUnknown");

    answer = (commandId) => ({ kind: "released", commandId, revision: 2 });
    const second = await mutations.submitAuthorized(actor, "second", releaseOf(held));
    assert.equal(second.kind === "result" && second.result.state, "committed");
    assert.deepEqual(gateway.releases.map(({ commandId }) => commandId), ["first", "first", "second"]);

    // The step was held again: another number, and nothing of the earlier hold reaches it.
    gateway.held = [heldStep(2)];
    assert.deepEqual(await mutations.submitAuthorized(actor, "third", releaseOf(held)), { kind: "conflict" });
    assert.equal(await stores.actions.get("third"), null);
    assert.equal(gateway.releases.length, 3);
  });
});

test("a held step that is missing from an incomplete reading is not known to be over", async () => {
  await withStores(async (stores) => {
    const gateway = gatewayFor([], async () => assert.fail("nothing is sent"));
    gateway.observeIncidents = async () => ({ status: "unreadable", cause: new TypeError("damaged") });
    await assert.rejects(service(stores, gateway).submitAuthorized(actor, "early", releaseOf(heldStep(1))), IncidentSnapshotUnavailableError);
    assert.equal(await stores.actions.get("early"), null);
  });
});
