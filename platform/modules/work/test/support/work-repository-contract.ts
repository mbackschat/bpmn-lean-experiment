import assert from "node:assert/strict";
import { test } from "node:test";

import type { WorkAuditEvent } from "@bpmn-lean/platform-contracts";
import type {
  ConfirmedProcessWorkPublication,
  StoredWorkClaimReleaseAction,
  StoredWorkCompletionAction,
  WorkAuditOutboxItem,
  WorkClaimSnapshot,
  WorkClaimTransitionInput,
  WorkClaimTransitionResult,
  WorkCompletionBinding,
  WorkCompletionOutcomeInput,
  WorkCompletionOutcomeResult,
  WorkCompletionReservationInput,
  WorkCompletionReservationResult,
  WorkCompletionSubmissionResult,
  WorkProcessObservation,
  WorkProcessRegistration,
  WorkReleaseTransitionInput,
  WorkReleaseTransitionResult,
  WorkTaskReference,
} from "@bpmn-lean/platform-work";

import { printedStatements } from "../../../../../scripts/backup-guide-commands.ts";

export type ContractWorkRepository = Readonly<{
  recordConfirmedProcessInstance(publication: ConfirmedProcessWorkPublication): Promise<void>;
  getProcessRegistration(processInstanceId: string): Promise<WorkProcessRegistration | null>;
  recordObservation(processInstanceId: string, observation: WorkProcessObservation): Promise<void>;
  getClaim(task: WorkTaskReference): Promise<WorkClaimSnapshot>;
  getClaimReleaseAction(actionId: string): Promise<StoredWorkClaimReleaseAction | null>;
  claimTask(input: WorkClaimTransitionInput): Promise<WorkClaimTransitionResult>;
  releaseTask(input: WorkReleaseTransitionInput): Promise<WorkReleaseTransitionResult>;
  getCompletionAction(actionId: string): Promise<StoredWorkCompletionAction | null>;
  reserveCompletion(input: WorkCompletionReservationInput): Promise<WorkCompletionReservationResult>;
  beginCompletionSubmission(
    actionId: string,
    binding: WorkCompletionBinding,
  ): Promise<WorkCompletionSubmissionResult>;
  resumeCompletionSubmission(
    actionId: string,
    binding: WorkCompletionBinding,
  ): Promise<WorkCompletionSubmissionResult>;
  recordCompletionOutcome(input: WorkCompletionOutcomeInput): Promise<WorkCompletionOutcomeResult>;
  listUndeliveredAuditEvents(limit?: number): Promise<ReadonlyArray<WorkAuditOutboxItem>>;
  acknowledgeAuditEvent(eventId: string): Promise<void>;
}>;

type ContractHarness = Readonly<{
  first: ContractWorkRepository;
  second: ContractWorkRepository;
  /** The rows of one statement in the words of PostgreSQL. */
  ask(statement: string): Promise<readonly Readonly<Record<string, unknown>>[]>;
  dispose(): Promise<void>;
}>;

export const task: WorkTaskReference = {
  hostingProcessInstanceId: "host\u0000one",
  taskId: {
    processInstanceId: "task\u0000process",
    elementId: "review\u0000task",
    activation: 1,
  },
};

export const publication: ConfirmedProcessWorkPublication = {
  instance: {
    processInstanceId: task.hostingProcessInstanceId,
    definition: {
      processId: "Review\u0000Process",
      version: 1,
      source: {
        kind: "bpmnSource",
        id: "review\u0000.bpmn",
        sha256: "a".repeat(64),
        byteLength: 42,
        declaredEncoding: null,
        decodedAs: "UTF-8",
      },
      semanticProfile: "profile\u0000one",
      startCapabilities: { messageStarts: [], timerStarts: [] },
      sourceOverlay: null,
    },
  },
  locator: "bpmn-process-work-v1:private\u0000address",
};

export function registerWorkRepositoryContract(
  label: string,
  create: () => Promise<ContractHarness>,
): void {
  test(`${label}: registration is exact, deterministic, and detached`, async () => {
    const harness = await create();
    try {
      const later = withProcessId("z-process");
      await harness.first.recordConfirmedProcessInstance(later);
      await harness.first.recordConfirmedProcessInstance(publication);
      await harness.second.recordConfirmedProcessInstance(structuredClone(publication));
      const read = await harness.second.getProcessRegistration(task.hostingProcessInstanceId);
      assert.deepEqual(read, { ...publication, observation: "indeterminate" });
      assert.deepEqual(await harness.second.getProcessRegistration("z-process"), { ...later, observation: "indeterminate" });
      assert.equal(await harness.second.getProcessRegistration("nobody"), null);
      (read!.instance.definition.startCapabilities.messageStarts as unknown[]).push("drift");
      assert.deepEqual(await harness.first.getProcessRegistration(task.hostingProcessInstanceId), {
        ...publication,
        observation: "indeterminate",
      });
      await assert.rejects(
        harness.first.recordConfirmedProcessInstance({
          ...publication,
          locator: `${publication.locator}-changed`,
        }),
      );
      await harness.first.recordObservation(task.hostingProcessInstanceId, "active");
      assert.equal((await harness.second.getProcessRegistration(task.hostingProcessInstanceId))?.observation, "active");
      await harness.first.recordObservation(task.hostingProcessInstanceId, "closed");
      await harness.second.recordObservation(task.hostingProcessInstanceId, "active");
      await harness.second.recordObservation(task.hostingProcessInstanceId, "indeterminate");
      assert.equal((await harness.first.getProcessRegistration(task.hostingProcessInstanceId))?.observation, "closed");
      await assert.rejects(
        harness.first.recordObservation("missing-process", "active"),
      );
    } finally {
      await harness.dispose();
    }
  });

  test(`${label}: a completion without entries keeps none, through a lost answer to its end`, async () => {
    const harness = await create();
    try {
      await harness.first.recordConfirmedProcessInstance(publication);
      assert.equal((await harness.first.claimTask(claimInput("claim-one", "actor\u0000a", 0, "c1"))).kind, "claimed");
      const oneValue = completionBinding("completion-without-entries");
      const binding: WorkCompletionBinding = { ...oneValue, submittedField: null };
      const audit = completionAudit(binding, "reserved");
      assert.equal((await harness.first.reserveCompletion({ binding, audit })).kind, "reserved");
      assert.equal((await harness.second.reserveCompletion({ binding: oneValue, audit })).kind, "conflict");
      const sent = await harness.second.beginCompletionSubmission(binding.actionId, binding);
      assert.ok(sent.kind === "acquired");
      assert.deepEqual(sent.action.binding, binding);
      const lost = await harness.first.recordCompletionOutcome({
        binding, outcome: { kind: "indeterminate" }, audit: completionAudit(binding, "indeterminate"),
      });
      assert.equal(lost.kind, "recorded");
      assert.deepEqual((await harness.second.getCompletionAction(binding.actionId))?.binding, binding);
      assert.equal((await harness.second.beginCompletionSubmission(binding.actionId, binding)).kind, "acquired");
      const ended = await harness.second.recordCompletionOutcome({
        binding, outcome: { kind: "committed" }, audit: completionAudit(binding, "committed"),
      });
      assert.ok(ended.kind === "recorded" && ended.action.result?.state === "committed");
    } finally {
      await harness.dispose();
    }
  });

  test(`${label}: claim generations reject stale ABA transitions`, async () => {
    const harness = await create();
    try {
      await harness.first.recordConfirmedProcessInstance(publication);
      const first = claimInput("claim\u0000one", "actor\u0000a", 0, "c1");
      assert.equal((await harness.first.claimTask(first)).kind, "claimed");
      const release = releaseInput("release\u0000one", "actor\u0000a", 1, "r1");
      assert.equal((await harness.second.releaseTask(release)).kind, "released");
      assert.equal(
        (await harness.first.claimTask(claimInput("claim-two", "actor-b", 2, "c2"))).kind,
        "claimed",
      );
      assert.deepEqual(await harness.second.claimTask(first), { kind: "conflict" });
      assert.equal((await harness.second.releaseTask(release)).kind, "idempotent");
      assert.deepEqual(await harness.first.getClaim(task), {
        claimGeneration: 3,
        claim: { actorId: "actor-b", generation: 3 },
      });
      assert.equal((await harness.first.getClaimReleaseAction(release.actionId))?.binding.kind, "release");
      const outbox = await harness.first.listUndeliveredAuditEvents();
      assert.deepEqual(outbox.map(({ ordinal }) => ordinal), [1, 2, 3, 4]);
      assert.deepEqual(
        (await harness.first.listUndeliveredAuditEvents(2)).map(({ ordinal }) => ordinal),
        [1, 2],
      );
      await assert.rejects(harness.first.listUndeliveredAuditEvents(1_001), RangeError);
      await harness.second.acknowledgeAuditEvent(outbox[0]!.event.eventId);
      await harness.second.acknowledgeAuditEvent(outbox[0]!.event.eventId);
      assert.deepEqual(
        (await harness.first.listUndeliveredAuditEvents()).map(({ ordinal }) => ordinal),
        [2, 3, 4],
      );
    } finally {
      await harness.dispose();
    }
  });

  test(`${label}: the guide's query names who acted on the tasks of one instance, beside an event that is damaged`, async () => {
    const harness = await create();
    try {
      const [first, longer] = [{ ...task, hostingProcessInstanceId: "order-1" }, { ...task, hostingProcessInstanceId: "order-10" }];
      const about = <Input extends WorkClaimTransitionInput | WorkReleaseTransitionInput>(input: Input, on: WorkTaskReference): Input => ({
        ...input, task: on,
        audit: Object.fromEntries(Object.entries(input.audit).map(([outcome, event]) => [outcome, { ...event, hostingProcessInstanceId: on.hostingProcessInstanceId }])),
      });
      for (const { hostingProcessInstanceId: processInstanceId } of [first, longer]) {
        await harness.first.recordConfirmedProcessInstance({ ...publication, instance: { ...publication.instance, processInstanceId } });
      }
      await harness.first.claimTask(about(claimInput("claim-1", "ada", 0, "c1"), first));
      await harness.first.claimTask(about(claimInput("claim-2", "bob", 0, "c2"), longer));
      await harness.first.releaseTask(about(releaseInput("release-1", "ada", 1, "r1"), first));
      await harness.ask("UPDATE bpmn_platform.work_audit_outbox SET event_json = replace(event_json, '}', '') WHERE action_outcome = 'released'");
      const [, , acted] = await printedStatements("Who acted on an instance");
      const rows = await harness.ask(acted!.replace("the ID of the instance", "order-1"));
      assert.deepEqual(rows.map(({ ordinal, action_outcome }) => [Number(ordinal), action_outcome]), [[1, "claimed"], [3, "released"]]);
      for (const { event_json } of rows) assert.match(String(event_json), /"actorId":"ada"/u);
    } finally {
      await harness.dispose();
    }
  });

  test(`${label}: concurrent claims produce one exact winner`, async () => {
    const harness = await create();
    try {
      await harness.first.recordConfirmedProcessInstance(publication);
      const results = await Promise.all([
        harness.first.claimTask(claimInput("race-a", "actor-a", 0, "race-a")),
        harness.second.claimTask(claimInput("race-b", "actor-b", 0, "race-b")),
      ]);
      assert.deepEqual(
        results.map(({ kind }) => kind).sort(),
        ["claimed", "conflict"],
      );
      const winner = results.find((result) => result.kind === "claimed");
      assert.ok(winner !== undefined && winner.kind === "claimed");
      assert.deepEqual(await harness.first.getClaim(task), {
        claimGeneration: 1,
        claim: winner.result.claim,
      });
      assert.deepEqual(
        (await harness.first.listUndeliveredAuditEvents()).map(({ ordinal }) => ordinal),
        [1, 2],
      );
    } finally {
      await harness.dispose();
    }
  });

  test(`${label}: completion has one active slot and one submission winner`, async () => {
    const harness = await create();
    const binding = completionBinding("completion\u0000one");
    try {
      await harness.first.recordConfirmedProcessInstance(publication);
      await harness.first.claimTask(claimInput("claim", "actor\u0000a", 0, "claim"));
      assert.equal((await harness.first.reserveCompletion({
        binding,
        audit: completionAudit(binding, "reserved"),
      })).kind, "reserved");
      assert.equal((await harness.second.reserveCompletion({
        binding: { ...binding, actionId: "completion-two" },
        audit: completionAudit({ ...binding, actionId: "completion-two" }, "reserved"),
      })).kind, "completionUnderway");
      const submissions = await Promise.all([
        harness.first.beginCompletionSubmission(binding.actionId, binding),
        harness.second.beginCompletionSubmission(binding.actionId, binding),
      ]);
      assert.deepEqual(
        submissions.map(({ kind }) => kind).sort(),
        ["acquired", "retained"],
      );
      const outcome: WorkCompletionOutcomeInput = {
        binding,
        outcome: { kind: "committed" },
        audit: completionAudit(binding, "committed"),
      };
      assert.equal((await harness.first.recordCompletionOutcome(outcome)).kind, "recorded");
      assert.equal((await harness.second.recordCompletionOutcome(outcome)).kind, "retained");
      assert.deepEqual(await harness.first.getClaim(task), {
        claimGeneration: 2,
        claim: null,
      });
      assert.deepEqual(
        (await harness.first.listUndeliveredAuditEvents()).map(({ ordinal }) => ordinal),
        [1, 2, 3],
      );
    } finally {
      await harness.dispose();
    }
  });

  for (const outcome of [{ kind: "semanticRejected", outcome: "rejected" }, { kind: "processClosed" }] as const) {
    test(`${label}: ${outcome.kind} settles a completion only while no earlier answer was lost`, async () => {
      const harness = await create();
      const once = completionBinding("completion-once");
      const reserve = (binding: WorkCompletionBinding) =>
        harness.first.reserveCompletion({ binding, audit: completionAudit(binding, "reserved") });
      try {
        await harness.first.recordConfirmedProcessInstance(publication);
        await harness.first.claimTask(claimInput("claim", "actor\u0000a", 0, "claim"));
        const uncertain = completionBinding("completion-uncertain");
        await reserve(uncertain);
        await harness.first.beginCompletionSubmission(uncertain.actionId, uncertain);
        // Another server takes the submission over while the answer to it is still on its way.
        assert.equal((await harness.second.resumeCompletionSubmission(uncertain.actionId, uncertain)).kind, "acquired");
        const kept = await harness.first.recordCompletionOutcome(unproven(uncertain, outcome));
        assert.equal(kept.kind === "recorded" ? kept.action.state : kept.kind, "indeterminate");
        assert.equal((await harness.second.recordCompletionOutcome(unproven(uncertain, outcome))).kind, "retained");
        assert.deepEqual((await harness.first.getClaim(task)).claim, { actorId: "actor\u0000a", generation: 1 });
        assert.equal((await harness.first.getProcessRegistration(task.hostingProcessInstanceId))?.observation, "indeterminate");
        assert.equal((await reserve(once)).kind, "completionUnderway");

        const proven = await harness.first.recordCompletionOutcome({
          binding: uncertain, outcome: { kind: "semanticRejected", outcome: "rejected" }, audit: completionAudit(uncertain, "rejected"),
        });
        assert.equal(proven.kind === "recorded" ? proven.action.state : proven.kind, "rejected");
        assert.equal((await reserve(once)).kind, "reserved");
        await harness.first.beginCompletionSubmission(once.actionId, once);
        const settled = await harness.first.recordCompletionOutcome(unproven(once, outcome));
        assert.equal(settled.kind === "recorded" ? settled.action.state : settled.kind, "rejected");
        assert.deepEqual(
          (await harness.first.listUndeliveredAuditEvents()).map(({ event }) => event.action.outcome),
          ["claimed", "reserved", "indeterminate", "rejected", "reserved", "rejected"],
        );
      } finally {
        await harness.dispose();
      }
    });
  }

  test(`${label}: a completion not taken frees its slot only while no earlier answer was lost`, async () => {
    const harness = await create();
    const first = completionBinding("completion-first");
    const later = completionBinding("completion-later");
    const notTaken = (binding: WorkCompletionBinding): WorkCompletionOutcomeInput => unproven(binding, { kind: "notTaken", waitsForService: true });
    const reserve = (repository: ContractWorkRepository, binding: WorkCompletionBinding) =>
      repository.reserveCompletion({ binding, audit: completionAudit(binding, "reserved") });
    try {
      await harness.first.recordConfirmedProcessInstance(publication);
      await harness.first.claimTask(claimInput("claim", "actor\u0000a", 0, "claim"));
      await reserve(harness.first, first);
      await harness.first.beginCompletionSubmission(first.actionId, first);
      const freed = await harness.first.recordCompletionOutcome(notTaken(first));
      assert.equal(freed.kind === "recorded" ? freed.action.state : freed.kind, "rejected");
      assert.equal((await harness.second.recordCompletionOutcome(notTaken(first))).kind, "retained");
      assert.deepEqual((await harness.second.getCompletionAction(first.actionId))?.result, { state: "rejected", actionId: first.actionId,
        taskId: first.task.taskId, engineResult: { kind: "notTaken", waitsForService: true } });
      assert.deepEqual((await harness.second.getClaim(task)).claim, { actorId: "actor\u0000a", generation: 1 });

      assert.equal((await reserve(harness.second, later)).kind, "reserved");
      await harness.second.beginCompletionSubmission(later.actionId, later);
      assert.equal((await harness.first.resumeCompletionSubmission(later.actionId, later)).kind, "acquired");
      const kept = await harness.second.recordCompletionOutcome(notTaken(later));
      assert.equal(kept.kind === "recorded" ? kept.action.state : kept.kind, "indeterminate");
      assert.equal((await reserve(harness.first, completionBinding("completion-third"))).kind, "completionUnderway");
      await harness.first.beginCompletionSubmission(later.actionId, later);
      const again = await harness.first.recordCompletionOutcome(notTaken(later));
      assert.equal(again.kind === "recorded" ? again.action.state : again.kind, "indeterminate");
      assert.deepEqual(
        (await harness.first.listUndeliveredAuditEvents()).map(({ event }) => event.action.outcome),
        ["claimed", "reserved", "rejected", "reserved", "indeterminate"],
      );
    } finally {
      await harness.dispose();
    }
  });

  test(`${label}: a claim cannot be given back while its completion may have been sent`, async () => {
    const harness = await create();
    const binding = completionBinding("completion-open");
    const release = releaseInput("release", "actor\u0000a", 1, "release");
    const refused = async () => assert.deepEqual(await harness.second.releaseTask(release), { kind: "completionUnderway" });
    try {
      await harness.first.recordConfirmedProcessInstance(publication);
      await harness.first.claimTask(claimInput("claim", "actor\u0000a", 0, "claim"));
      await harness.first.reserveCompletion({ binding, audit: completionAudit(binding, "reserved") });
      await harness.first.beginCompletionSubmission(binding.actionId, binding);
      await refused();
      await harness.first.recordCompletionOutcome({
        binding, outcome: { kind: "indeterminate" }, audit: completionAudit(binding, "indeterminate"),
      });
      await refused();
      assert.deepEqual(await harness.first.claimTask(claimInput("claim-b", "actor-b", 1, "claim-b")), { kind: "conflict" });
      assert.deepEqual(await harness.first.getClaim(task), { claimGeneration: 1, claim: { actorId: "actor\u0000a", generation: 1 } });

      await harness.first.recordCompletionOutcome({
        binding, outcome: { kind: "semanticRejected", outcome: "rejected" }, audit: completionAudit(binding, "rejected"),
      });
      assert.equal((await harness.second.releaseTask(release)).kind, "released");
      assert.deepEqual(
        (await harness.first.listUndeliveredAuditEvents()).map(({ event }) => event.action.outcome),
        ["claimed", "reserved", "conflict", "indeterminate", "conflict", "rejected", "released"],
      );
    } finally {
      await harness.dispose();
    }
  });

  test(`${label}: an operator frees a task from the one who holds it, once, and the history names both`, async () => {
    const harness = await create();
    const free = (actionId: string, heldBy: string, generation: number) => releaseInput(actionId, "olga", generation, actionId, heldBy);
    const freed = free("free", "actor\u0000a", 1);
    const result = { taskId: task.taskId, claimGeneration: 2, released: true, heldBy: "actor\u0000a" };
    try {
      await harness.first.recordConfirmedProcessInstance(publication);
      assert.deepEqual(await harness.first.releaseTask(free("free-early", "actor\u0000a", 1)), { kind: "notFound" });
      await harness.first.claimTask(claimInput("claim", "actor\u0000a", 0, "claim"));
      assert.deepEqual(await harness.first.releaseTask(releaseInput("release-by-olga", "olga", 1, "release-by-olga")), { kind: "conflict" }, "only who names the holder takes a claim away");
      assert.deepEqual(await harness.first.releaseTask(free("free-other", "actor-b", 1)), { kind: "conflict" });
      assert.deepEqual(await harness.first.releaseTask(free("free-later", "actor\u0000a", 2)), { kind: "conflict" });
      assert.deepEqual((await harness.second.getClaim(task)).claim, { actorId: "actor\u0000a", generation: 1 });

      assert.deepEqual(await harness.first.releaseTask(freed), { kind: "released", result });
      assert.deepEqual(await harness.second.getClaim(task), { claimGeneration: 2, claim: null });
      assert.deepEqual(await harness.second.releaseTask(freed), { kind: "idempotent", result });
      assert.deepEqual(await harness.second.releaseTask(free("free", "actor-b", 1)), { kind: "conflict" }, "the action is bound to its holder");
      assert.deepEqual((await harness.second.getClaimReleaseAction("free"))?.binding, { actionId: "free", actorId: "olga", task, kind: "release", generation: 1, heldBy: "actor\u0000a" });

      assert.equal((await harness.second.claimTask(claimInput("claim-b", "actor-b", 2, "claim-b"))).kind, "claimed");
      assert.deepEqual(await harness.second.releaseTask(freed), { kind: "idempotent", result });
      assert.deepEqual((await harness.first.getClaim(task)).claim, { actorId: "actor-b", generation: 3 }, "the repeated action takes nothing from the next holder");
      assert.deepEqual(
        (await harness.first.listUndeliveredAuditEvents()).flatMap(({ event: { actorId, action } }) => action.kind === "release" ? [[actorId, action.outcome, action.heldBy]] : []).slice(0, 4),
        [["olga", "conflict", undefined], ["olga", "conflict", "actor-b"], ["olga", "conflict", "actor\u0000a"], ["olga", "released", "actor\u0000a"]],
      );
    } finally {
      await harness.dispose();
    }
  });

  test(`${label}: a task that names a person begins as held by them, whatever is done with it first`, async () => {
    const [namedPerson, binding] = ["actor\u0000a", completionBinding("complete")] as const;
    const held = { claimGeneration: 1, claim: { actorId: namedPerson, generation: 1 } };
    const inHarness = async (use: (harness: ContractHarness) => Promise<void>) => {
      const harness = await create();
      try {
        await harness.first.recordConfirmedProcessInstance(publication);
        await use(harness);
      } finally {
        await harness.dispose();
      }
    };
    const completed = async ({ first, second }: ContractHarness) => {
      assert.equal((await first.reserveCompletion({ binding, namedPerson, audit: completionAudit(binding, "reserved") })).kind, "reserved");
      // From here on nobody hands in the name, as the recovery of a restarted server.
      assert.equal((await second.beginCompletionSubmission(binding.actionId, binding)).kind, "acquired");
      assert.deepEqual(await first.releaseTask({ ...releaseInput("free", "olga", 1, "free", namedPerson), namedPerson }), { kind: "completionUnderway" });
      assert.equal((await second.recordCompletionOutcome({ binding, outcome: { kind: "committed" }, audit: completionAudit(binding, "committed") })).kind, "recorded");
      assert.deepEqual(await first.getClaim(task), { claimGeneration: 2, claim: null });
    };
    await inHarness(completed);
    await inHarness(async (harness) => {
      for (const [actor, generation] of [["actor-b", 0], ["actor-b", 1], [namedPerson, 0], [namedPerson, 1]] as const) {
        assert.deepEqual(await harness.first.claimTask({ ...claimInput(`claim-${actor}-${String(generation)}`, actor, generation, `claim-${actor}-${String(generation)}`), namedPerson }), { kind: "conflict" });
        assert.deepEqual(await harness.second.getClaim(task), held);
      }
      await completed(harness);
    });
    for (const release of [releaseInput("give-back", namedPerson, 1, "give-back"), releaseInput("free", "olga", 1, "free", namedPerson)]) {
      await inHarness(async ({ first, second }) => {
        const { heldBy } = release;
        const result = { taskId: task.taskId, claimGeneration: 2, released: true, ...(heldBy === undefined ? {} : { heldBy }) };
        assert.deepEqual(await first.releaseTask({ ...release, namedPerson }), { kind: "released", result });
        assert.deepEqual(await second.releaseTask({ ...release, namedPerson }), { kind: "idempotent", result });
        assert.deepEqual(await first.reserveCompletion({ binding, namedPerson, audit: completionAudit(binding, "reserved") }), { kind: "notFound" }, "the name does not come back");
        assert.equal((await second.claimTask({ ...claimInput("claim-b", "actor-b", 2, "claim-b"), namedPerson })).kind, "claimed");
        assert.deepEqual(await first.getClaim(task), { claimGeneration: 3, claim: { actorId: "actor-b", generation: 3 } });
      });
    }
    await inHarness(async ({ first, second }) => {
      const reserve = async () => (await first.reserveCompletion({ binding, namedPerson, audit: completionAudit(binding, "reserved") })).kind;
      const free = async () => (await second.releaseTask({ ...releaseInput("free", "olga", 1, "free", namedPerson), namedPerson })).kind;
      const [reserved, freed] = await Promise.all([reserve(), free()]);
      assert.equal(freed, "released", "a completion that was not sent keeps nobody from freeing the task");
      assert.ok(reserved === "reserved" || reserved === "notFound");
      if (reserved === "reserved") assert.deepEqual(await first.beginCompletionSubmission(binding.actionId, binding), { kind: "claimLost" });
      assert.deepEqual(await first.getClaim(task), { claimGeneration: 2, claim: null });
    });
  });

  test(`${label}: an action ID that is refused again, for another task, person or claim, changes nothing and keeps the first refusal`, async () => {
    const harness = await create();
    const other: WorkTaskReference = { ...task, taskId: { ...task.taskId, activation: 2 } };
    const on = <Input extends WorkClaimTransitionInput | WorkReleaseTransitionInput>(input: Input): Input => ({
      ...input, task: other, audit: Object.fromEntries(Object.entries(input.audit).map(([outcome, event]) => [outcome, { ...event, taskId: other.taskId }])),
    });
    const conflict = { kind: "conflict" };
    try {
      await harness.first.recordConfirmedProcessInstance(publication);
      await harness.first.claimTask(claimInput("claim", "actor\u0000a", 0, "claim"));
      await harness.first.claimTask(on(claimInput("claim-other", "actor\u0000a", 0, "claim-other")));
      assert.deepEqual(await harness.first.claimTask(claimInput("taken", "actor-b", 0, "taken-1")), conflict);
      assert.deepEqual(await harness.second.claimTask(on(claimInput("taken", "actor-b", 0, "taken-2"))), conflict);
      assert.deepEqual(await harness.second.claimTask(claimInput("taken", "actor-c", 0, "taken-3")), conflict);
      assert.deepEqual(await harness.second.releaseTask(releaseInput("taken", "actor-b", 1, "taken-4")), conflict);
      assert.deepEqual(await harness.first.releaseTask(releaseInput("free", "olga", 1, "free-1", "actor-b")), conflict);
      assert.deepEqual(await harness.second.releaseTask(on(releaseInput("free", "olga", 1, "free-2", "actor-c"))), conflict);
      // An ID that did something once is refused for everything else.
      assert.deepEqual(await harness.first.claimTask(on(claimInput("claim", "actor\u0000a", 0, "claim-2"))), conflict);
      assert.deepEqual(await harness.second.releaseTask(releaseInput("claim", "actor\u0000a", 1, "claim-3")), conflict);
      for (const reference of [task, other]) {
        assert.deepEqual(await harness.first.getClaim(reference), { claimGeneration: 1, claim: { actorId: "actor\u0000a", generation: 1 } });
      }
      assert.deepEqual(
        (await harness.first.listUndeliveredAuditEvents()).map(({ event: { eventId } }) => eventId),
        ["claim-claimed", "claim-other-claimed", "taken-1-conflict", "free-1-conflict", "claim-2-conflict"],
      );
    } finally {
      await harness.dispose();
    }
  });

  test(`${label}: an operator does not free a task whose completion may have been sent, and may once it was refused`, async () => {
    const harness = await create();
    const binding = completionBinding("completion-open");
    const freed = releaseInput("free", "olga", 1, "free", "actor\u0000a");
    try {
      await harness.first.recordConfirmedProcessInstance(publication);
      await harness.first.claimTask(claimInput("claim", "actor\u0000a", 0, "claim"));
      await harness.first.reserveCompletion({ binding, audit: completionAudit(binding, "reserved") });
      await harness.first.beginCompletionSubmission(binding.actionId, binding);
      assert.deepEqual(await harness.second.releaseTask(freed), { kind: "completionUnderway" });
      assert.deepEqual((await harness.first.getClaim(task)).claim, { actorId: "actor\u0000a", generation: 1 });
      await harness.first.recordCompletionOutcome({
        binding, outcome: { kind: "semanticRejected", outcome: "rejected" }, audit: completionAudit(binding, "rejected"),
      });
      assert.equal((await harness.second.releaseTask(freed)).kind, "released");
    } finally {
      await harness.dispose();
    }
  });

  test(`${label}: a completion that was never sent neither holds its claim nor outlives it`, async () => {
    const harness = await create();
    const binding = completionBinding("completion-reserved");
    try {
      await harness.first.recordConfirmedProcessInstance(publication);
      await harness.first.claimTask(claimInput("claim", "actor\u0000a", 0, "claim"));
      await harness.first.reserveCompletion({ binding, audit: completionAudit(binding, "reserved") });
      assert.equal((await harness.second.releaseTask(releaseInput("release", "actor\u0000a", 1, "release"))).kind, "released");
      const refused = async () => {
        assert.deepEqual(await harness.first.beginCompletionSubmission(binding.actionId, binding), { kind: "claimLost" });
        assert.equal((await harness.second.getCompletionAction(binding.actionId))?.state, "reserved");
      };
      await refused();
      await harness.second.claimTask(claimInput("claim-b", "actor-b", 2, "claim-b"));
      await refused();
      assert.deepEqual((await harness.first.getClaim(task)).claim, { actorId: "actor-b", generation: 3 });
    } finally {
      await harness.dispose();
    }
  });

  test(`${label}: the first final outcome of a completion stands against every later one`, async () => {
    const harness = await create();
    const first = completionBinding("completion-first");
    const later: WorkCompletionBinding = { ...completionBinding("completion-later"), claimGeneration: 3 };
    const reserveAndSendTwice = async (binding: WorkCompletionBinding) => {
      await harness.first.reserveCompletion({ binding, audit: completionAudit(binding, "reserved") });
      await harness.first.beginCompletionSubmission(binding.actionId, binding);
      assert.equal((await harness.second.resumeCompletionSubmission(binding.actionId, binding)).kind, "acquired");
    };
    const lost = (binding: WorkCompletionBinding): WorkCompletionOutcomeInput =>
      ({ binding, outcome: { kind: "indeterminate" }, audit: completionAudit(binding, "indeterminate") });
    const committed = (binding: WorkCompletionBinding): WorkCompletionOutcomeInput =>
      ({ binding, outcome: { kind: "committed" }, audit: completionAudit(binding, "committed") });
    const refused = (binding: WorkCompletionBinding): WorkCompletionOutcomeInput =>
      ({ binding, outcome: { kind: "semanticRejected", outcome: "rejected" }, audit: completionAudit(binding, "rejected") });
    const closed = (binding: WorkCompletionBinding): WorkCompletionOutcomeInput => unproven(binding, { kind: "processClosed" });
    try {
      await harness.first.recordConfirmedProcessInstance(publication);
      await harness.first.claimTask(claimInput("claim", "actor\u0000a", 0, "claim"));
      await reserveAndSendTwice(first);
      const uncertain = await harness.second.recordCompletionOutcome(lost(first));
      assert.equal(uncertain.kind === "recorded" ? uncertain.action.state : uncertain.kind, "indeterminate");
      const decided = await harness.first.recordCompletionOutcome(committed(first));
      assert.equal(decided.kind === "recorded" ? decided.action.state : decided.kind, "committed");
      for (const late of [lost(first), refused(first), closed(first)]) {
        const kept = await harness.second.recordCompletionOutcome(late);
        assert.equal(kept.kind === "retained" ? kept.action.state : kept.kind, "committed", late.outcome.kind);
      }
      assert.deepEqual(await harness.first.getClaim(task), { claimGeneration: 2, claim: null });

      await harness.first.claimTask(claimInput("claim-again", "actor\u0000a", 2, "claim-again"));
      await reserveAndSendTwice(later);
      assert.equal((await harness.first.recordCompletionOutcome(refused(later))).kind, "recorded");
      for (const late of [lost(later), closed(later)]) {
        const kept = await harness.second.recordCompletionOutcome(late);
        assert.deepEqual(
          kept.kind === "retained" && kept.action.result?.state === "rejected" ? kept.action.result.engineResult : kept.kind,
          { kind: "semantic", outcome: "rejected" },
          late.outcome.kind,
        );
      }
      // A commit after a recorded refusal is a contradiction, which nobody may pass over.
      assert.deepEqual(await harness.second.recordCompletionOutcome(committed(later)), { kind: "conflict" });
      assert.equal((await harness.first.getCompletionAction(later.actionId))?.state, "rejected");
      assert.deepEqual(
        (await harness.first.listUndeliveredAuditEvents()).map(({ event }) => event.action.outcome),
        ["claimed", "reserved", "indeterminate", "committed", "claimed", "reserved", "rejected"],
      );
    } finally {
      await harness.dispose();
    }
  });
}

/** An outcome that settles the action only if no answer to an earlier submission was lost. */
function unproven(
  binding: WorkCompletionBinding,
  outcome: Extract<WorkCompletionOutcomeInput, { audit: { nothingTaken: unknown } }>["outcome"],
): WorkCompletionOutcomeInput {
  return {
    binding,
    outcome,
    audit: { nothingTaken: completionAudit(binding, "rejected"), answerLostBefore: completionAudit(binding, "indeterminate") },
  };
}

export function claimInput(
  actionId: string,
  actorId: string,
  expectedGeneration: number,
  prefix: string,
): WorkClaimTransitionInput {
  return {
    actionId,
    actorId,
    task,
    expectedGeneration,
    audit: {
      claimed: audit(`${prefix}-claimed`, actorId, "claim", actionId, "claimed"),
      idempotent: audit(`${prefix}-idempotent`, actorId, "claim", actionId, "idempotent"),
      conflict: audit(`${prefix}-conflict`, actorId, "claim", actionId, "conflict"),
    },
  };
}

export function releaseInput(
  actionId: string,
  actorId: string,
  generation: number,
  prefix: string,
  heldBy?: string,
): WorkReleaseTransitionInput {
  const holder = heldBy === undefined ? {} : { heldBy };
  const event = (outcome: "released" | "idempotent" | "conflict"): WorkAuditEvent => {
    const made = audit(`${prefix}-${outcome}`, actorId, "release", actionId, outcome);
    return { ...made, action: { kind: "release", actionId, outcome, ...holder } };
  };
  return {
    actionId,
    actorId,
    task,
    generation,
    ...holder,
    audit: { released: event("released"), idempotent: event("idempotent"), conflict: event("conflict") },
  };
}

export function completionBinding(actionId: string): WorkCompletionBinding {
  return {
    actionId,
    actorId: "actor\u0000a",
    task,
    claimGeneration: 1,
    submittedField: {
      key: "approved",
      declaredType: "boolean",
      value: { kind: "boolean", value: true },
    },
  };
}

export function completionAudit(
  binding: WorkCompletionBinding,
  outcome: "reserved" | "committed" | "rejected" | "indeterminate",
): WorkAuditEvent {
  return {
    eventId: `${binding.actionId}-${outcome}`,
    actorId: binding.actorId,
    recordedAt: "2026-08-12T10:00:00.000Z",
    hostingProcessInstanceId: binding.task.hostingProcessInstanceId,
    taskId: binding.task.taskId,
    action: { kind: "completion", actionId: binding.actionId, outcome },
  };
}

function audit(
  eventId: string,
  actorId: string,
  kind: "claim" | "release",
  actionId: string,
  outcome: "claimed" | "idempotent" | "conflict" | "released",
): WorkAuditEvent {
  return {
    eventId,
    actorId,
    recordedAt: "2026-08-12T10:00:00.000Z",
    hostingProcessInstanceId: task.hostingProcessInstanceId,
    taskId: task.taskId,
    action: kind === "claim"
      ? { kind, actionId, outcome: outcome as "claimed" | "idempotent" | "conflict" }
      : { kind, actionId, outcome: outcome as "released" | "idempotent" | "conflict" },
  };
}

function withProcessId(processInstanceId: string): ConfirmedProcessWorkPublication {
  return {
    instance: { ...publication.instance, processInstanceId },
    locator: `${publication.locator}-${processInstanceId}`,
  };
}
