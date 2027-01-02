/** The incident and the Work list over one database, as a recovery Worker fills them and the servers read them, with an engine that the test makes answer. */
import assert from "node:assert/strict";

import { publicUnreadInstances } from "@bpmn-lean/platform-contracts";
import { instanceCallersWithin } from "@bpmn-lean/platform-engine-gateway";
import type { BpmnProcessReadingGateway } from "@bpmn-lean/platform-engine-gateway";
import {
  PostgresqlExecutionProjectionReader, PostgresqlInstanceHistory, PostgresqlOperateRecoveryCandidateSource,
  PostgresqlIncidentActionRepository, PostgresqlIncidentLookup, PostgresqlIncidentSnapshotReader, PostgresqlOpenIncidents, PostgresqlProcessInstanceRepository, readPostgresqlBusinessKeys,
} from "@bpmn-lean/platform-operate";
import type { BoundIncidentAction, EnginePopulationFinding, IncidentActionBinding, IncidentActionResult } from "@bpmn-lean/platform-operate";
import type { PostgresqlRuntime } from "@bpmn-lean/platform-postgresql-runtime";
import { EndedLookService, InstanceLookService, LeaseMutationResult, PostgresqlEndedLookRepository, PostgresqlInstanceLookRepository } from "@bpmn-lean/platform-recovery-runtime";
import type { RecoveryCandidatePage, RecoveryHandlerOutcome } from "@bpmn-lean/platform-recovery-runtime";
import { PostgresqlOpenTasks, PostgresqlWorkRepository, PostgresqlWorkSnapshotReader, PostgresqlWorkTaskLookup } from "@bpmn-lean/platform-work";
import type { WorkCompletionBinding, WorkTaskReference } from "@bpmn-lean/platform-work";

import { incidentAudit } from "../../../../modules/operate/test/support/incident-action-repository-contract.ts";
import { processPublication } from "../../../../modules/operate/test/support/process-instance-repository-contract.ts";
import { historyAnswer } from "./engine-history.ts";
import type { EngineHistory } from "./engine-history.ts";
import { comparePagesWithWholeList } from "./pages-beside-whole-list.ts";
import { claimInput, completionAudit, completionBinding } from "../../../../modules/work/test/support/work-repository-contract.ts";

const { InstanceReading } = await import(new URL("../../dist/instance-reading.js", import.meta.url).href) as typeof import("../../src/instance-reading.ts");

export const maxAgeMs = 60_000;
export const readingFamily = "instances.reading";
const maxEntries = 10;

type Reading = Awaited<ReturnType<BpmnProcessReadingGateway["read"]>>;

/**
 * What the engine has of an instance. Its list shows a running one, `silent` and `unreadable` ones too, and neither an ended nor an unknown
 * one. `crowded` is one with more open than a list takes, and in `reviewed` its tasks are done. `absurd`
 * is one of which the engine tells what nobody foresaw.
 */
export type EngineState = "running" | "silent" | "unreadable" | "unreadableTasks" | "crowded" | "reviewed" | "absurd" | "closed" | "unknown";
export type Outcome = "committed" | "rejected" | "indeterminate";

/** Empties every table that these lists use. */
export const emptyTables = `
  TRUNCATE bpmn_platform.operate_process_instances, bpmn_platform.operate_history_faults, bpmn_platform.operate_reading_wishes, bpmn_platform.operate_step_population_totals,
    bpmn_platform.operate_step_totals, bpmn_platform.operate_incident_snapshot_control, bpmn_platform.operate_incident_actions,
    bpmn_platform.operate_incident_action_audit_outbox, bpmn_platform.work_processes, bpmn_platform.work_snapshot_control, bpmn_platform.work_claims, bpmn_platform.work_actions,
    bpmn_platform.work_completions, bpmn_platform.work_audit_outbox, bpmn_platform.instance_look, bpmn_platform.instance_readings, bpmn_platform.engine_silence,
    bpmn_platform.recovery_leases CASCADE;
  INSERT INTO bpmn_platform.operate_incident_snapshot_control (singleton, population_head) VALUES (true, 0);
  INSERT INTO bpmn_platform.work_snapshot_control (singleton, population_head) VALUES (true, 0)
`;

/** A clock by which every test may ask for the turn as often as it wants. */
function everLater(): () => number {
  let now = 0;
  return () => now += 10_000;
}

/**
 * Both lists over `runtime`. Every instance has one incident and one task, those named `held…` a held step too, and those named `parallel…`
 * the three tasks of a review, and the model gives the task of those named `named…` to Anna. The state of one named `silent…`, `past…` or `unknown…` is what its name says until the test gives it another.
 */
export function openLists(runtime: PostgresqlRuntime, monotonicMs: () => number = everLater(), longestWaitMs = 300_000) {
  const operate = new PostgresqlProcessInstanceRepository(runtime);
  const work = new PostgresqlWorkRepository(runtime);
  const states = new Map<string, EngineState>();
  const steps = new Map<string, number>();
  const asked: string[] = [];
  const reported: unknown[] = [];
  /** Why a history was given up, once for each. */
  const givenUp: string[] = [];
  /**
   * `isListed` is whether Temporal gives its list, and `answersIn` holds each answer back until it is through. While the list `isBehind`,
   * it shows every instance as it did before, and for good those that are `lostToList`.
   */
  const engine = {
    /** What the engine tells of the histories that are not `complete`, and the pages after a gap that it was asked for alone. */
    histories: new Map<string, EngineHistory>(), pagesAlone: [] as number[],
    states, asked, isListed: true, isBehind: false, lostToList: new Set<string>(), /** What Temporal shows as closed, which one is that somebody reset, too, though it runs. */ closedInList: new Set<string>(), isWorking: true, hasForms: true,
    /** Whether a due step of each instance `waits…` waits for a call, as a stand-in: no engine host lets one wait yet. */
    lets: true, /** Whether what such an instance tells of that step cannot be read. */ isGarbled: false, activities: false,
    /** How far from now the time is that the engine names to read again, `null` where it names none. */
    lookAgainInMs: null as number | null, /** The group of each open task of an instance, `null` for one that the model gives to none. Without an entry there is one for the reviewers. */
    groups: new Map<string, readonly (string | null)[]>(), /** The step of an instance and whom the model names for it, where they are others than by its name, and the called instance that it is of. */
    steps: new Map<string, Readonly<{ elementId: string; namedPerson?: string; processInstanceId?: string }>>(), answersIn: async (_id: string): Promise<void> => undefined,
    state: (id: string): EngineState => states.get(id) ?? (id.startsWith("silent") ? "silent" : id.startsWith("past") ? "closed" : id.startsWith("unknown") ? "unknown" : "running"),
    /** The instance made a step, so the list shows another mark of it. */
    step: (...ids: readonly string[]) => { for (const id of ids) steps.set(id, (steps.get(id) ?? 1) + 1); },
    /** The instance has made `count` steps, each of which has one batch in its history. */
    stepsMade: (id: string, count: number) => { steps.set(id, count); },
  };
  const markOf = (id: string) => `run:${String(steps.get(id) ?? 1)}`;
  const shown = new Map<string, string>();

  const historyOf = (id: string, page: Readonly<{ afterRevision: number; limit: number }>) =>
    historyAnswer(id, steps.get(id) ?? 1, engine.state(id) === "closed", engine.histories.get(id) ?? "complete", page);

  async function read({ processInstanceId: id, afterRevision, limit = 100 }: Readonly<{ processInstanceId: string; afterRevision: number; limit?: number }>): Promise<Reading> {
    asked.push(id);
    const [state, mark] = [engine.state(id), markOf(id)];
    const isSilent = state === "silent" || !engine.isWorking && state !== "closed" && state !== "unknown";
    const answer = isSilent ? { work: { status: "unavailable" }, incidents: { status: "unavailable" } }
      : state === "closed" || state === "unknown" ? { work: { status: state }, incidents: { status: state } }
      : state === "absurd" ? { work: { status: "absurd" }, incidents: { status: "absurd" } }
      : state === "unreadable" ? { work: { status: "unreadable", cause: new TypeError("secret") }, incidents: { status: "unreadable", cause: new TypeError("secret") } }
      : {
          work: state === "unreadableTasks" ? { status: "unreadable", cause: new TypeError("secret") } : {
            status: "open", unsupportedTasks: [],
            openUserTasks: (state === "reviewed" ? [] : state === "crowded" ? Array.from({ length: maxEntries + 1 }, (_, index) => index + 1) : id.startsWith("parallel") ? [1, 2, 3] : engine.groups.get(id)?.map((_, index) => index + 1) ?? [1]).map((activation) => ({
              id: { processInstanceId: engine.steps.get(id)?.processInstanceId ?? id, elementId: engine.steps.get(id)?.elementId ?? "Review", activation }, name: "Review", state: "active", ...assignedTo(engine.groups.get(id)?.[activation - 1]),
              ...(id.startsWith("named") ? { namedPerson: "anna" } : {}), ...(engine.steps.get(id)?.namedPerson === undefined ? {} : { namedPerson: engine.steps.get(id)!.namedPerson }),
            })),
          },
          incidents: {
            status: "observed", incidents: [failedEffect(id)], heldSteps: id.startsWith("held") ? [heldStep(id)] : [], untakenSteps: { known: true, untaken: [] }, unsupportedIncidents: [],
            ...(engine.lets && id.startsWith("waits") ? { waitingSteps: engine.isGarbled ? { ...waitingSteps(id), moreSteps: -1 } : waitingSteps(id) } : {}),
          },
        };
    await engine.answersIn(id);
    const kind = state === "unknown" ? "notFound" : "unavailable";
    const history = state === "unknown" || isSilent ? { revision: null, execution: { kind }, occurrences: { kind } } : historyOf(id, { afterRevision, limit });
    return { ...answer, ...history, mark: state === "unknown" ? null : mark, activities: engine.activities, lookAgainAtMs: engine.lookAgainInMs === null ? null : Date.now() + engine.lookAgainInMs, running: state !== "closed" && state !== "unknown" } as unknown as Reading;
  }

  const candidates = new PostgresqlOperateRecoveryCandidateSource(runtime);
  const history = new PostgresqlInstanceHistory({
    gateway: {
      observe: async ({ processInstanceId, afterRevision, limit }) => {
        engine.pagesAlone.push(afterRevision);
        return historyOf(processInstanceId, { afterRevision, limit: limit ?? 100 }).execution;
      },
    },
    population: { look: async (): Promise<EnginePopulationFinding> => assert.fail("no steps of an ended instance are gone") },
    reportFailure: (error) => { reported.push(error); },
  });
  const reading = new InstanceReading({
    database: runtime, family: readingFamily, longestWaitMs, engine: { read }, candidateLimit: 1_000, reportFailure: (error) => { reported.push(error); },
    incidents: new PostgresqlOpenIncidents({ maxIncidentsPerProcess: maxEntries }),
    candidates,
    history,
    tasks: new PostgresqlOpenTasks({
      maxTasks: maxEntries,
      catalogs: {
        readHumanTaskCatalog: async () => {
          if (engine.hasForms) return null;
          throw new Error("the stored file is damaged");
        },
        readCalledDefinition: async () => null,
      },
      readBusinessKeys: readPostgresqlBusinessKeys,
      callersWithin: instanceCallersWithin,
    }),
    monotonicMs,
  });
  const lookService = new InstanceLookService({
    repository: new PostgresqlInstanceLookRepository(runtime), everyMs: 5_000,
    listRunning: async () => {
      if (!engine.isListed) throw new Error("Temporal refuses the list");
      const { rows } = await runtime.query({ text: "SELECT process_instance_id FROM bpmn_platform.operate_process_instances ORDER BY process_instance_id" });
      const ids = rows.map(({ process_instance_id: id }) => Buffer.from(id as Uint8Array).toString());
      for (const id of ids) {
        if (engine.isBehind || engine.lostToList.has(id)) continue;
        if (["closed", "unknown"].includes(engine.state(id))) shown.delete(id);
        else shown.set(id, markOf(id));
      }
      return { instances: [...shown].map(([processInstanceId, mark]) => ({ processInstanceId, mark })), next: null };
    },
  });

  const endedLookService = new EndedLookService({
    repository: new PostgresqlEndedLookRepository(runtime), turn: async () => true, isRefusal: () => false,
    listEnded: async () => ({ instances: [...engine.closedInList].map((processInstanceId) => ({ processInstanceId })), next: null }),
  });

  /** All that is due, whatever the reason, as the loop has it in two lists. */
  const due = async (): Promise<RecoveryCandidatePage> => {
    const keys = [...await reading.listDue("news"), ...await reading.listDue("again")];
    return keys.filter((key, place) => keys.findIndex((other) => Buffer.compare(key, other) === 0) === place).toSorted((left, right) => Buffer.compare(left, right)) as unknown as RecoveryCandidatePage;
  };
  /** `leftBehind` is for an attempt after one that ended with its Worker, and `attempts` counts them all since one came through. */
  const prepare = async (key: Uint8Array, withinMs = 10_000, leftBehind = false, attempts = 1): Promise<RecoveryHandlerOutcome> => await reading.handle({ itemKey: key, leftBehind, attempt: attempts }, {
    deadlineEpochMs: Date.now() + withinMs,
    applyWhileOwned: async (apply) => { await runtime.transaction(async (session) => { await apply(session); }); return LeaseMutationResult.Applied; },
  });
  const store = async (outcome: RecoveryHandlerOutcome): Promise<void> => {
    if ("apply" in outcome && outcome.apply !== undefined) await runtime.transaction(async (session) => {
      const written = await outcome.apply!(session);
      if (written) givenUp.push(written.reason);
    });
  };
  /** Reads every instance that is due once, and says which the engine was asked about. */
  async function turn(): Promise<readonly string[]> {
    asked.length = 0;
    for (const key of await due()) await store(await prepare(key));
    return asked.toSorted();
  }
  /** Reads every instance of whose history something is left once, and says which the engine was asked about. */
  async function readOn(): Promise<readonly string[]> {
    asked.length = 0;
    for (const key of await reading.listHistories()) await store(await prepare(key));
    return asked.toSorted();
  }
  /** Looks at the engine's list and returns why it could not. */
  const look = async (): Promise<unknown> => (await lookService.step(Date.now() + 10_000))?.error ?? null;

  /** Asks Temporal what has ended since it was asked last. */
  const lookAtEnds = async (): Promise<unknown> => (await endedLookService.step(Date.now() + 10_000))?.error ?? null;

  return {
    lookAtEnds, operate, work, engine, /** The engine's answer about one instance. */ read, reported, givenUp, candidates, history, reading, due, prepare, store, turn, readOn, look,
    start: async (...ids: readonly string[]) => {
      for (const id of ids) {
        await operate.recordConfirmed(processPublication(id));
        await work.recordConfirmedProcessInstance(processPublication(id));
      }
    },
    /** Every instance makes a step, and all of them are read again. */
    round: async () => {
      const { rows } = await runtime.query({ text: "SELECT process_instance_id FROM bpmn_platform.instance_readings" });
      engine.step(...rows.map(({ process_instance_id: id }) => Buffer.from(id as Uint8Array).toString()));
      assert.equal(await look(), null);
      return await turn();
    },
    /** Whom the turn through all instances would ask. */
    longestUnread: async (): Promise<string | null> => {
      const [key] = await reading.listWished();
      return key === undefined ? null : Buffer.from(key).toString();
    },
    /** Moves every stored time back, which is what the statements see when time passes. */
    pass: async (milliseconds: number) => {
      for (const [table, columns] of Object.entries({
        instance_look: ["began_at_epoch_ms", "rests_until_epoch_ms", "turn_at_epoch_ms", "unshown_since_epoch_ms", "put_back_at_epoch_ms", "listed_at_epoch_ms"], engine_silence: ["since_epoch_ms"],
        instance_readings: ["told_since_epoch_ms", "listed_at_epoch_ms", "complete_again_at_epoch_ms", "unshown_since_epoch_ms", "read_at_epoch_ms", "unanswered_since_epoch_ms", "behind_since_epoch_ms", "read_again_at_epoch_ms", "look_again_at_epoch_ms", "history_whole_until_epoch_ms", "history_again_at_epoch_ms"],
        operate_reading_wishes: ["asked_at_epoch_ms"],
        work_instance_readings: ["unread_since_epoch_ms"], operate_instance_readings: ["unread_since_epoch_ms"],
      })) {
        const moved = columns.map((column) => `${column} = CASE WHEN ${column} > ${String(milliseconds)} THEN ${column} - ${String(milliseconds)} ELSE ${column} END`).toString();
        await runtime.query({ text: `UPDATE bpmn_platform.${table} SET ${moved}` });
      }
    },
    pages: new PostgresqlExecutionProjectionReader({ runtime, maxAgeMs }),
    /** The lists of one server. Each look at the tasks also holds their pages against the whole list, unless somebody writes meanwhile, when the two are of two moments. */
    lists: (sharing: Readonly<{ sharedForMs?: number; isWrittenMeanwhile?: true }> = {}) => listsOver(runtime, operate, work, sharing),
    /** The notices of the Work list. What cannot be read for it is told by `lists`, and never stands in `reported`, which is what the family reports. */
    notices: async () => (await new PostgresqlWorkSnapshotReader({ runtime, maxAgeMs, reportUnread: () => undefined }).read()).value.unsupportedTasks,
    taskLookup: new PostgresqlWorkTaskLookup(runtime),
    incidentLookup: new PostgresqlIncidentLookup({ runtime, maxAgeMs }),
  };
}

function listsOver(runtime: PostgresqlRuntime, operate: PostgresqlProcessInstanceRepository, work: PostgresqlWorkRepository, { isWrittenMeanwhile, ...sharing }: Readonly<{ sharedForMs?: number; isWrittenMeanwhile?: true }>) {
  const reported: unknown[] = [];
  const reportUnread = (failure: unknown) => { reported.push(failure); };
  const incidentReader = new PostgresqlIncidentSnapshotReader({ runtime, maxAgeMs, maxIncidentsPerProcess: maxEntries, shownEntries: 1_000, reportUnread, ...sharing });
  const workReader = new PostgresqlWorkSnapshotReader({ runtime, maxAgeMs, reportUnread, ...sharing });
  return [{
    name: "incidents", registrations: "bpmn_platform.operate_process_instances", part: "bpmn_platform.operate_instance_readings", reported,
    end: async (id: string) => { await operate.recordObservation(id, "closed"); },
    waitingStepsOf: async (id: string) => await incidentReader.waitingStepsOf(id),
    read: async () => {
      const { value, freshness } = await incidentReader.read();
      return { told: value.incidents.map(({ hostingInstance }) => hostingInstance.processInstanceId), unread: value.unread?.causes ?? [], lost: value.lostRecords ?? 0, lostTasks: value.lostTaskRecords ?? 0,
        mayBeOver: [...value.incidents, ...value.heldSteps ?? []].filter(({ mayBeOver }) => mayBeOver).map(({ hostingInstance }) => hostingInstance.processInstanceId),
        held: (value.heldSteps ?? []).map(({ hostingInstance }) => hostingInstance.processInstanceId), aged: value.aged,
        waiting: (value.waitingSteps?.instances ?? []).map(({ hostingInstance, occurrence }) => [hostingInstance.processInstanceId, occurrence.elementId]),
        notKnown: (value.waitingSteps?.notKnown ?? []).map(({ processInstanceId }) => processInstanceId), from: freshness!.observedAfterEpochMs, askedSince: value.everyInstanceAskedSinceEpochMs };
    },
  }, {
    name: "work", registrations: "bpmn_platform.work_processes", part: "bpmn_platform.work_instance_readings", reported,
    end: async (id: string) => { await work.recordObservation(id, "closed"); },
    read: async () => {
      if (isWrittenMeanwhile !== true) await comparePagesWithWholeList(runtime, maxAgeMs);
      const { value, freshness } = await workReader.read();
      return { told: value.tasks.map(({ registration }) => registration.instance.processInstanceId),
        mayBeOver: value.tasks.filter(({ mayBeOver }) => mayBeOver).map(({ registration }) => registration.instance.processInstanceId),
        claims: value.tasks.map(({ storedClaim }) => [storedClaim.claim?.actorId ?? null, storedClaim.claimGeneration]), unread: publicUnreadInstances(value.unread, value.unnamedSinceEpochMs)?.causes ?? [], lost: value.lostRecords ?? 0,
        aged: value.aged, from: freshness!.observedAfterEpochMs, askedSince: value.everyInstanceAskedSinceEpochMs };
    },
  }] as const;
}

const assignedTo = (group: string | null = "reviewers") => group === null ? {} : { metadata: { assignment: { candidates: [{ kind: "group", id: group }] } } };

export type OpenLists = ReturnType<typeof openLists>;
export type OpenList = ReturnType<typeof listsOver>[number];

export function retryOf(id: string): BoundIncidentAction {
  const { instance: hostingInstance, locator } = processPublication(id);
  const { incident: { effect: { id: effectId, descriptor }, ...failure } } = failedEffect(id);
  const incident = { ...failure, effect: { id: effectId, descriptor, arguments: [] } } as const;
  return { actionId: `retry-${id}`, actorId: "otto", hostingInstance, locator, incident, interaction: { kind: "retryIncident", incidentId: incident.id } };
}

/** Sends an action on an incident, a held step or an instance, and records what the engine answered. */
export async function operateOn(runtime: PostgresqlRuntime, binding: IncidentActionBinding, outcome: Outcome): Promise<void> {
  const repository = new PostgresqlIncidentActionRepository(runtime);
  const { actionId, interaction } = binding;
  await repository.reserve(binding, incidentAudit(binding, "reserved"));
  await repository.beginSubmission(actionId, binding);
  const result: IncidentActionResult = outcome === "rejected"
    ? { state: outcome, actionId, interaction, engineResult: { kind: "semantic", outcome: "rejected" } }
    : { state: outcome, actionId, interaction };
  assert.equal((await repository.recordOutcome(binding, result, incidentAudit(binding, outcome))).kind, "recorded");
}

export const reviewOf = (id: string, activation = 1): WorkTaskReference => ({ hostingProcessInstanceId: id, taskId: { processInstanceId: id, elementId: "Review", activation } });

/** Claims the first task of the instance, completes it and records what the engine answered. */
export async function completeReview(runtime: PostgresqlRuntime, id: string, outcome: Outcome): Promise<void> {
  const repository = new PostgresqlWorkRepository(runtime);
  const task = reviewOf(id);
  const own = <Event extends object>(event: Event) => ({ ...event, ...task });
  const { audit: { claimed, idempotent, conflict }, ...claim } = claimInput(`claim-${id}`, "ada", 0, `claim-${id}`);
  await repository.claimTask({ ...claim, task, audit: { claimed: own(claimed), idempotent: own(idempotent), conflict: own(conflict) } });
  await completeAs(repository, { ...completionBinding(`complete-${id}`), actorId: "ada", task }, outcome);
}

/** Sends the completion of a claimed task and records what the engine answered. */
export async function completeAs(repository: PostgresqlWorkRepository, binding: WorkCompletionBinding, outcome: Outcome, named: Readonly<{ namedPerson?: string }> = {}): Promise<void> {
  const { kind } = await repository.reserveCompletion({ binding, ...named, audit: completionAudit(binding, "reserved") });
  // The engine may still be working on what was sent for this claim before.
  if (kind !== "reserved") return;
  await repository.beginCompletionSubmission(binding.actionId, binding);
  assert.equal((await repository.recordCompletionOutcome({
    binding, audit: completionAudit(binding, outcome),
    outcome: outcome === "rejected" ? { kind: "semanticRejected", outcome } : { kind: outcome },
  })).kind, "recorded");
}

export function waitingSteps(processInstanceId: string) {
  const step = (elementId: string) => ({ processInstanceId, elementId, activation: 1 });
  return { steps: [{ occurrence: step("Remind"), dueAt: "2026-12-31T09:12:00.000Z", cause: "calls" }], moreSteps: 0, awaitedCalls: [step("Book")], moreAwaitedCalls: 0 } as const;
}

export function heldStep(processInstanceId: string) {
  return {
    id: { life: "life", number: 1, occurrence: { processInstanceId, elementId: "Ship", activation: 1 } },
    heldAt: "2026-12-28T00:00:00.000Z", reason: "answerRefused", received: "answer",
  } as const;
}

/** The incident that the engine tells of every instance. */
export function failedEffect(processInstanceId: string) {
  const effectId = { processInstanceId, elementId: "Pay", activation: 1 } as const;
  const incidentId = { effectId, generation: 1 } as const;
  return {
    incident: {
      kind: "effectExecutionFailed", id: incidentId,
      effect: { id: effectId, descriptor: { protocol: "demo", operation: "invoke" }, withheldInputs: 0 },
    },
    interactions: [{ kind: "retryIncident", incidentId }],
  } as const;
}
