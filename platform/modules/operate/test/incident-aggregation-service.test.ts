import assert from "node:assert/strict";
import { mkdtemp, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { DatabaseSync } from "node:sqlite";
import { test } from "node:test";

import {
  IncidentAggregationService,
  IncidentEntryNotFoundError,
  IncidentSnapshotUnavailableError,
  IncidentTexts,
  SqliteProcessInstanceRepository,
} from "@bpmn-lean/platform-operate";
import type { IncidentAggregationServiceOptions } from "@bpmn-lean/platform-operate";
import { decodePublicIncidentSnapshot, DiagnosedFailure, FailureDiagnosis, findTextMatcher } from "@bpmn-lean/platform-contracts";
import type { PublicProcessInstanceIdentity } from "@bpmn-lean/platform-contracts";

import { mistake, withMistakeAt } from "../../../contracts/test/support/mistaken-decoder.ts";
import { keptIncident } from "./support/incident-action-repository-contract.ts";

function aggregation(
  options: Omit<IncidentAggregationServiceOptions, "reportUnread" | "hasUnrecordedInstances"> & Readonly<{ unrecorded?: boolean }>,
  reported: DiagnosedFailure[] = [],
) {
  const { unrecorded = false, ...rest } = options;
  return new IncidentAggregationService({ ...rest, hasUnrecordedInstances: async () => unrecorded, reportUnread: (failure) => { reported.push(failure); } });
}

test("tells an instance that does not answer beside the incidents of the others until it answers", async () => {
  await withRepository(async (repository) => {
    await repository.recordConfirmed(publication("first"));
    await repository.recordConfirmed(publication("second"));
    const outcomes = new Map<string, unknown>([
      ["first", { status: "observed", incidents: [operationsIncident("first", "Task_A")], heldSteps: [], untakenSteps: { known: true, untaken: [] }, unsupportedIncidents: [] }],
      ["second", { status: "unavailable" }],
    ]);
    const service = aggregation({
      repository,
      gateway: {
        observeIncidents: async ({ hostingProcessInstanceId }) =>
          structuredClone(outcomes.get(hostingProcessInstanceId)),
      },
    });

    const { incidents, unread } = await service.currentSnapshot();
    assert.deepEqual(incidents.map(({ incident }) => incident.id.effectId.elementId), ["Task_A"]);
    assert.deepEqual(unread?.instances?.map(({ hostingInstance, cause }) => [hostingInstance.processInstanceId, cause]), [["second", "unanswered"]]);
    assert.equal((await repository.getRegistration("first"))?.observation, "active");
    assert.equal((await repository.getRegistration("second"))?.observation, "indeterminate");

    outcomes.set("second", { status: "observed", incidents: [], heldSteps: [], untakenSteps: { known: true, untaken: [] }, unsupportedIncidents: [] });
    const recovered = await service.currentSnapshot();
    assert.equal(recovered.unread, undefined);
    assert.deepEqual(
      recovered.incidents.map(({ incident }) => incident.id.effectId.elementId),
      ["Task_A"],
    );
    assert.equal((await repository.getRegistration("second"))?.observation, "active");
  });
});

test("tells a mistake at a record apart from damage, and lists the incidents of the others", async () => {
  await withRepository(async (repository) => {
    for (const id of ["first", "hit", "second"]) await repository.recordConfirmed(publication(id));
    const reported: DiagnosedFailure[] = [];
    const service = aggregation({
      repository,
      gateway: { observeIncidents: async ({ hostingProcessInstanceId: id }) => ({ status: "observed", incidents: [operationsIncident(id, "Task_A")], heldSteps: [], untakenSteps: { known: true, untaken: [] }, unsupportedIncidents: [] }) },
    }, reported);
    await withMistakeAt("hit", async () => {
      for (const { incidents, unread } of [await service.currentSnapshot(), await service.currentSnapshot()]) assert.deepEqual([incidents.length, unread?.unnamed], [2, 1]);
    });
    assert.deepEqual(reported.map(({ diagnosis, processInstanceId, cause }) => [diagnosis, processInstanceId, cause]), [[FailureDiagnosis.RecordNotUnderstood, "hit", mistake]]);
  });
});

test("counts an open instance whose own record is damaged without a name, beside the incidents of the others", async () => {
  await withRepository(async (repository, databaseFile) => {
    for (const id of ["first", "damaged", "second"]) await repository.recordConfirmed(publication(id));
    const database = new DatabaseSync(databaseFile);
    database.exec("UPDATE process_instances SET public_identity_json = '{}' WHERE process_instance_id = 'damaged'");
    database.close();
    let isAnswering = true;
    const reported: DiagnosedFailure[] = [];
    const service = aggregation({
      repository,
      gateway: {
        observeIncidents: async ({ hostingProcessInstanceId: id }) => isAnswering
          ? { status: "observed", incidents: [operationsIncident(id, "Task_A")], heldSteps: [], untakenSteps: { known: true, untaken: [] }, unsupportedIncidents: [] }
          : { status: "unavailable" },
      },
    }, reported);

    const before = Date.now();
    const { incidents, unread } = decodePublicIncidentSnapshot(await service.currentSnapshot());
    assert.deepEqual(incidents.map(({ hostingInstance }) => hostingInstance.processInstanceId), ["first", "second"]);
    assert.deepEqual([unread?.unnamed, unread?.instances, unread?.causes.map(({ cause, processInstances }) => [cause, processInstances])], [1, undefined, [["unreadable", 1]]]);
    const since = unread?.causes[0].sinceEpochMs ?? 0;
    assert.ok(since >= before);

    // It is no answer of the engine: while that is silent the others keep their last readings.
    isAnswering = false;
    const silent = decodePublicIncidentSnapshot(await service.currentSnapshot());
    assert.deepEqual([silent.incidents.length, silent.unread?.causes], [2, unread?.causes]);
    assert.deepEqual(reported.map(({ diagnosis, processInstanceId }) => [diagnosis, processInstanceId]), [[FailureDiagnosis.IncidentsUnreadable, "damaged"]]);
    // An entry of an instance that nobody knows may belong to it.
    await assert.rejects(service.findIncident(operationsIncident("called", "Task_B").incident.id), IncidentEntryNotFoundError);
  });
});

test("reports each instance that failed to be read once, by its name and with its cause", async () => {
  await withRepository(async (repository) => {
    for (const id of ["first", "second", "third"]) await repository.recordConfirmed(publication(id));
    const failures = new Map([["second", new TypeError("no effect")], ["third", new TypeError("later")]]);
    const reported: DiagnosedFailure[] = [];
    const service = aggregation({
      repository,
      gateway: {
        observeIncidents: async ({ hostingProcessInstanceId }) => {
          const failure = failures.get(hostingProcessInstanceId);
          if (failure !== undefined) throw failure;
          return { status: "observed", incidents: [], heldSteps: [], untakenSteps: { known: true, untaken: [] }, unsupportedIncidents: [] };
        },
      },
    }, reported);

    for (let read = 0; read < 2; read += 1) {
      assert.deepEqual((await service.currentSnapshot()).unread?.causes.map(({ cause, processInstances }) => [cause, processInstances]), [["unanswered", 2]]);
    }
    assert.deepEqual(new Map(reported.map(({ processInstanceId, cause }) => [processInstanceId, cause])), failures);
    assert.deepEqual(reported.map(({ diagnosis }) => diagnosis), [FailureDiagnosis.IncidentsUnreadable, FailureDiagnosis.IncidentsUnreadable]);
  });
});

test("tells damage in what the engine published apart from an engine that does not answer", async () => {
  await withRepository(async (repository) => {
    await repository.recordConfirmed(publication("only"));
    const cause = new TypeError("damaged");
    let answer: object = { status: "unreadable", cause };
    const reported: DiagnosedFailure[] = [];
    const service = aggregation({ repository, gateway: { observeIncidents: async () => answer } }, reported);
    const snapshot = await service.currentSnapshot();
    assert.deepEqual([snapshot.incidents, snapshot.unread?.causes.map(({ cause: told }) => told)], [[], ["unreadable"]]);
    assert.deepEqual(reported.map((failure) => [failure.diagnosis, failure.cause]), [[FailureDiagnosis.IncidentsUnreadable, cause]]);
    assert.ok(!JSON.stringify(snapshot).includes("damaged"));
    assert.equal((await repository.getRegistration("only"))?.observation, "indeterminate");
    answer = { status: "unavailable" };
    await assert.rejects(service.currentSnapshot(), (error: unknown) =>
      error instanceof IncidentSnapshotUnavailableError && error.cause === undefined);
  });
});

test("sorts by exact scalar identity, shows as many as the list may and counts the rest", async () => {
  await withRepository(async (repository) => {
    await repository.recordConfirmed(publication("\u{1f300}"));
    await repository.recordConfirmed(publication("\ue000"));
    const service = aggregation({
      repository,
      gateway: {
        observeIncidents: async ({ hostingProcessInstanceId }) => ({
          status: "observed",
          heldSteps: [], untakenSteps: { known: true, untaken: [] }, unsupportedIncidents: [],
          incidents: [operationsIncident(hostingProcessInstanceId, "Task")],
        }),
      },
    });
    assert.deepEqual(
      (await service.currentSnapshot()).incidents.map(
        ({ hostingInstance }) => hostingInstance.processInstanceId,
      ),
      ["\ue000", "\u{1f300}"],
    );
    const two = aggregation({
      repository, shownEntries: 3,
      gateway: {
        observeIncidents: async ({ hostingProcessInstanceId }) => ({
          status: "observed",
          heldSteps: [], untakenSteps: { known: true, untaken: [] }, unsupportedIncidents: [],
          incidents: [operationsIncident(hostingProcessInstanceId, "A"), operationsIncident(hostingProcessInstanceId, "B")],
        }),
      },
    });
    const { incidents, omittedIncidents } = await two.currentSnapshot();
    assert.deepEqual([incidents.map(({ hostingInstance, incident }) => [hostingInstance.processInstanceId, incident.id.effectId.elementId]), omittedIncidents],
      [[["\ue000", "A"], ["\u{1f300}", "A"], ["\u{1f300}", "B"]], 1], "the instance registered first is told whole");
  });
  assert.throws(
    () => aggregation({
      repository: {} as never,
      gateway: {} as never,
      askedInstances: 0,
    }),
    /positive safe integer/u,
  );
  assert.throws(() => aggregation({ repository: {} as never, gateway: {} as never, shownEntries: 0 }), /positive safe integer/u);
});

test("one hundred and one open instances are told by two looks, and a held step of a called one is found and proved gone among them", async () => {
  await withRepository(async (repository) => {
    const ids = Array.from({ length: 101 }, (_, index) => `instance-${String(index).padStart(3, "0")}`);
    for (const id of ids) await repository.recordConfirmed(publication(id));
    const own = operationsIncident(ids[100]!, "Task");
    const held = { id: { life: "life-1", number: 3, occurrence: { ...own.incident.id.effectId, processInstanceId: "called" } }, heldAt: "2026-12-28T00:00:00.000Z", reason: "answerTooLarge", received: "answer" } as const;
    let isGone = false;
    const gateway = {
      observeIncidents: async ({ hostingProcessInstanceId: id }: { hostingProcessInstanceId: string }) => ({
        status: "observed", untakenSteps: { known: true, untaken: [] }, unsupportedIncidents: [],
        ...(id === ids[100] && !isGone ? { incidents: [own], heldSteps: [held] } : { incidents: [], heldSteps: [] }),
      }),
    };
    const list = aggregation({ repository, gateway });
    const first = await list.currentSnapshot();
    assert.deepEqual([first.incidents.length, first.unread?.causes.map(({ cause, processInstances }) => [cause, processInstances])], [0, [["notReadYet", 1]]]);
    const second = await list.currentSnapshot();
    assert.deepEqual([second.incidents.length, second.heldSteps?.length, second.unread], [1, 1, undefined]);

    const service = aggregation({ repository, gateway });
    const release = { kind: "releaseHeldStep", heldStepId: held.id } as const;
    assert.equal((await service.publishedSubject(release))?.registration.instance.processInstanceId, ids[100]);
    assert.equal((await service.findIncident(own.incident.id))?.hostingInstance.processInstanceId, ids[100]);
    assert.equal(await service.publishedSubject({ ...release, heldStepId: { ...held.id, number: 4 } }), null);
    isGone = true;
    assert.equal(await service.publishedSubject(release), null, "the last reading still has the step, and the instance itself has not");
  });
});

test("an entry that the list only counts is found all the same", async () => {
  await withRepository(async (repository) => {
    await repository.recordConfirmed(publication("caller"));
    const incidents = ["A", "B"].map((elementId) => operationsIncident("caller", elementId));
    const heldSteps = [1, 2].map((number) => ({
      id: { life: "life-1", number, occurrence: { processInstanceId: "called", elementId: "Held", activation: number } },
      heldAt: "2026-12-28T00:00:00.000Z", reason: "answerTooLarge", received: "answer",
    } as const));
    const service = aggregation({ repository, shownEntries: 1, gateway: {
      observeIncidents: async () => ({ status: "observed", incidents, heldSteps, untakenSteps: { known: true, untaken: [] }, unsupportedIncidents: [] }),
    } });
    const { omittedIncidents, omittedHeldSteps } = await service.currentSnapshot();
    assert.deepEqual([omittedIncidents, omittedHeldSteps], [1, 1]);
    assert.equal((await service.findIncident(incidents[1]!.incident.id))?.incident.id.effectId.elementId, "B");
    const release = { kind: "releaseHeldStep", heldStepId: heldSteps[1]!.id } as const;
    assert.deepEqual((await service.publishedSubject(release))?.subject, { interaction: release });
  });
});

test("accepts any positive engine generation and orders by it after the effect occurrence", async () => {
  await withRepository(async (repository) => {
    await repository.recordConfirmed(publication("instance"));
    const service = aggregation({
      repository,
      gateway: {
        observeIncidents: async () => ({
          status: "observed",
          heldSteps: [], untakenSteps: { known: true, untaken: [] }, unsupportedIncidents: [],
          incidents: [operationsIncident("instance", "Task", 2), operationsIncident("instance", "Task", 3)],
        }),
      },
    });
    assert.deepEqual(
      (await service.currentSnapshot()).incidents.map(({ incident }) => incident.id.generation),
      [2, 3],
    );
    const unordered = aggregation({
      repository,
      gateway: {
        observeIncidents: async () => ({
          status: "observed",
          heldSteps: [], untakenSteps: { known: true, untaken: [] }, unsupportedIncidents: [],
          incidents: [operationsIncident("instance", "Task", 3), operationsIncident("instance", "Task", 2)],
        }),
      },
    });
    assert.equal((await unordered.currentSnapshot()).unread?.causes[0].cause, "unreadable");
    for (const generation of [0, 1.5]) {
      const malformed = aggregation({
        repository,
        gateway: {
          observeIncidents: async () => ({
            status: "observed",
            heldSteps: [], untakenSteps: { known: true, untaken: [] }, unsupportedIncidents: [],
            incidents: [operationsIncident("instance", "Task", generation)],
          }),
        },
      });
      assert.equal((await malformed.currentSnapshot()).unread?.causes[0].cause, "unreadable");
    }
  });
});

test("keeps the readable incidents beside the ones it cannot present", async () => {
  await withRepository(async (repository) => {
    await repository.recordConfirmed(publication("second"));
    await repository.recordConfirmed(publication("first"));
    const notice = { processInstanceId: "called", elementId: "Timer", reason: "timer" };
    const script = { ...notice, elementId: "Job", reason: "occurrenceRole", scriptFailure: "scriptTime" };
    const gateway = {
      observeIncidents: async ({ hostingProcessInstanceId }: { hostingProcessInstanceId: string }) => ({
        status: "observed",
        incidents: [operationsIncident(hostingProcessInstanceId, "Task")].map((own) => ({ ...own, incident: { ...own.incident, script: true, scriptFailure: "scriptThrew" } })),
        heldSteps: [], untakenSteps: { known: true, untaken: [] }, unsupportedIncidents: hostingProcessInstanceId === "second" ? [notice, script] : [notice],
      }),
    };
    const snapshot = await aggregation({ repository, gateway }).currentSnapshot();
    assert.deepEqual(snapshot.incidents.map(({ hostingInstance }) => hostingInstance.processInstanceId), ["first", "second"]);
    assert.deepEqual(snapshot.unsupportedIncidents?.map(({ hostingInstance, entry }) => [
      hostingInstance.processInstanceId, entry.elementId, entry.reason, entry.scriptFailure,
    ]), [["first", "Timer", "timer", undefined], ["second", "Job", "occurrenceRole", "scriptTime"], ["second", "Timer", "timer", undefined]]);
    assert.deepEqual(snapshot.incidents.map(({ incident }) => incident.scriptFailure), ["scriptThrew", "scriptThrew"]);
    assert.deepEqual(decodePublicIncidentSnapshot(JSON.parse(JSON.stringify(snapshot))), snapshot);
  });
});

test("lists the held steps of every instance by instance and number, shows as many as the list may and counts the rest", async () => {
  await withRepository(async (repository) => {
    for (const id of ["second", "first"]) await repository.recordConfirmed(publication(id));
    const step = (processInstanceId: string, number: number) => ({
      id: { life: "life-1", number, occurrence: { processInstanceId, elementId: "Task", activation: 1 } },
      heldAt: "2026-12-28T00:00:00.000Z", reason: "stepFailed", received: "failure",
    });
    let numbers = [2, 10];
    const gateway = {
      observeIncidents: async ({ hostingProcessInstanceId }: { hostingProcessInstanceId: string }) => ({
        status: "observed",
        incidents: [operationsIncident(hostingProcessInstanceId, "Task")],
        unsupportedIncidents: [],
        heldSteps: hostingProcessInstanceId === "first" ? numbers.map((number) => step("called", number)) : [step("second", 1)],
        untakenSteps: { known: true, untaken: [] },
      }),
    };
    const snapshot = await aggregation({ repository, gateway }).currentSnapshot();
    assert.deepEqual(snapshot.heldSteps?.map(({ hostingInstance, heldStep }) => [hostingInstance.processInstanceId, heldStep]), [
      ["first", step("called", 2)], ["first", step("called", 10)], ["second", step("second", 1)],
    ]);
    assert.deepEqual(decodePublicIncidentSnapshot(JSON.parse(JSON.stringify(snapshot))), snapshot);
    const { heldSteps, omittedHeldSteps, omittedIncidents, incidents } = await aggregation({ repository, gateway, shownEntries: 2 }).currentSnapshot();
    // "second" was registered before "first", so its step is shown before the later one of "first".
    assert.deepEqual([heldSteps, omittedHeldSteps, incidents.length, omittedIncidents], [[snapshot.heldSteps?.[0], snapshot.heldSteps?.[2]], 1, 2, undefined]);
    numbers = [10, 2];
    const disordered = await aggregation({ repository, gateway }).currentSnapshot();
    assert.deepEqual(disordered.unread?.instances?.map(({ hostingInstance, cause }) => [hostingInstance.processInstanceId, cause]), [["first", "unreadable"]]);
  });
});

test("tells the steps no Worker has taken by handler, outside what the list shows of the incidents, and counts where it is not known", async () => {
  await withRepository(async (repository) => {
    for (const id of ["second", "first"]) await repository.recordConfirmed(publication(id));
    const steps = (operation: string, since: string, reason = "notTaken") =>
      ({ handler: { protocol: "urn:p", operation }, reason, steps: 1, since, elements: [{ elementId: "Task", calledProcessId: null }], among: false });
    const [early, late] = ["2026-12-28T00:00:00.000Z", "2026-12-28T00:01:00.000Z"] as const;
    const gateway = {
      observeIncidents: async ({ hostingProcessInstanceId }: { hostingProcessInstanceId: string }) => ({
        status: "observed", incidents: [], heldSteps: [], unsupportedIncidents: [],
        untakenSteps: hostingProcessInstanceId === "first" ? { known: true, untaken: [steps("ship", late)] }
          : { known: false, untaken: [steps("ship", early), steps("bill", late, "unanswered")] },
      }),
    };
    const snapshot = await aggregation({ repository, gateway, shownEntries: 1 }).currentSnapshot();
    assert.deepEqual(snapshot.untakenSteps?.handlers.map(({ handler, reason, steps: count, instances, since, example }) =>
      [handler?.operation, reason, count, instances, since, example.processInstanceId]), [["ship", "notTaken", 2, 2, early, "second"], ["bill", "unanswered", 1, 1, late, "second"]]);
    assert.equal(snapshot.untakenSteps?.unknownInstances, 1);
    assert.deepEqual(decodePublicIncidentSnapshot(JSON.parse(JSON.stringify(snapshot))), snapshot);
  });
});

/** `names` has the name of a step by its identifier, and `keys` the one key of an instance. */
function incidentTexts({ names = {}, unknown = {}, keys = {}, hasAllKeys = true }: Readonly<{ names?: Readonly<Record<string, string | null>>; unknown?: Readonly<Record<string, "notYet" | "lost">>; keys?: Readonly<Record<string, string>>; hasAllKeys?: boolean }> = {}) {
  const asked = { answers: 0, names: [] as string[], keys: [] as string[] };
  const texts = new IncidentTexts({
    names: { forAnswer: () => {
      asked.answers += 1;
      return { stepNames: async (steps) => steps.map(({ elementId, processInstanceId, hostingProcessInstanceId }) => {
        asked.names.push(`${hostingProcessInstanceId}/${processInstanceId}/${elementId}`);
        return unknown[elementId] === undefined ? { name: names[elementId] ?? null } : { unknown: unknown[elementId] };
      }) };
    } },
    keys: {
      searchFor: (find) => async (entries) => {
        asked.keys.push(...entries.map(({ processInstanceId }) => processInstanceId));
        return { hasAllKeys, matches: entries.map(({ texts: own, processInstanceId }) => findTextMatcher(find)([...own, keys[processInstanceId]])) };
      },
      reasonsFor: async (find, entries) => entries.map(({ texts: own, processInstanceId }) =>
        findTextMatcher(find)(own) ? undefined : { thisProcess: { processId: "Called", businessKey: keys[processInstanceId] ?? "none" } }),
    },
  });
  return { texts, asked };
}

test("a search finds an entry by its step's name and by a key, and its row says which, also where the match stood behind the shown ones", async () => {
  await withRepository(async (repository) => {
    for (const id of ["first", "second", "third"]) await repository.recordConfirmed(publication(id));
    const gateway = {
      observeIncidents: async ({ hostingProcessInstanceId: id }: { hostingProcessInstanceId: string }) => ({
        status: "observed", untakenSteps: { known: true, untaken: [] }, incidents: [operationsIncident(id, id === "third" ? "Task_9" : "Task_1")],
        unsupportedIncidents: [{ processInstanceId: `${id}-called`, elementId: "Task_2", reason: "timer" }],
        heldSteps: [{ id: { life: "life-1", number: 1, occurrence: { processInstanceId: `${id}-called`, elementId: "Task_3", activation: 1 } }, heldAt: "2026-12-28T00:00:00.000Z", reason: "answerTooLarge", received: "answer" }],
      }),
    };
    const list = aggregation({ repository, gateway, shownEntries: 1 });
    const names = { Task_1: "Charge the card", Task_9: `Ship ${"x".repeat(300)} late`, Task_2: null, Task_3: "Print the label" };
    const { texts, asked } = incidentTexts({ names, keys: { "third-called": "K-4711" } });
    const answer = async (find?: string) => {
      const { search, addTo } = texts.forAnswer(find);
      const snapshot = await addTo(await list.currentSnapshot(search));
      assert.deepEqual(decodePublicIncidentSnapshot(JSON.parse(JSON.stringify(snapshot))), snapshot);
      return snapshot;
    };
    const byName = await answer("CARD charge");
    assert.equal(asked.answers, 1, "the search and the rows share the one time that an answer waits");
    assert.deepEqual([byName.incidents.map(({ stepName, businessKeys }) => [stepName, businessKeys]), byName.omittedIncidents, byName.heldSteps, byName.unsupportedIncidents],
      [[["Charge the card", undefined]], 1, undefined, undefined]);
    const { incidents: [late] } = await answer("ship late");
    assert.equal(late?.stepName, `Ship ${"x".repeat(250)}…`, "found by the part that the row cuts away");
    const byKey = await answer("4711");
    const businessKeys = { thisProcess: { processId: "Called", businessKey: "K-4711" } };
    assert.deepEqual([byKey.incidents, byKey.heldSteps?.map((step) => [step.hostingInstance.processInstanceId, step.stepName, step.businessKeys]), byKey.unsupportedIncidents?.map((entry) => ["stepName" in entry, entry.businessKeys])],
      [[], [["third", "Print the label", businessKeys]], [[false, businessKeys]]]);
    const all = await answer();
    assert.deepEqual([all.incidents[0]?.stepName, all.heldSteps?.[0].stepName, all.unsupportedIncidents?.length], ["Charge the card", "Print the label", 3]);
    assert.equal([...all.incidents, ...all.heldSteps!, ...all.unsupportedIncidents!].some((entry) => "businessKeys" in entry), false, "keys are only the reason for a match");
    asked.names.length = asked.keys.length = 0;
    await list.currentSnapshot(texts.forAnswer("task_1").search);
    assert.deepEqual([asked.names.length, asked.keys.length, asked.names.some((step) => step.endsWith("Task_1"))], [7, 7, false], "nothing is asked for what matches already");
  });
});

test("a search says which names and keys it could not look at, and which names no later search can look at either", async () => {
  await withRepository(async (repository) => {
    await repository.recordConfirmed(publication("first"));
    const gateway = { observeIncidents: async () => ({ status: "observed", untakenSteps: { known: true, untaken: [] }, incidents: [operationsIncident("first", "Charge")], unsupportedIncidents: [], heldSteps: [] }) };
    const list = aggregation({ repository, gateway });
    const marks = async (find: string, unknown: Readonly<Record<string, "notYet" | "lost">>) => {
      const { search, addTo } = incidentTexts({ unknown, hasAllKeys: false }).texts.forAnswer(find);
      const { incidents, unsearchedStepNames, lostStepNames, unsearchedBusinessKeys } = decodePublicIncidentSnapshot(JSON.parse(JSON.stringify(await addTo(await list.currentSnapshot(search)))));
      return [incidents.length, incidents[0]?.stepName, unsearchedStepNames, lostStepNames, unsearchedBusinessKeys];
    };
    assert.deepEqual(await marks("card", { Charge: "notYet" }), [0, undefined, true, undefined, true]);
    assert.deepEqual(await marks("card", { Charge: "lost" }), [0, undefined, undefined, true, true]);
    assert.deepEqual(await marks("charge", { Charge: "lost" }), [1, undefined, undefined, undefined, true]);
  });
});

test("an instance with waiting steps is listed once with the names of both, whatever a search finds", async () => {
  await withRepository(async (repository) => {
    await repository.recordConfirmed(publication("first"));
    const step = (elementId: string) => ({ processInstanceId: "first", elementId, activation: 1 });
    const due = { occurrence: step("Remind"), dueAt: "2026-12-31T09:12:00.000Z" };
    let waitingSteps: object = { steps: [{ ...due, cause: "calls" }], moreSteps: 2, awaitedCalls: [step("Book")], moreAwaitedCalls: 0 };
    // A stand-in: no engine host lets a step wait yet.
    const gateway = { observeIncidents: async () => ({ status: "observed", incidents: [], heldSteps: [], untakenSteps: { known: true, untaken: [] }, waitingSteps, unsupportedIncidents: [] }) };
    const list = aggregation({ repository, gateway });
    const { texts } = incidentTexts({ names: { Remind: "Remind warehouse", Book: "Book carrier" } });
    for (const find of [undefined, "nothing like it"]) {
      const { search, addTo } = texts.forAnswer(find);
      const snapshot = await addTo(await list.currentSnapshot(search));
      assert.deepEqual(decodePublicIncidentSnapshot(JSON.parse(JSON.stringify(snapshot))), snapshot);
      assert.deepEqual(snapshot.waitingSteps?.instances.map((entry) => [entry.stepName, entry.dueAt, entry.moreSteps, entry.cause === "calls" ? entry.awaitedSteps.map((awaited) => awaited.stepName) : null]),
        [["Remind warehouse", "2026-12-31T09:12:00.000Z", 2, ["Book carrier"]]]);
    }
    for (const why of [{ cause: "earlierDates", follows: step("Book") }, { cause: "freePlace", follows: step("Book"), followsDueAt: "2026-12-31T09:40:00.000Z" }]) {
      waitingSteps = { steps: [{ ...due, ...why }], moreSteps: 0, awaitedCalls: [], moreAwaitedCalls: 0 };
      const { search, addTo } = texts.forAnswer(undefined);
      const snapshot = await addTo(await list.currentSnapshot(search));
      assert.deepEqual(decodePublicIncidentSnapshot(JSON.parse(JSON.stringify(snapshot))), snapshot);
      assert.deepEqual(snapshot.waitingSteps?.instances.map((entry) => [entry.stepName, entry.cause, "follows" in entry ? entry.follows.stepName : null]), [["Remind warehouse", why.cause, "Book carrier"]]);
    }
  });
});

test("local mode asks the engine for the waiting steps of the one instance that somebody looks at", async () => {
  await withRepository(async (repository) => {
    await repository.recordConfirmed(publication("first"));
    const occurrence = { processInstanceId: "first", elementId: "Remind", activation: 1 };
    const waitingSteps = { steps: [{ occurrence, dueAt: "2026-12-31T09:12:00.000Z", cause: "earlierSignals" }], moreSteps: 0, awaitedCalls: [], moreAwaitedCalls: 0 };
    const sound = { status: "observed", incidents: [], heldSteps: [], untakenSteps: { known: true, untaken: [] }, unsupportedIncidents: [], waitingSteps };
    let answer: object = sound;
    const asked: string[] = [];
    const service = aggregation({ repository, gateway: { observeIncidents: async ({ hostingProcessInstanceId }) => { asked.push(hostingProcessInstanceId); return answer as never; } } });
    const told = async () => { const { readAt, waitingSteps: steps } = (await service.waitingStepsOf("first"))!; assert.ok(readAt !== null); return steps; };
    assert.deepEqual(await told(), waitingSteps);
    for (const [next, expected] of [[{ ...sound, waitingSteps: undefined }, null], [{ status: "unavailable" }, "notKnown"], [{ status: "closed" }, null]] as const) {
      answer = JSON.parse(JSON.stringify(next)) as object;
      assert.deepEqual(await told(), expected);
    }
    assert.equal(await service.waitingStepsOf("unheard-of"), null);
    assert.deepEqual(asked, ["first", "first", "first", "first"]);
  });
});

test("what is wrong with the steps that only wait costs nothing else of their instance, which can still be acted on", async () => {
  await withRepository(async (repository) => {
    await repository.recordConfirmed(publication("first"));
    const step = (elementId: string) => ({ processInstanceId: "first", elementId, activation: 1 });
    const due = { occurrence: step("Remind"), dueAt: "2026-12-31T09:12:00.000Z", cause: "calls" };
    const waiting = { steps: [due], moreSteps: 0, awaitedCalls: [step("Book")], moreAwaitedCalls: 0 };
    const incident = operationsIncident("first", "Charge");
    const sound = { status: "observed", incidents: [incident], heldSteps: [], untakenSteps: { known: true, untaken: [] }, unsupportedIncidents: [], waitingSteps: waiting };
    const failed = new RangeError("a due time that is no date");
    for (const [wrong, unknown] of [
      [{ waitingSteps: { ...waiting, awaitedCalls: [{ ...step("Book"), role: "other" }] } }, "waiting"],
      [{ waitingSteps: { ...waiting, steps: [{ ...due, dueAt: "soon" }] } }, "waiting"],
      [{ waitingSteps: "notKnown", stepsFailure: { cause: failed } }, "waiting"],
      [{ untakenSteps: { known: true, untaken: [{}] } }, "untaken"],
    ] as const) {
      const reported: DiagnosedFailure[] = [];
      const list = aggregation({ repository, gateway: { observeIncidents: async () => ({ ...sound, ...wrong }) } }, reported);
      for (let look = 0; look < 2; look += 1) {
        const snapshot = await list.currentSnapshot();
        assert.deepEqual(decodePublicIncidentSnapshot(JSON.parse(JSON.stringify(snapshot))), snapshot);
        assert.deepEqual([snapshot.incidents.map(({ incident: { id } }) => id.effectId.elementId), snapshot.unread], [["Charge"], undefined], unknown);
        assert.deepEqual([snapshot.waitingSteps?.notKnown.map(({ processInstanceId }) => processInstanceId) ?? [], snapshot.untakenSteps?.unknownInstances ?? 0],
          unknown === "waiting" ? [["first"], 0] : [[], 1], unknown);
      }
      // Once while it lasts, and Retry still finds its incident.
      assert.deepEqual(reported.map(({ diagnosis, processInstanceId }) => [diagnosis, processInstanceId]), [[FailureDiagnosis.StepNoticesUnreadable, "first"]], unknown);
      assert.ok(await list.publishedSubject(incident.interactions[0]!), unknown);
    }
  });
});

test("a search finds incidents and held steps behind the shown ones by step, process and instance, and counts one above the limit", async () => {
  await withRepository(async (repository) => {
    for (const id of ["first", "second", "third"]) await repository.recordConfirmed(publication(id));
    const untakenSteps = { known: true, untaken: [{ handler: null, reason: "notTaken", steps: 1, since: "2026-12-28T00:00:00.000Z", elements: [{ elementId: "Task", calledProcessId: null }], among: false }] };
    const gateway = {
      observeIncidents: async ({ hostingProcessInstanceId: id }: { hostingProcessInstanceId: string }) => ({
        status: "observed", untakenSteps, incidents: [operationsIncident(id, "Charge")],
        unsupportedIncidents: [{ processInstanceId: "called", elementId: "Pay", reason: "timer" }],
        heldSteps: [{ id: { life: "life-1", number: 1, occurrence: { processInstanceId: "called", elementId: "Ship", activation: 1 } }, heldAt: "2026-12-28T00:00:00.000Z", reason: "answerTooLarge", received: "answer" }],
      }),
    };
    const list = aggregation({ repository, gateway, shownEntries: 2 });
    const { texts } = incidentTexts();
    const found = async (find: string) => {
      const snapshot = await list.currentSnapshot(texts.forAnswer(find).search);
      assert.deepEqual(decodePublicIncidentSnapshot(JSON.parse(JSON.stringify(snapshot))), snapshot);
      assert.equal(snapshot.untakenSteps?.handlers.length, 1, "what is no entry of the search stays");
      const { incidents, omittedIncidents, heldSteps, omittedHeldSteps, unsupportedIncidents } = snapshot;
      return [incidents.map(({ hostingInstance }) => hostingInstance.processInstanceId), omittedIncidents, heldSteps?.length, omittedHeldSteps, unsupportedIncidents?.length];
    };
    assert.deepEqual(await found("THIRD charge"), [["third"], undefined, undefined, undefined, undefined]);
    assert.deepEqual(await found("charge process_inc"), [["first", "second"], 1, undefined, undefined, undefined]);
    assert.deepEqual(await found("called ship"), [[], undefined, 2, 1, undefined]);
    assert.deepEqual(await found("called third"), [[], undefined, 1, undefined, 1]);
    assert.deepEqual(await found("absent"), [[], undefined, undefined, undefined, undefined]);
  });
});

test("an incident and a held step are found by their own instance at one hundred and one open ones, and nobody else is asked", async (t) => {
  await withRepository(async (repository) => {
    const ids = Array.from({ length: 101 }, (_, index) => `instance-${String(index).padStart(3, "0")}`);
    for (const id of [...ids, "over"]) await repository.recordConfirmed(publication(id));
    await repository.recordObservation("over", "closed");
    const id = "instance-050";
    const published = operationsIncident(id, "Task");
    const [retry] = published.interactions;
    const cancel = { kind: "cancelIncidentProcess", processInstanceId: id, incidentId: retry.incidentId } as const;
    const held = { id: { life: "life-1", number: 3, occurrence: { processInstanceId: id, elementId: "Held", activation: 1 } }, heldAt: "2026-12-28T00:00:00.000Z", reason: "answerTooLarge", received: "answer" } as const;
    const release = { kind: "releaseHeldStep", heldStepId: held.id } as const;
    const reading = { status: "observed", incidents: [{ ...published, interactions: [retry, cancel] }], heldSteps: [held], untakenSteps: { known: true, untaken: [] }, unsupportedIncidents: [] };
    const asked: string[] = [];
    let answer: () => Promise<unknown> = async () => reading;
    const service = aggregation({ repository, gateway: {
      observeIncidents: async ({ hostingProcessInstanceId }) => { asked.push(hostingProcessInstanceId); return await answer(); },
    } });

    for (const interaction of [retry, cancel, release]) {
      const found = await service.publishedSubject(interaction);
      assert.deepEqual([found?.registration.instance.processInstanceId, found?.subject],
        [id, interaction === release ? { interaction } : { incident: keptIncident(published.incident), interaction }]);
    }
    assert.deepEqual((await service.findIncident(retry.incidentId))?.availableInteractions, [retry, cancel]);
    const later = { ...retry, incidentId: { ...retry.incidentId, generation: 2 } };
    assert.deepEqual([await service.publishedSubject(later), await service.findIncident(later.incidentId)], [null, null], "its instance answered without it");
    assert.deepEqual(asked, Array.from({ length: 6 }, () => id));
    const over = operationsIncident("over", "Task").interactions[0];
    assert.deepEqual([await service.publishedSubject(over), await service.findIncident(over.incidentId)], [null, null]);
    assert.equal(asked.length, 6);

    const damage = new TypeError("damaged");
    for (const [silent, cause] of [
      [async () => ({ status: "unavailable" }), undefined], [async () => ({ status: "unknown" }), undefined],
      [async () => ({ status: "unreadable", cause: damage }), damage], [async () => { throw damage; }, damage],
    ] as const) {
      answer = silent;
      const refused = (error: unknown) => error instanceof IncidentSnapshotUnavailableError && error.cause === cause;
      await assert.rejects(service.publishedSubject(retry), refused);
      await assert.rejects(service.findIncident(retry.incidentId), refused);
    }
    t.mock.timers.enable({ apis: ["setTimeout"] });
    const waiting = Promise.withResolvers<void>();
    answer = () => { waiting.resolve(); return new Promise(() => undefined); };
    const silent = service.publishedSubject(release);
    await waiting.promise;
    t.mock.timers.tick(5_000);
    await assert.rejects(silent, IncidentSnapshotUnavailableError);
  });
});

test("an entry of an instance nobody has registered is gone only when every instance was read and none waits to be taken up", async () => {
  await withRepository(async (repository) => {
    await repository.recordConfirmed(publication("caller"));
    const { incidentId } = operationsIncident("called", "Task").interactions[0];
    const held = { id: { life: "life-1", number: 3, occurrence: incidentId.effectId }, heldAt: "2026-12-28T00:00:00.000Z", reason: "answerTooLarge", received: "answer" } as const;
    const release = { kind: "releaseHeldStep", heldStepId: held.id } as const;
    const absent = { ...release, heldStepId: { ...held.id, number: 4 } };
    const reading = { status: "observed", incidents: [], heldSteps: [held], untakenSteps: { known: true, untaken: [] }, unsupportedIncidents: [] };
    for (const unrecorded of [false, true]) {
      const service = aggregation({ repository, unrecorded, gateway: { observeIncidents: async () => structuredClone(reading) } });
      assert.equal((await service.publishedSubject(release))?.registration.instance.processInstanceId, "caller");
      for (const find of [async () => await service.publishedSubject(absent), async () => await service.findIncident(incidentId)]) {
        if (unrecorded) await assert.rejects(find(), IncidentSnapshotUnavailableError);
        else assert.equal(await find(), null);
      }
    }
  });
});

test("classifies exact closed results and rejects malformed Product 1 incident bytes", async () => {
  await withRepository(async (repository) => {
    await repository.recordConfirmed(publication("closed"));
    const closed = aggregation({
      repository,
      gateway: { observeIncidents: async () => ({ status: "closed" }) },
    });
    assert.deepEqual(await closed.currentSnapshot(), { incidents: [] });
    assert.equal((await repository.getRegistration("closed"))?.observation, "closed");

    await repository.recordConfirmed(publication("malformed"));
    const malformed = aggregation({
      repository,
      gateway: {
        observeIncidents: async ({ hostingProcessInstanceId }) =>
          hostingProcessInstanceId === "malformed"
            ? {
                status: "observed",
                heldSteps: [], untakenSteps: { known: true, untaken: [] }, unsupportedIncidents: [],
                incidents: [{
                  ...operationsIncident("malformed", "Task"),
                  privateWorkflowId: "must-not-cross",
                }],
              }
            : { status: "closed" },
      },
    });
    const snapshot = await malformed.currentSnapshot();
    assert.equal(snapshot.unread?.causes[0].cause, "unreadable");
    assert.ok(!JSON.stringify(snapshot).includes("must-not-cross"));
    assert.equal((await repository.getRegistration("malformed"))?.observation, "indeterminate");
  });
});

function publication(processInstanceId: string) {
  return {
    instance: instance(processInstanceId),
    locator: `bpmn-process-work-v1:${encodeURIComponent(`workflow-${processInstanceId}`)}`,
  } as const;
}

function operationsIncident(processInstanceId: string, elementId: string, generation = 1) {
  const effectId = { processInstanceId, elementId, activation: 1 } as const;
  const incidentId = { effectId, generation } as const;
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
    interactions: [{ kind: "retryIncident", incidentId }],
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

async function withRepository(
  run: (repository: SqliteProcessInstanceRepository, databaseFile: string) => Promise<void>,
): Promise<void> {
  const root = await mkdtemp(join(tmpdir(), "bpmn-lean-incident-aggregate-"));
  const databaseFile = join(root, "operate.sqlite");
  const repository = new SqliteProcessInstanceRepository(databaseFile);
  try {
    await run(repository, databaseFile);
  } finally {
    repository.close();
    await rm(root, { recursive: true, force: true });
  }
}
