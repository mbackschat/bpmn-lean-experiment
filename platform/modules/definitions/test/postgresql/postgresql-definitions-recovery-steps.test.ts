import assert from "node:assert/strict";
import { createHash, randomUUID } from "node:crypto";
import { after, before, test } from "node:test";
import { fileURLToPath } from "node:url";

import { PostgresqlExactArtifactStore } from "@bpmn-lean/platform-artifact-store";
import { DiagnosedFailure, FailureDiagnosis } from "@bpmn-lean/platform-contracts";
import { DefinitionRegistrationStatus } from "@bpmn-lean/platform-engine-gateway";
import {
  DefinitionsRecoveryFamily,
  encodeDefinitionsRecoveryCandidateKey,
  PostgresqlConfirmedProcessInstanceRepository,
  PostgresqlDefinitionRepository,
  PostgresqlDefinitionScheduleRepository,
  PostgresqlEngineRegistrationRecoveryStep,
  PostgresqlMessageStartPublicationRepository,
} from "@bpmn-lean/platform-definitions";
import { runPostgresqlMigrations } from "@bpmn-lean/platform-postgresql-runtime/migrations";
import { LeaseMutationResult, PostgresqlRecoveryLeaseStore } from "@bpmn-lean/platform-recovery-runtime";

import {
  PostgresqlConfirmedRegistrationRecoveryStep,
} from "@bpmn-lean/platform-definitions";
import {
  PostgresqlDefinitionScheduleRecoveryStep,
} from "@bpmn-lean/platform-definitions";
import {
  PostgresqlDefinitionsRecoveryIntermediateResult,
  PostgresqlDefinitionsRecoveryStepKind,
  PostgresqlDefinitionsRecoveryFailureCode,
  PostgresqlDefinitionsRecoveryFailureEvidence,
  DefinitionScheduleHostPhase,
} from "@bpmn-lean/platform-definitions";
import type {
  DefinitionScheduleHostResult,
  PostgresqlDefinitionScheduleRecoveryStepOptions,
  PostgresqlDefinitionsRecoveryStepResult,
} from "@bpmn-lean/platform-definitions";
import { PostgresqlDirectStartRecoveryStep } from "@bpmn-lean/platform-definitions";
import {
  PostgresqlDefinitionsRecoveryCandidateSource,
  PostgresqlMessageStartRecoveryStep,
  decodeDefinitionsRecoveryCandidateKey,
} from "@bpmn-lean/platform-definitions";
import {
  apply,
  applyIntermediateFence,
  confirmedKey,
  confirmedPublication,
  continueIntermediate,
  createTestRuntime,
  createRetainedOverlayRecoveryFixture,
  directKey,
  directReservation,
  messageIdentities,
  messageKey,
  messageRecord,
  registered,
  registrationCounts,
  resetDatabase,
  scheduleKey,
  scheduleRecord,
  seedDefinition,
  subscriber,
} from "./support/definitions-recovery-step-fixture.ts";
import { overlayBytes, overlayIdentity, registerRetainedOverlayRecoveryContract } from "../support/definitions-repository-contract.ts";
import { recoverThroughWorker, registerMessageStartSentRowsContract } from "../support/message-start-sent-rows-contract.ts";
import { registerScheduleCancellationContract } from "../support/definition-schedule-cancellation-contract.ts";
import { contractScheduleId, recoverScheduleThroughWorker, registerScheduleEngineChangeContract } from "../support/definition-schedule-engine-change-contract.ts";
import { readyStart } from "../support/direct-start-host.ts";
import { judgedIn } from "../support/judged-row.ts";
import { judgedRowMetadata, registerJudgedRowContract } from "../support/judged-row-contract.ts";
import { claimDue } from "../../../../foundation/recovery-runtime/test/postgresql/claim-due.ts";

const baseUrl = process.env.BPMN_TEST_POSTGRES_URL;

if (baseUrl === undefined) {
  test("PostgreSQL Definitions recovery steps require the explicit real-database witness", {
    skip: "BPMN_TEST_POSTGRES_URL is not set",
  });
} else {
  const runtime = createTestRuntime(baseUrl);
  const artifacts = new PostgresqlExactArtifactStore(runtime);

  before(async () => {
    await runPostgresqlMigrations({
      connectionString: baseUrl,
      migrationDirectories: [
        fileURLToPath(
          new URL("../../../../foundation/artifact-store/migrations", import.meta.url),
        ),
        fileURLToPath(new URL("../../migrations", import.meta.url)),
        fileURLToPath(new URL("../../../operate/migrations", import.meta.url)),
        fileURLToPath(new URL("../../../work/migrations", import.meta.url)),
        fileURLToPath(new URL("../../../../foundation/audit/migrations", import.meta.url)),
        fileURLToPath(
          new URL("../../../../foundation/recovery-runtime/migrations", import.meta.url),
        ),
      ],
    });
  });

  after(async () => {
    await runtime.close();
  });

  registerRetainedOverlayRecoveryContract("PostgreSQL retained overlay", async () =>
    await createRetainedOverlayRecoveryFixture(baseUrl));

  test("direct recovery fences dispatch ownership and ignores a stale callback", async () => {
    await resetDatabase(runtime);
    const definition = await seedDefinition(runtime, artifacts);
    const repository = new PostgresqlConfirmedProcessInstanceRepository(runtime);
    const processInstanceId = "direct\u0000😀";
    await repository.reserveDirect({ ...directReservation(processInstanceId, definition), starter: { person: "anna" } });
    let startCalls = 0;
    let describeCalls = 0;
    const recovery = new PostgresqlDirectStartRecoveryStep({
      runtime,
      host: {
        ready: readyStart(async () => {
          startCalls += 1;
          throw new Error("accepted response was lost");
        }),
        describe: async () => {
          describeCalls += 1;
          return { status: "matching" };
        },
      },
    });

    const dispatch = await recovery.prepare(directKey(processInstanceId));
    assert.equal(dispatch.kind, PostgresqlDefinitionsRecoveryStepKind.Intermediate);
    assert.equal(startCalls, 0);
    assert.equal(describeCalls, 0);
    assert.equal((await repository.get(processInstanceId))?.state, "reserved");
    const lost = dispatch;
    assert.equal((await repository.get(processInstanceId))?.state, "reserved");
    const responseLost = await continueIntermediate(runtime, dispatch);
    assert.equal(responseLost.kind, PostgresqlDefinitionsRecoveryStepKind.Undecided);
    assert.equal(startCalls, 1);
    assert.equal((await repository.get(processInstanceId))?.state, "starting");

    const observed = await recovery.prepare(directKey(processInstanceId));
    assert.equal(startCalls, 1);
    assert.equal(describeCalls, 1);
    assert.equal((await repository.get(processInstanceId))?.state, "starting");
    await apply(runtime, observed);
    assert.equal((await repository.get(processInstanceId))?.state, "confirmed");
    assert.equal(
      await applyIntermediateFence(runtime, lost),
      PostgresqlDefinitionsRecoveryIntermediateResult.LeaseLost,
    );
    assert.equal((await repository.get(processInstanceId))?.state, "confirmed");
    assert.equal(startCalls, 1);
  });

  for (const proof of [{}, { provesStarter: true }] as const) test(`recovery that meets a start in the engine already ${"provesStarter" in proof ? "keeps who stands in the row, where the start is theirs alone" : "does not keep who stands in the row as its starter"}`, async () => {
    const known = "provesStarter" in proof ? "carl" : undefined, person = known === undefined ? undefined : { person: known };
    await resetDatabase(runtime);
    const definition = await seedDefinition(runtime, artifacts);
    const confirmed = new PostgresqlConfirmedProcessInstanceRepository(runtime);
    await confirmed.reserveDirect({ ...directReservation("lost", definition), starter: { person: "carl" } });
    const direct = new PostgresqlDirectStartRecoveryStep({
      runtime, host: { ready: readyStart(async () => ({ status: "started", found: true, ...proof })), describe: async () => assert.fail("its start was answered") },
    });
    await apply(runtime, await continueIntermediate(runtime, await direct.prepare(directKey("lost"))));
    const { state, starter } = (await confirmed.get("lost"))!;
    assert.deepEqual([state, starter], ["confirmed", person]);

    const publications = new PostgresqlMessageStartPublicationRepository(runtime);
    const record = { ...messageRecord(definition, "lost message"), startedBy: "carl" };
    await publications.reserve(record);
    const message = new PostgresqlMessageStartRecoveryStep({
      runtime, artifacts, definitions: new PostgresqlDefinitionRepository(runtime), identities: messageIdentities, locators: { canonicalLocator: (id) => `message:${id}` },
      host: {
        ready: async () => ({ status: "ready", send: async () => ({ status: "started", found: true, ...proof }) }),
        describe: async () => assert.fail("its start was answered"),
      },
    });
    await apply(runtime, await continueIntermediate(runtime, await message.prepare(messageKey("lost message"))));
    const published = (await publications.get("lost message"))!;
    const instance = (await confirmed.get(record.identity.processInstanceId))!;
    assert.deepEqual([published.state, published.startedBy, instance.state, instance.starter], ["accepted", known, "confirmed", person]);
  });

  // The statements of the version before migration 0058, whose Worker may have been left running.
  test("an earlier recovery Worker beside the starter's columns leaves an instance without a starter, or the name that stands in its row", async () => {
    await resetDatabase(runtime);
    const definition = await seedDefinition(runtime, artifacts);
    const confirmed = new PostgresqlConfirmedProcessInstanceRepository(runtime);
    const bytes = (value: string) => Buffer.from(value, "utf8");
    const { instance, locator } = directReservation("found by the earlier", definition);
    await runtime.query({
      text: `
        INSERT INTO bpmn_platform.confirmed_process_instances (
          process_instance_id, public_instance_json, work_locator,
          direct_intent_json, direct_start_command,
          state, operate_pending, work_pending
        ) VALUES ($1, $2, $3, NULL, NULL, 'confirmed', true, true)
        ON CONFLICT (process_instance_id) DO NOTHING
      `,
      values: [bytes(instance.processInstanceId), JSON.stringify(instance), bytes(locator)],
    });
    assert.deepEqual([(await confirmed.get("found by the earlier"))?.state, (await confirmed.get("found by the earlier"))?.starter], ["confirmed", undefined]);
    await confirmed.reserveDirect({ ...directReservation("repeated", definition), starter: { person: "carl" } });
    for (const [next, before] of [["starting", "reserved"], ["confirmed", "starting"]] as const) {
      await runtime.query({
        text: `
          UPDATE bpmn_platform.confirmed_process_instances
          SET state = $1,
            operate_pending = ($1 = 'confirmed'),
            work_pending = ($1 = 'confirmed')
          WHERE process_instance_id = $2 AND state = $3
        `,
        values: [next, bytes("repeated"), before],
      });
    }
    assert.deepEqual([(await confirmed.get("repeated"))?.state, (await confirmed.get("repeated"))?.starter], ["confirmed", { person: "carl" }]);
  });

  test("direct recovery leaves a start the engine leaves undecided reserved, and sends it once the engine decides", async () => {
    await resetDatabase(runtime);
    const definition = await seedDefinition(runtime, artifacts);
    const repository = new PostgresqlConfirmedProcessInstanceRepository(runtime);
    const processInstanceId = "undecided\u0000😀";
    await repository.reserveDirect(directReservation(processInstanceId, definition));
    let decided = false;
    let startCalls = 0;
    const send = readyStart(async () => {
      startCalls += 1;
      return { status: "started" };
    });
    const recovery = new PostgresqlDirectStartRecoveryStep({
      runtime,
      host: {
        ready: async (reservation) =>
          decided ? await send(reservation) : { status: "undecided", evidence: "the deployment serves no User Tasks" },
        describe: async () => assert.fail("a reserved start is not described"),
      },
    });

    const undecided = await recovery.prepare(directKey(processInstanceId));
    if (undecided.kind !== PostgresqlDefinitionsRecoveryStepKind.Undecided) return assert.fail(`the start was ${undecided.kind}`);
    await runtime.transaction(async (session) => await undecided.apply(session));
    assert.equal((await repository.get(processInstanceId))?.state, "reserved");
    decided = true;
    await apply(runtime, await continueIntermediate(runtime, await recovery.prepare(directKey(processInstanceId))));
    assert.equal((await repository.get(processInstanceId))?.state, "confirmed");
    assert.equal(startCalls, 1);
  });

  test("confirmed delivery inserts both exact subscribers and acknowledges atomically", async () => {
    await resetDatabase(runtime);
    const definition = await seedDefinition(runtime, artifacts);
    const confirmed = new PostgresqlConfirmedProcessInstanceRepository(runtime);
    const publication = confirmedPublication("confirmed\u0000😀", definition);
    await confirmed.confirm(publication);
    const calls: string[] = [];
    const recovery = new PostgresqlConfirmedRegistrationRecoveryStep({
      runtime,
      operate: subscriber("operate", calls),
      work: subscriber("work", calls),
    });

    const step = await recovery.prepare(confirmedKey(publication.instance.processInstanceId));
    assert.deepEqual(calls, []);
    assert.equal((await confirmed.get(publication.instance.processInstanceId))?.operatePending, true);
    await apply(runtime, step);
    assert.deepEqual(calls, ["operate", "work"]);
    assert.deepEqual(await registrationCounts(runtime), { operate: 1, work: 1 });
    assert.deepEqual(await confirmed.get(publication.instance.processInstanceId), {
      ...publication,
      intent: null,
      startCommandBytes: null,
      state: "confirmed",
      operatePending: false,
      workPending: false,
    });

    const rollback = confirmedPublication("rollback", definition);
    await confirmed.confirm(rollback);
    const failing = new PostgresqlConfirmedRegistrationRecoveryStep({
      runtime,
      operate: subscriber("operate", []),
      work: {
        recordConfirmedProcessInstance: async () => {
          throw new Error("injected Work failure");
        },
      },
    });
    const rollbackStep = await failing.prepare(confirmedKey("rollback"));
    await assert.rejects(apply(runtime, rollbackStep), /injected Work failure/u);
    assert.equal(await registered(runtime, "operate", "rollback"), false);
    assert.equal((await confirmed.get("rollback"))?.operatePending, true);
  });

  test("Schedule recovery separates host work from fenced state and publication", async () => {
    await resetDatabase(runtime);
    const definition = await seedDefinition(runtime, artifacts);
    const schedules = new PostgresqlDefinitionScheduleRepository(runtime);
    const confirmed = new PostgresqlConfirmedProcessInstanceRepository(runtime);
    const record = scheduleRecord(definition, "schedule\u0000😀", "scheduled-instance");
    await schedules.reserve(record);
    let createCalls = 0;
    let deleteCalls = 0;
    const recovery = new PostgresqlDefinitionScheduleRecoveryStep({
      runtime,
      artifacts,
      host: {
        createOrCompare: async () => {
          createCalls += 1;
          return { phase: "pending", paused: false };
        },
        inspect: async () => ({ phase: "pending", paused: false }),
        pause: async () => ({ phase: "pending", paused: true }),
        hold: async () => { assert.fail("nobody cancels the schedule"); },
        delete: async () => {
          deleteCalls += 1;
          return true;
        },
      },
    });

    const dispatch = await recovery.prepare(scheduleKey(record));
    assert.equal(createCalls, 0);
    assert.equal((await schedules.get(record.reference))?.state, "creating");
    await apply(runtime, dispatch);
    assert.equal((await schedules.get(record.reference))?.state, "creatingHost");

    const observed = await recovery.prepare(scheduleKey(record));
    assert.equal(createCalls, 1);
    assert.equal((await schedules.get(record.reference))?.state, "creatingHost");
    await apply(runtime, observed);
    assert.equal((await schedules.get(record.reference))?.state, "scheduled");
    await schedules.compareAndSet(
      await judgedIn("scheduled", schedules.get(record.reference)),
      { state: "started", processLocator: "bpmn-process-work-v1:execution%00%F0%9F%98%80" },
    );

    const lostCleanup = await recovery.prepare(scheduleKey(record));
    assert.equal(deleteCalls, 1);
    assert.equal((await schedules.get(record.reference))?.cleanupComplete, false);
    assert.equal(await confirmed.get(record.identity.processInstanceId), null);
    void lostCleanup;
    const cleanup = await recovery.prepare(scheduleKey(record));
    assert.equal(deleteCalls, 2);
    await apply(runtime, cleanup);
    assert.equal((await schedules.get(record.reference))?.cleanupComplete, true);
    const { state, starter } = (await confirmed.get(record.identity.processInstanceId))!;
    assert.deepEqual([state, starter], ["confirmed", { person: null }], "a date began it, and nobody");
  });

  test("Schedule recovery keeps a firing row and records the engine's refusal without confirmation", async () => {
    await resetDatabase(runtime);
    const definition = await seedDefinition(runtime, artifacts);
    const schedules = new PostgresqlDefinitionScheduleRepository(runtime);
    const confirmed = new PostgresqlConfirmedProcessInstanceRepository(runtime);
    const record = scheduleRecord(definition, "refused", "refused-instance");
    await schedules.reserve(record);
    await schedules.compareAndSet(await judgedIn("creating", schedules.get(record.reference)), { state: "creatingHost" });
    let inspected: DefinitionScheduleHostResult = { phase: DefinitionScheduleHostPhase.Firing, paused: false };
    let deleteCalls = 0;
    const recovery = new PostgresqlDefinitionScheduleRecoveryStep({
      runtime,
      artifacts,
      host: {
        createOrCompare: async () => ({ phase: DefinitionScheduleHostPhase.Firing, paused: false }),
        inspect: async () => inspected,
        pause: async () => { assert.fail("a firing schedule is not paused"); },
        hold: async () => { assert.fail("a firing schedule is not held"); },
        delete: async () => {
          deleteCalls += 1;
          return true;
        },
      },
    });

    await apply(runtime, await recovery.prepare(scheduleKey(record)));
    assert.equal((await schedules.get(record.reference))?.state, "scheduled");
    const unanswered = await schedules.get(record.reference);
    const firing = settled(await recovery.prepare(scheduleKey(record)));
    if (firing.kind !== PostgresqlDefinitionsRecoveryStepKind.Undecided) assert.fail(firing.kind);
    await runtime.transaction(firing.apply);
    assert.deepEqual(await schedules.get(record.reference), unanswered);

    inspected = { phase: DefinitionScheduleHostPhase.Refused, code: "timer-start-superseded" };
    await apply(runtime, await recovery.prepare(scheduleKey(record)));
    const refused = await schedules.get(record.reference);
    assert.equal(refused?.state, "refused");
    assert.equal(refused?.refusalCode, "timer-start-superseded");
    assert.equal(deleteCalls, 0);

    await apply(runtime, await recovery.prepare(scheduleKey(record)));
    assert.equal(deleteCalls, 1);
    assert.equal((await schedules.get(record.reference))?.cleanupComplete, true);
    assert.equal(await confirmed.get(record.identity.processInstanceId), null);
  });

  test("a schedule planned under the ID of one that was given up and taken away is recovered, and a Worker that holds one taken away lost its lease", async () => {
    await resetDatabase(runtime);
    const definition = await seedDefinition(runtime, artifacts);
    const schedules = new PostgresqlDefinitionScheduleRepository(runtime);
    const leases = new PostgresqlRecoveryLeaseStore(runtime);
    const record = scheduleRecord(definition, "again", "instance-again");
    const itemKey = scheduleKey(record);
    const family = DefinitionsRecoveryFamily.Schedule;
    const forget = async () => {
      await runtime.query({ text: "DELETE FROM bpmn_platform.recovery_leases WHERE family = $1", values: [family] });
    };
    const claim = async () => await claimDue(leases, {
      family, candidateKeys: [itemKey], batchSize: 1, leaseDurationMs: 60_000, workerId: Buffer.from("worker"), createLeaseToken: randomUUID,
    });
    const plan = async () => {
      await schedules.reserve(record);
      await schedules.compareAndSet(await judgedIn("creating", schedules.get(record.reference)), { state: "creatingHost" });
    };
    const nobodyHoldsIt = async () => {
      const { rows } = await runtime.query({ text: "SELECT item_key FROM bpmn_platform.recovery_leases WHERE family = $1", values: [family] });
      assert.deepEqual(rows, []);
    };
    const takeAway = async () => {
      const cancelling = await schedules.requestCancellation(record.reference);
      assert(cancelling !== null);
      assert.equal(await schedules.remove(cancelling), true);
      await nobodyHoldsIt();
    };
    await forget();
    try {
      await plan();
      const [first] = await claim();
      assert(first !== undefined);
      assert.equal(await leases.fail(first, { failureCode: "hostIntegrityFailure", failureEvidence: Buffer.from("test") }), LeaseMutationResult.Applied);
      assert.deepEqual(await claim(), [], "an item given up for good is not taken again");
      await takeAway();

      await plan();
      const [held] = await claim();
      assert(held !== undefined, "the next schedule under the ID is an item of its own");
      await takeAway();
      assert.equal(await leases.fail(held, { failureCode: "hostIntegrityFailure", failureEvidence: Buffer.from("test") }), LeaseMutationResult.LeaseLost);

      // A Worker that listed the row before it was taken away claims it after.
      const [late] = await claim();
      assert(late !== undefined);
      const unused = async () => assert.fail("a row that is gone asks the engine nothing");
      const step = await new PostgresqlDefinitionScheduleRecoveryStep({
        runtime, artifacts, host: { createOrCompare: unused, inspect: unused, pause: unused, hold: unused, delete: unused },
      }).prepare(late.itemKey);
      assert(step.kind === PostgresqlDefinitionsRecoveryStepKind.Complete);
      assert.equal(await leases.complete(late, async (session) => { await step.apply(session); }), LeaseMutationResult.Applied);
      assert.equal(await schedules.get(record.reference), null);
      await nobodyHoldsIt();
    } finally {
      await forget();
    }
  });

  const openSchedules: Parameters<typeof registerScheduleEngineChangeContract>[1] = async (metadata, bytes) => {
    await resetDatabase(runtime);
    await artifacts.put({ sha256: metadata.source.sha256, bytes });
    const definitions = new PostgresqlDefinitionRepository(runtime);
    const definition = await definitions.allocateNext(metadata, null, []);
    const schedules = new PostgresqlDefinitionScheduleRepository(runtime);
    return {
      definition, definitions, artifacts, schedules,
      recover: async (_service, host, steps) => {
        // By its reference and not by its row, which a removal takes away while a Worker still holds the item.
        const reference = { processId: definition.processId, version: definition.version, scheduleId: contractScheduleId };
        return await recoverScheduleThroughWorker(runtime, artifacts, host, reference, steps);
      },
      close: async () => undefined,
    };
  };
  registerScheduleEngineChangeContract("the shared platform", openSchedules);
  registerScheduleCancellationContract("the shared platform", openSchedules);
  registerJudgedRowContract("the shared platform", true, async () => {
    await resetDatabase(runtime);
    const bytes = new TextEncoder().encode("judged rows");
    const sha256 = createHash("sha256").update(bytes).digest("hex");
    await artifacts.put({ sha256, bytes });
    const definition = await new PostgresqlDefinitionRepository(runtime).allocateNext(judgedRowMetadata({
      kind: "bpmnSource", id: "source", sha256, byteLength: bytes.byteLength, declaredEncoding: null, decodedAs: "UTF-8",
    }), null, []);
    return {
      definition,
      publications: new PostgresqlMessageStartPublicationRepository(runtime),
      schedules: new PostgresqlDefinitionScheduleRepository(runtime),
      instances: new PostgresqlConfirmedProcessInstanceRepository(runtime),
      read: async ({ table, key, id }) => {
        const { rows: [row] } = await runtime.query({
          text: `SELECT * FROM bpmn_platform.${table} WHERE ${key} = $1`, values: [Buffer.from(id)],
        });
        assert(row !== undefined);
        return row;
      },
      rewrite: async ({ table, key, id }, column, value) => {
        await runtime.query({
          text: `UPDATE bpmn_platform.${table} SET ${column} = $1 WHERE ${key} = $2`, values: [value, Buffer.from(id)],
        });
      },
      close: async () => undefined,
    };
  });

  async function retainedSchedule(operation: "createOrCompare" | "inspect") {
    await resetDatabase(runtime);
    const definition = await seedDefinition(runtime, artifacts, { ...overlayIdentity, bytes: overlayBytes });
    const schedules = new PostgresqlDefinitionScheduleRepository(runtime);
    const record = scheduleRecord(definition, "classification", "classification-instance");
    await schedules.reserve(record);
    await schedules.compareAndSet(await judgedIn("creating", schedules.get(record.reference)), { state: "creatingHost" });
    if (operation === "inspect") await schedules.compareAndSet(await judgedIn("creatingHost", schedules.get(record.reference)), { state: "scheduled" });
    const before = await schedules.get(record.reference);
    const calls: string[] = [];
    const host: PostgresqlDefinitionScheduleRecoveryStepOptions["host"] = {
      createOrCompare: async (request) => {
        calls.push("createOrCompare");
        assert.deepEqual(request.sourceOverlay, { ...overlayIdentity, bytes: overlayBytes });
        return { phase: DefinitionScheduleHostPhase.Pending, paused: false };
      },
      inspect: async (request) => {
        calls.push("inspect");
        assert.deepEqual(request.sourceOverlay, { ...overlayIdentity, bytes: overlayBytes });
        return { phase: DefinitionScheduleHostPhase.Pending, paused: false };
      },
      pause: async () => { assert.fail("observation must not pause a schedule"); },
      hold: async () => { assert.fail("observation must not hold a schedule"); },
      delete: async () => { assert.fail("observation must not delete a schedule"); },
    };
    return { definition, schedules, record, before, calls, host };
  }

  for (const operation of ["createOrCompare", "inspect"] as const) {
    for (const artifact of ["source", "overlay"] as const) {
      test(`Schedule ${operation} propagates an ordinary ${artifact} artifact-store exception without terminal classification`, async () => {
        const value = await retainedSchedule(operation);
        const failedSha256 = artifact === "source" ? value.definition.source.sha256 : overlayIdentity.sha256;
        const unavailable = new Error(`${artifact} artifact transport unavailable`);
        const reads: string[] = [];
        const recovery = new PostgresqlDefinitionScheduleRecoveryStep({ runtime, host: value.host, artifacts: {
          put: async (request) => await artifacts.put(request),
          get: async (sha256) => {
            reads.push(sha256);
            if (sha256 === failedSha256) throw unavailable;
            return await artifacts.get(sha256);
          },
        } });
        await assert.rejects(recovery.prepare(scheduleKey(value.record)), (error) => error === unavailable);
        assert.deepEqual(reads, artifact === "source" ? [failedSha256] : [value.definition.source.sha256, failedSha256]);
        assert.deepEqual(value.calls, []);
        assert.deepEqual(await value.schedules.get(value.record.reference), value.before);
      });
      for (const fault of ["missing", "corrupt"] as const) {
        test(`Schedule ${operation} refuses a genuinely ${fault} retained ${artifact} artifact before host entry`, async () => {
          const value = await retainedSchedule(operation);
          const failedSha256 = artifact === "source" ? value.definition.source.sha256 : overlayIdentity.sha256;
          if (fault === "missing") {
            await runtime.transaction(async (session) => {
              await session.query({ text: "SET LOCAL session_replication_role = replica" });
              await session.query({ text: "DELETE FROM bpmn_platform.exact_artifacts WHERE sha256 = $1", values: [failedSha256] });
            });
          } else {
            const corrupt = Buffer.from("corrupt retained bytes");
            await runtime.query({ text: "UPDATE bpmn_platform.exact_artifacts SET bytes = $1, byte_length = $2 WHERE sha256 = $3", values: [corrupt, corrupt.length, failedSha256] });
          }
          const recovery = new PostgresqlDefinitionScheduleRecoveryStep({ runtime, artifacts, host: value.host });
          const { cause, ...step } = settled(await recovery.prepare(scheduleKey(value.record)));
          assert.ok(cause?.error instanceof Error);
          assert.deepEqual(step, {
            kind: PostgresqlDefinitionsRecoveryStepKind.Fail,
            code: PostgresqlDefinitionsRecoveryFailureCode.MissingArtifact,
            evidence: PostgresqlDefinitionsRecoveryFailureEvidence.Artifact,
          });
          assert.deepEqual(value.calls, []);
          assert.deepEqual(await value.schedules.get(value.record.reference), value.before);
        });
      }
    }
    test(`Schedule ${operation} is undecided after an ordinary host exception and changes nothing`, async () => {
      const value = await retainedSchedule(operation);
      const unavailable = new Error(`${operation} host transport unavailable`);
      value.host[operation] = async (request) => {
        value.calls.push(operation);
        assert.deepEqual(request.sourceOverlay, { ...overlayIdentity, bytes: overlayBytes });
        throw unavailable;
      };
      const recovery = new PostgresqlDefinitionScheduleRecoveryStep({ runtime, artifacts, host: value.host });
      // An engine can be away for hours, so the loop asks after ever longer pauses and no more each second.
      const step = settled(await recovery.prepare(scheduleKey(value.record)));
      if (step.kind !== PostgresqlDefinitionsRecoveryStepKind.Undecided) assert.fail(step.kind);
      assert.deepEqual(step.cause, { error: unavailable });
      await runtime.transaction(step.apply);
      assert.deepEqual(value.calls, [operation]);
      assert.deepEqual(await value.schedules.get(value.record.reference), value.before);
    });
  }

  test("engine-registration recovery registers pending versions in order and records every answer only when applied", async () => {
    await resetDatabase(runtime);
    const first = await seedDefinition(runtime, artifacts);
    const second = await seedDefinition(runtime, artifacts);
    const definitions = new PostgresqlDefinitionRepository(runtime);
    const key = encodeDefinitionsRecoveryCandidateKey({
      family: DefinitionsRecoveryFamily.EngineRegistration,
      processId: first.processId,
    });
    const calls: number[] = [];
    let secondAnswer: "unavailable" | "undecided" | "unfit" | "refused" = "unavailable";
    const recovery = new PostgresqlEngineRegistrationRecoveryStep({
      runtime,
      artifacts,
      registrar: {
        recordedVersion: async () => null,
        registerDefinitionVersion: async (request) => {
          calls.push(request.version);
          if (request.version === first.version) {
            return { status: DefinitionRegistrationStatus.Registered, registered: { numbers: [{ processId: first.processId, version: 1 }], calls: [] } };
          }
          if (secondAnswer === "unavailable") throw new Error("engine transport unavailable");
          if (secondAnswer === "unfit") return { status: DefinitionRegistrationStatus.CalledUnfit, failure: { code: "host.call.options", evidence: "Deploy `Check` again." } };
          return secondAnswer === "undecided"
            ? { status: DefinitionRegistrationStatus.Undecided, failure: { code: "host.population.configurationConflict", evidence: "refused" } }
            : { status: DefinitionRegistrationStatus.Refused, failure: { code: "definition-host-unsupported", evidence: "refused" } };
        },
      },
    });
    const pending = async () => (await definitions.listPendingEngineRegistrations(first.processId)).map(({ version }) => version);

    // The first version's answer is recorded though the second gets none, and the process is taken up again for that one alone.
    await apply(runtime, await recovery.prepare(key));
    assert.deepEqual([calls, await pending()], [[1, 2], [2]]);
    for (const undecided of ["unavailable", "undecided"] as const) {
      secondAnswer = undecided;
      const step = settled(await recovery.prepare(key));
      assert.notEqual(step.cause, null, `${undecided}: an answer that leaves the version pending says why, too`);
      // Both can last for hours, so the version is asked for after ever longer pauses.
      if (step.kind !== PostgresqlDefinitionsRecoveryStepKind.Undecided) assert.fail(step.kind);
      await runtime.transaction(step.apply);
      assert.deepEqual(await pending(), [2]);
    }

    // Kept back by what it calls: the pause before the next question grows, and the operator is told the reason once.
    secondAnswer = "unfit";
    for (const isNews of [true, false]) {
      const kept = settled(await recovery.prepare(key));
      if (kept.kind !== PostgresqlDefinitionsRecoveryStepKind.Undecided) assert.fail(kept.kind);
      assert.equal(kept.cause?.error instanceof DiagnosedFailure ? kept.cause.error.diagnosis : null, isNews ? FailureDiagnosis.EngineCallsUnfit : null);
      await runtime.transaction(kept.apply);
      assert.deepEqual((await definitions.pendingProcesses()).map(({ version, refusal }) => [version, refusal]),
        [[2, { code: "host.call.options", evidence: "Deploy `Check` again." }]]);
    }

    secondAnswer = "refused";
    const step = await recovery.prepare(key);
    assert.deepEqual(calls, [1, 2, 2, 2, 2, 2, 2]);
    assert.deepEqual(await pending(), [2]);
    await apply(runtime, step);
    assert.deepEqual(await pending(), []);
    assert.deepEqual((await runtime.query({
      text: "SELECT version::integer AS version, state, refusal_code FROM bpmn_platform.definition_engine_registrations ORDER BY version",
    })).rows.map((row) => ({ ...row })), [
      { version: 1, state: "registered", refusal_code: null },
      { version: 2, state: "refused", refusal_code: "definition-host-unsupported" },
    ]);

    await apply(runtime, await recovery.prepare(key));
    assert.deepEqual(calls, [1, 2, 2, 2, 2, 2, 2]);
  });

  const listedMessageStarts = async () =>
    (await new PostgresqlDefinitionsRecoveryCandidateSource(runtime).listCandidateKeys(DefinitionsRecoveryFamily.MessageStart, 10))
      .map((key) => decodeDefinitionsRecoveryCandidateKey(DefinitionsRecoveryFamily.MessageStart, key))
      .map((candidate) => "publicationId" in candidate ? candidate.publicationId : assert.fail(candidate.family));

  registerMessageStartSentRowsContract("the shared platform", async () => {
    await resetDatabase(runtime);
    return {
      definition: await seedDefinition(runtime, artifacts),
      definitions: new PostgresqlDefinitionRepository(runtime),
      artifacts,
      publications: new PostgresqlMessageStartPublicationRepository(runtime),
      recover: async (publicationId, reader) => await recoverThroughWorker(runtime, artifacts, publicationId, reader),
      close: async () => undefined,
    };
  });

  test("Message Start recovery never redispatches and accepted repair performs zero host calls", async () => {
    await resetDatabase(runtime);
    const definition = await seedDefinition(runtime, artifacts);
    const publications = new PostgresqlMessageStartPublicationRepository(runtime);
    const confirmed = new PostgresqlConfirmedProcessInstanceRepository(runtime);
    const record = { ...messageRecord(definition, "message\u0000😀"), businessKey: "4711", startedBy: "anna😀" };
    await publications.reserve(record);
    let hostCalls = 0;
    let registryReadable = false;
    const recovery = new PostgresqlMessageStartRecoveryStep({
      runtime,
      artifacts,
      host: {
        ready: async (request) => {
          if (!registryReadable) throw new Error("the registry could not be read");
          assert.equal(
            new TextDecoder().decode(request.bytes),
            "lease-fenced recovery definition",
          );
          assert.equal(request.definition.processId, definition.processId);
          assert.deepEqual(request.expectedIntent, record.intent);
          assert.equal(request.businessKey, "4711");
          return {
            status: "ready",
            send: async () => {
              hostCalls += 1;
              return { status: "started" };
            },
          };
        },
        describe: async () => {
          hostCalls += 1;
          return { status: "matching" };
        },
      },
      definitions: new PostgresqlDefinitionRepository(runtime),
      identities: messageIdentities,
      locators: { canonicalLocator: (id) => `message:${id}` },
    });

    const unread = await recovery.prepare(messageKey(record.publicationId));
    assert.equal(unread.kind, PostgresqlDefinitionsRecoveryStepKind.Undecided);
    assert.equal((await publications.get(record.publicationId))?.state, "reserved");
    registryReadable = true;
    const dispatch = await recovery.prepare(messageKey(record.publicationId));
    assert.equal(hostCalls, 0);
    assert.equal((await publications.get(record.publicationId))?.state, "reserved");
    const started = await continueIntermediate(runtime, dispatch);
    assert.equal(hostCalls, 1);
    assert.equal((await publications.get(record.publicationId))?.state, "starting");
    assert.equal(await confirmed.get(record.identity.processInstanceId), null);
    assert.deepEqual(await listedMessageStarts(), [record.publicationId]);
    await apply(runtime, started);
    assert.equal((await publications.get(record.publicationId))?.state, "accepted");
    assert.equal((await confirmed.get(record.identity.processInstanceId))?.state, "confirmed");
    assert.deepEqual((await confirmed.get(record.identity.processInstanceId))?.starter, { person: "anna😀" });
    assert.deepEqual(await listedMessageStarts(), [], "the transaction that stores the confirmation takes the start off the list");
    assert.equal(
      await applyIntermediateFence(runtime, dispatch),
      PostgresqlDefinitionsRecoveryIntermediateResult.LeaseLost,
    );
    assert.equal(hostCalls, 1);

    await runtime.query({
      text: "DELETE FROM bpmn_platform.confirmed_process_instances WHERE process_instance_id = $1",
      values: [Buffer.from(record.identity.processInstanceId, "utf8")],
    });
    const beforeAcceptedRepair = hostCalls;
    let acceptedArtifactReads = 0;
    const acceptedRecovery = new PostgresqlMessageStartRecoveryStep({
      runtime,
      artifacts: {
        get: async () => {
          acceptedArtifactReads += 1;
          throw new Error("accepted recovery must not read artifacts");
        },
        put: async () => {
          throw new Error("accepted recovery must not write artifacts");
        },
      },
      host: {
        ready: async () => {
          throw new Error("accepted recovery must not start Product 1");
        },
        describe: async () => {
          throw new Error("accepted recovery must not describe Product 1");
        },
      },
      definitions: new PostgresqlDefinitionRepository(runtime),
      identities: messageIdentities,
      locators: { canonicalLocator: (id) => `message:${id}` },
    });
    const acceptedRepair = await acceptedRecovery.prepare(
      messageKey(record.publicationId),
    );
    assert.equal(hostCalls, beforeAcceptedRepair);
    assert.equal(acceptedArtifactReads, 0);
    assert.equal(await confirmed.get(record.identity.processInstanceId), null);
    await apply(runtime, acceptedRepair);
    assert.equal((await confirmed.get(record.identity.processInstanceId))?.state, "confirmed");

    const lostRecord = messageRecord(definition, "message-response-lost");
    await publications.reserve(lostRecord);
    let lostStarts = 0;
    let lostDescribes = 0;
    const lostRecovery = new PostgresqlMessageStartRecoveryStep({
      runtime,
      artifacts,
      host: {
        ready: async () => ({
          status: "ready",
          send: async () => {
            lostStarts += 1;
            throw new Error("accepted response was lost");
          },
        }),
        describe: async () => {
          lostDescribes += 1;
          return { status: "matching" };
        },
      },
      definitions: new PostgresqlDefinitionRepository(runtime),
      identities: messageIdentities,
      locators: { canonicalLocator: (id) => `message:${id}` },
    });
    const lostDispatch = await lostRecovery.prepare(
      messageKey(lostRecord.publicationId),
    );
    const unavailable = await continueIntermediate(runtime, lostDispatch);
    assert.equal(unavailable.kind, PostgresqlDefinitionsRecoveryStepKind.Undecided);
    assert.equal(lostStarts, 1);
    assert.equal(lostDescribes, 0);
    assert.equal((await publications.get(lostRecord.publicationId))?.state, "starting");
    const described = await lostRecovery.prepare(messageKey(lostRecord.publicationId));
    assert.equal(lostStarts, 1);
    assert.equal(lostDescribes, 1);
    await apply(runtime, described);
    assert.equal((await publications.get(lostRecord.publicationId))?.state, "accepted");
  });

  test("an accepted Message start leaves the list only once its confirmation is stored, whoever stored it", async () => {
    await resetDatabase(runtime);
    const definition = await seedDefinition(runtime, artifacts);
    const publications = new PostgresqlMessageStartPublicationRepository(runtime);
    const nobody = async () => assert.fail("neither the engine nor an artifact is asked");
    const recovery = new PostgresqlMessageStartRecoveryStep({
      runtime,
      artifacts: { get: nobody, put: nobody },
      host: { ready: nobody, describe: nobody },
      definitions: new PostgresqlDefinitionRepository(runtime),
      identities: messageIdentities,
      locators: { canonicalLocator: (id) => `message:${id}` },
    });
    const record = messageRecord(definition, "message\u0000😀");
    await publications.reserve(record);
    for (const state of ["starting", "accepted"] as const) await publications.compareAndSet((await publications.get(record.publicationId))!, state);
    // As the server stores it, which leaves the mark alone.
    const confirm = async () => {
      await new PostgresqlConfirmedProcessInstanceRepository(runtime).confirm(confirmedPublication(record.identity.processInstanceId, definition));
    };
    await confirm();
    assert.deepEqual(await listedMessageStarts(), [record.publicationId]);
    const seen = await recovery.prepare(messageKey(record.publicationId));
    await runtime.query({ text: "DELETE FROM bpmn_platform.confirmed_process_instances" });
    await apply(runtime, seen);
    assert.deepEqual(await listedMessageStarts(), [record.publicationId], "without a confirmation the mark cannot be set");
    await confirm();
    await apply(runtime, seen);
    assert.deepEqual(await listedMessageStarts(), []);
    assert.equal((await publications.get(record.publicationId))?.state, "accepted");
  });

  test("a start that takes the place of a marked one is on the list until its own confirmation is seen", async () => {
    await resetDatabase(runtime);
    const definition = await seedDefinition(runtime, artifacts);
    const publications = new PostgresqlMessageStartPublicationRepository(runtime);
    const record = messageRecord(definition, "message\u0000taken over");
    await publications.reserve(record);
    for (const state of ["starting", "accepted"] as const) await publications.compareAndSet((await publications.get(record.publicationId))!, state);
    await runtime.query({ text: "UPDATE bpmn_platform.message_start_publications SET confirmation_stored = true" });
    assert.deepEqual(await listedMessageStarts(), []);
    const held = { ...record, intent: { ...record.intent, intentSha256: "7".repeat(64) } };
    await assert.rejects(publications.takeOver((await publications.get(record.publicationId))!, held), /unaccepted publication/u);

    const failed = await publications.compareAndSet((await publications.get(record.publicationId))!, "integrityFailure");
    assert.equal((await publications.takeOver(failed!, held))?.state, "accepted");
    assert.deepEqual(await listedMessageStarts(), [record.publicationId]);
  });
}

function settled(
  step: PostgresqlDefinitionsRecoveryStepResult,
): Exclude<PostgresqlDefinitionsRecoveryStepResult, { kind: typeof PostgresqlDefinitionsRecoveryStepKind.Intermediate }> {
  return step.kind === PostgresqlDefinitionsRecoveryStepKind.Intermediate ? assert.fail("the step has not ended") : step;
}
