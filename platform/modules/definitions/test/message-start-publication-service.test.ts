import assert from "node:assert/strict";
import { mkdtemp, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { DatabaseSync } from "node:sqlite";
import { test } from "node:test";

import type {
  PutMessageStartPublicationRequest,
} from "@bpmn-lean/platform-contracts";
import type {
  DefinitionMessageStartHost,
} from "@bpmn-lean/platform-engine-gateway";
import { definitionProgramChangedCode, definitionUnregisteredCode } from "@bpmn-lean/platform-engine-gateway";
import {
  ConfirmedProcessInstancePublicationService,
  InMemoryConfirmedProcessInstanceRepository,
  MessageStartPublicationConflictError,
  MessageStartPublicationDeliveryUnavailableError,
  MessageStartPublicationIntegrityError,
  MessageStartPublicationService,
  MessageStartPublicationState,
  MessageStartPublicationProgramChangedError,
  MessageStartPublicationUnregisteredError,
  MessageStartPublicationUnderWayError,
  MessageStartPublicationValidationError,
  SqliteMessageStartPublicationRepository,
} from "@bpmn-lean/platform-definitions";
import type {
  ConfirmedProcessInstancePublication,
  ConfirmedProcessInstanceReservationResult,
  DefinitionMetadata,
  DefinitionRepository,
  ExactArtifactStore,
  MessageStartPublicationDescriptionResult,
  MessageStartPublicationHost,
  MessageStartPublicationHostRequest,
  MessageStartPublicationReadiness,
  MessageStartPublicationRepository,
} from "@bpmn-lean/platform-definitions";

type GatewayHostIsLifecycleCompatible = DefinitionMessageStartHost extends
  MessageStartPublicationHost ? true : false;

test("accepts the gateway Message Start host without widening its closed result", () => {
  const compatible: GatewayHostIsLifecycleCompatible = true;
  assert.equal(compatible, true);
});

test("an ambiguous missing description is durable and never redispatches after restart", async () => {
  await withDatabase(async ({ databaseFile, artifacts, definitions }) => {
    const host = new RecordingHost();
    host.startBehavior = "throw";
    host.descriptionStatus = "missing";

    const firstRepository = new SqliteMessageStartPublicationRepository(databaseFile);
    const firstService = service(firstRepository, host, artifacts, definitions);
    const first = await firstService.put("ambiguous", request());
    assert.equal(first.created, true);
    assert.equal(first.publication.status, "indeterminate");
    assert.equal(first.publication.instance, null);
    assert.equal(host.starts, 1);
    firstRepository.close();

    const reopenedRepository = new SqliteMessageStartPublicationRepository(databaseFile);
    const reopenedService = service(
      reopenedRepository,
      host,
      artifacts,
      definitions,
    );
    const retried = await reopenedService.put("ambiguous", request());
    assert.equal(retried.created, false);
    assert.equal(retried.publication.status, "indeterminate");
    assert.equal(host.starts, 1);
    assert.equal(host.describes, 2);
    reopenedRepository.close();
  });
});

test("a look at a publication whose request is under way is no answer that there is none, until that request ended without storing one", async () => {
  await withDatabase(async ({ databaseFile, artifacts, definitions }) => {
    const repository = new SqliteMessageStartPublicationRepository(databaseFile);
    const host = new RecordingHost();
    const sut = service(repository, host, artifacts, definitions);
    for (const [publicationId, registryReadable, afterwards] of [["kept", true, "accepted"], ["lost", false, undefined]] as const) {
      const reached = Promise.withResolvers<void>();
      const engine = Promise.withResolvers<void>();
      host.registryReadable = registryReadable;
      host.onReady = async () => { reached.resolve(); await engine.promise; };
      const asked = [sut.put(publicationId, request()), sut.put(publicationId, request())].map(async (put) => await put.then(({ publication }) => publication.status, () => undefined));
      await reached.promise;
      await assert.rejects(sut.get(publicationId), MessageStartPublicationUnderWayError);
      assert.equal(await sut.get("another"), null);
      engine.resolve();
      assert.deepEqual(await Promise.all(asked), [afterwards, afterwards]);
      assert.equal((await sut.get(publicationId))?.status, afterwards);
    }
    repository.close();
  });
});

test("a look that finds no publication while its request ends says that it was under way", async () => {
  await withDatabase(async ({ databaseFile, artifacts, definitions }) => {
    const repository = new SqliteMessageStartPublicationRepository(databaseFile);
    const looked = Promise.withResolvers<void>();
    let isLook = false;
    const slow = { ...forwarding(repository), get: async (publicationId: string) => {
      const found = await repository.get(publicationId);
      if (isLook) { isLook = false; await looked.promise; }
      return found;
    } };
    const host = new RecordingHost();
    const engine = Promise.withResolvers<void>();
    const reached = Promise.withResolvers<void>();
    host.onReady = async () => { reached.resolve(); await engine.promise; };
    const sut = service(slow, host, artifacts, definitions);
    const put = sut.put("raced", request());
    await reached.promise;
    isLook = true;
    const look = assert.rejects(sut.get("raced"), MessageStartPublicationUnderWayError);
    engine.resolve();
    assert.equal((await put).publication.status, "accepted");
    looked.resolve();
    await look;
    repository.close();
  });
});

test("accepted is the only state exposing the reserved semantic instance", async () => {
  await withDatabase(async ({ databaseFile, artifacts, definitions }) => {
    const repository = new SqliteMessageStartPublicationRepository(databaseFile);
    const host = new RecordingHost();
    let observedStarting = false;
    host.onStart = async () => {
      observedStarting = (await repository.get("accepted"))?.state ===
        MessageStartPublicationState.Starting;
    };
    const capture = publicationCapture();
    const sut = service(repository, host, artifacts, definitions, capture);

    const first = await sut.put("accepted", request());
    const retried = await sut.put("accepted", request());

    assert.equal(observedStarting, true);
    assert.equal(host.starts, 1);
    assert.equal(first.created, true);
    assert.equal(first.publication.status, "accepted");
    assert.equal(first.publication.instance?.processInstanceId, "instance:accepted");
    assert.deepEqual(retried.publication, first.publication);
    assert.equal(retried.created, false);
    assert.deepEqual(capture.canonicalInputs, [
      "instance:accepted",
      "instance:accepted",
    ]);
    assert.deepEqual(capture.confirmedPublications, [{
      instance: {
        processInstanceId: "instance:accepted",
        definition: definition(),
      },
      locator: "canonical-locator:instance%3Aaccepted",
    }]);
    assert.doesNotMatch(
      JSON.stringify(capture.confirmedPublications),
      /private-workflow/u,
    );

    const hostCalls = host.prepares + host.starts + host.describes;
    await sut.reconcilePublication("accepted");
    assert.equal(host.prepares + host.starts + host.describes, hostCalls);
    assert.equal(capture.confirmedPublications.length, 1);
    repository.close();
  });
});

test("restart republishes a stored accepted Message Start after confirmation persistence failed", async () => {
  await withDatabase(async ({ databaseFile, artifacts, definitions }) => {
    const host = new RecordingHost();
    const confirmed = new FailFirstConfirmationRepository();
    const capture = publicationCapture();
    const firstRepository = new SqliteMessageStartPublicationRepository(databaseFile);
    const first = service(
      firstRepository,
      host,
      artifacts,
      definitions,
      capture,
      confirmed,
    );

    await assert.rejects(
      first.put("accepted-recovery", request()),
      /injected confirmation failure/u,
    );
    assert.equal(
      (await firstRepository.get("accepted-recovery"))?.state,
      MessageStartPublicationState.Accepted,
    );
    firstRepository.close();

    const reopenedRepository = new SqliteMessageStartPublicationRepository(databaseFile);
    const unavailable = unavailableAcceptedRecoveryDependencies();
    try {
      await service(
        reopenedRepository,
        unavailable.host,
        unavailable.artifacts,
        unavailable.definitions,
        capture,
        confirmed,
      ).reconcileAll({ reportFailure: assert.ifError });
      assert.deepEqual(unavailable.calls, {
        prepare: 0,
        artifactGet: 0,
        definitionGet: 0,
      });
      assert.deepEqual(capture.confirmedPublications, [{
        instance: {
          processInstanceId: "instance:accepted-recovery",
          definition: definition(),
        },
        locator: "canonical-locator:instance%3Aaccepted-recovery",
      }]);
    } finally {
      reopenedRepository.close();
    }
  });
});

test("snapshots exact host input again after asynchronous preparation", async () => {
  await withDatabase(async ({ databaseFile, artifacts, definitions }) => {
    const repository = new SqliteMessageStartPublicationRepository(databaseFile);
    const host = new RecordingHost();
    host.mutatePreparationRequest = true;
    const sut = service(repository, host, artifacts, definitions);

    await sut.put("snapshot", request());

    assert.equal(host.startedRequest?.bytes[0], 1);
    assert.equal(host.startedRequest?.definition.source.id, "message-source");
    const channel = host.startedRequest?.messageStart.channel;
    assert.equal(channel?.kind === "operationMessage" && channel.interfaceOperationId, "SubmitOrder");
    repository.close();
  });
});

test("changed target reuse conflicts without changing or redispatching the accepted row", async () => {
  await withDatabase(async ({ databaseFile, artifacts, definitions }) => {
    const repository = new SqliteMessageStartPublicationRepository(databaseFile);
    const host = new RecordingHost();
    const sut = service(repository, host, artifacts, definitions);
    await sut.put("conflict", request());
    const changed: PutMessageStartPublicationRequest = {
      ...request(),
      messageStart: {
        ...messageStart(),
        channel: {
          ...messageStart().channel,
          interfaceOperationId: "ChangedOperation",
        },
      },
    };

    await assert.rejects(
      () => sut.put("conflict", changed),
      (error: unknown) => error instanceof MessageStartPublicationConflictError,
    );
    assert.equal(
      (await repository.get("conflict"))?.state,
      MessageStartPublicationState.Accepted,
    );
    assert.equal(host.starts, 1);
    repository.close();
  });
});

test("the business key goes to the engine, to the row and to Operate, and a repeat with another one or without it is a conflict", async () => {
  await withDatabase(async ({ databaseFile, artifacts, definitions }) => {
    const host = new RecordingHost();
    const capture = publicationCapture();
    const named = { ...request(), businessKey: "4711" };
    const first = new SqliteMessageStartPublicationRepository(databaseFile);
    assert.equal((await service(first, host, artifacts, definitions, capture).put("order", named)).created, true);
    assert.equal(host.startedRequest?.businessKey, "4711");
    assert.equal((await first.get("order"))?.businessKey, "4711");
    assert.deepEqual(capture.operateKeys, ["4711"]);
    first.close();

    const reopened = new SqliteMessageStartPublicationRepository(databaseFile);
    const sut = service(reopened, host, artifacts, definitions, capture);
    assert.equal((await sut.put("order", named)).created, false);
    for (const changed of [request(), { ...request(), businessKey: "4712" }]) {
      await assert.rejects(() => sut.put("order", changed), MessageStartPublicationConflictError);
    }
    await sut.put("without", request());
    assert.equal(Object.hasOwn(host.startedRequest ?? {}, "businessKey"), false);
    assert.equal(Object.hasOwn(await reopened.get("without") ?? {}, "businessKey"), false);
    await assert.rejects(() => sut.put("without", named), MessageStartPublicationConflictError);
    assert.deepEqual([(await reopened.get("without"))?.state, host.starts], [MessageStartPublicationState.Accepted, 2]);
    reopened.close();
  });
});

test("a Message start keeps who sent it, hands that on with the instance, and its repeat is that person's alone", async () => {
  await withDatabase(async ({ databaseFile, artifacts, definitions }) => {
    const host = new RecordingHost();
    const repository = new SqliteMessageStartPublicationRepository(databaseFile);
    const confirmed = new InMemoryConfirmedProcessInstanceRepository();
    const sut = service(repository, host, artifacts, definitions, publicationCapture(), confirmed);
    const other = { name: "MessageStartPublicationConflictError", held: "otherPerson" };
    const changed = { ...request(), businessKey: "4711" };
    assert.equal((await sut.put("order", request(), "anna")).created, true);
    assert.deepEqual([(await repository.get("order"))?.startedBy, (await confirmed.get("instance:order"))?.starter], ["anna", { person: "anna" }]);
    assert.equal((await sut.put("order", request(), "anna")).created, false);
    for (const asked of [request(), changed]) await assert.rejects(() => sut.put("order", asked, "carl"), other);
    await assert.rejects(() => sut.put("order", changed, "anna"), { ...other, held: "otherStart" });

    // One from before this was stored is answered to whoever repeats it, and keeps that nobody is known.
    await sut.put("earlier", request());
    for (const person of ["anna", "carl"]) assert.equal((await sut.put("earlier", request(), person)).created, false);
    assert.deepEqual([(await repository.get("earlier"))?.startedBy, (await confirmed.get("instance:earlier"))?.starter], [undefined, undefined]);

    // One whose row was lost is met in the engine: whoever repeats it first is not its starter.
    host.startBehavior = "found";
    assert.equal((await sut.put("lost", request(), "carl")).publication.status, "accepted");
    assert.deepEqual([(await repository.get("lost"))?.startedBy, (await confirmed.get("instance:lost"))?.starter], [undefined, undefined]);
    assert.equal((await sut.put("lost", request(), "anna")).created, false);
    host.startBehavior = "started";

    const race = await Promise.allSettled(["anna", "carl"].map(async (person) => await sut.put("race", request(), person)));
    assert.deepEqual(race.map(({ status }) => status).sort(), ["fulfilled", "rejected"]);
    assert.equal((race.find(({ status }) => status === "rejected") as PromiseRejectedResult).reason.held, "otherPerson");
    assert.equal(host.starts, 4);
    repository.close();
  });
});

test("also while a Message start is open, or after it failed here though the engine has it, another person is told that it is not theirs", async () => {
  await withDatabase(async ({ databaseFile, artifacts, definitions }) => {
    const host = new RecordingHost();
    const repository = new SqliteMessageStartPublicationRepository(databaseFile);
    const confirmed = new InMemoryConfirmedProcessInstanceRepository();
    const sut = service(repository, host, artifacts, definitions, publicationCapture(), confirmed);
    await sut.put("sample", request());
    const { state: _state, ...sample } = (await repository.get("sample"))!;
    const held = async (publicationId: string, digest: string, state: "indeterminate" | "integrityFailure") => {
      const identity = { processInstanceId: `instance:${publicationId}`, commandId: `command:${publicationId}`, workflowId: expectedWorkflowId(`instance:${publicationId}`) };
      const { record } = await repository.reserve({ ...sample, publicationId, identity, intent: { ...sample.intent, intentSha256: digest.repeat(64) }, startedBy: "anna" });
      const starting = await repository.compareAndSet(record, "starting");
      await repository.compareAndSet(starting!, state);
    };
    const refused = { name: "MessageStartPublicationConflictError", held: "otherPerson" };
    await held("open", "1", "indeterminate");
    for (const description of ["missing", "divergent"] as const) {
      host.descriptionStatus = description;
      await assert.rejects(() => sut.put("open", { ...request(), businessKey: "4711" }, "carl"), refused, description);
      await assert.rejects(() => sut.put("open", request(), "carl"), refused, description);
    }
    host.descriptionStatus = "matching";
    await held("same", "1", "integrityFailure");
    await assert.rejects(() => sut.put("same", request(), "carl"), refused);
    assert.deepEqual([(await repository.get("same"))?.state, (await confirmed.get("instance:same"))?.starter], ["accepted", { person: "anna" }]);
    // What failed there was another start, so the one that the engine has is nobody's that the platform knows.
    await held("wrong", "3", "integrityFailure");
    assert.equal((await sut.put("wrong", request(), "carl")).created, false);
    assert.deepEqual([(await repository.get("wrong"))?.startedBy, (await confirmed.get("instance:wrong"))?.starter], [undefined, undefined]);
    assert.equal(host.starts, 1);
    repository.close();
  });
});

test("a Message start left reserved is sent later with the key it was stored with", async () => {
  await withDatabase(async ({ databaseFile, artifacts, definitions }) => {
    const host = new RecordingHost();
    const repository = new SqliteMessageStartPublicationRepository(databaseFile);
    const stored = service({ ...forwarding(repository), compareAndSet: async () => { throw new Error("the platform stops here"); } }, host, artifacts, definitions);
    await assert.rejects(() => stored.put("order", { ...request(), businessKey: "4711" }), /stops here/u);
    assert.equal(host.starts, 0);
    await service(repository, host, artifacts, definitions).reconcilePublication("order");
    assert.deepEqual([host.starts, host.startedRequest?.businessKey], [1, "4711"]);
    repository.close();
  });
});

test("revalidation turns private drift in an accepted row into a stable integrity tombstone", async () => {
  await withDatabase(async ({ databaseFile, artifacts, definitions }) => {
    const firstRepository = new SqliteMessageStartPublicationRepository(databaseFile);
    await service(firstRepository, new RecordingHost(), artifacts, definitions)
      .put("drift", request());
    firstRepository.close();

    const database = new DatabaseSync(databaseFile);
    database.prepare(`
      UPDATE message_start_publications
      SET command_id = 'drifted-private-command'
      WHERE publication_id = 'drift'
    `).run();
    database.close();

    const repository = new SqliteMessageStartPublicationRepository(databaseFile);
    const sut = service(repository, new RecordingHost(), artifacts, definitions);
    await assert.rejects(
      () => sut.get("drift"),
      (error: unknown) => error instanceof MessageStartPublicationIntegrityError,
    );
    assert.equal(
      (await repository.get("drift"))?.state,
      MessageStartPublicationState.IntegrityFailure,
    );
    await assert.rejects(
      () => sut.get("drift"),
      (error: unknown) => error instanceof MessageStartPublicationIntegrityError,
    );
    repository.close();
  });
});

test("pre-SDK constructor failure persists integrityFailure with zero Workflow calls", async () => {
  await withDatabase(async ({ databaseFile, artifacts, definitions }) => {
    const repository = new SqliteMessageStartPublicationRepository(databaseFile);
    const host = new RecordingHost();
    host.startBehavior = "integrityFailure";
    const sut = service(repository, host, artifacts, definitions);

    await assert.rejects(
      () => sut.put("constructor-failure", request()),
      (error: unknown) => error instanceof MessageStartPublicationIntegrityError,
    );
    assert.equal(host.sdkStarts, 0);
    assert.equal(
      (await repository.get("constructor-failure"))?.state,
      MessageStartPublicationState.IntegrityFailure,
    );
    repository.close();
  });
});

test("describe infrastructure failure preserves starting and returns an unavailable error", async () => {
  await withDatabase(async ({ databaseFile, artifacts, definitions }) => {
    const repository = new SqliteMessageStartPublicationRepository(databaseFile);
    const host = new RecordingHost();
    host.startBehavior = "throw";
    host.descriptionStatus = "unavailable";
    const sut = service(repository, host, artifacts, definitions);

    await assert.rejects(
      () => sut.put("unavailable", request()),
      (error: unknown) =>
        error instanceof MessageStartPublicationDeliveryUnavailableError,
    );
    assert.equal(
      (await repository.get("unavailable"))?.state,
      MessageStartPublicationState.Starting,
    );
    assert.equal(host.starts, 1);
    repository.close();
  });
});

test("a lost response over an undecided Message start stays pending, and the kernel's refusal is never accepted", async () => {
  await withDatabase(async ({ databaseFile, artifacts, definitions }) => {
    const repository = new SqliteMessageStartPublicationRepository(databaseFile);
    const host = new RecordingHost();
    host.startBehavior = "throw";
    host.descriptionStatus = "pending";
    const capture = publicationCapture();
    const sut = service(repository, host, artifacts, definitions, capture);

    const undecided = await sut.put("undecided", request());
    assert.equal(undecided.publication.status, "pending");
    assert.equal(undecided.publication.instance, null);
    assert.equal((await repository.get("undecided"))?.state, MessageStartPublicationState.Starting);
    assert.deepEqual(capture.failures.map(String), ["Error: possibly transmitted"]);

    host.descriptionStatus = "notCommitted";
    await assert.rejects(
      () => sut.reconcilePublication("undecided"),
      { name: "MessageStartPublicationRefusedError" },
    );
    assert.equal((await repository.get("undecided"))?.state, MessageStartPublicationState.IntegrityFailure);
    const told = await sut.get("undecided");
    assert.ok(told?.status === "refused" && told.refusal === null);
    assert.equal(host.starts, 1);
    assert.deepEqual(capture.confirmedPublications, []);
    repository.close();
  });
});

test("a Message start the engine keeps failing at stays pending and is accepted once the engine goes on", async () => {
  await withDatabase(async ({ databaseFile, artifacts, definitions }) => {
    const repository = new SqliteMessageStartPublicationRepository(databaseFile);
    const host = new RecordingHost();
    host.startBehavior = "throw";
    host.descriptionStatus = "failing";
    const sut = service(repository, host, artifacts, definitions);
    for (const _ of ["first", "repeated"]) {
      const { publication } = await sut.put("failing", request());
      assert.deepEqual([publication.status, publication.instance], ["pending", null]);
      assert.equal((await repository.get("failing"))?.state, MessageStartPublicationState.Starting);
    }
    host.descriptionStatus = "matching";
    assert.equal((await sut.put("failing", request())).publication.status, "accepted");
    assert.equal(host.starts, 1);
    repository.close();
  });
});

test("a publication of a version that compiles to another program than the registered one reserves nothing", async () => {
  await withDatabase(async ({ databaseFile, artifacts, definitions }) => {
    const repository = new SqliteMessageStartPublicationRepository(databaseFile);
    const host = new RecordingHost();
    host.refusal = { status: "rejected", failure: { code: definitionProgramChangedCode, evidence: "refused" } };
    const sut = service(repository, host, artifacts, definitions);
    await assert.rejects(sut.put("changed", request()), MessageStartPublicationProgramChangedError);
    host.refusal = { status: "integrityFailure", failure: { code: "drift", evidence: "refused" } };
    await assert.rejects(sut.put("changed", request()), MessageStartPublicationIntegrityError);
    host.refusal = { status: "undecided", failure: { code: "host.requirements", evidence: "refused" } };
    await assert.rejects(sut.put("changed", request()), MessageStartPublicationValidationError);
    assert.equal(await repository.get("changed"), null);
    assert.equal(host.starts, 0);
    repository.close();
  });
});

test("a publication before its version is registered reserves nothing, and the same identity starts once it is registered", async () => {
  await withDatabase(async ({ databaseFile, artifacts, definitions }) => {
    const repository = new SqliteMessageStartPublicationRepository(databaseFile);
    const host = new RecordingHost();
    const unregistered = { status: "undecided", failure: { code: definitionUnregisteredCode, evidence: "refused" } } as const;
    host.refusal = unregistered;
    const sut = service(repository, host, artifacts, definitions);

    await assert.rejects(sut.put("early", request()), MessageStartPublicationUnregisteredError);
    assert.equal(await repository.get("early"), null);
    assert.equal(host.starts, 0);

    host.refusal = null;
    assert.equal((await sut.put("early", request())).publication.status, "accepted");

    // A stored publication is judged by its own start, so reading it asks nothing of the registration.
    host.refusal = unregistered;
    assert.equal((await sut.get("early"))?.status, "accepted");
    assert.equal((await sut.put("early", request())).publication.status, "accepted");
    repository.close();
  });
});

test("a stored row that cannot be recovered is reported, and the start recovers the others", async () => {
  await withDatabase(async ({ databaseFile, artifacts, definitions }) => {
    const repository = new CrashAfterReservationRepository(databaseFile);
    const host = new RecordingHost();
    const sut = service(repository, host, artifacts, definitions);
    for (const id of ["a", "b"]) await assert.rejects(sut.put(id, request()), /simulated crash/u);
    let read = 0;
    const { ready } = host;
    host.ready = async (request) => {
      if (++read === 1) throw new Error("the registry could not be read");
      return await ready.call(host, request);
    };
    const failures: unknown[] = [];
    await sut.reconcileAll({ reportFailure: (error) => failures.push(error) });
    assert.match(String(failures), /the registry could not be read/u);
    assert.deepEqual([(await repository.get("a"))?.state, (await repository.get("b"))?.state], ["reserved", "accepted"]);
    repository.close();
  });
});

test("a reserved publication whose registration cannot be read is not dispatched, and a later reading starts it", async () => {
  await withDatabase(async ({ databaseFile, artifacts, definitions }) => {
    const repository = new CrashAfterReservationRepository(databaseFile);
    const host = new RecordingHost();
    const sut = service(repository, host, artifacts, definitions);
    await assert.rejects(sut.put("unsent", request()), /simulated crash after the reservation/u);

    host.registryReadable = false;
    await assert.rejects(sut.get("unsent"), /the registry could not be read/u);
    assert.equal((await repository.get("unsent"))?.state, MessageStartPublicationState.Reserved);
    assert.equal(host.starts, 0);

    host.registryReadable = true;
    assert.equal((await sut.get("unsent"))?.status, "accepted");
    assert.equal(host.starts, 1);
    repository.close();
  });
});

class CrashAfterReservationRepository extends SqliteMessageStartPublicationRepository {
  override async reserve(...reservation: Parameters<SqliteMessageStartPublicationRepository["reserve"]>): Promise<never> {
    await super.reserve(...reservation);
    throw new Error("simulated crash after the reservation");
  }
}

class RecordingHost implements MessageStartPublicationHost {
  refusal: Exclude<MessageStartPublicationReadiness, Readonly<{ status: "ready" }>> | null = null;
  registryReadable = true;
  prepares = 0;
  starts = 0;
  sdkStarts = 0;
  describes = 0;
  startBehavior: "started" | "found" | "throw" | "integrityFailure" = "started";
  descriptionStatus: MessageStartPublicationDescriptionResult["status"] = "matching";
  onStart: (() => Promise<void>) | null = null;
  onReady: (() => Promise<void>) | null = null;
  mutatePreparationRequest = false;
  startedRequest: MessageStartPublicationHostRequest | null = null;

  async prepare(request: MessageStartPublicationHostRequest) {
    this.prepares += 1;
    if (this.mutatePreparationRequest) {
      request.bytes.fill(9);
      Object.assign(request.definition.source, { id: "mutated-source" });
      Object.assign(request.messageStart.channel, {
        interfaceOperationId: "MutatedOperation",
      });
    }
    return {
      status: "admitted" as const,
      intent: {
        protocol: "message-start-v1",
        intentSha256: request.workflowId === expectedWorkflowId(request.processInstanceId)
          ? "1".repeat(64)
          : "2".repeat(64),
      },
    };
  }

  async ready(request: MessageStartPublicationHostRequest): Promise<MessageStartPublicationReadiness> {
    await this.onReady?.();
    if (!this.registryReadable) throw new Error("the registry could not be read");
    return this.refusal === null
      ? { status: "ready", send: async () => await this.#send(request) }
      : { ...this.refusal, failure: { ...this.refusal.failure } };
  }

  async #send(request: MessageStartPublicationHostRequest) {
    this.starts += 1;
    this.startedRequest = request;
    await this.onStart?.();
    switch (this.startBehavior) {
      case "started":
        this.sdkStarts += 1;
        return { status: "started" as const };
      case "found":
        return { status: "started" as const, found: true as const };
      case "integrityFailure":
        return { status: "integrityFailure" as const, evidence: "constructor failed" };
      case "throw":
        this.sdkStarts += 1;
        throw new Error("possibly transmitted");
      default:
        return assertNever(this.startBehavior);
    }
  }

  async describe() {
    this.describes += 1;
    return { status: this.descriptionStatus };
  }
}

function forwarding(repository: SqliteMessageStartPublicationRepository): MessageStartPublicationRepository {
  return {
    reserve: async (record) => await repository.reserve(record),
    get: async (publicationId) => await repository.get(publicationId),
    listForReconciliation: async (reportUnreadable) => await repository.listForReconciliation(reportUnreadable),
    compareAndSet: async (judged, next) => await repository.compareAndSet(judged, next),
    takeOver: async (judged, held) => await repository.takeOver(judged, held),
  };
}

function service(
  publications: MessageStartPublicationRepository,
  host: MessageStartPublicationHost,
  artifacts: ExactArtifactStore,
  definitions: DefinitionRepository,
  capture = publicationCapture(),
  confirmedRepository = new InMemoryConfirmedProcessInstanceRepository(),
): MessageStartPublicationService {
  const confirmedInstances = new ConfirmedProcessInstancePublicationService({
    reportFailure: () => undefined,
    repository: confirmedRepository,
    operate: { recordConfirmedProcessInstance: async ({ businessKey }) => { capture.operateKeys.push(businessKey ?? null); } },
    work: {
      recordConfirmedProcessInstance: async (publication) => {
        capture.confirmedPublications.push(structuredClone(publication));
      },
    },
  });
  return new MessageStartPublicationService({
    reportFailure: (error) => {
      capture.failures.push(error);
      throw new Error("no publication may depend on its report");
    },
    publications,
    host,
    artifacts,
    definitions,
    identities: {
      processInstanceId: (publicationId) => `instance:${publicationId}`,
      commandId: (publicationId) => `command:${publicationId}`,
      workflowId: expectedWorkflowId,
    },
    confirmedInstances,
    locators: {
      canonicalLocator: (processInstanceId) => {
        capture.canonicalInputs.push(processInstanceId);
        return `canonical-locator:${encodeURIComponent(processInstanceId)}`;
      },
    },
  });
}

class FailFirstConfirmationRepository extends InMemoryConfirmedProcessInstanceRepository {
  #fail = true;

  override async confirm(
    publication: ConfirmedProcessInstancePublication,
  ): Promise<ConfirmedProcessInstanceReservationResult> {
    if (this.#fail) {
      this.#fail = false;
      throw new Error("injected confirmation failure");
    }
    return await super.confirm(publication);
  }
}

function unavailableAcceptedRecoveryDependencies() {
  const calls = { prepare: 0, artifactGet: 0, definitionGet: 0 };
  const host: MessageStartPublicationHost = {
    prepare: async () => {
      calls.prepare += 1;
      throw new Error("accepted recovery must not prepare through Product 1");
    },
    ready: async () => {
      throw new Error("accepted recovery must not start through Product 1");
    },
    describe: async () => {
      throw new Error("accepted recovery must not describe through Product 1");
    },
  };
  const artifacts: ExactArtifactStore = {
    put: async () => {
      throw new Error("accepted recovery must not write artifacts");
    },
    get: async () => {
      calls.artifactGet += 1;
      throw new Error("accepted recovery must not read artifacts");
    },
  };
  const definitions: DefinitionRepository = {
    allocateNext: async () => {
      throw new Error("accepted recovery must not allocate definitions");
    },
    listLatest: async () => {
      throw new Error("accepted recovery must not list definitions");
    },
    decisionFiles: async () => [], decisionsElsewhere: async () => [], listVersions: async () => {
      throw new Error("accepted recovery must not list versions");
    },
    get: async () => {
      calls.definitionGet += 1;
      throw new Error("accepted recovery must not read definitions");
    },
  };
  return { calls, host, artifacts, definitions };
}

function expectedWorkflowId(processInstanceId: string): string {
  return `private-workflow:${processInstanceId}`;
}

function publicationCapture() {
  return {
    canonicalInputs: [] as string[],
    failures: [] as unknown[],
    operateKeys: [] as (string | null)[],
    confirmedPublications: [] as Array<Readonly<{
      instance: Readonly<{
        processInstanceId: string;
        definition: DefinitionMetadata;
      }>;
      locator: string;
    }>>,
  };
}

async function withDatabase(
  run: (fixture: Readonly<{
    databaseFile: string;
    artifacts: ExactArtifactStore;
    definitions: DefinitionRepository;
  }>) => Promise<void>,
): Promise<void> {
  const root = await mkdtemp(join(tmpdir(), "bpmn-lean-publication-service-"));
  const databaseFile = join(root, "definitions.sqlite");
  const stored = definition();
  const bytes = Uint8Array.from({ length: stored.source.byteLength }, () => 1);
  const artifacts: ExactArtifactStore = {
    put: async () => ({ status: "stored" }),
    get: async (sha256) => sha256 === stored.source.sha256
      ? Uint8Array.from(bytes)
      : null,
  };
  const definitions: DefinitionRepository = {
    allocateNext: async () => stored,
    listLatest: async () => [stored],
    decisionFiles: async () => [], decisionsElsewhere: async () => [], listVersions: async () => [stored],
    get: async (reference) =>
      reference.processId === stored.processId &&
        reference.version === stored.version
        ? structuredClone(stored)
        : null,
  };
  try {
    await run({
      databaseFile,
      artifacts,
      definitions,
    });
  } finally {
    await rm(root, { recursive: true, force: true });
  }
}

function definition(): DefinitionMetadata {
  return {
    processId: "Process_Message",
    version: 1,
    source: {
      kind: "bpmnSource",
      id: "message-source",
      sha256: "a".repeat(64),
      byteLength: 22,
      declaredEncoding: null,
      decodedAs: "UTF-8",
    },
    semanticProfile: "message-start-profile",
    startCapabilities: {
      messageStarts: [messageStart()],
      timerStarts: [],
    },
    sourceOverlay: null,
  };
}

function request(): PutMessageStartPublicationRequest {
  return {
    definition: { processId: "Process_Message", version: 1 },
    messageStart: messageStart(),
  };
}

function messageStart() {
  return {
    startEventId: "MessageStart",
    channel: {
      kind: "operationMessage" as const,
      interfaceId: "Orders",
      interfaceOperationId: "SubmitOrder",
      messageId: "OrderSubmitted",
    },
  };
}

function assertNever(value: never): never {
  throw new TypeError(`Unsupported test variant: ${String(value)}`);
}
