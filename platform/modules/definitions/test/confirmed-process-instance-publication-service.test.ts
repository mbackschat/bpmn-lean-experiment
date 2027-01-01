import assert from "node:assert/strict";
import { mkdtemp, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { DatabaseSync } from "node:sqlite";
import { test } from "node:test";

import {
  ConfirmedProcessInstancePublicationService,
  ConfirmedProcessInstanceState,
  InMemoryConfirmedProcessInstanceRepository,
  SqliteConfirmedProcessInstanceRepository,
} from "@bpmn-lean/platform-definitions";
import type {
  ConfirmedProcessInstancePublication,
  ConfirmedProcessInstanceRecord,
  ConfirmedProcessInstanceState as ConfirmedProcessInstanceStateValue,
  DirectProcessInstanceDescription,
} from "@bpmn-lean/platform-definitions";
import { readyStart } from "./support/direct-start-host.ts";
import { judgedIn } from "./support/judged-row.ts";

const publication = {
  instance: {
    processInstanceId: "instance-1",
    definition: {
      processId: "Review_Process",
      version: 1,
      source: {
        kind: "bpmnSource" as const,
        id: "review.bpmn",
        sha256: "3".repeat(64),
        byteLength: 42,
        declaredEncoding: null,
        decodedAs: "UTF-8" as const,
      },
      semanticProfile: "profile-1",
      startCapabilities: { messageStarts: [], timerStarts: [] },
      sourceOverlay: null,
    },
  },
  locator: "bpmn-process-work-v1:private-address",
};
const emptyStartCommandBytes = new TextEncoder().encode('{"initialVariables":[]}');

test("retains subscriber acknowledgements and retries only missing delivery", async () => {
  const repository = new InMemoryConfirmedProcessInstanceRepository();
  const operate: ConfirmedProcessInstancePublication[] = [];
  const work: ConfirmedProcessInstancePublication[] = [];
  let failWork = true;
  const service = new ConfirmedProcessInstancePublicationService({
    reportFailure: () => undefined,
    repository,
    operate: {
      recordConfirmedProcessInstance: async (confirmed) => {
        operate.push(structuredClone(confirmed));
      },
    },
    work: {
      recordConfirmedProcessInstance: async (confirmed) => {
        work.push(structuredClone(confirmed));
        if (failWork) {
          failWork = false;
          throw new Error("work delivery failed");
        }
      },
    },
  });

  await assert.rejects(service.publishConfirmed(publication, undefined), /work delivery failed/u);
  const result = await service.publishConfirmed(publication, undefined);

  assert.deepEqual(result, publication.instance);
  assert.deepEqual(operate, [publication]);
  assert.deepEqual(work, [publication, publication]);
  assert.deepEqual(await repository.get("instance-1"), {
    ...publication,
    intent: null,
    startCommandBytes: null,
    state: ConfirmedProcessInstanceState.Confirmed,
    operatePending: false,
    workPending: false,
  });
});

test("single-item delivery re-reads one exact registration", async () => {
  const repository = new InMemoryConfirmedProcessInstanceRepository();
  const delivered: string[] = [];
  const other = {
    ...structuredClone(publication),
    instance: {
      ...structuredClone(publication.instance),
      processInstanceId: "instance-2",
    },
  };
  await repository.confirm(publication);
  await repository.confirm(other);
  const service = new ConfirmedProcessInstancePublicationService({
    reportFailure: () => undefined,
    repository,
    operate: {
      recordConfirmedProcessInstance: async ({ instance }) => {
        delivered.push(`operate:${instance.processInstanceId}`);
      },
    },
    work: {
      recordConfirmedProcessInstance: async ({ instance }) => {
        delivered.push(`work:${instance.processInstanceId}`);
      },
    },
  });

  await service.reconcileDelivery(publication.instance.processInstanceId);

  assert.deepEqual(delivered, ["operate:instance-1", "work:instance-1"]);
  assert.equal((await repository.get("instance-1"))?.operatePending, false);
  assert.equal((await repository.get("instance-2"))?.operatePending, true);
});

test("in-memory direct records snapshot, compare, and CAS exact command bytes", async () => {
  const repository = new InMemoryConfirmedProcessInstanceRepository();
  const originalText = '{"initialVariables":[{"name":"items","value":{"kind":"stringList","value":["a","b"]}}]}';
  const callerBytes = new TextEncoder().encode(originalText);
  const direct = {
    ...publication,
    intent: {
      protocol: "bpmn-direct-start-v1",
      intentSha256: "3".repeat(64),
    },
    startCommandBytes: callerBytes,
  };

  const reserved = await repository.reserveDirect(direct);
  callerBytes.fill(0);
  reserved.record.startCommandBytes!.fill(0);
  assert.equal(
    new TextDecoder().decode(
      (await repository.get(publication.instance.processInstanceId))!.startCommandBytes!,
    ),
    originalText,
  );
  assert.equal((await repository.reserveDirect({
    ...direct,
    startCommandBytes: new TextEncoder().encode(originalText),
  })).inserted, false);
  await assert.rejects(
    repository.reserveDirect({
      ...direct,
      startCommandBytes: new TextEncoder().encode(
        '{"initialVariables":[{"name":"items","value":{"kind":"stringList","value":["changed"]}}]}',
      ),
    }),
    /integrity/u,
  );

  const starting = await repository.compareAndSetState(
    await judgedIn(ConfirmedProcessInstanceState.Reserved, repository.get(publication.instance.processInstanceId)),
    ConfirmedProcessInstanceState.Starting,
  );
  starting!.startCommandBytes!.fill(0);
  assert.equal(
    new TextDecoder().decode(
      (await repository.get(publication.instance.processInstanceId))!.startCommandBytes!,
    ),
    originalText,
  );
});

test("never redispatches a direct start after ambiguous transmission", async () => {
  const repository = new InMemoryConfirmedProcessInstanceRepository();
  let starts = 0;
  let matching = false;
  const service = new ConfirmedProcessInstancePublicationService({
    reportFailure: () => undefined,
    repository,
    operate: { recordConfirmedProcessInstance: async () => undefined },
    work: { recordConfirmedProcessInstance: async () => undefined },
  });
  const direct = {
    ...publication,
    intent: {
      protocol: "bpmn-direct-start-v1",
      intentSha256: "4".repeat(64),
    },
    startCommandBytes: Uint8Array.from(emptyStartCommandBytes),
  };
  const host = {
    ready: readyStart(async () => {
      starts += 1;
      throw new Error("response lost");
    }),
    describe: async () => ({
      status: matching ? "matching" as const : "missing" as const,
    }),
  };

  const ambiguous = await service.startDirect(direct, host);
  assert.equal(ambiguous.state, ConfirmedProcessInstanceState.Indeterminate);
  matching = true;
  const recovered = await service.startDirect(direct, host);

  assert.equal(recovered.state, ConfirmedProcessInstanceState.Confirmed);
  assert.equal(recovered.operatePending, false);
  assert.equal(recovered.workPending, false);
  assert.equal(starts, 1);
});

test("a direct start that answers although its host failed tells each failure, and a failing report changes no answer", async () => {
  const started = async (reportFailure: (error: unknown) => void) => {
    const service = new ConfirmedProcessInstancePublicationService({
      reportFailure,
      repository: new InMemoryConfirmedProcessInstanceRepository(),
      operate: { recordConfirmedProcessInstance: async () => undefined },
      work: { recordConfirmedProcessInstance: async () => undefined },
    });
    const direct = {
      ...publication,
      intent: { protocol: "bpmn-direct-start-v1", intentSha256: "7".repeat(64) },
      startCommandBytes: Uint8Array.from(emptyStartCommandBytes),
    };
    const describe = async () => { throw new Error("description lost"); };
    const unready = await service.startDirect(direct, { ready: async () => { throw new Error("not ready"); }, describe });
    const lost = await service.startDirect(direct, { ready: readyStart(async () => { throw new Error("response lost"); }), describe });
    return [unready.state, lost.state];
  };
  const told: unknown[] = [];
  const states = await started((error) => {
    told.push(error);
    throw new Error("no sink");
  });
  assert.deepEqual(states, [ConfirmedProcessInstanceState.Reserved, ConfirmedProcessInstanceState.Indeterminate]);
  assert.deepEqual(told.map(String), ["Error: not ready", "Error: response lost", "Error: description lost"]);
  assert.deepEqual(await started(() => undefined), states);
});

test("keeps a start whose address another one holds as that, and sends it once", async () => {
  const repository = new InMemoryConfirmedProcessInstanceRepository();
  const service = new ConfirmedProcessInstancePublicationService({
    reportFailure: () => undefined,
    repository,
    operate: { recordConfirmedProcessInstance: async () => undefined },
    work: { recordConfirmedProcessInstance: async () => undefined },
  });
  const direct = {
    ...publication,
    intent: {
      protocol: "bpmn-direct-start-v1",
      intentSha256: "5".repeat(64),
    },
    startCommandBytes: Uint8Array.from(emptyStartCommandBytes),
  };
  let starts = 0;
  const host = {
    ready: readyStart(async () => {
      starts += 1;
      throw new Error("response lost");
    }),
    describe: async () => ({ status: "divergent" as const }),
  };

  await assert.rejects(service.startDirect(direct, host), /another start at its address/u);
  await assert.rejects(service.startDirect(direct, host), /another start at its address/u);
  assert.equal(starts, 1);
  assert.equal(
    (await repository.get("instance-1"))?.state,
    ConfirmedProcessInstanceState.AddressTaken,
  );
});

test("startup reconciliation describes direct uncertain state without dispatch", async () => {
  const repository = new InMemoryConfirmedProcessInstanceRepository();
  const direct = {
    ...publication,
    intent: {
      protocol: "bpmn-direct-start-v1",
      intentSha256: "6".repeat(64),
    },
    startCommandBytes: Uint8Array.from(emptyStartCommandBytes),
  };
  await repository.reserveDirect(direct);
  await repository.compareAndSetState(
    await judgedIn(ConfirmedProcessInstanceState.Reserved, repository.get(publication.instance.processInstanceId)),
    ConfirmedProcessInstanceState.Starting,
  );
  let starts = 0;
  let describes = 0;
  const service = new ConfirmedProcessInstancePublicationService({
    reportFailure: () => undefined,
    repository,
    operate: { recordConfirmedProcessInstance: async () => undefined },
    work: { recordConfirmedProcessInstance: async () => undefined },
  });

  await service.reconcileAll({
    ready: readyStart(async () => {
      starts += 1;
      return { status: "started" };
    }),
    describe: async () => {
      describes += 1;
      return { status: "matching" };
    },
  }, { reportFailure: (error) => assert.fail(String(error)) });

  assert.equal(starts, 0);
  assert.equal(describes, 1);
  assert.deepEqual(await repository.get(publication.instance.processInstanceId), {
    ...direct,
    state: ConfirmedProcessInstanceState.Confirmed,
    operatePending: false,
    workPending: false,
  });
});

test("startup reconciliation reports each pending delivery that cannot be read once and delivers their sibling", async () => {
  const root = await mkdtemp(join(tmpdir(), "bpmn-lean-unreadable-delivery-"));
  const databaseFile = join(root, "definitions.sqlite");
  const repository = new SqliteConfirmedProcessInstanceRepository(databaseFile);
  const database = new DatabaseSync(databaseFile);
  const delivered: string[] = [];
  let refuses = false;
  const subscriber = {
    recordConfirmedProcessInstance: async ({ instance }: ConfirmedProcessInstancePublication) => {
      if (refuses) throw new Error("the subscriber refused");
      delivered.push(instance.processInstanceId);
    },
  };
  const service = new ConfirmedProcessInstancePublicationService({ reportFailure: () => undefined, repository, operate: subscriber, work: subscriber });
  const host = { ready: () => assert.fail("nothing is sent"), describe: () => assert.fail("nothing is described") };
  const reported: unknown[] = [];
  const recover = () => service.reconcileAll(host, { reportFailure: (error) => reported.push(error) });
  try {
    for (const processInstanceId of ["a", "b", "c"]) {
      await repository.confirm({ ...publication, instance: { ...publication.instance, processInstanceId } });
    }
    database.exec("UPDATE confirmed_process_instances SET public_instance_json = '{}' WHERE process_instance_id = 'a'");
    // Not UTF-8, so the list cannot name it and reports it before the first delivery.
    database.exec("UPDATE confirmed_process_instances SET process_instance_id = CAST(X'FF' AS TEXT) WHERE process_instance_id = 'c'");

    refuses = true;
    await assert.rejects(recover(), /the subscriber refused/u);
    refuses = false;
    reported.length = 0;
    await recover();

    assert.deepEqual(reported.map((error) => (error as Error).name), ["TypeError", "ConfirmedProcessInstanceStoredValueError"]);
    assert.deepEqual(delivered, ["b", "b"]);
    assert.equal((await repository.get("b"))?.workPending, false);
  } finally {
    database.close();
    repository.close();
    await rm(root, { recursive: true, force: true });
  }
});

test("definitive direct-start success converges after recovery marks the dispatch indeterminate", async () => {
  const repository = new ConcurrentIndeterminateRepository(
    ConfirmedProcessInstanceState.Confirmed,
  );
  const service = directPublicationService(repository);

  const result = await service.startDirect(directReservation(), {
    ready: readyStart(async () => ({ status: "started" })),
    describe: async () => ({ status: "missing" }),
  });

  assert.equal(result.state, ConfirmedProcessInstanceState.Confirmed);
  assert.equal(
    (await repository.get(publication.instance.processInstanceId))?.state,
    ConfirmedProcessInstanceState.Confirmed,
  );
});

test("definitive direct-start rejection converges after recovery marks the dispatch indeterminate", async () => {
  const repository = new ConcurrentIndeterminateRepository(
    ConfirmedProcessInstanceState.IntegrityFailure,
  );
  const service = directPublicationService(repository);

  await assert.rejects(
    service.startDirect(directReservation(), {
      ready: readyStart(async () => ({ status: "rejected", evidence: "not admitted" })),
      describe: async () => ({ status: "missing" }),
    }),
    /integrity/u,
  );

  assert.equal(
    (await repository.get(publication.instance.processInstanceId))?.state,
    ConfirmedProcessInstanceState.IntegrityFailure,
  );
});

test("a request that loses the dispatch right asks the engine once its wait is over, and never demotes the owner's starting row", async () => {
  const repository = new DispatchRightLostRepository(null);
  const host = countingHost();
  const service = directPublicationService(repository, 120);

  const result = await service.startDirect(directReservation(), host);

  assert.equal(result.state, ConfirmedProcessInstanceState.Starting, "the wait for the owner ends");
  assert.deepEqual(host.calls, { starts: 0, describes: 1 });
  assert.notEqual(
    await repository.compareAndSetState(
      await judgedIn(ConfirmedProcessInstanceState.Starting, repository.get(publication.instance.processInstanceId)),
      ConfirmedProcessInstanceState.Confirmed,
    ),
    null,
    "the owner's definitive success lands on the row it left starting",
  );
});

test("a request that loses the dispatch right answers from the owner's definitive state", async () => {
  const confirmedHost = countingHost();
  const confirmed = await directPublicationService(
    new DispatchRightLostRepository(ConfirmedProcessInstanceState.Confirmed),
  ).startDirect(directReservation(), confirmedHost);
  assert.deepEqual(confirmedHost.calls, { starts: 0, describes: 0 });
  assert.equal(confirmed.state, ConfirmedProcessInstanceState.Confirmed);
  assert.equal(confirmed.operatePending, false);
  assert.equal(confirmed.workPending, false);

  const failedHost = countingHost();
  await assert.rejects(
    directPublicationService(
      new DispatchRightLostRepository(ConfirmedProcessInstanceState.IntegrityFailure),
    ).startDirect(directReservation(), failedHost),
    /integrity/u,
  );
  assert.deepEqual(failedHost.calls, { starts: 0, describes: 1 }, "the engine tells whether it refused the owner's start");
});

test("a request that finds the start in another's hands waits for its outcome, and describes it once the owner gave up", async () => {
  for (const [outcome, state, describes] of [["confirmed", "confirmed", 0], ["indeterminate", "indeterminate", 1]] as const) {
    const repository = new InMemoryConfirmedProcessInstanceRepository();
    const starting = await repository.compareAndSetState((await repository.reserveDirect(directReservation())).record, ConfirmedProcessInstanceState.Starting);
    assert(starting !== null);
    const host = countingHost();
    const answer = directPublicationService(repository).startDirect(directReservation(), host);
    setTimeout(() => void repository.compareAndSetState(starting, outcome), 20);
    assert.equal((await answer).state, state);
    assert.deepEqual(host.calls, { starts: 0, describes });
  }
});

test("a request that finds a start whose sender is gone settles it by what the engine tells, and sends nothing", async () => {
  for (const [status, state] of [
    ["matching", "confirmed"], ["notCommitted", "integrityFailure"], ["divergent", "addressTaken"],
    ["pending", "starting"], ["failing", "starting"], ["missing", "starting"], ["unavailable", "starting"],
  ] as const) {
    const repository = new InMemoryConfirmedProcessInstanceRepository();
    await repository.compareAndSetState((await repository.reserveDirect(directReservation())).record, ConfirmedProcessInstanceState.Starting);
    const host = { ...countingHost(), describe: async () => ({ status }) as DirectProcessInstanceDescription };
    const answer = directPublicationService(repository, 0).startDirect(directReservation(), host);
    if (state === "integrityFailure") await assert.rejects(answer, { name: "ConfirmedProcessInstanceRefusedError" });
    else if (state === "addressTaken") await assert.rejects(answer, { name: "ConfirmedProcessInstanceIntegrityError" });
    else assert.equal((await answer).state, state, status);
    assert.equal((await repository.get(publication.instance.processInstanceId))?.state, state, status);
    assert.equal(host.calls.starts, 0);
  }
});

test("a sender that stores its outcome while a request asks the engine has the last word", async () => {
  const repository = new InMemoryConfirmedProcessInstanceRepository();
  const starting = await repository.compareAndSetState((await repository.reserveDirect(directReservation())).record, ConfirmedProcessInstanceState.Starting);
  assert(starting !== null);
  const host = { ...countingHost(), describe: async () => {
    await repository.compareAndSetState(starting, ConfirmedProcessInstanceState.Confirmed);
    return { status: "pending" as const };
  } };
  assert.equal((await directPublicationService(repository, 0).startDirect(directReservation(), host)).state, ConfirmedProcessInstanceState.Confirmed);
});

/** Lets another dispatcher win reserved-to-starting just before the request's own compare-and-set. */
class DispatchRightLostRepository extends InMemoryConfirmedProcessInstanceRepository {
  readonly #ownerOutcome: ConfirmedProcessInstanceStateValue | null;
  #interposed = false;

  constructor(ownerOutcome: ConfirmedProcessInstanceStateValue | null) {
    super();
    this.#ownerOutcome = ownerOutcome;
  }

  override async compareAndSetState(
    judged: ConfirmedProcessInstanceRecord,
    next: ConfirmedProcessInstanceStateValue,
  ): Promise<ConfirmedProcessInstanceRecord | null> {
    if (
      !this.#interposed &&
      judged.state === ConfirmedProcessInstanceState.Reserved &&
      next === ConfirmedProcessInstanceState.Starting
    ) {
      this.#interposed = true;
      const owned = await super.compareAndSetState(judged, next);
      assert(owned !== null);
      if (this.#ownerOutcome !== null) await super.compareAndSetState(owned, this.#ownerOutcome);
    }
    return await super.compareAndSetState(judged, next);
  }
}

function countingHost() {
  const calls = { starts: 0, describes: 0 };
  return {
    calls,
    ready: readyStart(async () => {
      calls.starts += 1;
      return { status: "started" as const };
    }),
    describe: async () => {
      calls.describes += 1;
      return { status: "missing" as const };
    },
  };
}

class ConcurrentIndeterminateRepository extends InMemoryConfirmedProcessInstanceRepository {
  readonly #target: ConfirmedProcessInstanceStateValue;
  #interposed = false;

  constructor(target: ConfirmedProcessInstanceStateValue) {
    super();
    this.#target = target;
  }

  override async compareAndSetState(
    judged: ConfirmedProcessInstanceRecord,
    next: ConfirmedProcessInstanceStateValue,
  ): Promise<ConfirmedProcessInstanceRecord | null> {
    if (
      !this.#interposed &&
      judged.state === ConfirmedProcessInstanceState.Starting &&
      next === this.#target
    ) {
      this.#interposed = true;
      await super.compareAndSetState(judged, ConfirmedProcessInstanceState.Indeterminate);
      return null;
    }
    return await super.compareAndSetState(judged, next);
  }
}

function directPublicationService(
  repository: InMemoryConfirmedProcessInstanceRepository,
  waitForSenderMs?: number,
): ConfirmedProcessInstancePublicationService {
  return new ConfirmedProcessInstancePublicationService({
    ...(waitForSenderMs === undefined ? {} : { waitForSenderMs }),
    reportFailure: () => undefined,
    repository,
    operate: { recordConfirmedProcessInstance: async () => undefined },
    work: { recordConfirmedProcessInstance: async () => undefined },
  });
}

function directReservation() {
  return {
    ...publication,
    intent: {
      protocol: "bpmn-direct-start-v1",
      intentSha256: "7".repeat(64),
    },
    startCommandBytes: Uint8Array.from(emptyStartCommandBytes),
  };
}
