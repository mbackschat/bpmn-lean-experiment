import assert from "node:assert/strict";
import { test } from "node:test";

import { DiagnosedFailure, FailureDiagnosis } from "@bpmn-lean/platform-contracts";
import {
  ConfirmedProcessInstanceIntegrityError,
  ConfirmedProcessInstanceOperateBootstrap,
  ConfirmedProcessInstanceState,
  InMemoryConfirmedProcessInstanceRepository,
} from "@bpmn-lean/platform-definitions";
import type {
  ConfirmedProcessInstanceOperateSubscriber,
  ConfirmedProcessInstancePublication,
} from "@bpmn-lean/platform-definitions";
import { judgedIn } from "./support/judged-row.ts";

const publication = confirmedPublication("instance-1", "direct-locator");
/** A bootstrap that is to report nothing. */
const unreported = { reportFailure: (error: unknown): never => { throw error; } };
const emptyStartCommandBytes = new TextEncoder().encode('{"initialVariables":[]}');

test("bootstraps every acknowledged confirmed publication without changing delivery markers", async () => {
  const repository = new InMemoryConfirmedProcessInstanceRepository();
  await repository.confirm(publication);
  await repository.acknowledge(
    await judgedIn("confirmed", repository.get(publication.instance.processInstanceId)),
    "operate",
  );
  await repository.acknowledge(await judgedIn("confirmed", repository.get(publication.instance.processInstanceId)), "work");
  const retained = await repository.get(publication.instance.processInstanceId);
  const attempts: ConfirmedProcessInstancePublication[] = [];
  const bootstrap = new ConfirmedProcessInstanceOperateBootstrap({
    repository,
    operate: {
      recordConfirmedProcessInstance: async (confirmed) => {
        attempts.push(structuredClone(confirmed));
      },
    },
  });

  assert.deepEqual(await repository.listForReconciliation(), []);
  await bootstrap.bootstrap(unreported);
  await bootstrap.bootstrap(unreported);

  assert.deepEqual(attempts, [publication, publication]);
  assert.deepEqual(
    await repository.get(publication.instance.processInstanceId),
    retained,
  );
});

test("enumerates only confirmed rows for retrospective Operate delivery", async () => {
  const repository = new InMemoryConfirmedProcessInstanceRepository();
  const confirmed = confirmedPublication("confirmed", "confirmed-locator");
  await repository.confirm(confirmed);
  await reserve(repository, "reserved");
  await reserve(repository, "starting");
  await repository.compareAndSetState(
    await judgedIn(ConfirmedProcessInstanceState.Reserved, repository.get("starting")),
    ConfirmedProcessInstanceState.Starting,
  );
  await reserve(repository, "indeterminate");
  await repository.compareAndSetState(
    await judgedIn(ConfirmedProcessInstanceState.Reserved, repository.get("indeterminate")),
    ConfirmedProcessInstanceState.Starting,
  );
  await repository.compareAndSetState(
    await judgedIn(ConfirmedProcessInstanceState.Starting, repository.get("indeterminate")),
    ConfirmedProcessInstanceState.Indeterminate,
  );
  await reserve(repository, "integrity-failure");
  await repository.compareAndSetState(
    await judgedIn(ConfirmedProcessInstanceState.Reserved, repository.get("integrity-failure")),
    ConfirmedProcessInstanceState.IntegrityFailure,
  );

  assert.deepEqual(await repository.listConfirmed(), [confirmed.instance.processInstanceId]);
});

/** Bootstraps and returns the instance and the class of the cause of each failure that was reported. */
async function reportedBy(bootstrap: ConfirmedProcessInstanceOperateBootstrap): Promise<readonly unknown[]> {
  const reported: unknown[] = [];
  await bootstrap.bootstrap({ reportFailure: (error) => {
    assert.ok(error instanceof DiagnosedFailure);
    reported.push([error.diagnosis, error.processInstanceId, (error.cause as Error).constructor.name]);
  } });
  return reported;
}

test("reports a delivery that fails with its instance, delivers all others, and converges after a restart", async () => {
  const repository = new InMemoryConfirmedProcessInstanceRepository();
  const publications = ["a", "b", "c"].map((name) => confirmedPublication(`instance-${name}`, `locator-${name}`));
  const [first, , third] = publications;
  for (const each of publications) await repository.confirm(each);
  const operate = new ExactOperateSubscriber("instance-b");
  const bootstrap = new ConfirmedProcessInstanceOperateBootstrap({ repository, operate });

  assert.deepEqual(await reportedBy(bootstrap), [[FailureDiagnosis.InstanceRecordUnchecked, "instance-b", "Error"]]);
  assert.deepEqual([operate.attempts, operate.retained()], [publications, [first, third]]);

  assert.deepEqual(await reportedBy(bootstrap), []);
  assert.deepEqual(operate.retained().toSorted((left, right) => left.locator < right.locator ? -1 : 1), publications);
});

test("reports locator and identity drift without overwriting retained data", async () => {
  const repository = new InMemoryConfirmedProcessInstanceRepository();
  await repository.confirm(publication);
  const divergentPublications = [
    { ...publication, locator: "divergent-locator" },
    {
      ...publication,
      instance: {
        ...publication.instance,
        definition: {
          ...publication.instance.definition,
          semanticProfile: "divergent-profile",
        },
      },
    },
  ];

  for (const divergent of divergentPublications) {
    const operate = new ExactOperateSubscriber();
    operate.seed(divergent);
    assert.deepEqual(await reportedBy(new ConfirmedProcessInstanceOperateBootstrap({ repository, operate })),
      [[FailureDiagnosis.InstanceRecordUnchecked, "instance-1", "ConfirmedProcessInstanceIntegrityError"]]);
    assert.deepEqual(operate.retained(), [divergent]);
  }
});

class ExactOperateSubscriber implements ConfirmedProcessInstanceOperateSubscriber {
  readonly attempts: ConfirmedProcessInstancePublication[] = [];
  readonly #records = new Map<string, ConfirmedProcessInstancePublication>();
  #failOnceFor: string | null;

  constructor(failOnceFor: string | null = null) {
    this.#failOnceFor = failOnceFor;
  }

  async recordConfirmedProcessInstance(
    confirmed: ConfirmedProcessInstancePublication,
  ): Promise<void> {
    const snapshot = structuredClone(confirmed);
    this.attempts.push(snapshot);
    if (this.#failOnceFor === snapshot.instance.processInstanceId) {
      this.#failOnceFor = null;
      throw new Error("delivery unavailable");
    }
    const existing = this.#records.get(snapshot.instance.processInstanceId);
    if (existing !== undefined && !samePublication(existing, snapshot)) {
      throw new ConfirmedProcessInstanceIntegrityError(
        snapshot.instance.processInstanceId,
      );
    }
    this.#records.set(snapshot.instance.processInstanceId, snapshot);
  }

  seed(confirmed: ConfirmedProcessInstancePublication): void {
    const snapshot = structuredClone(confirmed);
    this.#records.set(snapshot.instance.processInstanceId, snapshot);
  }

  retained(): ReadonlyArray<ConfirmedProcessInstancePublication> {
    return [...this.#records.values()]
      .sort((left, right) => {
        const leftId = left.instance.processInstanceId;
        const rightId = right.instance.processInstanceId;
        return leftId < rightId ? -1 : leftId > rightId ? 1 : 0;
      })
      .map((record) => structuredClone(record));
  }
}

async function reserve(
  repository: InMemoryConfirmedProcessInstanceRepository,
  processInstanceId: string,
): Promise<void> {
  await repository.reserveDirect({
    ...confirmedPublication(processInstanceId, `${processInstanceId}-locator`),
    intent: {
      protocol: "bpmn-direct-start-v1",
      intentSha256: processInstanceId.length.toString(16).padStart(64, "0"),
    },
    startCommandBytes: Uint8Array.from(emptyStartCommandBytes),
  });
}

function confirmedPublication(
  processInstanceId: string,
  locator: string,
): ConfirmedProcessInstancePublication {
  return {
    instance: {
      processInstanceId,
      definition: {
        processId: "Review_Process",
        version: 1,
        source: {
          kind: "bpmnSource",
          id: "review.bpmn",
          sha256: "3".repeat(64),
          byteLength: 42,
          declaredEncoding: null,
          decodedAs: "UTF-8",
        },
        semanticProfile: "profile-1",
        startCapabilities: { messageStarts: [], timerStarts: [] },
        sourceOverlay: null,
      },
    },
    locator,
  };
}

function samePublication(
  left: ConfirmedProcessInstancePublication,
  right: ConfirmedProcessInstancePublication,
): boolean {
  return JSON.stringify(left) === JSON.stringify(right);
}
