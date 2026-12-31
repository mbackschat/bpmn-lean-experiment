import assert from "node:assert/strict";
import { test } from "node:test";

import { DiagnosedFailure, FailureDiagnosis, UndecodableValueError } from "@bpmn-lean/platform-contracts";
import {
  ConfirmedProcessInstanceOperateBootstrap,
  ConfirmedProcessInstanceState,
  ConfirmedProcessInstanceStoredValueError,
  InMemoryConfirmedProcessInstanceRepository,
} from "@bpmn-lean/platform-definitions";
import type {
  ConfirmedProcessInstanceDamage,
  ConfirmedProcessInstancePublication,
  ConfirmedProcessInstanceStore,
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
    stores: [{
      replayConfirmed: async (confirmed) => {
        attempts.push(structuredClone(confirmed));
        return null;
      },
      recorded: async () => null, refuse: () => undefined,
    }],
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

test("reports an instance once whose record is damaged in any store, and goes on with the others", async () => {
  const repository = new InMemoryConfirmedProcessInstanceRepository();
  const publications = ["a", "b", "c"].map((name) => confirmedPublication(`instance-${name}`, `locator-${name}`));
  for (const each of publications) await repository.confirm(each);
  const first = new Store({ "instance-b": { damage: new Error("cut") } });
  const second = new Store({ "instance-b": { damage: new TypeError("contradicts") }, "instance-c": { damage: new TypeError("contradicts") } });
  assert.deepEqual(await reportedBy(new ConfirmedProcessInstanceOperateBootstrap({ repository, stores: [first, second] })), [
    [FailureDiagnosis.InstanceRecordDamaged, "instance-b", "Error"], [FailureDiagnosis.InstanceRecordDamaged, "instance-c", "TypeError"],
  ]);
  assert.deepEqual([first.asked, second.asked], [publications, publications]);
});

test("passes over an instance at whose record the program makes a mistake, tells it apart from damage and holds the uncompared record back", async () => {
  const repository = new InMemoryConfirmedProcessInstanceRepository();
  const publications = ["a", "b", "c"].map((name) => confirmedPublication(`instance-${name}`, `locator-${name}`));
  for (const each of publications) await repository.confirm(each);
  const mistake = { damage: new RangeError("a mistake"), mayBeSound: true };
  const contradicting = { damage: new TypeError("contradicts"), held: confirmedPublication("instance-b", "another") };
  const operate = new Store({ "instance-a": mistake, "instance-b": contradicting });
  const work = new Store({ "instance-b": mistake });
  assert.deepEqual(await reportedBy(new ConfirmedProcessInstanceOperateBootstrap({ repository, stores: [operate, work] })), [
    [FailureDiagnosis.RecordNotUnderstood, "instance-a", "RangeError"],
    [FailureDiagnosis.RecordNotUnderstood, "instance-b", "RangeError"], [FailureDiagnosis.InstanceRecordDamaged, "instance-b", "TypeError"],
  ]);
  assert.deepEqual([operate.refused, work.refused], [["instance-a", "instance-b"], ["instance-b"]]);
  assert.deepEqual([operate.asked, work.asked], [publications, publications]);
});

// A locked file was once reported as damage of every instance, with the advice to put back a copy.
test("ends with the true cause where a store or the list itself fails, and reports no damage", async () => {
  const repository = new InMemoryConfirmedProcessInstanceRepository();
  for (const name of ["a", "b"]) await repository.confirm(confirmedPublication(`instance-${name}`, `locator-${name}`));
  const locked = new Error("database is locked");
  const store: ConfirmedProcessInstanceStore = { replayConfirmed: async () => { throw locked; }, recorded: async () => null, refuse: () => undefined };
  await assert.rejects(new ConfirmedProcessInstanceOperateBootstrap({ repository, stores: [store] }).bootstrap(unreported), (error) => error === locked);

  repository.get = async () => { throw locked; };
  await assert.rejects(new ConfirmedProcessInstanceOperateBootstrap({ repository, stores: [new Store({})] }).bootstrap(unreported), (error) => error === locked);
});

test("passes over a start that cannot be read itself, tells damage from a mistake, and still compares the records with each other", async () => {
  const [one, two] = ["locator-a", "locator-b"].map((locator) => confirmedPublication("instance-a", locator));
  const [cut, broken, mistake] = [new UndecodableValueError("cut"), new SyntaxError("cut"), new TypeError("a mistake")];
  for (const [cause, start] of [[cut, FailureDiagnosis.InstanceStartDamaged], [broken, FailureDiagnosis.InstanceStartDamaged], [mistake, FailureDiagnosis.RecordNotUnderstood]] as const) {
    for (const [held, refused] of [[[one, two], [true, true]], [[one, one], [false, false]], [[one, null], [false, true]], [[null, two], [true, false]], [[null, null], [true, true]]] as const) {
      const repository = new InMemoryConfirmedProcessInstanceRepository();
      for (const name of ["a", "b"]) await repository.confirm(confirmedPublication(`instance-${name}`, `locator-${name}`));
      const get = repository.get.bind(repository);
      repository.get = async (id) => {
        if (id === "instance-a") throw new ConfirmedProcessInstanceStoredValueError(cause);
        return await get(id);
      };
      const stores = held.map((record) => new Store({}, record ?? null));
      const reported: unknown[] = [];
      await new ConfirmedProcessInstanceOperateBootstrap({ repository, stores }).bootstrap({ reportFailure: (error) => {
        assert.ok(error instanceof DiagnosedFailure);
        reported.push([error.diagnosis, error.processInstanceId]);
      } });
      assert.deepEqual(reported, [[start, "instance-a"], ...(refused.some(Boolean) ? [[FailureDiagnosis.InstanceRecordDamaged, "instance-a"]] : [])]);
      assert.deepEqual(stores.map((store) => [store.asked.map(({ instance }) => instance.processInstanceId), store.refused]), refused.map((isRefused) => [["instance-b"], isRefused ? ["instance-a"] : []]));
    }
  }
});

test("refuses the record that stands alone or cannot be read, and none where all of them agree against the start", async () => {
  const [start, other, third] = ["locator-a", "locator-b", "locator-c"].map((locator) => confirmedPublication("instance-a", locator));
  const damage = new TypeError("contradicts");
  const says = (held: ConfirmedProcessInstancePublication): ConfirmedProcessInstanceDamage | null => held === start ? null : { damage, held };
  const unreadable: ConfirmedProcessInstanceDamage = { damage };
  for (const [operate, work, refused, diagnosis] of [
    [says(other!), says(other!), [false, false], FailureDiagnosis.InstanceStartDamaged],
    [says(other!), says(start!), [true, false], FailureDiagnosis.InstanceRecordDamaged],
    [says(start!), says(other!), [false, true], FailureDiagnosis.InstanceRecordDamaged],
    [says(other!), says(third!), [true, true], FailureDiagnosis.InstanceRecordDamaged],
    [says(other!), unreadable, [true, true], FailureDiagnosis.InstanceRecordDamaged],
    [unreadable, says(start!), [true, false], FailureDiagnosis.InstanceRecordDamaged],
  ] as const) {
    const repository = new InMemoryConfirmedProcessInstanceRepository();
    await repository.confirm(start!);
    const stores = [new Store({ "instance-a": operate }), new Store({ "instance-a": work })];
    assert.deepEqual((await reportedBy(new ConfirmedProcessInstanceOperateBootstrap({ repository, stores }))).map((told) => (told as readonly unknown[])[0]), [diagnosis]);
    assert.deepEqual(stores.map((store) => store.refused.length > 0), refused);
  }
});

test("tells a store that refuses a record which versions the start and the records name", async () => {
  const of = (version: number, id: string) => {
    const { instance, locator } = confirmedPublication(id, "locator");
    return { instance: { ...instance, definition: { ...instance.definition, version } }, locator };
  };
  const ids = ["contradicts", "mistaken", "unreadable"];
  const damage = new TypeError("contradicts");
  const repository = new InMemoryConfirmedProcessInstanceRepository();
  for (const id of ids) await repository.confirm(of(1, id));
  const operate = new Store({ contradicts: { damage, held: of(2, "contradicts") }, mistaken: { damage, mayBeSound: true }, unreadable: { damage } });
  await reportedBy(new ConfirmedProcessInstanceOperateBootstrap({ repository, stores: [operate, new Store({ contradicts: { damage, held: of(3, "contradicts") } })] }));
  assert.deepEqual(operate.versions, [[1, 2, 3], [1], [1]]);

  const [one, other, gone] = [of(2, "contradicts"), of(3, "contradicts"), null].map((held) => new Store({}, held));
  const unreadable: Pick<InMemoryConfirmedProcessInstanceRepository, "listConfirmed" | "get"> = {
    listConfirmed: async () => ["contradicts"], get: async () => { throw new ConfirmedProcessInstanceStoredValueError(new UndecodableValueError("cut")); },
  };
  const compare = async (...stores: readonly Store[]) => await reportedBy(new ConfirmedProcessInstanceOperateBootstrap({ repository: unreadable as InMemoryConfirmedProcessInstanceRepository, stores }));
  await compare(one!, other!);
  assert.deepEqual([one!.versions, other!.versions], [[[2, 3]], [[2, 3]]]);
  await compare(gone!, new Store({}, of(2, "contradicts")));
  assert.deepEqual(gone!.versions, [[2]], "only the record for the tasks tells the version of an instance that the metrics lack");
});

/** A store that finds the named damage. */
class Store implements ConfirmedProcessInstanceStore {
  readonly asked: ConfirmedProcessInstancePublication[] = [];

  readonly refused: string[] = [];
  readonly versions: (readonly number[])[] = [];
  readonly #held: ConfirmedProcessInstancePublication | null;
  readonly #damaged: Readonly<Record<string, ConfirmedProcessInstanceDamage | null>>;

  constructor(damaged: Readonly<Record<string, ConfirmedProcessInstanceDamage | null>>, held: ConfirmedProcessInstancePublication | null = null) {
    this.#damaged = damaged;
    this.#held = held;
  }

  async replayConfirmed(confirmed: ConfirmedProcessInstancePublication): Promise<ConfirmedProcessInstanceDamage | null> {
    this.asked.push(structuredClone(confirmed));
    return this.#damaged[confirmed.instance.processInstanceId] ?? null;
  }

  async recorded(): Promise<ConfirmedProcessInstancePublication | null> {
    return this.#held;
  }

  refuse(processInstanceId: string, _damage: unknown, versions: readonly Readonly<{ version: number }>[]): void {
    this.refused.push(processInstanceId);
    this.versions.push(versions.map(({ version }) => version));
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
