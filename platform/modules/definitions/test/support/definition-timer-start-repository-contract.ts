/** What both databases keep of the timers of stored versions. */
import assert from "node:assert/strict";
import { test } from "node:test";

import { TimerStartSetter, TimerStartState, TimerStartWish, serializeDefinitionVersionStartCommand } from "@bpmn-lean/platform-contracts";
import type {
  ConfirmedProcessInstanceRepository, DefinitionEngineRegistrationRepository, DefinitionRepository, DefinitionTimerStartRepository, NewDefinitionMetadata, NewTimerStart,
  StoredTimerStart, TimerStartMark,
} from "@bpmn-lean/platform-definitions";

import { timerMetadata } from "./definitions-repository-contract.ts";

export type DefinitionTimerStartRepositoryFixture = Readonly<{
  definitions: DefinitionRepository & DefinitionEngineRegistrationRepository;
  timers: DefinitionTimerStartRepository;
  instances: Pick<ConfirmedProcessInstanceRepository, "confirm" | "reserveDirect">;
  /** The processes with a timer to order or to read now. */
  due: () => Promise<readonly string[]>;
  dispose: () => Promise<void>;
}>;

const { Active, Held } = TimerStartWish;
const atEpochMs = 1_700_000_000_123;
const chosen = (choice: TimerStartWish | null, afterLoss = false): NewTimerStart =>
  ({ choice, fallback: Active, schedule: { kind: "cycle", periodMs: 1_000, repetitions: 3 }, afterLoss, atEpochMs });
const process = (processId: string): NewDefinitionMetadata => ({ ...timerMetadata(), processId });
const named = (timers: readonly StoredTimerStart[]): readonly string[] => timers.map(({ reference }) => `${reference.processId}/${reference.version}`);
const engineTimer = (state: TimerStartState, nextDueAt: string | null, revision = 1) =>
  ({ state, revision, nextDueAt, startingDueAt: null, lastStart: null, notMade: [], stoppedBy: null }) as const;

/** An instance of the first version of `P` as a start by hand stores it. */
function instanceOf(processInstanceId: string) {
  const { source, semanticProfile, startCapabilities } = process("P");
  return { instance: { processInstanceId, definition: { processId: "P", version: 1, source, semanticProfile, sourceOverlay: null, startCapabilities } }, locator: `locator-${processInstanceId}` };
}

export function registerDefinitionTimerStartRepositoryContract(label: string, createFixture: () => Promise<DefinitionTimerStartRepositoryFixture>): void {
  const contract = (name: string, run: (fixture: DefinitionTimerStartRepositoryFixture) => Promise<void>): void => {
    test(`${label}: ${name}`, async () => {
      const fixture = await createFixture();
      try {
        await run(fixture);
      } finally {
        await fixture.dispose();
      }
    });
  };

  contract("a version is stored with its timer, which takes over what the last version that was not refused has", async ({ definitions, timers }) => {
    await definitions.allocateNext(process("P"), null, [], 0, chosen(Held));
    const second = await definitions.allocateNext(process("P"), null, [], 0, chosen(Active));
    await definitions.recordEngineRegistration(second, { state: "refused", code: "test.refused" });
    await definitions.allocateNext(process("P"), null, [], 0, chosen(null));
    const { running, newest, timers: stored } = await timers.ofProcess("P");
    assert.deepEqual([running, newest, named(stored)], [null, 3, ["P/1", "P/3"]]);
    assert.deepEqual(stored[1], {
      reference: { processId: "P", version: 3 }, startEventId: "TimerStart", schedule: { kind: "cycle", periodMs: 1_000, repetitions: 3 },
      wanted: "held", revision: 1, setBy: TimerStartSetter.Inherited, actorId: null, fromVersion: 1, setAtEpochMs: atEpochMs,
      confirmed: false, beginsHeld: true, engine: null, readAtEpochMs: null, engineLacks: null, marks: [], startByHand: null, writes: 1,
    });
  });

  contract("of the versions of a process it tells the running one, the registered one before it, and the newest", async ({ definitions, timers }) => {
    const told = async () => {
      const { running, replaced, newest } = await timers.ofProcess("P");
      return [running, replaced, newest];
    };
    assert.deepEqual(await told(), [null, null, null]);
    const states = [{ state: "registered" }, { state: "refused", code: "test.refused" }, { state: "registered" }] as const;
    for (const state of states) await definitions.recordEngineRegistration(await definitions.allocateNext(process("P"), null, [], 0, chosen(Active)), state);
    await definitions.allocateNext(process("P"), null, [], 0, chosen(Active));
    assert.deepEqual(await told(), [3, 1, 4]);
  });

  contract("a version without a Timer start has no timer, and one whose storer says nothing of it is held", async ({ definitions, timers }) => {
    await definitions.allocateNext({ ...process("None"), startCapabilities: { messageStarts: [], timerStarts: [] } }, null, [], 0, chosen(Active));
    await definitions.allocateNext(process("Said"), null, []);
    const stored = await timers.list(100);
    assert.deepEqual(named(stored), ["Said/1"]);
    assert.equal(stored[0]?.wanted, "held");
  });

  contract("a timer is written only as it was read, with everything the engine told", async ({ definitions, timers }) => {
    const stored = await definitions.allocateNext(process("P"), null, [], 0, chosen(Active));
    await definitions.recordEngineRegistration(stored, { state: "registered" });
    const read = (await timers.ofProcess("P")).timers[0]!;
    const next: StoredTimerStart = {
      ...read, confirmed: true, readAtEpochMs: atEpochMs + 1, engineLacks: "version",
      engine: {
        state: TimerStartState.Stopped, revision: 7, nextDueAt: null, startingDueAt: "2027-01-01T00:00:00.000Z", stoppedBy: "test.stopped",
        lastStart: { dueAt: "2026-12-31T00:00:00.000Z", processInstanceId: "instance" },
        notMade: [{ reason: "refused", refusal: "test.refused", count: 2, atLeast: true, firstDueAt: "2026-01-01T00:00:00.000Z", lastDueAt: "2026-02-01T00:00:00.000Z" }],
      },
    };
    assert.deepEqual(await Promise.all([timers.replace(read, next), timers.replace(read, next)]).then((written) => written.filter(Boolean).length), 1);
    assert.deepEqual((await timers.ofProcess("P")).timers, [{ ...next, writes: 2 }]);
  });

  contract("the marks of a timer are written with its row, and only by the writer who read it last", async ({ definitions, timers }) => {
    const stored = await definitions.allocateNext(process("P"), null, [], 0, chosen(Active));
    await definitions.recordEngineRegistration(stored, { state: "registered" });
    const read = (await timers.ofProcess("P")).timers[0]!;
    const refused: TimerStartMark = { reason: "refused", refusal: "test.refused", count: 2, actorId: "olga", atEpochMs };
    const skipped: TimerStartMark = { reason: "skipped", refusal: null, count: 5, actorId: "otto", atEpochMs: atEpochMs + 1 };
    assert.ok(await timers.replace(read, { ...read, marks: [refused] }));
    assert.equal(await timers.replace(read, { ...read, marks: [skipped] }), false);
    const marked = (await timers.ofProcess("P")).timers[0]!;
    assert.deepEqual(marked.marks, [refused]);
    assert.ok(await timers.replace(marked, { ...marked, marks: [{ ...refused, count: 3 }, skipped] }));
    const [both] = await timers.list(100);
    assert.deepEqual([...both!.marks].sort((one, other) => one.count - other.count), [{ ...refused, count: 3 }, skipped]);
    assert.ok(await timers.replace(both!, { ...both!, marks: [] }));
    assert.deepEqual((await timers.list(100))[0]?.marks, []);
  });

  contract("of the starts by hand the last one that is an instance or can still become one is told", async ({ definitions, timers, instances }) => {
    const reference = { processId: "P", version: 1 };
    await definitions.allocateNext(process("P"), null, [], 0, chosen(Active));
    const by = (processInstanceId: string, actorId: string, laterMs: number) => ({ reference, processInstanceId, actorId, atEpochMs: atEpochMs + laterMs });
    for (const start of [by("first", "olga", 0), by("second", "otto", 1), by("never", "olga", 2), by("first", "otto", 3)]) await timers.recordStartByHand(start);
    const told = async () => (await timers.list(100))[0]?.startByHand;
    assert.equal(await told(), null);
    await instances.confirm(instanceOf("first"));
    assert.deepEqual(await told(), { state: "started", processInstanceId: "first", actorId: "olga", atEpochMs });
    await instances.reserveDirect({ ...instanceOf("second"), intent: { protocol: "p", intentSha256: "b".repeat(64) }, startCommandBytes: Uint8Array.from(serializeDefinitionVersionStartCommand({ initialVariables: [] })) });
    assert.deepEqual(await told(), { state: "requested", processInstanceId: "second", actorId: "otto", atEpochMs: atEpochMs + 1 });
  });

  contract("a change is decided and stored at once for the version and the later ones that wait", async ({ definitions, timers }) => {
    const first = await definitions.allocateNext(process("P"), null, [], 0, chosen(Active));
    await definitions.recordEngineRegistration(first, { state: "registered" });
    await definitions.allocateNext(process("P"), null, [], 0, chosen(Active));
    const hold = { reference: { processId: "P", version: 1 }, state: Held, revision: 1, actorId: "olga", atEpochMs };
    const outcomes = await Promise.all([timers.change(hold), timers.change({ ...hold, actorId: "otto" })]);
    assert.deepEqual(outcomes.map(({ kind }) => kind).sort(), ["changed", "otherRevision"]);
    assert.deepEqual((await timers.ofProcess("P")).timers.map(({ wanted, revision, setBy }) => [wanted, revision, setBy]), [["held", 2, "operator"], ["held", 2, "operator"]]);
    assert.deepEqual(await timers.change({ ...hold, reference: { processId: "Q", version: 1 } }), { kind: "notFound" });
  });

  contract("the list tells the running and the waiting versions, first the unconfirmed ones and then those with something that did not happen", async ({ definitions, timers }) => {
    for (const processId of ["A", "B", "C"]) {
      for (let version = 1; version <= 2; version += 1) {
        const stored = await definitions.allocateNext(process(processId), null, [], 0, chosen(Active));
        await definitions.recordEngineRegistration(stored, processId === "C" ? { state: "refused", code: "test.refused" } : { state: "registered" });
      }
    }
    await definitions.allocateNext(process("A"), null, [], 0, chosen(Active));
    const [replaced, running] = (await timers.ofProcess("B")).timers;
    await timers.replace(running!, { ...running!, confirmed: true, engine: { ...engineTimer(TimerStartState.Stopped, null), stoppedBy: "test.stopped" } });
    const first = (await timers.ofProcess("A")).timers[1]!;
    await timers.replace(first, { ...first, confirmed: true, engine: engineTimer(TimerStartState.Active, null) });
    assert.deepEqual(named(await timers.list(100)), ["A/3", "B/2", "A/2"]);
    assert.deepEqual(named(await timers.list(1)), ["A/3"]);
    await timers.replace(replaced!, { ...replaced!, confirmed: true, engine: engineTimer(TimerStartState.Held, null), engineLacks: "laterVersion" });
    assert.deepEqual(named(await timers.list(100)), ["A/3", "B/1", "B/2", "A/2"], "the engine runs this one in the place of the later one");
  });

  contract("a timer is due while it is not confirmed or has a later one to end it, soon after its date passed, and otherwise every five minutes, also once it ended", async ({ definitions, timers, due }) => {
    const now = Date.now();
    const read = async (processId: string, engine: StoredTimerStart["engine"], agoMs: number, over: Partial<StoredTimerStart> = {}): Promise<void> => {
      const stored = (await timers.ofProcess(processId)).timers.at(-1)!;
      assert.ok(await timers.replace(stored, { ...stored, engine, confirmed: engine !== null, readAtEpochMs: now - agoMs, ...over }));
    };
    const later = new Date(now + 3_600_000).toISOString();
    const passed = new Date(now - 60_000).toISOString();
    for (const processId of ["Fresh", "New", "Looking", "Looked", "Passed", "Sleeping", "Old", "Held", "Ended", "Waiting"]) {
      const stored = await definitions.allocateNext(process(processId), null, [], 0, chosen(Active));
      if (processId !== "Waiting") await definitions.recordEngineRegistration(stored, { state: "registered" });
    }
    await read("Fresh", engineTimer(TimerStartState.Active, later), 0, { confirmed: false });
    await read("Looking", engineTimer(TimerStartState.Active, null), 2_000);
    await read("Looked", engineTimer(TimerStartState.Active, null), 8_000);
    await read("Passed", engineTimer(TimerStartState.Active, passed), 40_000);
    await read("Sleeping", engineTimer(TimerStartState.Active, later), 60_000);
    await read("Old", engineTimer(TimerStartState.Active, later), 301_000);
    await read("Held", engineTimer(TimerStartState.Held, passed), 302_000, { wanted: Held });
    await read("Ended", engineTimer(TimerStartState.Finished, null), 200_000);
    assert.deepEqual([...await due()].sort(), ["Fresh", "Held", "Looked", "New", "Old", "Passed"]);
    await read("Ended", engineTimer(TimerStartState.Finished, null), 301_000);
    assert.ok((await due()).includes("Ended"));
    await definitions.recordEngineRegistration(await definitions.allocateNext(process("Ended"), null, [], 0, chosen(Active)), { state: "registered" });
    await read("Ended", engineTimer(TimerStartState.Active, later), 0);
    assert.ok(!(await due()).includes("Ended"), "of the timers that ended only the latest is read on");
    const timerless = { ...process("Ended"), startCapabilities: { messageStarts: [], timerStarts: [] } };
    await read("Ended", engineTimer(TimerStartState.Replaced, null), 301_000);
    await definitions.recordEngineRegistration(await definitions.allocateNext(timerless, null, []), { state: "registered" });
    assert.ok((await due()).includes("Ended"), "the running version has no Timer start");
    const next = await definitions.allocateNext(process("Sleeping"), null, [], 0, chosen(null));
    await definitions.recordEngineRegistration(next, { state: "registered" });
    await read("Sleeping", engineTimer(TimerStartState.Active, later), 0);
    assert.ok((await due()).includes("Sleeping"), "the version before still has a timer to end");
  });
}
