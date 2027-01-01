import assert from "node:assert/strict";
import { test } from "node:test";

import {
  DefinitionScheduleConflictError,
  DefinitionScheduleIntegrityError,
  DefinitionScheduleState,
} from "@bpmn-lean/platform-definitions";

import {
  schedule,
  scheduleReference,
  timerMetadata,
  usingFixture,
  type DefinitionsRepositoryContractFactory,
} from "./definitions-repository-contract.ts";
import { judgedIn } from "./judged-row.ts";

/** The Definition Schedule repository contract every storage adapter satisfies. */
export function registerDefinitionScheduleRepositoryContract(
  label: string,
  createFixture: DefinitionsRepositoryContractFactory,
): void {
  test(`${label}: schedules preserve identities, deterministic order, and cancellation`, async () => {
    await usingFixture(createFixture, async ({ definitions, schedules }) => {
      const definition = await definitions.allocateNext(timerMetadata(), null, []);
      await schedules.reserve(schedule(definition, "😀", 1));
      const exactA = schedule(definition, "A", 2);
      await schedules.reserve(exactA);
      const changedA = schedule(definition, "A", 9);
      assert.deepEqual(
        await schedules.reserve(changedA),
        { inserted: false, record: { ...exactA, state: DefinitionScheduleState.Creating,
          cleanupComplete: false, cancellationOrigin: null,
          processLocator: null, refusalCode: null } },
      );
      assert.deepEqual(
        (await schedules.listForDefinition(definition)).map(
          ({ reference }) => reference.scheduleId,
        ),
        ["A", "😀"],
      );
      const hostCollision = schedule(definition, "other-host", 3);
      Object.assign(hostCollision.identity, { hostScheduleId: "host-schedule-1" });
      await assert.rejects(
        schedules.reserve(hostCollision),
        DefinitionScheduleIntegrityError,
      );
      await schedules.reserve(schedule(definition, "race", 4));
      const scheduleRace = await Promise.all([
        schedules.compareAndSet(
          await judgedIn(DefinitionScheduleState.Creating, schedules.get(scheduleReference(definition, "race"))),
          { state: DefinitionScheduleState.CreatingHost },
        ),
        schedules.compareAndSet(
          await judgedIn(DefinitionScheduleState.Creating, schedules.get(scheduleReference(definition, "race"))),
          { state: DefinitionScheduleState.CreatingHost },
        ),
      ]);
      assert.equal(scheduleRace.filter((value) => value !== null).length, 1);
      await schedules.reserve(schedule(definition, "illegal", 5));
      await assert.rejects(
        schedules.compareAndSet(
          await judgedIn(DefinitionScheduleState.Creating, schedules.get(scheduleReference(definition, "illegal"))),
          { state: DefinitionScheduleState.Started, processLocator: "bpmn-process-work-v1:execution" },
        ),
        /illegal schedule transition/u,
      );
      assert.equal(
        (await schedules.get(scheduleReference(definition, "illegal")))?.state,
        DefinitionScheduleState.Creating,
      );
      const creatingHost = await schedules.compareAndSet(
        await judgedIn(DefinitionScheduleState.Creating, schedules.get({ processId: definition.processId, version: definition.version, scheduleId: "A" })),
        { state: DefinitionScheduleState.CreatingHost },
      );
      assert.equal(creatingHost?.state, DefinitionScheduleState.CreatingHost);
      const cancelling = await schedules.requestCancellation(
        { processId: definition.processId, version: definition.version, scheduleId: "A" },
      );
      assert.equal(cancelling?.state, DefinitionScheduleState.Cancelling);
      assert.equal(cancelling?.cancellationOrigin, DefinitionScheduleState.CreatingHost);
      assert.equal(
        await schedules.compareAndSet(
          await judgedIn(DefinitionScheduleState.CreatingHost, schedules.get({ processId: definition.processId, version: definition.version, scheduleId: "A" })),
          { state: DefinitionScheduleState.Scheduled },
        ),
        null,
      );
      const cancelled = await schedules.compareAndSet(
        await judgedIn(DefinitionScheduleState.Cancelling, schedules.get(scheduleReference(definition, "A"))),
        { state: DefinitionScheduleState.Cancelled },
      );
      assert.equal(cancelled?.cleanupComplete, false);
      const cleaned = await schedules.compareAndSet(
        await judgedIn(DefinitionScheduleState.Cancelled, schedules.get(scheduleReference(definition, "A"))),
        { state: DefinitionScheduleState.Cancelled, cleanupComplete: true },
      );
      assert.equal(cleaned?.cleanupComplete, true);
      assert(cancelled !== null);
      assert.equal(await schedules.compareAndSet(cancelled, { state: DefinitionScheduleState.Cancelled, cleanupComplete: true }), null);
    });
  });

  test(`${label}: a refused schedule keeps the engine's code and finishes like any terminal outcome`, async () => {
    await usingFixture(createFixture, async ({ definitions, schedules }) => {
      const definition = await definitions.allocateNext(timerMetadata(), null, []);
      const record = schedule(definition, "refused", 1);
      await schedules.reserve(record);
      await assert.rejects(
        schedules.compareAndSet(
          await judgedIn(DefinitionScheduleState.Creating, schedules.get(record.reference)),
          { state: DefinitionScheduleState.Refused, refusalCode: "occurrence-refused" },
        ),
        /illegal schedule transition/u,
      );
      await schedules.compareAndSet(
        await judgedIn(DefinitionScheduleState.Creating, schedules.get(record.reference)),
        { state: DefinitionScheduleState.CreatingHost },
      );
      await schedules.compareAndSet(
        await judgedIn(DefinitionScheduleState.CreatingHost, schedules.get(record.reference)),
        { state: DefinitionScheduleState.Scheduled },
      );
      await assert.rejects(
        schedules.compareAndSet(
          await judgedIn(DefinitionScheduleState.Scheduled, schedules.get(record.reference)),
          { state: DefinitionScheduleState.Refused },
        ),
        TypeError,
      );
      await assert.rejects(
        schedules.compareAndSet(
          await judgedIn(DefinitionScheduleState.Scheduled, schedules.get(record.reference)),
          { state: DefinitionScheduleState.Missed, refusalCode: "occurrence-refused" },
        ),
        TypeError,
      );
      const refused = await schedules.compareAndSet(
        await judgedIn(DefinitionScheduleState.Scheduled, schedules.get(record.reference)),
        { state: DefinitionScheduleState.Refused, refusalCode: "occurrence-refused" },
      );
      assert.deepEqual(refused, {
        ...record,
        state: DefinitionScheduleState.Refused,
        cleanupComplete: false,
        cancellationOrigin: null,
        processLocator: null,
        refusalCode: "occurrence-refused",
      });
      assert.deepEqual(
        (await schedules.listForReconciliation((error) => { throw error; })).map(({ scheduleId }) => scheduleId),
        ["refused"],
      );
      await assert.rejects(
        schedules.compareAndSet(
          await judgedIn(DefinitionScheduleState.Refused, schedules.get(record.reference)),
          { state: DefinitionScheduleState.Cancelled },
        ),
        /illegal schedule transition/u,
      );
      const unchanged = await schedules.requestCancellation(record.reference);
      assert.equal(unchanged?.state, DefinitionScheduleState.Refused);
      const cleaned = await schedules.compareAndSet(
        await judgedIn(DefinitionScheduleState.Refused, schedules.get(record.reference)),
        { state: DefinitionScheduleState.Refused, cleanupComplete: true },
      );
      assert.deepEqual(cleaned, { ...refused, cleanupComplete: true });
      assert.deepEqual(await schedules.listForReconciliation((error) => { throw error; }), []);
      assert.deepEqual(await schedules.get(record.reference), cleaned);
    });
  });

  test(`${label}: a date that a schedule holds is refused with that one's name, and whether it was cancelled`, async () => {
    await usingFixture(createFixture, async ({ definitions, schedules }) => {
      const definition = await definitions.allocateNext(timerMetadata(), null, []);
      const later = await definitions.allocateNext(timerMetadata(), null, []);
      const reference = scheduleReference(definition, "first");
      const { record } = await schedules.reserve(schedule(definition, "first", 1));
      const holderTold = async (version: typeof definition) => {
        const taken = schedule(version, "second", 2);
        Object.assign(taken.identity, { processInstanceId: record.identity.processInstanceId });
        const refused: unknown = await schedules.reserve(taken).then(() => null, (error: unknown) => error);
        assert.ok(refused instanceof DefinitionScheduleConflictError);
        return refused.holder;
      };
      assert.deepEqual(await holderTold(definition), { scheduleId: "first", isCancelled: false });
      assert.equal(await holderTold(later), null, "the list of that version lacks it");
      await schedules.compareAndSet(record, { state: DefinitionScheduleState.CreatingHost });
      const cancelling = (await schedules.requestCancellation(reference))!;
      assert.equal(cancelling.state, DefinitionScheduleState.Cancelling);
      assert.deepEqual(await holderTold(definition), { scheduleId: "first", isCancelled: false }, "it may still start its instance");
      await schedules.compareAndSet(cancelling, { state: DefinitionScheduleState.Cancelled });
      assert.deepEqual(await holderTold(definition), { scheduleId: "first", isCancelled: true });
    });
  });

  test(`${label}: only a schedule being cancelled is taken away, and only as it was judged`, async () => {
    await usingFixture(createFixture, async ({ definitions, schedules }) => {
      const definition = await definitions.allocateNext(timerMetadata(), null, []);
      const [first, second] = [schedule(definition, "first", 1), schedule(definition, "second", 2)];
      for (const { reference } of [(await schedules.reserve(first)).record, (await schedules.reserve(second)).record]) {
        await schedules.compareAndSet(
          await judgedIn(DefinitionScheduleState.Creating, schedules.get(reference)), { state: DefinitionScheduleState.CreatingHost });
      }
      const open = await judgedIn(DefinitionScheduleState.CreatingHost, schedules.get(first.reference));
      await assert.rejects(schedules.remove(open), DefinitionScheduleIntegrityError);
      const cancelling = await schedules.requestCancellation(first.reference);
      assert(cancelling !== null);
      assert.equal(await schedules.remove({ ...cancelling, dueAt: "2026-11-09T12:00:09.000Z" }), false);
      assert.deepEqual(await schedules.get(first.reference), cancelling);
      assert.equal(await schedules.remove(cancelling), true);
      assert.equal(await schedules.remove(cancelling), false);
      assert.equal(await schedules.get(first.reference), null);
      assert.deepEqual((await schedules.listForDefinition(definition)).map(({ reference }) => reference.scheduleId), ["second"]);
    });
  });

  test(`${label}: one engine occurrence belongs to at most one public schedule identity`, async () => {
    await usingFixture(createFixture, async ({ definitions, schedules }) => {
      const definition = await definitions.allocateNext(timerMetadata(), null, []);
      const first = schedule(definition, "first", 1);
      await schedules.reserve(first);
      const taken = schedule(definition, "second", 2);
      Object.assign(taken.identity, { processInstanceId: first.identity.processInstanceId });
      await assert.rejects(schedules.reserve(taken), DefinitionScheduleConflictError);
      assert.equal(await schedules.get(taken.reference), null);
      assert.deepEqual(
        (await schedules.listForDefinition(definition)).map(({ reference }) => reference.scheduleId),
        ["first"],
      );
      assert.equal((await schedules.get(first.reference))?.identity.hostScheduleId, "host-schedule-1");
      assert.deepEqual(await schedules.reserve(first), {
        inserted: false,
        record: {
          ...first,
          state: DefinitionScheduleState.Creating,
          cleanupComplete: false,
          cancellationOrigin: null,
          processLocator: null,
          refusalCode: null,
        },
      });
    });
  });

  test(`${label}: a due instant with milliseconds and an unresolved Timer start duration round-trip exactly`, async () => {
    await usingFixture(createFixture, async ({ definitions, schedules }) => {
      const fixed = await definitions.allocateNext(timerMetadata(), null, []);
      const fractional = schedule(fixed, "fractional", 1, "2026-11-09T12:00:01.250Z");
      await schedules.reserve(fractional);
      assert.equal((await schedules.get(fractional.reference))?.dueAt, "2026-11-09T12:00:01.250Z");
      const unresolved = await definitions.allocateNext(timerMetadata(null), null, []);
      const dated = schedule(unresolved, "unresolved", 2, "2026-11-09T12:00:00.001Z");
      assert.equal(dated.timerStart.durationMs, null);
      await schedules.reserve(dated);
      const stored = await schedules.get(dated.reference);
      assert.equal(stored?.timerStart.durationMs, null);
      assert.deepEqual(stored?.definition.startCapabilities.timerStarts, [
        { startEventId: "TimerStart", durationMs: null },
      ]);
      assert.equal(stored?.dueAt, "2026-11-09T12:00:00.001Z");
      assert.deepEqual(
        (await schedules.listForDefinition(unresolved)).map(({ timerStart }) => timerStart.durationMs),
        [null],
      );
    });
  });
}
