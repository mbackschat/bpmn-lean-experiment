/**
 * A conditional write takes effect only on the row that was judged: whichever column of it was written over since, nothing
 * more is written. The columns are the stored row's own, so a new one is covered from its first day. Run against every
 * store of the three lifecycles that wait for an engine between reading a row and moving it.
 */
import assert from "node:assert/strict";
import { test } from "node:test";
import { isDeepStrictEqual } from "node:util";

import type {
  ConfirmedProcessInstanceRepository,
  DefinitionMetadata,
  DefinitionScheduleRepository,
  MessageStartPublicationRepository,
  NewDefinitionMetadata,
} from "@bpmn-lean/platform-definitions";

import { judgedIn } from "./judged-row.ts";

type Columns = Readonly<Record<string, unknown>>;
/** One stored row, found by the public identity in its `key` column. */
export type StoredRowAddress = Readonly<{ table: string; key: string; id: string }>;

export type JudgedRowStore = Readonly<{
  definition: DefinitionMetadata;
  publications: MessageStartPublicationRepository;
  schedules: DefinitionScheduleRepository;
  instances: ConfirmedProcessInstanceRepository;
  read: (row: StoredRowAddress) => Promise<Columns>;
  /** Writes over one column past the repositories; throws when the store itself refuses the value there. */
  rewrite: (row: StoredRowAddress, column: string, value: unknown) => Promise<void>;
  close: () => Promise<void>;
}>;

const messageStart = {
  startEventId: "MessageStart",
  channel: { kind: "operationMessage", interfaceId: "Orders", interfaceOperationId: "SubmitOrder", messageId: "OrderSubmitted" },
} as const;
const timerStart = { startEventId: "TimerStart", durationMs: 1_000 };
const startCommandBytes = new TextEncoder().encode('{"initialVariables":[]}');

export const judgedRowMetadata = (source: NewDefinitionMetadata["source"]): NewDefinitionMetadata => ({
  processId: "Process", source, semanticProfile: "profile",
  startCapabilities: { messageStarts: [messageStart], timerStarts: [timerStart] }, sourceOverlay: null,
});

type ConditionalWrite = Readonly<{
  table: string;
  key: string;
  /** Columns another process may change without touching what was judged. */
  free?: readonly string[];
  /** A column every store lets be written over, so that the test cannot pass by having rewritten nothing. */
  certain: string;
  /** Stores a row under `id` and answers the write of a process that judged it as it is now. */
  judge: (store: JudgedRowStore, id: string) => Promise<() => Promise<unknown>>;
}>;

const scheduleOf = async ({ schedules, definition }: JudgedRowStore, id: string) => (await schedules.reserve({
  reference: { processId: definition.processId, version: definition.version, scheduleId: id },
  definition, timerStart, dueAt: "2026-08-17T12:00:01.000Z",
  identity: { processInstanceId: `instance:${id}`, hostScheduleId: `host:${id}` },
})).record;

const directOf = async ({ instances, definition }: JudgedRowStore, id: string) => (await instances.reserveDirect({
  instance: { processInstanceId: id, definition }, locator: `locator:${id}`,
  intent: { protocol: "direct-start-v1", intentSha256: "2".repeat(64) }, startCommandBytes,
})).record;

/**
 * `confirmation_stored`, which the shared store alone has, may change under a judged Message start. It says of an accepted start
 * whose confirmation is stored that recovery need not look at it, and is set in that state only. Neither write can carry it to
 * another start: a move never leads back to `accepted`, and a take-over is refused for an accepted start and stores a new row,
 * which begins without the mark.
 */
const message = { table: "message_start_publications", key: "publication_id", certain: "intent_sha256", free: ["confirmation_stored"] };
const schedule = { table: "definition_schedules", key: "schedule_id", certain: "host_schedule_id" };
const instance = { table: "confirmed_process_instances", key: "process_instance_id", certain: "work_locator" };

const publicationOf = ({ definition }: JudgedRowStore, id: string, intent: string) => ({
  publicationId: id, definition, messageStart,
  identity: { processInstanceId: `instance:${id}`, commandId: `command:${id}`, workflowId: `workflow:${id}` },
  intent: { protocol: "message-start-v1", intentSha256: intent.repeat(64) },
});

const writes: Readonly<Record<string, ConditionalWrite>> = {
  "a move of a Message start": {
    ...message,
    judge: async (store, id) => {
      const { record } = await store.publications.reserve(publicationOf(store, id, "1"));
      return () => store.publications.compareAndSet(record, "starting");
    },
  },
  "the start that the engine holds, in the place of a wrong Message start": {
    ...message,
    judge: async (store, id) => {
      const { record } = await store.publications.reserve(publicationOf(store, id, "1"));
      return async () => {
        const held = { ...publicationOf(store, id, "3"), businessKey: "4711" };
        const taken = await store.publications.takeOver(record, held);
        if (taken !== null) assert.deepEqual(taken, { ...held, state: "accepted" });
        return taken;
      };
    },
  },
  "the start that the engine holds, in the place of a wrong direct start": {
    ...instance,
    judge: async (store, id) => {
      const record = await directOf(store, id);
      const held = { instance: record.instance, locator: `held:${id}`, intent: { protocol: "direct-start-v1", intentSha256: "3".repeat(64) },
        startCommandBytes: new TextEncoder().encode('{"initialVariables":[{"name":"held","value":{"kind":"string","value":"one"}}]}') };
      return async () => {
        const taken = await store.instances.takeOver(record, held);
        if (taken !== null) assert.deepEqual(taken, { ...held, state: "confirmed", operatePending: true, workPending: true });
        return taken;
      };
    },
  },
  "a move of a Schedule": {
    ...schedule,
    judge: async (store, id) => {
      const record = await scheduleOf(store, id);
      return () => store.schedules.compareAndSet(record, { state: "creatingHost" });
    },
  },
  "the end of a Schedule's cleanup": {
    ...schedule,
    judge: async (store, id) => {
      const { reference } = await scheduleOf(store, id);
      await store.schedules.compareAndSet(await judgedIn("creating", store.schedules.get(reference)), { state: "creatingHost" });
      const record = await store.schedules.compareAndSet(
        await judgedIn("creatingHost", store.schedules.get(reference)), { state: "missed" });
      assert(record !== null);
      return () => store.schedules.compareAndSet(record, { state: "missed", cleanupComplete: true });
    },
  },
  "a move of a direct start": {
    ...instance,
    judge: async (store, id) => {
      const record = await directOf(store, id);
      return () => store.instances.compareAndSetState(record, "starting");
    },
  },
  "the acknowledgement of a delivery": {
    ...instance, free: ["operate_pending", "work_pending"],
    judge: async (store, id) => {
      const starting = await store.instances.compareAndSetState(await directOf(store, id), "starting");
      assert(starting !== null);
      const record = await store.instances.compareAndSetState(starting, "confirmed");
      assert(record !== null);
      return () => store.instances.acknowledge(record, "operate");
    },
  },
};

/** Some other value of the kind a column holds. */
function another(value: unknown): unknown {
  if (value === null) return "x";
  if (value instanceof Uint8Array) return Buffer.concat([value, Buffer.from("x")]);
  if (typeof value === "string") return /^[0-9a-f]{64}$/u.test(value) ? "9".repeat(64) : `${value}x`;
  if (typeof value === "number") return value + 1;
  if (typeof value === "boolean") return !value;
  throw new TypeError(`a stored column holds a ${typeof value}`);
}

/** `refuses` tells whether the store's own constraints may refuse a value; otherwise every column must be written over. */
export function registerJudgedRowContract(name: string, refuses: boolean, open: () => Promise<JudgedRowStore>): void {
  for (const [title, { table, key, free = [], certain, judge }] of Object.entries(writes)) {
    test(`${name}: ${title} takes effect on the judged row alone`, async () => {
      const store = await open();
      try {
        const untouched = { table, key, id: "untouched" };
        const effective = await judge(store, untouched.id);
        const columns = await store.read(untouched);
        assert.notEqual(await effective(), null);
        assert.ok(!isDeepStrictEqual(await store.read(untouched), columns));

        const rewritten: string[] = [];
        for (const column of Object.keys(columns).filter((each) => each !== key && !free.includes(each))) {
          const row = { table, key, id: `other ${column}` };
          const write = await judge(store, row.id);
          try {
            await store.rewrite(row, column, another((await store.read(row))[column]));
          } catch (error: unknown) {
            if (!refuses) throw error;
            continue;
          }
          const before = await store.read(row);
          assert.equal(await write().catch(() => null), null, column);
          assert.deepEqual(await store.read(row), before, column);
          rewritten.push(column);
        }
        assert.ok(rewritten.includes(certain));
      } finally {
        await store.close();
      }
    });
  }
}
