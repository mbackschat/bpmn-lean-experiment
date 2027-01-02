/** The pages of the lists of tasks that are cut from a list in memory, and the places between them. */
import assert from "node:assert/strict";
import { test } from "node:test";

import { ListPlaceError, maximumListPlaceLength } from "@bpmn-lean/platform-contracts";
import { FakeActorResolver, OperationsAuthorizationPolicy, TaskAuthorizationPolicy } from "@bpmn-lean/platform-identity-policy";
import { boundedKey, decodeTaskPlace, encodeTaskPlace, standsBackAfter, TaskPart, WorkService, WorkTaskList } from "@bpmn-lean/platform-work";
import type { EntrySearch, TaskPlace } from "@bpmn-lean/platform-work";

type Open = Readonly<{ id: string; elementId?: string; group?: string; claimedBy?: string }>;

const definition = {
  processId: "Order", version: 1, source: { kind: "bpmnSource", id: "order.bpmn", sha256: "a".repeat(64), byteLength: 1, declaredEncoding: null, decodedAs: "UTF-8" },
  semanticProfile: "profile", startCapabilities: { messageStarts: [], timerStarts: [] }, sourceOverlay: null,
} as const;
const padded = (number: number): string => String(number).padStart(4, "0");
const instances = (count: number, more: Partial<Open> = {}): Open[] => Array.from({ length: count }, (_, index) => ({ id: `i-${padded(index)}`, ...more }));

/** A platform in local mode whose engine has the tasks of `open`, which stand as their instances were registered. A test may change them. */
function platform(open: Open[], { groups = ["reviewers"], shownTasks = 100, countedTasks = 1_000 }: Readonly<{ groups?: readonly string[]; shownTasks?: number; countedTasks?: number }> = {}) {
  const places = new Map<string, number>();
  const placed = (id: string): number => {
    if (!places.has(id)) places.set(id, places.size + 1);
    return places.get(id)!;
  };
  const registered = () => [...new Set(open.map(({ id }) => id))].map((id) => ({ instance: { processInstanceId: id, definition }, locator: "private", observation: "active", place: placed(id) } as const))
    .toSorted((left, right) => left.place - right.place);
  const elementOf = ({ elementId = "Step" }: Open) => elementId;
  const service = new WorkService({
    repository: {
      listNonclosed: async (limit, after) => registered().filter(({ place }) => place > (after === undefined ? 0 : placed(after.instance.processInstanceId))).slice(0, limit),
      listUnreadable: async () => [], getProcessRegistration: async () => null, recordObservation: async () => undefined,
      getClaim: async ({ hostingProcessInstanceId, taskId }) => {
        const claimedBy = open.find((one) => one.id === hostingProcessInstanceId && elementOf(one) === taskId.elementId)?.claimedBy;
        return claimedBy === undefined ? { claimGeneration: 0, claim: null } : { claimGeneration: 1, claim: { actorId: claimedBy, generation: 1 } };
      },
    },
    gateway: { observeOpenWork: async ({ hostingProcessInstanceId: id }) => ({ status: "open", unsupportedTasks: [], openUserTasks: open.filter((one) => one.id === id).map((one) => ({
      id: { processInstanceId: id, elementId: elementOf(one), activation: 1 }, name: null, state: "active", metadata: { assignment: { candidates: [{ kind: "group", id: one.group ?? "reviewers" }] } },
    })) }) },
    ends: { hasKnownEnd: async () => false }, hasUnrecordedInstances: async () => false, actors: new FakeActorResolver({ id: "ada", groups: [...groups] }),
    authorization: new TaskAuthorizationPolicy("operators"), operationsAuthorization: new OperationsAuthorizationPolicy("operators"),
    catalogs: { readHumanTaskCatalog: async () => null, readCalledDefinition: async () => null }, limits: { maxProcesses: 10_000, shownTasks, countedTasks }, reportUnread: assert.fail,
  });
  const page = async (after?: string, { search, list = WorkTaskList.Inbox }: Readonly<{ search?: EntrySearch; list?: WorkTaskList }> = {}) => {
    const { tasks, allTasks, nextPage } = await service.listTasks({ list, ...(search === undefined ? {} : { search }), ...(after === undefined ? {} : { after: decodeTaskPlace(after, list) }) });
    return { named: tasks.map(({ task: { id } }) => id.elementId === "Step" ? id.processInstanceId : `${id.processInstanceId}/${id.elementId}`), allTasks, nextPage };
  };
  const pages = async (asked?: Parameters<typeof page>[1]) => {
    const all = [await page(undefined, asked)];
    while (all.at(-1)!.nextPage !== undefined) all.push(await page(all.at(-1)!.nextPage, asked));
    return all;
  };
  return { page, pages };
}

test("the pages together have every task once and in order, and each says how many there are", async () => {
  const open = instances(250);
  const all = await platform(open).pages();
  assert.deepEqual(all.map(({ named }) => named.length), [100, 100, 50]);
  assert.deepEqual(all.flatMap(({ named }) => named), open.map(({ id }) => id));
  assert.deepEqual(all.map(({ allTasks }) => allTasks), [{ counted: 250 }, { counted: 250 }, { counted: 250 }]);
  assert.equal((await platform(instances(200)).pages()).length, 2, "no empty page follows a full one");
  const whole = await platform(instances(100)).page();
  assert.deepEqual([whole.named.length, whole.allTasks, whole.nextPage], [100, undefined, undefined]);
});

test("a list is counted up to a limit, and from there on only said to have more", async () => {
  const limits = { shownTasks: 2, countedTasks: 5 };
  assert.deepEqual([(await platform(instances(5), limits).page()).allTasks, (await platform(instances(6), limits).page()).allTasks], [{ counted: 5 }, { counted: 5, isMore: true }]);
});

test("a later page begins after its place, whatever is done or comes before it, and also where the task of the place is gone", async () => {
  const open = instances(6);
  const { page } = platform(open, { shownTasks: 2 });
  const { nextPage } = await page();
  assert.deepEqual((await page(nextPage)).named, ["i-0002", "i-0003"]);
  open.splice(0, 2);
  assert.deepEqual((await page(nextPage)).named, ["i-0002", "i-0003"]);
  open.push({ id: "new" });
  open[2] = { ...open[2]!, claimedBy: "ada" };
  assert.deepEqual([(await page(nextPage)).named, (await page()).named], [["i-0002", "i-0003"], ["i-0004", "i-0002"]]);
  open.splice(0);
  assert.deepEqual(await page(nextPage), { named: [], allTasks: { counted: 0 }, nextPage: undefined });
});

test("the own tasks fill the first pages, and the free ones follow them", async () => {
  const open = [...instances(3), ...instances(5, { claimedBy: "ada" }).map((one) => ({ ...one, id: `own-${one.id}` }))];
  const all = await platform(open, { shownTasks: 2 }).pages();
  assert.deepEqual(all.map(({ named }) => named), [["own-i-0000", "own-i-0001"], ["own-i-0002", "own-i-0003"], ["own-i-0004", "i-0000"], ["i-0001", "i-0002"]]);
});

test("a large instance gives its first tasks of a group, and lets those of others go before the rest, for whoever sees only some of them, too", async () => {
  const large = Array.from({ length: standsBackAfter + 2 }, (_, index) => ({ id: "large", elementId: `T${padded(index)}` }));
  const named = large.map(({ id, elementId }) => `${id}/${elementId}`);
  const open: Open[] = [...large, { id: "large", elementId: "Z", group: "clerks" }, { id: "small" }];
  assert.deepEqual((await platform(open).page()).named, [...named.slice(0, standsBackAfter), "small", ...named.slice(standsBackAfter)]);
  // Another person holds the first one, and still it counts.
  open[0] = { ...open[0]!, claimedBy: "ben" };
  assert.deepEqual((await platform(open).page()).named, [...named.slice(1, standsBackAfter), "small", ...named.slice(standsBackAfter)]);
  assert.deepEqual((await platform(open, { groups: ["clerks"] }).page()).named, ["large/Z"]);
});

test("the claimed tasks come in pages by the names of who holds them", async () => {
  const holders = ["\u{1f600}", "bob", "ada", "bob", "bob"];
  const open = holders.map((claimedBy, index) => ({ id: `i-${String(index)}`, claimedBy }));
  const all = await platform([...open, { id: "free" }], { groups: ["operators"], shownTasks: 2 }).pages({ list: WorkTaskList.Claimed });
  assert.deepEqual(all.map(({ named }) => named), [["i-2", "i-1"], ["i-3", "i-4"], ["i-0"]]);
  assert.deepEqual(all.at(-1)!.allTasks, { counted: 5 });
});

test("the matches of a search come in pages of their own, and only they are counted", async () => {
  const search: EntrySearch = async (entries) => ({ matches: entries.map(({ processInstanceId }) => Number(processInstanceId.slice(2)) % 2 === 1), hasAllKeys: true });
  const all = await platform(instances(10), { shownTasks: 2 }).pages({ search });
  assert.deepEqual(all.map(({ named }) => named), [["i-0001", "i-0003"], ["i-0005", "i-0007"], ["i-0009"]]);
  assert.deepEqual(all[0]!.allTasks, { counted: 5 });
});

const order = { rank: 50, standsBack: false, place: 7, processInstanceId: "order-4711", elementId: "Prüfen", activation: 2 };
const free: TaskPlace = { part: TaskPart.Free, order };
const claimed: TaskPlace = { part: TaskPart.Claimed, holderKey: boundedKey("bob"), order };

test("a place is read as it was written, and nothing else is taken for one", () => {
  for (const place of [free, { ...free, part: TaskPart.Own }] as const) assert.deepEqual(decodeTaskPlace(encodeTaskPlace(place), WorkTaskList.Inbox), place);
  assert.deepEqual(decodeTaskPlace(encodeTaskPlace(claimed), WorkTaskList.Claimed), claimed);
  const written = (value: unknown) => Buffer.from(typeof value === "string" ? value : JSON.stringify(value)).toString("base64url");
  const parts = ["free", 50, false, 7, "order-4711", "Prüfen", 2];
  assert.deepEqual(decodeTaskPlace(written(parts), WorkTaskList.Inbox), free);
  const wrong = [
    "", "x", written("{"), written("{}"), written(null), written(parts.slice(0, 6)), written([...parts, "Ym9i"]), written(JSON.stringify(parts).replace(",", ", ")),
    ...[[0, "claimed"], [0, "other"], [1, 101], [1, -1], [1, "50"], [2, 0], [3, 1.5], [3, 2 ** 60], [4, ""], [4, 1], [5, "\ud800"], [6, null]].map(([index, value]) => written(parts.with(Number(index), value as never))),
  ];
  for (const text of wrong) assert.throws(() => decodeTaskPlace(text, WorkTaskList.Inbox), ListPlaceError, text);
  assert.throws(() => decodeTaskPlace(encodeTaskPlace(claimed), WorkTaskList.Inbox), ListPlaceError);
  assert.throws(() => decodeTaskPlace(encodeTaskPlace(free), WorkTaskList.Claimed), ListPlaceError);
  for (const holder of ["", "a".repeat(400)]) assert.throws(() => decodeTaskPlace(written(["claimed", ...parts.slice(1), holder]), WorkTaskList.Claimed), ListPlaceError);
});

test("names of any length leave the next page to be read, which then begins at most too early", () => {
  for (const name of ["x".repeat(1_024), "\u0001".repeat(1_024), "\u{1f600}".repeat(3_000), `${"a".repeat(1_399)}é`]) {
    const place: TaskPlace = { part: TaskPart.Claimed, holderKey: boundedKey(name), order: { ...order, processInstanceId: name, elementId: name } };
    const text = encodeTaskPlace(place);
    assert.ok(text.length <= maximumListPlaceLength, `${String(text.length)} characters`);
    const read = decodeTaskPlace(text, WorkTaskList.Claimed);
    assert.ok(name.startsWith(read.order.processInstanceId) && name.startsWith(read.order.elementId));
    assert.deepEqual(read.part === TaskPart.Claimed && read.holderKey, boundedKey(name));
  }
});
