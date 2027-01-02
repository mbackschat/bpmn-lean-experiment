/**
 * The statements that the backup guide prints under "If a single record cannot be read", each run as it stands there on a store with exactly
 * that damage: what it brings back, what it leaves alone and what is lost. Run against both stores, with the real gateway on the engine in process.
 */
import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import { test } from "node:test";

import { DiagnosedFailure, TimerStartSetter, TimerStartState, TimerStartWish, withoutPerson } from "@bpmn-lean/platform-contracts";
import type { DamagedEntry } from "@bpmn-lean/platform-contracts";
import {
  ConfirmedProcessInstancePublicationService, DefinitionDeploymentService, DefinitionScheduleService, DefinitionTimerStartService, DefinitionVersionPendingError,
  InMemoryConfirmedProcessInstanceRepository,
} from "@bpmn-lean/platform-definitions";
import type { DefinitionEngineNames, DefinitionScheduleRepository, DefinitionTimerStartRepository, ExactArtifactStore } from "@bpmn-lean/platform-definitions";
import {
  BpmnDefinitionScheduleGateway, BpmnEngineGateway, BpmnTimerStartGateway, definitionScheduleHostId,
} from "@bpmn-lean/platform-engine-gateway";
import type { DefinitionTimerHost } from "@bpmn-lean/platform-engine-gateway";
import { createMemoryEngineHostRuntime } from "@bpmn-lean/platform-engine-gateway/testing";

import { guide, inLocalMode, printedBlocks } from "../../../../../scripts/backup-guide-commands.ts";
import { callingFile } from "./calling-files.ts";
import { profile } from "./decision-file-platform.ts";
import { hourMs, nightly } from "./timer-start-platform.ts";

/** Where a store keeps a part of a record's key: in the row and once more in an index of the table, of which a failing disk can hit one alone. */
export type DamagedPlace = "index" | "table" | "index and table";
type DefinitionTable = "definition_versions" | "definition_processes" | "definition_engine_registrations" | "definition_timer_starts" | "definition_schedules";
export type DamagedPart = Readonly<{ table: DefinitionTable; column: "process_id" | "version" | "process_instance_id" | "host_schedule_id"; processId: string; version: number; byte?: number }>;

export type RepairedStore = Readonly<{
  artifacts: ExactArtifactStore;
  definitions: ConstructorParameters<typeof DefinitionDeploymentService>[2] & DefinitionEngineNames;
  timers: DefinitionTimerStartRepository;
  schedules: DefinitionScheduleRepository;
  /** The SQL of a value for a stored name that is no text. */
  unreadableText: string;
  /** Changes the first byte of one part of a record to `byte`: by default of a text to one of no text, and of a small number so that it is `lostVersion`. The records beside it keep theirs. */
  damage(part: DamagedPart, place: DamagedPlace): Promise<void>;
  /** The delivered file with the query for this store. */
  query: URL;
  /** Runs one statement in the words of the guide, which are those of PostgreSQL, and returns its rows. */
  run(statement: string): Promise<readonly Readonly<Record<string, unknown>>[]>;
  /** What goes on by itself in this mode, once: the open versions and the timers that are due. */
  round(platform: Readonly<{ deployment: DefinitionDeploymentService; timers: DefinitionTimerStartService; engine: BpmnEngineGateway }>, reportFailure: (error: unknown) => void): Promise<void>;
  close(): Promise<void>;
}>;

/** What the guide prints under `heading`, with the names of a log line in place of its own where they are others. */
async function statements(heading: string, names: Readonly<Record<string, string>> = {}): Promise<readonly string[]> {
  const blocks = await printedBlocks(guide, heading, "sql");
  for (const own of Object.keys(names)) assert.ok(blocks.some((block) => block.includes(own)), `no statement of the guide has ${own}`);
  return blocks.map((block) => Object.entries(names).reduce((statement, [own, other]) => statement.replaceAll(own, other), block));
}

/** A record as the query shows it, with the process and the version that its statement writes, if it has one. */
type Line = readonly [record: string, stored: string, version: number, process: string | null, number: number | null];

/**
 * What the guide has done before every repair, done as it says there: the `repair` that the delivered query shows is run as it stands, and
 * the query is run again until it shows none. Returns what it showed first and last, and what the statements before it said that failed.
 */
async function begin(store: RepairedStore): Promise<Readonly<{ shown: readonly Line[]; left: readonly Line[]; failed: readonly string[] }>> {
  const [anew, inLocalWords, ...others] = await statements("Before every repair");
  const isLocal = store.query.pathname.endsWith(".local.sql");
  // Local mode keeps no days of history, so it has no such table.
  const inLocalStore = anew!.split("\n").filter((statement) => !statement.includes("definition_history_days"));
  assert.deepEqual([inLocalWords, others], [inLocalMode(inLocalStore.join("\n")), []]);
  const failed: string[] = [];
  for (const statement of isLocal ? inLocalStore : anew!.split("\n")) await store.run(statement).catch((error: unknown) => failed.push(`${statement.trim()} ${String(error)}`));
  const query = await readFile(store.query, "utf8");
  const look = async () => {
    const rows = await store.run(query);
    assert.ok(rows.every(({ database }) => typeof database === "string" && database.length > 0), "the database has its name in every look");
    const found = rows.filter(({ record }) => record !== null);
    const lines = found.map(({ record, stored, version, repair }): Line => {
      const [, process = null, number = null] = /process_id = (?:decode\()?'([\w.-]+)'(?:, 'escape'\))?, version = (\d+) WHERE/u.exec(String(repair)) ?? [];
      assert.equal(process === null, repair === null);
      return [String(record), String(stored), Number(version), process, number === null ? null : Number(number)];
    });
    return { lines, repair: found.find(({ repair }) => repair !== null) };
  };
  const first = await look();
  let last = first;
  for (let round = 1; last.repair !== undefined; round += 1) {
    assert.ok(round < 4 && last.lines.length === 1, "a statement stands alone, and helps");
    const { repair, answer } = last.repair;
    assert.equal(`UPDATE ${String((await store.run(String(repair).replace(/;$/u, " RETURNING version;"))).length)}`, answer);
    last = await look();
  }
  return { shown: first.lines, left: last.lines, failed };
}

function platform(store: RepairedStore) {
  const clock = { nowMs: Math.ceil(Date.now() / 1_000) * 1_000 };
  const { host } = createMemoryEngineHostRuntime({ taskQueue: "repairs", now: () => clock.nowMs });
  const limits = { maxSourceBytes: 1_048_576 } as const;
  const profileRelations = () => profile.bpmn.relationships;
  const engine = new BpmnEngineGateway({ ...limits, host, profileRelations });
  /** Whether the engine answers about versions, and those it was asked to register. */
  const at = { isAway: false, losesAnswers: false, isAwayForTimers: false, takesNoOrders: false, awayFrom: Infinity, isAwayForPlannedStarts: false, asked: [] as string[] };
  const register = engine.registerDefinitionVersion.bind(engine);
  engine.registerDefinitionVersion = async (request) => {
    at.asked.push(`${request.expectedProcessId}/${String(request.version)}`);
    if (at.isAway || request.version >= at.awayFrom) throw new Error("engine unavailable");
    const answer = await register(request);
    if (at.losesAnswers) throw new Error("the answer was lost");
    return answer;
  };
  let told: unknown[] = [];
  const reportFailure = (error: unknown): void => { told.push(error); };
  const now = () => clock.nowMs;
  const [timerGateway, scheduleHost] = [new BpmnTimerStartGateway(host), new BpmnDefinitionScheduleGateway({ limits: { maxBytes: limits.maxSourceBytes }, host, profileRelations })];
  const timerHost: DefinitionTimerHost = {
    order: async (...order) => at.isAwayForTimers || at.takesNoOrders ? await Promise.reject(new Error("engine unavailable")) : await timerGateway.order(...order),
    read: async (...read) => at.isAwayForTimers ? await Promise.reject(new Error("engine unavailable")) : await timerGateway.read(...read),
  };
  const place = scheduleHost.createOrCompare.bind(scheduleHost);
  scheduleHost.createOrCompare = async (request) => at.isAwayForPlannedStarts ? await Promise.reject(new Error("engine unavailable")) : await place(request);
  const timers = new DefinitionTimerStartService({
    repository: store.timers, definitions: store.definitions, host: timerHost, now, defaultWish: TimerStartWish.Active, reportFailure, inPersonsTime: withoutPerson,
  });
  const deployment = new DefinitionDeploymentService(engine, store.artifacts, store.definitions, null, async () => undefined, timers, reportFailure);
  const schedules = new DefinitionScheduleService({
    artifacts: store.artifacts, definitions: store.definitions, schedules: store.schedules, now, reportFailure, inPersonsTime: withoutPerson,
    host: scheduleHost,
    identities: { hostScheduleId: definitionScheduleHostId }, locators: { canonicalLocator: () => assert.fail("a planned start mints no locator") },
    confirmedInstances: new ConfirmedProcessInstancePublicationService({
      reportFailure, repository: new InMemoryConfirmedProcessInstanceRepository(),
      operate: { recordConfirmedProcessInstance: async () => undefined }, work: { recordConfirmedProcessInstance: async () => undefined },
    }),
  });
  return {
    at, clock, host, timers, timerHost, schedules, deployment,
    deploy: async (bytes: Uint8Array, timerStart: TimerStartWish | null = null): Promise<string> => {
      try {
        return (await deployment.deploy({ bytes, decisionFiles: [], sourceId: "s", semanticProfile: profile.id, expectedSha256: undefined, timerStart, asVersion: null })).status;
      } catch (error: unknown) {
        if (error instanceof DefinitionVersionPendingError) return "saved";
        throw error;
      }
    },
    /** As often as a process that waits for another one's answer needs. */
    rounds: async (): Promise<void> => { for (const _ of [1, 2]) await store.round({ deployment, timers, engine }, reportFailure); },
    /** The entries the operator was told of since the last call, each once. */
    named: (): readonly DamagedEntry[] => {
      const entries = told.flatMap((error) => {
        for (let one = error; one instanceof Error; one = one.cause) if (one instanceof DiagnosedFailure && one.entry !== undefined) return [one.entry];
        return [];
      });
      told = [];
      return [...new Map(entries.map((entry) => [JSON.stringify(entry), entry])).values()];
    },
    /** Each version of `processId` that the page lists, and how many it says are missing. */
    listed: async (processId: string) => {
      const { versions, unnamed } = await deployment.listDefinitionVersions(processId);
      return [versions.map(({ version }) => version), unnamed];
    },
    state: async (processId: string, version: number) => (await store.definitions.engineRegistration({ processId, version }))?.state ?? "waits",
  };
}

/** `places` are those that `damage` of this store can change, and `lostVersion` is what becomes of a version number, by default one that no version can have. */
export function registerSingleRecordRepairContract(
  name: string, { places, lostVersion }: Readonly<{ places: readonly DamagedPlace[]; lostVersion: number }>, open: () => Promise<RepairedStore>,
): void {
  const scenario = (title: string, run: (store: RepairedStore, at: ReturnType<typeof platform>) => Promise<void>) => {
    test(`${name}: ${title}`, async () => {
      const store = await open();
      try {
        await run(store, platform(store));
      } finally {
        await store.close();
      }
    });
  };

  const waiting = "Bringing a waiting version on";
  const damagedVersion = [{ kind: "definitionVersion", processId: "Check", version: 2 }];
  /** Versions 2 and, where `isLast` does not say otherwise, 3 of the process were sent while the engine was away, or took them and its answer was lost. */
  const sent = async (store: RepairedStore, { at, deploy, rounds, named }: ReturnType<typeof platform>, damage: string, { hasTaken = false, isLast = false, file = callingFile({ id: "Check" }) } = {}) => {
    assert.equal(await deploy(file), "deployed");
    [at.isAway, at.losesAnswers] = [!hasTaken, hasTaken];
    assert.equal(await deploy(file), "saved");
    [at.isAway, at.losesAnswers] = [true, false];
    if (!isLast) assert.equal(await deploy(file), "saved");
    await store.run(`UPDATE bpmn_platform.${damage} WHERE process_id = convert_to('Check', 'UTF8') AND version = 2`);
    at.isAway = false;
    at.asked.length = 0;
    await rounds();
    assert.deepEqual([at.asked, named()], [[], damagedVersion]);
  };

  for (const damage of ["definition_processes SET declared_json = '[5]'", "definition_processes SET called_json = '[5]'"]) for (const hasTaken of [false, true]) {
    scenario(`a waiting version that the engine ${hasTaken ? "took without an answer" : "never had"} comes into use after ${damage}, once that is written anew`, async (store, platform) => {
      const { at, deploy, deployment, rounds, named, listed, state } = platform;
      const file = callingFile({ id: "Check", calls: ["Score"] }, { id: "Check_2" });
      assert.equal(await deploy(callingFile({ id: "Score" })), "deployed");
      await sent(store, platform, damage, { hasTaken, file });
      assert.equal(await deploy(callingFile({ id: "Order", calls: ["Check"] })), "saved");
      await store.run((await statements(waiting, { '["Check"]': '["Check", "Check_2"]' }))[0]!);
      await rounds();
      assert.deepEqual([at.asked, await state("Check", 2), await state("Check", 3), await state("Order", 1)], [["Check/2", "Check/3", "Order/1"], "registered", "registered", "registered"]);
      assert.deepEqual([await listed("Check"), named()], [[[1, 2, 3], 0], []]);
      const [written, asSent] = await store.run("SELECT declared_json, called_json FROM bpmn_platform.definition_processes WHERE process_id = convert_to('Check', 'UTF8') AND version > 1 ORDER BY version");
      for (const column of ["declared_json", "called_json"]) assert.deepEqual(JSON.parse(String(written![column])), JSON.parse(String(asSent![column])));
      const [repaired, beside] = await Promise.all([2, 3].map(async (version) => await deployment.getCalls({ processId: "Check", version })));
      assert.deepEqual([repaired?.areProcessesKnown, repaired?.numbers.map(({ processId }) => processId)], [true, beside?.numbers.map(({ processId }) => processId)]);
      assert.deepEqual(repaired?.calls?.listed.map(({ caller, path }) => [caller.processId, path.map(({ processId }) => processId)]), [["Check", ["Score"]]], "the engine told what it calls");
    });
  }

  scenario("a waiting version written anew still waits for the waiting one that it calls, and calls that one", async (store, { at, deploy, deployment, rounds, named }) => {
    const [score, check] = [callingFile({ id: "Score" }), callingFile({ id: "Check", calls: ["Score"] })];
    for (const file of [score, check]) assert.equal(await deploy(file), "deployed");
    at.isAway = true;
    for (const file of [check, score]) assert.equal(await deploy(file), "saved");
    await store.run("UPDATE bpmn_platform.definition_processes SET called_json = '[5]' WHERE process_id = convert_to('Check', 'UTF8') AND version = 2");
    await store.run((await statements(waiting))[0]!);
    at.isAway = false;
    at.asked.length = 0;
    named();
    await rounds();
    assert.deepEqual([at.asked, named()], [["Score/2", "Check/2"], []]);
    const calls = await deployment.getCalls({ processId: "Check", version: 2 });
    assert.deepEqual(calls?.calls?.listed.map(({ path }) => path.map(({ upload }) => upload)), [[{ processId: "Score", version: 2 }]]);
  });

  for (const hasTaken of [false, true]) for (const isLast of [false, true]) {
    scenario(`a version whose own row cannot be read is given up, ${isLast ? "the last one" : "with a later one behind it"}, and the engine ${hasTaken ? "took it without an answer" : "never had it"}`, async (store, platform) => {
      const { at, deploy, deployment, rounds, named, listed, state } = platform;
      const [anew, giveUp, ...others] = await statements(waiting, { '["Score"]': "[]" });
      assert.equal(others.length, 0);
      await sent(store, platform, "definition_versions SET start_capabilities_json = '{\"timerStarts\": []}'", { hasTaken, isLast });
      await store.run(anew!);
      await rounds();
      assert.deepEqual([at.asked, await state("Check", 2)], [[], "waits"], "the first statement changes nothing here");
      named();

      await store.run(giveUp!);
      await rounds();
      assert.deepEqual([at.asked, await state("Check", 2)], [isLast ? [] : ["Check/3"], "refused"]);
      const later = isLast ? [] : [3];
      assert.deepEqual([await listed("Check"), named()], [[[1, ...later], 0], []]);
      if (hasTaken && isLast) await assert.rejects(deploy(callingFile({ id: "Check" })), "the very same file is the version that was given up");
      const next = isLast ? 3 : 4;
      assert.equal(await deploy(new TextEncoder().encode(`${new TextDecoder().decode(callingFile({ id: "Check" }))}<!-- sent anew -->`)), "deployed");
      assert.deepEqual([await listed("Check"), named()], [[[1, ...later, next], 0], []], "no number is given out twice");
      assert.equal(await deploy(callingFile({ id: "Order", calls: ["Check"] })), "deployed");
      const calls = await deployment.getCalls({ processId: "Order", version: 1 });
      assert.deepEqual(calls?.calls?.listed.map(({ path }) => path.map(({ upload }) => upload)), [[{ processId: "Check", version: next }]]);
      const { definitions, unnamed } = await deployment.listLatestDefinitions();
      assert.deepEqual([definitions.map(({ processId, version }) => [processId, version]).toSorted(), unnamed], [[["Check", next], ["Order", 1]], 0]);
    });
  }

  const damages = (["process_id", "version"] as const).flatMap((column) => places.map((place) => ({ column, place })));
  /** What the query shows of version 2 of `processId` in `table`, whose row has lost `column`. Without a damaged row it shows nothing. */
  const shownOf = (table: DefinitionTable, processId: string, { column, place }: (typeof damages)[number]): readonly Line[] => place === "index" ? [] : [[
    table, `${column === "process_id" ? "ff" : ""}${Buffer.from(processId).subarray(column === "process_id" ? 1 : 0).toString("hex")}`, column === "version" ? lostVersion : 2, processId, 2,
  ]];

  /** No other record proves the number of a version or of its timer, so only an index can lose it and get it back. */
  const provenDamages = damages.filter(({ column, place }) => column === "process_id" || place === "index");
  for (const { column, place } of provenDamages) for (const hasTaken of [false, true]) {
    scenario(`a waiting version whose ${column} is damaged in its ${place} gets it back from its other records, and all that waited come into use, where the engine ${hasTaken ? "took it without an answer" : "never had it"}`, async (store, { at, deploy, deployment, rounds, named, listed, state }) => {
      for (const id of ["Check", "Score"]) assert.equal(await deploy(callingFile({ id })), "deployed");
      [at.isAway, at.losesAnswers] = [!hasTaken, hasTaken];
      assert.equal(await deploy(callingFile({ id: "Score" })), "saved");
      [at.isAway, at.losesAnswers] = [true, false];
      assert.equal(await deploy(callingFile({ id: "Order", calls: ["Score"] })), "saved");
      await store.damage({ table: "definition_versions", column, processId: "Score", version: 2 }, place);
      at.isAway = false;
      at.asked.length = 0;
      // A number that a version can have would be registered as it stands, and PostgreSQL reads such a small table past its index.
      const isToldApart = lostVersion < 0 || (column === "process_id" && place !== "index");
      if (isToldApart) await rounds();
      // Nothing reads the key from the row where the index has it, so nobody notices this damage and nothing waits for it.
      const isNoticed = place !== "table";
      const entry = { kind: "definitionVersion", ...column === "version" ? { processId: "Score" } : { version: 2 } };
      if (isToldApart && isNoticed) assert.deepEqual([at.asked, named()], [[], [entry]]);
      if (isToldApart) assert.equal((await deployment.getCalls({ processId: "Order", version: 1 }))?.needsOperator, isNoticed ? true : undefined);

      assert.deepEqual(await begin(store), { shown: shownOf("definition_versions", "Score", { column, place }), left: [], failed: [] });
      named();
      await rounds();
      assert.deepEqual([at.asked, await state("Score", 2), await state("Order", 1)], [["Score/2", "Order/1"], "registered", "registered"]);
      assert.equal(await deploy(callingFile({ id: "Score" })), "deployed");
      assert.deepEqual([await listed("Score"), await listed("Order"), named()], [[[1, 2, 3], 0], [[1], 0], []]);
    });
  }

  for (const { column, place } of provenDamages) {
    scenario(`a version in use whose ${column} is damaged in its ${place} is the newest one again without its file`, async (store, { deploy, deployment, rounds, named, listed }) => {
      for (const id of ["Check", "Other", "Check"]) assert.equal(await deploy(callingFile({ id })), "deployed");
      await store.damage({ table: "definition_versions", column, processId: "Check", version: 2 }, place);
      assert.deepEqual(await begin(store), { shown: shownOf("definition_versions", "Check", { column, place }), left: [], failed: [] });
      await rounds();
      const { definitions, unnamed } = await deployment.listLatestDefinitions();
      assert.deepEqual([definitions.map(({ processId, version }) => [processId, version]), unnamed, await listed("Check"), named()], [[["Check", 2], ["Other", 1]], 0, [[1, 2], 0], []]);
      assert.equal(await deploy(callingFile({ id: "Check" })), "deployed");
    });

    for (const wish of Object.values(TimerStartWish)) scenario(`a timer that is ${wish} and whose ${column} is damaged in its ${place} is again what it was, and a newer version takes over from it`, async (store, { clock, host, deploy, rounds, named, timers }) => {
      const reference = { processId: "Nightly", version: 2 };
      for (const one of [1, 2]) assert.equal(await deploy(nightly(String(one))), "deployed");
      if (wish === TimerStartWish.Held) {
        assert.equal((await timers.change({ reference, state: wish, revision: (await timers.get(reference))!.revision, actorId: "olga" })).kind, "changed");
      }
      const whole = await timers.list();
      await store.damage({ table: "definition_timer_starts", column, processId: "Nightly", version: 2 }, place);
      if (place !== "index" && column === "process_id") assert.deepEqual([(await timers.list()).unnamed, named()], [1, [{ kind: "timerStart", version: 2 }]]);
      assert.deepEqual(await begin(store), { shown: shownOf("definition_timer_starts", "Nightly", { column, place }), left: [], failed: [] });
      named();
      await rounds();
      assert.deepEqual([await timers.list(), named()], [whole, []]);
      assert.equal(await deploy(nightly("3")), "deployed");
      assert.equal((await timers.get({ processId: "Nightly", version: 3 }))?.state, wish);
      clock.nowMs += hourMs + 1_000;
      await host.timers.run();
      await timers.settle("Nightly");
      assert.equal((await timers.get({ processId: "Nightly", version: 3 }))?.lastStart !== null, wish === TimerStartWish.Active);
    });

  }

  for (const { column, place } of damages) {
    scenario(`a planned start whose ${column} is damaged in its ${place} is in the list again, and can be cancelled`, async (store, { host, deploy, schedules, named }) => {
      for (const one of [1, 2]) assert.equal(await deploy(nightly(String(one), undefined, "Order"), TimerStartWish.Held), "deployed");
      const version = { processId: "Order", version: 2 };
      const [first] = (await schedules.occurrences(version, null, 1)).occurrences;
      await schedules.put({ ...version, scheduleId: "evening", dueAt: first!.dueAt });
      await store.damage({ table: "definition_schedules", column, processId: "Order", version: 2 }, place);
      assert.deepEqual(await begin(store), { shown: shownOf("definition_schedules", "Order", { column, place }), left: [], failed: [] });
      named();
      assert.deepEqual((await schedules.list(version)).schedules.map(({ scheduleId, status }) => [scheduleId, status]), [["evening", "scheduled"]]);
      assert.equal((await schedules.delete({ ...version, scheduleId: "evening" }))?.status, "cancelled");
      assert.deepEqual([(await host.schedules.describe(definitionScheduleHostId({ ...version, scheduleId: "evening" })))?.paused, named()], [true, []]);
    });

    // On PostgreSQL what the platform writes anew here depends on how the database chooses to read, so only what it surely misses is damaged.
    for (const table of lostVersion < 0 || (column === "process_id" && place !== "index") ? ["definition_processes", "definition_engine_registrations"] as const : []) {
      scenario(`a version of which ${table} has the ${column} damaged in its ${place} is in use as before, and the repair of a timer beside it goes on`, async (store, { at, deploy, rounds, named, listed, state, timers }) => {
        assert.equal(await deploy(nightly("one")), "deployed");
        const timer = await timers.list();
        for (const _ of [1, 2]) assert.equal(await deploy(callingFile({ id: "Check" })), "deployed");
        at.isAway = true;
        assert.equal(await deploy(callingFile({ id: "Check" })), "saved");
        at.isAway = false;
        await store.damage({ table, column, processId: "Check", version: 2 }, place);
        await rounds();
        assert.deepEqual([await state("Check", 2), await state("Check", 3), await listed("Check"), named()], ["registered", "registered", [[1, 2, 3], 0], []]);

        await store.run("UPDATE bpmn_platform.definition_timer_starts SET engine_timer_json = 'no timer'");
        const { shown, left, failed } = await begin(store);
        // A number that is gone and what the engine answered are not written back: the platform goes on without them.
        // The index of the answers cannot be built anew once the platform has written the missing one again, and the query then reads it as it is.
        const [line] = shownOf(table, "Check", { column, place: table === "definition_engine_registrations" ? "table" : place });
        const isProven = table === "definition_processes" && column === "process_id";
        const lines: readonly Line[] = line === undefined ? [] : [isProven ? line : [line[0], line[1], line[2], null, null]];
        // What the platform missed there and wrote once more stands there twice, so the page shows a timer twice.
        assert.deepEqual([shown, left, failed.filter((one) => !one.startsWith(`REINDEX TABLE bpmn_platform.${table}; Error: UNIQUE constraint failed: ${table}.`))], [lines, isProven ? [] : lines, []]);
        await store.run((await statements("Having a timer read anew"))[0]!);
        await rounds();
        const { timerStarts, ...others } = await timers.list();
        const once = failed.length === 0 ? timerStarts : timerStarts.filter(({ processId }, at) => timerStarts.findIndex((one) => one.processId === processId) === at);
        assert.deepEqual([{ timerStarts: once, ...others }, await state("Check", 2), await listed("Check"), named()], [timer, "registered", [[1, 2, 3], 0], []]);
        assert.equal(await deploy(callingFile({ id: "Check" })), "deployed");
      });
    }
  }

  const lost = { column: "process_id", place: "index and table" } as const;
  /** Two processes in use, and a second version of each that waits, of which `Check` calls `Score`. */
  const twoWaiting = async ({ at, deploy }: ReturnType<typeof platform>) => {
    for (const calls of [false, true]) {
      at.isAway = calls;
      for (const file of [callingFile({ id: "Score" }), callingFile({ id: "Check", calls: ["Score"] })]) assert.equal(await deploy(file), calls ? "saved" : "deployed");
    }
    at.isAway = false;
    at.asked.length = 0;
  };
  const hex = (text: string) => Buffer.from(text).toString("hex");
  const sound: Line = ["definition_versions", hex("Check"), 2, null, null];

  for (const place of places) for (const { column, byte, stored, version } of [
    { column: "process_id", byte: 0xff, stored: `ff${hex("heck")}`, version: 2 },
    { column: "process_id", byte: 0x42, stored: hex("Bheck"), version: 2 },
    { column: "process_id", byte: 0x63, stored: hex("check"), version: 2 },
  ] as const) {
    scenario(`what a waiting version declares gets its ${column} back from the version, which is sound, after its first byte became ${String(byte)} in its ${place}`, async (store, platform) => {
      const { at, deployment, rounds, named, state } = platform;
      await twoWaiting(platform);
      await store.damage({ table: "definition_processes", column, processId: "Check", version: 2, byte }, place);
      assert.deepEqual(await begin(store), { shown: place === "index" ? [] : [["definition_processes", stored, version, "Check", 2]], left: [], failed: [] });
      await rounds();
      assert.deepEqual([at.asked, await state("Check", 2), named()], [["Score/2", "Check/2"], "registered", []], "it still waits for what it calls");
      const calls = await deployment.getCalls({ processId: "Check", version: 2 });
      assert.deepEqual(calls?.calls?.listed.map(({ path }) => path.map(({ upload }) => upload)), [[{ processId: "Score", version: 2 }]]);
    });
  }

  scenario("a name that is no text hides no other record, and of several damaged ones none is given a statement", async (store, platform) => {
    const { deploy } = platform;
    for (const one of [1, 2]) assert.equal(await deploy(nightly(String(one))), "deployed");
    await twoWaiting(platform);
    for (const part of [{ table: "definition_processes", processId: "Check" }, { table: "definition_versions", processId: "Nightly" }, { table: "definition_timer_starts", processId: "Nightly" }] as const) {
      await store.damage({ ...part, column: lost.column, version: 2 }, lost.place);
    }
    const lines: readonly Line[] = [
      ["definition_engine_registrations", hex("Nightly"), 2, null, null], ["definition_processes", hex("Nightly"), 2, null, null], ["definition_processes", `ff${hex("heck")}`, 2, null, null],
      sound, ["definition_versions", `ff${hex("ightly")}`, 2, null, null],
    ];
    assert.deepEqual(await begin(store), { shown: lines, left: lines, failed: [] });
  });

  scenario("a number that no other record proves is shown and left as it stands", async (store, { deploy }) => {
    for (const id of ["Nightly", "Weekly"]) for (const one of [1, 2]) assert.equal(await deploy(nightly(String(one), undefined, id)), "deployed");
    await store.damage({ table: "definition_timer_starts", column: "version", processId: "Nightly", version: 2 }, lost.place);
    const timer: Line = ["definition_timer_starts", hex("Nightly"), lostVersion, null, null];
    assert.deepEqual(await begin(store), { shown: [timer], left: [timer], failed: [] });
    await store.damage({ table: "definition_versions", column: "version", processId: "Weekly", version: 2 }, lost.place);
    const others = ["definition_engine_registrations", "definition_processes"].map((table): Line => [table, hex("Weekly"), 2, null, null]);
    const lines = [...others, timer, ["definition_timer_starts", hex("Weekly"), 2, null, null], ["definition_versions", hex("Weekly"), lostVersion, null, null]] as const;
    assert.deepEqual(await begin(store), { shown: lines, left: lines, failed: [] });
  });

  scenario("a name that would end the text of the statement early is shown without one", async (store, { at, deploy }) => {
    at.isAway = true;
    assert.equal(await deploy(callingFile({ id: "Check" })), "saved");
    // The platform takes no file with such a name, so only damage can bring one here.
    await store.damage({ table: "definition_processes", ...lost, processId: "Check", version: 1, byte: 0x27 }, lost.place);
    await store.run(`UPDATE bpmn_platform.definition_processes SET declared_json = '["''heck"]' WHERE encode(process_id, 'hex') = '${hex("'heck")}'`);
    await store.damage({ table: "definition_versions", ...lost, processId: "Check", version: 1 }, lost.place);
    const line: Line = ["definition_versions", `ff${hex("heck")}`, 1, null, null];
    assert.deepEqual(await begin(store), { shown: [line], left: [line], failed: [] });
  });

  scenario("a name that fits two first versions is given to neither, of which one is whole", async (store, { at, deploy }) => {
    at.isAway = true;
    for (const id of ["Old", "New"]) assert.equal(await deploy(callingFile({ id })), "saved");
    await store.run("DELETE FROM bpmn_platform.definition_processes WHERE process_id = convert_to('Old', 'UTF8')");
    await store.damage({ table: "definition_versions", ...lost, processId: "New", version: 1 }, lost.place);
    const lines: readonly Line[] = [["definition_processes", hex("New"), 1, null, null], ["definition_versions", hex("Old"), 1, null, null], ["definition_versions", `ff${hex("ew")}`, 1, null, null]];
    assert.deepEqual(await begin(store), { shown: lines, left: lines, failed: [] });
  });

  scenario("a timer whose name is one byte away from those of two versions is given to neither", async (store, { deploy }) => {
    for (const id of ["Nightly", "Mightly"]) for (const one of [1, 2]) assert.equal(await deploy(nightly(String(one), undefined, id)), "deployed");
    // A version that another one had replaced before the platform kept timers has none.
    await store.run("DELETE FROM bpmn_platform.definition_timer_starts WHERE process_id = convert_to('Mightly', 'UTF8') AND version = 2");
    await store.damage({ table: "definition_timer_starts", ...lost, processId: "Nightly", version: 2 }, lost.place);
    const line: Line = ["definition_timer_starts", `ff${hex("ightly")}`, 2, null, null];
    assert.deepEqual(await begin(store), { shown: [line], left: [line], failed: [] });
  });

  scenario("a planned start whose file was deployed three times is given to none of the versions when its number is lost", async (store, { deploy, schedules }) => {
    for (const _ of [1, 2, 3]) assert.equal(await deploy(nightly("one", undefined, "Order"), TimerStartWish.Held), "deployed");
    const version = { processId: "Order", version: 2 };
    const [first] = (await schedules.occurrences(version, null, 1)).occurrences;
    await schedules.put({ ...version, scheduleId: "evening", dueAt: first!.dueAt });
    await store.damage({ table: "definition_schedules", column: "version", ...version }, lost.place);
    const line: Line = ["definition_schedules", hex("Order"), lostVersion, null, null];
    assert.deepEqual(await begin(store), { shown: [line], left: [line], failed: [] });
  });

  scenario("a version that waits since before the platform kept what a file declares is shown without a statement, and comes into use as it stands", async (store, platform) => {
    const { at, rounds, named, state } = platform;
    await twoWaiting(platform);
    await store.run("DELETE FROM bpmn_platform.definition_processes WHERE process_id = convert_to('Check', 'UTF8') AND version = 2");
    assert.deepEqual(await begin(store), { shown: [sound], left: [sound], failed: [] });
    await rounds();
    assert.deepEqual([at.asked.toSorted(), await state("Check", 2), named()], [["Check/2", "Score/2"], "registered", []]);
  });

  scenario("beside a version that waits since before the platform kept what a file declares, nothing is given a statement", async (store, platform) => {
    await twoWaiting(platform);
    await store.run("DELETE FROM bpmn_platform.definition_processes WHERE process_id = convert_to('Check', 'UTF8') AND version = 2");
    await store.damage({ table: "definition_versions", ...lost, processId: "Score", version: 2 }, lost.place);
    const lines: readonly Line[] = [["definition_processes", hex("Score"), 2, null, null], sound, ["definition_versions", `ff${hex("core")}`, 2, null, null]];
    assert.deepEqual(await begin(store), { shown: lines, left: lines, failed: [] });
  });

  scenario("a newer version does not know that a timer without its process was held, as the guide warns", async (store, { deploy, timers }) => {
    const reference = { processId: "Nightly", version: 2 };
    for (const one of [1, 2]) assert.equal(await deploy(nightly(String(one))), "deployed");
    assert.equal((await timers.change({ reference, state: TimerStartWish.Held, revision: (await timers.get(reference))!.revision, actorId: "olga" })).kind, "changed");
    await store.damage({ table: "definition_timer_starts", ...reference, column: lost.column }, lost.place);
    assert.equal(await deploy(nightly("3")), "deployed");
    assert.equal((await timers.get({ processId: "Nightly", version: 3 }))?.state, TimerStartWish.Active);
  });

  for (const { column } of damages.filter(({ place }) => place === lost.place)) for (const choice of Object.values(TimerStartWish)) {
    scenario(`a newer version deployed as ${choice} is so, whatever the timer before it was, whose ${column} is lost`, async (store, { deploy, timers }) => {
      const other = choice === TimerStartWish.Held ? TimerStartWish.Active : TimerStartWish.Held;
      assert.equal(await deploy(nightly("1")), "deployed");
      assert.equal(await deploy(nightly("2"), other), "deployed");
      await store.damage({ table: "definition_timer_starts", processId: "Nightly", version: 2, column, ...column === "version" ? { byte: 0x42 } : {} }, lost.place);
      assert.equal(await deploy(nightly("3"), choice), "deployed");
      const timer = await timers.get({ processId: "Nightly", version: 3 });
      assert.deepEqual([timer?.state, timer?.setBy.by], [choice, TimerStartSetter.Deployment]);
    });
  }

  scenario("a version given up that the engine had taken does not come back with its own file, although the answer says so, and does with a changed one", async (store, platform) => {
    const { deploy, listed, state } = platform;
    await sent(store, platform, "definition_processes SET called_json = '[5]'", { hasTaken: true, isLast: true });
    await store.run((await statements(waiting))[1]!);
    assert.equal(await deploy(callingFile({ id: "Check" })), "deployed");
    assert.deepEqual([await state("Check", 2), await listed("Check")], ["refused", [[1], 0]]);
    assert.equal(await deploy(new TextEncoder().encode(`${new TextDecoder().decode(callingFile({ id: "Check" }))}<!-- sent anew -->`)), "deployed");
    assert.deepEqual(await listed("Check"), [[1, 3], 0]);
  });

  const { Active, Held } = TimerStartWish;
  const [ofVersion, ofTimer] = ["definition_versions SET", "definition_timer_starts SET engine_timer_json = 'no timer'"];
  for (const { what, damages, before, then, by, tells = "definitionVersion" } of [
    { what: "whose capabilities cannot be read", damages: [`${ofVersion} start_capabilities_json = '[]'`], before: Active, then: Active, by: TimerStartSetter.Inherited, tells: null },
    { what: "whose capabilities cannot be read", damages: [`${ofVersion} start_capabilities_json = '[]'`], before: Held, then: Held, by: TimerStartSetter.Inherited, tells: null },
    { what: "that nobody can name to the engine", damages: [`${ofVersion} semantic_profile = ?`], before: Active, then: Held, by: TimerStartSetter.Recovered },
    { what: "whose timer cannot be read", damages: [ofTimer], before: Active, then: Active, by: TimerStartSetter.Inherited, tells: "timerStart" },
    { what: "whose timer cannot be read", damages: [ofTimer], before: Held, then: Held, by: TimerStartSetter.Inherited, tells: "timerStart" },
    { what: "of which nothing can be read", damages: [ofTimer, `${ofVersion} semantic_profile = ?`], before: Active, then: Held, by: TimerStartSetter.Recovered, tells: "timerStart" },
  ] as const) {
    scenario(`the timer of a version deployed after an ${before} one ${what} is ${then}, and can be held and released`, async (store, { clock, host, deploy, rounds, named, timers, timerHost }) => {
      const change = async (version: number, state: TimerStartWish) => {
        const reference = { processId: "Nightly", version };
        assert.equal((await timers.change({ reference, state, revision: (await timers.get(reference))!.revision, actorId: "olga" })).kind, "changed");
      };
      const startsIn = async (hours: number): Promise<number> => {
        const starts = new Set<string>();
        const from = clock.nowMs;
        for (let hour = 0; hour < hours; hour += 1) {
          clock.nowMs += hourMs;
          await host.timers.run();
          await timers.settle("Nightly").catch(() => undefined);
          const last = (await timers.get({ processId: "Nightly", version: 3 }))?.lastStart;
          if (last !== null && last !== undefined && Date.parse(last.dueAt) > from) starts.add(last.processInstanceId);
        }
        return starts.size;
      };
      for (const name of ["one", "two"]) assert.equal(await deploy(nightly(name)), "deployed");
      if (before === Held) await change(2, Held);
      const ofBefore = await store.definitions.engineName({ processId: "Nightly", version: 2 });
      for (const damage of damages) await store.run(`UPDATE bpmn_platform.${damage.replace("?", store.unreadableText)} WHERE process_id = convert_to('Nightly', 'UTF8') AND version = 2`);
      named();

      assert.equal(await deploy(nightly("two")), "deployed");
      await rounds();
      const newest = await timers.get({ processId: "Nightly", version: 3 });
      assert.deepEqual([newest?.state, newest?.pending, newest?.setBy.by, named()], [then, false, by, tells === null ? [] : [{ kind: tells, processId: "Nightly", version: 2 }]]);
      assert.equal(await startsIn(4), then === Active ? 4 : 0);
      const engines = await timerHost.read(ofBefore!, "S");
      assert.deepEqual(engines.kind === "known" ? [engines.timer.state === TimerStartState.Active, engines.timer.lastStart] : engines, [false, null], "nothing starts of the version before");
      await change(3, then === Active ? Held : Active);
      assert.equal(await startsIn(2), then === Active ? 0 : 2);
    });
  }

  const { Inherited, Deployment } = TimerStartSetter;
  for (const { what, unnamed = false, versions, comeIn, release = null, chosen = null, then } of [
    { what: "two versions that waited", versions: 4, comeIn: [3, 4], then: Held },
    { what: "three versions that waited, one after the other", versions: 5, comeIn: [3, 4, 5], then: Held },
    { what: "three versions that waited, the last two together", versions: 5, comeIn: [3, 5], then: Held },
    { what: "two versions that waited behind one that nobody can name", unnamed: true, versions: 4, comeIn: [3, 4], then: Held },
    { what: "a version whose predecessor was released in between", versions: 4, comeIn: [3, 4], release: "taken", then: Active },
    { what: "a version whose predecessor's release did not reach the engine", versions: 4, comeIn: [3, 4], release: "lost", then: Active },
    { what: "a version that was deployed as active", versions: 4, comeIn: [3, 4], chosen: Active, then: Active },
  ] as const) {
    scenario(`a hold that only the engine knows, and the timer of ${what}: ${then}`, async (store, { at, clock, host, deploy, rounds, timers, timerHost }) => {
      const nightlyAt = (version: number) => ({ processId: "Nightly", version });
      for (const name of ["one", "two"]) assert.equal(await deploy(nightly(name)), "deployed");
      const second = (await store.definitions.engineName(nightlyAt(2)))!;
      assert.equal((await timerHost.order(second, "S", { state: Held, revision: 1 })).kind, "known", "as after the database was put back to a state from before the hold");
      at.isAway = true;
      for (let version = 3; version <= versions; version += 1) assert.equal(await deploy(nightly(String(version)), version === versions ? chosen : null), "saved");
      at.isAway = false;
      if (unnamed) await store.run(`UPDATE bpmn_platform.definition_versions SET semantic_profile = ${store.unreadableText} WHERE process_id = convert_to('Nightly', 'UTF8') AND version = 2`);
      for (const version of comeIn) {
        at.awayFrom = version + 1;
        at.takesNoOrders = version !== versions && release === null;
        await rounds();
        assert.equal((await timers.get(nightlyAt(version)))?.pending, at.takesNoOrders);
        if (version === 3) assert.equal((await timers.get(nightlyAt(3)))?.state, Held);
        if (version !== 3 || release === null) continue;
        at.takesNoOrders = release === "lost";
        assert.equal((await timers.change({ reference: nightlyAt(3), state: Active, revision: (await timers.get(nightlyAt(3)))!.revision, actorId: "olga" })).kind, "changed");
      }
      const newest = await timers.get(nightlyAt(versions));
      assert.deepEqual([newest?.state, newest?.pending], [then, false]);
      if (then === Active) assert.equal(newest?.setBy.by, chosen === null ? Inherited : Deployment);
      for (let hour = 0; hour < 2; hour += 1) {
        clock.nowMs += hourMs;
        await host.timers.run();
      }
      await timers.settle("Nightly");
      assert.equal((await timers.get(nightlyAt(versions)))?.lastStart !== null, then === Active);
    });
  }

  scenario("a version in use that cannot be read is replaced by sending its file again", async (store, { deploy, deployment, named, listed }) => {
    assert.equal(await deploy(callingFile({ id: "Check" })), "deployed");
    await store.run("UPDATE bpmn_platform.definition_versions SET start_capabilities_json = '{\"timerStarts\": []}' WHERE process_id = convert_to('Check', 'UTF8')");
    const newest = async () => {
      const { definitions, unnamed } = await deployment.listLatestDefinitions();
      return [definitions.map(({ processId, version }) => [processId, version]), unnamed];
    };
    assert.deepEqual([await newest(), named()], [[[], 1], [{ kind: "definitionVersion", processId: "Check", version: 1 }]]);
    assert.equal(await deploy(callingFile({ id: "Check" })), "deployed");
    assert.deepEqual([await newest(), await listed("Check")], [[[["Check", 2]], 0], [[2], 1]]);
  });

  const read = "Having a timer read anew";
  for (const wish of Object.values(TimerStartWish)) for (const version of [1, 2]) {
    scenario(`a timer of version ${version} that is ${wish} is read anew from the engine, and starts nothing twice`, async (store, { clock, host, deploy, rounds, named, timers }) => {
      const reference = { processId: "Nightly", version };
      for (let one = 1; one <= version; one += 1) assert.equal(await deploy(nightly(String(one))), "deployed");
      if (wish === TimerStartWish.Held) {
        assert.equal((await timers.change({ reference, state: wish, revision: (await timers.get(reference))!.revision, actorId: "olga" })).kind, "changed");
      }
      const whole = await timers.get(reference);
      assert.deepEqual([whole?.state, whole?.pending, whole?.schedule === null], [wish, false, false]);
      const names = version === 1 ? {} : { "version = 1": `version = ${version}` };
      const [anew, forget, ...others] = await statements(read, names);
      assert.equal(others.length, 0);
      const damaged = { kind: "timerStart", ...reference };
      const listed = async () => {
        const { timerStarts, unnamed } = await timers.list();
        return [timerStarts.filter((timer) => timer.version === version), unnamed];
      };

      await store.run(`UPDATE bpmn_platform.definition_timer_starts SET engine_timer_json = 'no timer' WHERE process_id = convert_to('Nightly', 'UTF8') AND version = ${version}`);
      assert.deepEqual([await listed(), named()], [[[], 1], [damaged]]);
      await store.run(anew!);
      await rounds();
      assert.deepEqual([await listed(), named()], [[[whole], undefined], []], "all of it is as before");

      await store.run(`UPDATE bpmn_platform.definition_timer_starts SET schedule_json = 'no schedule' WHERE process_id = convert_to('Nightly', 'UTF8') AND version = ${version}`);
      await store.run(anew!);
      await rounds();
      assert.deepEqual([await listed(), named()], [[[], 1], [damaged]], "the engine does not tell what the file says");
      await store.run(forget!);
      await rounds();
      assert.deepEqual([await listed(), named()], [[[{ ...whole, schedule: null }], undefined], []]);

      clock.nowMs += hourMs + 1_000;
      await host.timers.run();
      await timers.settle("Nightly");
      assert.equal((await timers.get(reference))?.lastStart !== null, wish === TimerStartWish.Active);
    });
  }

  scenario("a release that the engine did not take is lost when the timer is read anew, a hold is not, and it can be released again", async (store, { at, deploy, rounds, timers }) => {
    const reference = { processId: "Nightly", version: 1 };
    const change = async (state: TimerStartWish) =>
      (await timers.change({ reference, state, revision: (await timers.get(reference))!.revision, actorId: "olga" })).kind;
    const readAnew = async () => {
      await store.run("UPDATE bpmn_platform.definition_timer_starts SET engine_timer_json = 'no timer'");
      await store.run((await statements(read))[0]!);
      at.isAwayForTimers = false;
      await rounds();
      const timer = await timers.get(reference);
      return [timer?.state, timer?.pending, timer?.setBy.by];
    };
    assert.equal(await deploy(nightly("one")), "deployed");
    at.isAwayForTimers = true;
    assert.equal(await change(Held), "changed");
    assert.deepEqual(await readAnew(), [Held, false, TimerStartSetter.Operator]);
    at.isAwayForTimers = true;
    assert.equal(await change(Active), "changed");
    assert.deepEqual(await readAnew(), [Held, false, TimerStartSetter.Engine]);
    assert.equal(await change(Active), "changed");
    assert.deepEqual([(await timers.get(reference))?.state, (await timers.get(reference))?.pending], [Active, false]);
  });

  for (const column of ["process_id", "version", "process_instance_id", "host_schedule_id"] as const) for (const place of places.filter((one) => one === "index")) {
    scenario(`a planned start that cannot be read, and whose ${column} is damaged in its ${place} as well, is found and taken away`, async (store, { deploy, schedules }) => {
      for (const one of [1, 2]) assert.equal(await deploy(nightly(String(one), undefined, "Order"), TimerStartWish.Held), "deployed");
      const version = { processId: "Order", version: 2 };
      const [first] = (await schedules.occurrences(version, null, 1)).occurrences;
      await schedules.put({ ...version, scheduleId: "evening", dueAt: first!.dueAt });
      await store.run("UPDATE bpmn_platform.definition_schedules SET due_at = 'never'");
      await store.damage({ table: "definition_schedules", column, ...version }, place);
      assert.deepEqual(await begin(store), { shown: [], left: [], failed: [] });
      const [ask, remove] = await statements("Taking a planned start away", { "version = 3": "version = 2" });
      assert.deepEqual(Object.values((await store.run(ask!))[0]!).slice(1), ["scheduled", "never"]);
      await store.run(remove!);
      await schedules.put({ ...version, scheduleId: "evening again", dueAt: first!.dueAt });
      assert.deepEqual((await schedules.list(version)).schedules.map(({ scheduleId }) => scheduleId), ["evening again"]);
    });
  }

  scenario("the query tells of a planned start that never reached the engine, which starts nothing until it is planned again", async (store, { at, host, deploy, schedules }) => {
    const [ask, remove] = await statements("Taking a planned start away");
    for (const one of [1, 2, 3]) assert.equal(await deploy(nightly(String(one), undefined, "Order"), Held), "deployed");
    const version = { processId: "Order", version: 3 };
    const [first] = (await schedules.occurrences(version, null, 1)).occurrences;
    at.isAwayForPlannedStarts = true;
    await schedules.put({ ...version, scheduleId: "evening", dueAt: first!.dueAt }).catch(() => undefined);
    await store.run("UPDATE bpmn_platform.definition_schedules SET due_at = 'never'");
    const [row] = await store.run(ask!);
    const [hostScheduleId, state, dueAt] = Object.values(row!);
    assert.ok(["creating", "creatingHost"].includes(String(state)), String(state));
    assert.deepEqual([dueAt, await host.schedules.describe(String(hostScheduleId))], ["never", null]);
    at.isAwayForPlannedStarts = false;
    await store.run(remove!);
    await schedules.put({ ...version, scheduleId: "evening again", dueAt: first!.dueAt });
    assert.deepEqual((await schedules.list(version)).schedules.map(({ scheduleId, status }) => [scheduleId, status]), [["evening again", "scheduled"]]);
  });

  scenario("a planned start that cannot be read is taken away with its Schedule, and the others and its date stay free", async (store, { clock, host, deploy, schedules, named }) => {
    const [ask, remove, ...others] = await statements("Taking a planned start away");
    assert.equal(others.length, 0);
    for (const one of [1, 2, 3]) assert.equal(await deploy(nightly(String(one), undefined, "Order"), TimerStartWish.Held), "deployed");
    const version = { processId: "Order", version: 3 };
    const [first, second] = (await schedules.occurrences(version, null, 2)).occurrences;
    await schedules.put({ ...version, scheduleId: "morning", dueAt: first!.dueAt });
    await schedules.put({ ...version, scheduleId: "evening", dueAt: second!.dueAt });
    const listed = async () => {
      const { schedules: starts, unnamed } = await schedules.list(version);
      return [starts.map(({ scheduleId, status }) => [scheduleId, status]), unnamed];
    };
    assert.deepEqual(await listed(), [[["evening", "scheduled"], ["morning", "scheduled"]], 0]);
    await store.run("UPDATE bpmn_platform.definition_schedules SET due_at = 'never' WHERE schedule_id = convert_to('evening', 'UTF8')");
    assert.deepEqual([await listed(), named()], [[[["morning", "scheduled"]], 1], [{ kind: "plannedStart", ...version, scheduleId: "evening" }]]);

    const [row, ...rows] = await store.run(ask!);
    assert.equal(rows.length, 0);
    const [hostScheduleId, state, dueAt] = Object.values(row!) as [string, string, string];
    assert.deepEqual([state, dueAt], ["scheduled", "never"]);
    assert.equal((await host.schedules.describe(hostScheduleId))?.nextActionEpochMs.length, 1, "the engine would still make it");
    await host.schedules.delete(hostScheduleId);
    await store.run(remove!);
    assert.deepEqual([await listed(), named()], [[[["morning", "scheduled"]], 0], []]);
    await schedules.put({ ...version, scheduleId: "evening again", dueAt: second!.dueAt });
    assert.deepEqual(await listed(), [[["evening again", "scheduled"], ["morning", "scheduled"]], 0]);

    clock.nowMs = Date.parse(second!.dueAt) + 1_000;
    await assert.rejects(host.schedules.fire(hostScheduleId), /no active Schedule/u);
    assert.equal("refused" in await host.schedules.fire(definitionScheduleHostId({ ...version, scheduleId: "evening again" })), false);
  });
}
