/**
 * The statements that the backup guide prints under "If a single record cannot be read", each run as it stands there on a store with exactly
 * that damage: what it brings back, what it leaves alone and what is lost. Run against both stores, with the real gateway on the engine in process.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { DiagnosedFailure, TimerStartSetter, TimerStartState, TimerStartWish } from "@bpmn-lean/platform-contracts";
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

import { guide, printedBlocks } from "../../../../../scripts/backup-guide-commands.ts";
import { callingFile } from "./calling-files.ts";
import { profile } from "./decision-file-platform.ts";
import { hourMs, nightly } from "./timer-start-platform.ts";

/** Where a store keeps the process of a version: in the row and once more in the index of the table, of which a failing disk can hit one alone. */
export type DamagedPlace = "index" | "table" | "index and table";

export type RepairedStore = Readonly<{
  artifacts: ExactArtifactStore;
  definitions: ConstructorParameters<typeof DefinitionDeploymentService>[2] & DefinitionEngineNames;
  timers: DefinitionTimerStartRepository;
  schedules: DefinitionScheduleRepository;
  /** The SQL of a value for a stored name that is no text. */
  unreadableText: string;
  /** Changes the first byte of the process of version 1 to one of no text. The records beside the version keep the name. */
  hideProcess(processId: string, place: DamagedPlace): Promise<void>;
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
    repository: store.timers, definitions: store.definitions, host: timerHost, now, defaultWish: TimerStartWish.Active, reportFailure,
  });
  const deployment = new DefinitionDeploymentService(engine, store.artifacts, store.definitions, null, async () => undefined, timers, reportFailure);
  const schedules = new DefinitionScheduleService({
    artifacts: store.artifacts, definitions: store.definitions, schedules: store.schedules, now, reportFailure,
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

/** `places` are those that `hideProcess` of this store can damage. */
export function registerSingleRecordRepairContract(name: string, places: readonly DamagedPlace[], open: () => Promise<RepairedStore>): void {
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

  for (const place of places) for (const hasTaken of [false, true]) {
    scenario(`a waiting version that does not tell its process, damaged in its ${place}, gets it back from its other records, and all that waited come into use, where the engine ${hasTaken ? "took it without an answer" : "never had it"}`, async (store, { at, deploy, deployment, rounds, named, listed, state }) => {
      assert.equal(await deploy(callingFile({ id: "Check" })), "deployed");
      [at.isAway, at.losesAnswers] = [!hasTaken, hasTaken];
      assert.equal(await deploy(callingFile({ id: "Score" })), "saved");
      [at.isAway, at.losesAnswers] = [true, false];
      assert.equal(await deploy(callingFile({ id: "Order", calls: ["Check"] })), "saved");
      await store.hideProcess("Score", place);
      at.isAway = false;
      at.asked.length = 0;
      await rounds();
      // Nothing reads the name from the row where the index has it, so nobody notices this damage and nothing waits for it.
      const isNoticed = place !== "table";
      if (isNoticed) assert.deepEqual([at.asked, named()], [[], [{ kind: "definitionVersion", version: 1 }]]);
      assert.equal((await deployment.getCalls({ processId: "Order", version: 1 }))?.needsOperator, isNoticed ? true : undefined);
      named();

      const [renewIndex, find, giveBack, ...others] = await statements("Giving a waiting version its process back");
      assert.equal(others.length, 0);
      await store.run(renewIndex!);
      const found = await store.run(find!);
      assert.deepEqual(found.map(({ stored, version, process, file }) => [stored, Number(version), process, file]), place === "index" ? [] : [["ff636f7265", 1, "Score", "s"]]);
      if (place !== "index") await store.run(giveBack!);
      assert.deepEqual(await store.run(find!), []);
      await rounds();
      assert.deepEqual([at.asked.toSorted(), await state("Score", 1), await state("Order", 1)], [["Order/1", "Score/1"], "registered", "registered"]);
      assert.equal(await deploy(callingFile({ id: "Score" })), "deployed");
      assert.deepEqual([await listed("Score"), await listed("Order"), named()], [[[1, 2], 0], [[1], 0], []]);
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
