/** The search for instances the platform has no record of: what each step asks, when the time moves, and what is told. */
import assert from "node:assert/strict";
import { mkdtempSync, rmSync } from "node:fs";
import { mkdtemp, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { DatabaseSync } from "node:sqlite";
import { after, mock, test } from "node:test";

import { FailureDiagnosis, decodePublicInstanceSearch } from "@bpmn-lean/platform-contracts";
import type { DeployedDefinitionVersion, DiagnosedFailure, EnginePopulationLook } from "@bpmn-lean/platform-contracts";
import { InstanceSearchService, shortInstanceSearchEveryMs, SqliteInstanceSearchRepository, SqliteProcessInstanceRepository } from "@bpmn-lean/platform-operate";
import type { InstanceSearchEngine, InstanceToTakeUp } from "@bpmn-lean/platform-operate";

import { processPublication } from "./support/process-instance-repository-contract.ts";
import { exerciseInstanceSearchRepository, orderVersion } from "./support/instance-search-repository-contract.ts";
import { knownEngine } from "./support/engine-population-repository-contract.ts";

const minute = 60_000;
const day = 86_400_000;
type Listed = Awaited<ReturnType<InstanceSearchEngine["instancesSince"]>>["instances"][number];
type Start = Awaited<ReturnType<InstanceSearchEngine["instanceStart"]>>["status"];
const intent = { protocol: "direct", intentSha256: "1".repeat(64) };
const direct = (processInstanceId: string, startedAtEpochMs: number, version = 4): Listed =>
  ({ processInstanceId, startedAtEpochMs, definition: orderVersion(version), deploymentId: null });
const byItself = (processInstanceId: string, startedAtEpochMs: number, deploymentId = 7): Listed => ({ processInstanceId, startedAtEpochMs, definition: null, deploymentId });

/** A search over a store of its own at day 100, whose engine holds `at.held` in pages of `pageSize` and answers starts by `at.starts`, committed unless named. */
function platform({ pageSize = 500 } = {}) {
  const at = {
    now: 100 * day, run: "run-1" as string | null, look: "same" as EnginePopulationLook, held: [] as Listed[], foreign: 0, recorded: new Set<string>(), open: new Set<string>(), unsettled: new Set<string>(),
    starts: new Map<string, Start>(), versions: new Map<number, string>(), registrations: new Map<number, "refused" | "pending">(), listed: [] as (number | null)[], pages: [] as (string | null)[], broken: false, asked: [] as string[],
    ended: new Set<string>(), unregistered: null as null | { processId: string; version: number; registration: "pending" | "refused" }, taken: [] as InstanceToTakeUp[], refused: new Set<string>(),
    /** The version that the engine registered under a number, and whether it tells one. */
    numbers: new Map<number, number>(), numberless: false, /** Numbers without an answer, for which the question takes all the time it has. */
    silent: new Set<number>(), /** What the platform's list refuses, and how many entries the short round's page has. */
    listless: false, /** What the look for the released instances answers, and until when each may ask. */ releasedFailure: null as { error: unknown } | null, askedReleased: [] as number[], shortPage: 500, sources: [] as number[],
    /** The times from which the short rounds read the running instances. */
    short: [] as number[],
    /** What was told of rows that cannot be read. */
    damaged: [] as DiagnosedFailure[],
    /** Told after each request to the engine, as something that happens meanwhile. */
    meanwhile: () => {},
  };
  const directory = mkdtempSync(join(tmpdir(), "bpmn-lean-instance-search-"));
  after(() => { rmSync(directory, { recursive: true, force: true }); });
  const repository = new SqliteInstanceSearchRepository(join(directory, "operate.sqlite"), () => at.now);
  const instances = new SqliteProcessInstanceRepository(join(directory, "operate.sqlite"));
  const error = new Error("unavailable");
  const service = new InstanceSearchService({
    repository,
    reportDamaged: (failure) => { at.damaged.push(failure); },
    population: { known: async () => at.run === null ? null : { ...knownEngine, firstRunId: at.run },
      look: async () => ({ look: at.look, bound: true, known: at.run === null ? null : { ...knownEngine, firstRunId: at.run }, failure: at.look === "unanswered" ? { error } : null }) },
    engine: {
      instancesSince: async (since, page, _sendBefore, running = false) => {
        if (running) {
          at.short.push(since!);
          if (at.broken) throw error;
          const instances = at.held.filter(({ processInstanceId, startedAtEpochMs }) => startedAtEpochMs >= since! && !at.ended.has(processInstanceId));
          at.meanwhile();
          return { instances: instances.slice(0, at.shortPage), foreign: 0, next: instances.length > at.shortPage ? "further" : null };
        }
        at.listed.push(since);
        at.pages.push(page);
        if (at.broken || at.listless) throw error;
        const from = Number(page ?? 0);
        const begun = at.held.filter(({ startedAtEpochMs }) => since === null || startedAtEpochMs >= since);
        at.meanwhile();
        return { instances: begun.slice(from, from + pageSize), foreign: at.foreign, next: from + pageSize < begun.length ? String(from + pageSize) : null };
      },
      instanceStart: async (id, _committed, sendBefore) => {
        at.asked.push(id);
        if (Date.now() >= sendBefore) return { status: "undecided" };
        at.meanwhile();
        const status = at.starts.get(id) ?? "committed";
        return status === "committed" ? { status, directIntent: at.held.some(({ processInstanceId, definition }) => processInstanceId === id && definition === null) ? null : intent, ended: at.ended.has(id) } : { status };
      },
      deployedVersion: async (number) => {
        at.sources.push(number);
        return number === 99 ? null : { processId: "Order_Process", sourceSha256: "5f".repeat(32) };
      },
    },
    recordedInstances: async (ids) => ({
      recorded: new Set(ids.filter((id) => at.recorded.has(id))), open: new Set(ids.filter((id) => !at.recorded.has(id) && at.open.has(id))),
    }),
    version: async (processId, version) => {
      const sha256 = at.versions.get(version);
      return sha256 === undefined ? null : { registration: at.registrations.get(version) ?? "registered",
        definition: { processId, version, source: { sha256 }, semanticProfile: "cibseven-2.2.0", sourceOverlay: null } as DeployedDefinitionVersion };
    },
    deployments: {
      known: async (engine, number) => engine === "run-1" && at.numbers.has(number) ? { processId: "Order_Process", version: at.numbers.get(number)! } : null,
      of: async ({ firstRunId }, numbers, sendBefore) => {
        assert.equal(firstRunId, at.run);
        if (at.numberless) return { versions: new Map(), failure: { error } };
        const silent = numbers.some((number) => at.silent.has(number));
        if (silent) mock.timers.setTime(sendBefore);
        return { versions: new Map(numbers.filter((number) => at.numbers.has(number) && !at.silent.has(number)).map((number) => [number, { processId: "Order_Process", version: at.numbers.get(number)! }])), failure: silent ? { error } : null };
      },
      unregistered: async () => at.unregistered,
    },
    askSetAside: async (sendBefore) => { at.askedReleased.push(sendBefore); return at.releasedFailure; },
    takeUp: async (found) => {
      if (at.refused.has(found.instance.processInstanceId)) throw error;
      at.taken.push(found);
      if (at.unsettled.has(found.instance.processInstanceId)) return false;
      at.recorded.add(found.instance.processInstanceId);
      return true;
    },
  });
  const step = async () => await service.step(Date.now() + 60_000);
  return {
    at, instances, repository, service, step, error,
    /** Steps until none is due. */
    round: async () => { while ((await step()).again); },
    told: async () => decodePublicInstanceSearch(await service.tell()),
    state: async () => (await repository.read()).state,
    damage: (sql: string) => {
      const store = new DatabaseSync(join(directory, "operate.sqlite"));
      store.exec(sql);
      store.close();
    },
  };
}

test("an installation without a time searches everything, and each instance without a record is told with the version it runs", async () => {
  const { at, repository, step, round, told, state } = platform({ pageSize: 2 });
  const old = at.now - 30 * day;
  at.held = [direct("known", old), direct("lost-1", old), direct("lost-2", old, 5), direct("lost-3", old, 6), direct("lost-4", old, 7), direct("lost-5", old, 8), direct("lost-6", old, 9), { ...direct("signal", old), definition: null, deploymentId: 7 }];
  at.foreign = 1;
  at.recorded.add("known");
  at.versions = new Map([[4, "11".repeat(32)], [5, "00".repeat(32)], [7, "5f".repeat(32)], [8, "5f".repeat(32)], [9, "00".repeat(32)]]);
  // The same BPMN file, which the engine refused or has not answered yet: its DMN files may be others.
  at.registrations = new Map([[7, "refused"], [8, "pending"], [9, "pending"]]);
  assert.deepEqual(await told(), { looking: true, searchedAt: null, versions: [], deployments: [], moreVersions: false, undecided: 0, takenUp: 0, foreign: 0 });
  await step();
  assert.deepEqual(await repository.due(at.now, 10), [{ processInstanceId: "lost-1", committed: false, definition: orderVersion(4), deploymentId: null, begun: false }], "one with a record gets no row");
  await round();
  const version = (number: number, held: string) => ({ processId: "Order_Process", version: number, sourceSha256: "5f".repeat(32), state: held, instances: 1 });
  // The engine tells one foreign Workflow with each of the four pages.
  assert.deepEqual(await told(), {
    looking: false, searchedAt: new Date(at.now - 20 * minute).toISOString(), versions: [version(4, "replaced"), version(5, "replaced"), version(6, "missing"), version(7, "replaced"), version(8, "unconfirmed"), version(9, "replaced")],
    deployments: [{ number: 7, processId: "Order_Process", sourceSha256: "5f".repeat(32), instances: 1 }], moreVersions: false, undecided: 0, takenUp: 0, foreign: 4,
  });
  assert.deepEqual(at.listed, [null, null, null, null]);
  assert.deepEqual([(await state())?.searchedToEpochMs, (await state())?.restsUntilEpochMs], [at.now, at.now + 10 * minute]);
});

const held = new Map([[4, "5f".repeat(32)]]);
const names = (found: readonly InstanceToTakeUp[]) => found.map(({ instance }) => instance.processInstanceId).sort();

test("an instance whose start committed is taken up with what its chain tells, once the platform has its version", async () => {
  const { at, round, told } = platform();
  at.versions = held;
  at.held = [direct("runs", at.now - day), direct("has ended", at.now - day), direct("never began", at.now - day), direct("of a missing version", at.now - day, 5),
    { ...direct("by itself", at.now - day), definition: null, deploymentId: 7 }];
  at.ended.add("has ended");
  at.starts.set("never began", "notCommitted");
  await round();
  assert.deepEqual(at.taken.map(({ instance, directIntent, ended }) => [instance.processInstanceId, instance.definition.version, directIntent, ended]),
    [["has ended", 4, intent, true], ["runs", 4, intent, false]]);
  assert.deepEqual((await told()).versions.map(({ version, state, instances }) => [version, state, instances]), [[5, "missing", 1]]);
  at.now += 10 * minute;
  await round();
  assert.equal(at.taken.length, 2, "one that is recorded is taken up no more");
});

test("the task list lacks instances for as long as one that was found is not taken up, whatever keeps it", async () => {
  const { at, service, step, round } = platform();
  at.versions = held;
  assert.equal(await service.hasUnrecorded(), false);
  at.held = [direct("runs", at.now - day)];
  await step();
  assert.equal(await service.hasUnrecorded(), true, "not asked yet");
  at.run = "run-2";
  assert.equal(await service.hasUnrecorded(), false, "what was found at another engine is none of this one");
  at.run = "run-1";
  await round();
  assert.deepEqual([names(at.taken), await service.hasUnrecorded()], [["runs"], false]);
  for (const [name, found] of [["of a missing version", direct("missing", at.now, 5)], ["by itself", { ...direct("signal", at.now), definition: null, deploymentId: 7 }]] as const) {
    at.held = [found];
    at.now += day;
    await round();
    assert.equal(await service.hasUnrecorded(), true, name);
    at.recorded.add(found.processInstanceId);
    at.now += day;
    await round();
    assert.equal(await service.hasUnrecorded(), false, name);
  }
});

test("what the engine began by itself in the last minutes is taken up by the next short round, and by nobody twice", async () => {
  const { at, step, round, told, state } = platform();
  at.versions = held;
  at.numbers.set(7, 4);
  await round();
  const { searchedToEpochMs } = (await state())!;
  assert.deepEqual(at.short, [at.now - 10 * minute], "the first one reads what a pause may have left out");
  at.held = [byItself("signalled", at.now - 1_000), direct("a caller's", at.now - 1_000), byItself("over already", at.now - 1_000)];
  at.ended.add("over already");
  at.now += 4_999;
  assert.deepEqual([await step(), at.short.length], [{ again: false, failure: null }, 1], "it rests five seconds");
  at.now += 1;
  assert.deepEqual([await step(), at.short.at(-1)], [{ again: false, failure: null }, at.now - 2 * minute]);
  assert.deepEqual(at.taken.map(({ instance, directIntent, startedByEngine }) => [instance.processInstanceId, instance.definition.version, directIntent, startedByEngine]), [["signalled", 4, null, true]]);
  assert.deepEqual([(await state())?.searchedToEpochMs, (await told()).takenUp], [searchedToEpochMs, 0], "no time moves, and it was never lost");
  for (let rounds = 0; rounds < 40; rounds += 1) {
    at.now += 30_000;
    await round();
  }
  assert.deepEqual(at.taken.map(({ instance, startedByEngine }) => [instance.processInstanceId, startedByEngine]).sort(), [["a caller's", false], ["over already", true], ["signalled", true]]);
  assert.deepEqual([(await told()).versions, (await told()).deployments], [[], []]);
});

test("a timer that starts an instance every few seconds is kept up with, and a quiet engine is asked for its list alone", async () => {
  const { at, round } = platform();
  at.versions = held;
  at.numbers.set(7, 4);
  await round();
  let looks = 0;
  for (let seconds = 3; seconds <= 1_200; seconds += 3) {
    at.now += 3_000;
    at.held.push(byItself(`due ${String(seconds)}`, at.now));
    if (seconds % 30 === 0) await round();
  }
  assert.deepEqual([at.taken.length, new Set(names(at.taken)).size], [400, 400]);
  assert.equal(at.asked.length, 400, "each was asked for once");
  at.meanwhile = () => { looks += 1; };
  at.now += 30_000;
  await round();
  assert.equal(looks, 1);
});

test("the short round waits until a round came through, and takes up nothing at another engine", async () => {
  const { at, step, round } = platform();
  at.versions = held;
  at.numbers.set(7, 4);
  at.held = [byItself("begun", at.now)];
  at.look = "other";
  await step();
  assert.deepEqual([at.short, at.taken], [[], []]);
  at.look = "same";
  at.held = [];
  at.now += 10 * minute;
  await round();
  for (const elsewhere of [() => { at.look = "other"; }, () => { at.run = "run-2"; }]) {
    at.held = [byItself("elsewhere", at.now)];
    at.now += 30_000;
    at.meanwhile = elsewhere;
    await step();
    assert.deepEqual(at.taken, []);
    at.meanwhile = () => {};
    at.look = "same";
    at.run = "run-1";
  }
});

test("a short round that fails is reported and rests, and a long one that is due goes on beside it", async () => {
  const { at, step, round, error, state } = platform();
  at.versions = held;
  at.numbers.set(7, 4);
  await round();
  at.held = [byItself("begun", at.now)];
  for (const fails of ["broken", "numberless"] as const) {
    at.now += 30_000;
    at[fails] = true;
    assert.deepEqual([await step(), at.taken], [{ again: false, failure: { error } }, []], fails);
    assert.deepEqual(await step(), { again: false, failure: null });
    at[fails] = false;
  }
  at.now += 30_000;
  await step();
  assert.deepEqual(names(at.taken), ["begun"]);
  at.now += 10 * minute;
  at.numberless = true;
  at.held = [byItself("later", at.now), direct("of a caller", at.now - 9 * minute)];
  assert.deepEqual(await step(), { again: true, failure: { error } });
  assert.equal((await state())?.searchedToEpochMs, at.now);
});

test("a long round that its list refuses holds up no short one, which then reads as far back as the pause was long", async () => {
  const { at, step, round, error } = platform();
  at.versions = held;
  at.numbers.set(7, 4);
  await round();
  at.listless = true;
  for (let minutes = 0; minutes < 30; minutes += 5) {
    at.held.push(byItself(`begun after ${String(minutes)}`, at.now + minute));
    at.now += 5 * minute;
    assert.deepEqual((await step()).failure, minutes < 5 ? null : { error });
    assert.deepEqual(at.taken.length, at.held.length);
  }
});

test("what stands on a further page of the short round's list or meets a start still open here is left to the long one", async () => {
  const { at, step, round } = platform();
  at.versions = held;
  at.numbers.set(7, 4);
  await round();
  at.now += minute;
  at.shortPage = 2;
  at.held = ["open here", "on the page", "further"].map((id) => byItself(id, at.now));
  at.open.add("open here");
  assert.deepEqual([await step(), names(at.taken), at.asked], [{ again: false, failure: null }, ["on the page"], ["on the page"]]);
  at.open.clear();
  at.now += 10 * minute;
  await round();
  assert.deepEqual(names(at.taken), ["further", "on the page", "open here"]);
});

test("a lost number whose file is stored here in a version the engine did not register is told as for callers, and asks for no file", async () => {
  const { at, round, told } = platform();
  at.held = [byItself("by itself", at.now - day), direct("of a caller", at.now - day, 5)];
  await round();
  assert.deepEqual([(await told()).versions.length, (await told()).deployments.length], [1, 1]);
  for (const [registration, state] of [["pending", "unconfirmed"], ["refused", "replaced"]] as const) {
    at.unregistered = { processId: "Order_Process", version: 5, registration };
    at.versions = new Map([[5, "5f".repeat(32)]]);
    at.registrations.set(5, registration);
    const { versions, deployments } = await told();
    assert.deepEqual([versions, deployments], [[{ processId: "Order_Process", version: 5, sourceSha256: "5f".repeat(32), state, instances: 2 }], []]);
  }
});

test("what a short round took up is no longer told as waiting, though a round had found it before", async () => {
  const { at, repository, step, round, told } = platform();
  at.versions = held;
  at.numbers.set(7, 4);
  at.held = [byItself("begins", at.now)];
  at.starts.set("begins", "undecided");
  await round();
  assert.equal((await told()).undecided, 1);
  at.starts.clear();
  at.now += 30_000;
  await step();
  assert.deepEqual([names(at.taken), (await told()).undecided, await repository.due(at.now + day, 10)], [["begins"], 0, []]);
});

test("after a restore the engine's own instances of a lost version wait for its file, which is told with their number", async () => {
  const { at, instances, round, told } = platform();
  at.versions = held;
  at.numbers.set(7, 4);
  at.held = [byItself("present", at.now - day), direct("of a caller", at.now - day), byItself("lost", at.now - day, 8), byItself("gone", at.now - day, 99), byItself("half", at.now - day)];
  at.starts.set("half", "missing");
  await instances.takeUp(processPublication("half"), false, false);
  await round();
  assert.deepEqual(at.taken.map(({ instance, ended }) => [instance.processInstanceId, ended]).sort(), [["half", true], ["of a caller", false], ["present", false]]);
  const waiting = async () => [(await told()).versions.map(({ version }) => version), (await told()).deployments.map(({ number, processId, instances: count }) => [number, processId, count]), at.sources.toSorted()];
  assert.deepEqual(await waiting(), [[], [[8, "Order_Process", 1], [99, null, 1]], [8, 99]]);
  at.versions = new Map([...held, [5, "5f".repeat(32)]]);
  at.numbers.set(8, 5);
  assert.deepEqual((await waiting()).slice(0, 2), [[5], [[99, null, 1]]], "its version is here again, and it waits for the next round");
  at.now += 10 * minute;
  await round();
  assert.deepEqual([names(at.taken), await waiting()], [["half", "lost", "of a caller", "present"], [[], [[99, null, 1]], [8, 99]]]);
});

test("while the engine tells no numbers its own instances wait for the next round, and those of callers do not", async () => {
  const { at, step, round, told, error } = platform();
  at.versions = held;
  at.numbers.set(7, 4);
  at.numberless = true;
  at.held = [byItself("by itself", at.now - day), direct("of a caller", at.now - day)];
  await step();
  assert.deepEqual(await step(), { again: false, failure: { error } });
  assert.deepEqual([names(at.taken), (await told()).versions.map(({ version, instances }) => [version, instances])], [["of a caller"], [[4, 1]]]);
  at.numberless = false;
  at.now += 10 * minute;
  await round();
  assert.deepEqual(names(at.taken), ["by itself", "of a caller"]);
});

test("a number the engine never answers leaves time for the other instances, and the search rests after it", async () => {
  mock.timers.enable({ apis: ["Date"], now: 100 * day });
  try {
    const { at, step, error } = platform();
    at.versions = held;
    at.numbers = new Map([[7, 4], [8, 4]]);
    at.silent.add(8);
    at.held = [byItself("of a silent number", at.now - day, 8), direct("of a caller", at.now - day)];
    await step();
    assert.deepEqual(await step(), { again: false, failure: { error } });
    assert.deepEqual(names(at.taken), ["of a caller"]);
    at.held.push(byItself("begun now, silent", at.now, 8), byItself("begun now", at.now));
    at.now += minute;
    assert.deepEqual(await step(), { again: false, failure: { error } });
    assert.deepEqual(names(at.taken), ["begun now", "of a caller"], "the short round");
  } finally {
    mock.timers.reset();
  }
});

test("the instances of a version that arrives are taken up in the round after it, though they were asked for this day", async () => {
  const { at, round } = platform();
  at.held = [direct("waits", at.now - day), direct("waits for another", at.now - day, 5)];
  await round();
  at.versions = held;
  at.now += 10 * minute;
  await round();
  assert.deepEqual([names(at.taken), at.asked], [["waits"], ["waits", "waits for another", "waits"]]);
});

test("nothing is taken up where the engine is another one after the question than before it", async () => {
  const { at, repository, step } = platform();
  at.versions = held;
  at.held = [direct("elsewhere", at.now - day)];
  await step();
  await repository.endShortRound(at.now + shortInstanceSearchEveryMs, []);
  at.meanwhile = () => { at.look = "other"; };
  await step();
  assert.deepEqual([at.asked, at.taken], [["elsewhere"], []]);
});

test("the released instances are looked for once the search came to its rest, in half of the time that is left, and a failure is told", async () => {
  const { at, service, step, error } = platform({ pageSize: 1 });
  at.held = [direct("one", at.now - day), direct("two", at.now - day)];
  while (at.askedReleased.length === 0) assert.equal((await step()).again, at.askedReleased.length === 0);
  assert.ok(at.pages.length > 1);
  at.releasedFailure = { error };
  at.now += day;
  const before = Date.now();
  let last = await service.step(before + 60_000);
  while (last.again) last = await service.step(before + 60_000);
  assert.deepEqual([last.failure, at.askedReleased.length], [{ error }, 2]);
  assert.ok(at.askedReleased[1]! >= before + 30_000 && at.askedReleased[1]! < before + 60_000);
});

test("many are taken up in portions, and the page says that the search goes on until all are through", async () => {
  const { at, step, told } = platform();
  at.versions = held;
  at.held = Array.from({ length: 250 }, (_, index) => direct(`lost-${String(index)}`, at.now - day));
  await step();
  for (const done of [100, 200, 250]) {
    assert.equal((await step()).again, done < 250);
    assert.equal(at.taken.length, done);
    assert.equal((await told()).looking, done < 250);
  }
});

test("the page names 50 versions at most, and says that there are more", async () => {
  const { at, round, told } = platform();
  at.held = Array.from({ length: 60 }, (_, index) => direct(`lost-${String(index)}`, at.now - day, index + 1));
  await round();
  const { versions, moreVersions } = await told();
  assert.deepEqual([versions.length, moreVersions], [50, true]);
});

test("one that Temporal removed after a part of it was recorded is recorded whole, as ended, and another is dropped", async () => {
  const { at, instances, round, told } = platform();
  at.versions = held;
  at.held = [direct("half", at.now - day), direct("never", at.now - day)];
  at.starts = new Map([["half", "missing"], ["never", "missing"]]);
  await instances.takeUp(processPublication("half"), false, true);
  await round();
  assert.deepEqual(at.taken.map(({ instance, directIntent, ended }) => [instance.processInstanceId, directIntent, ended]), [["half", null, true]]);
  assert.deepEqual([(await told()).versions, (await told()).takenUp], [[], 1]);
});

test("an instance whose start is still open here after the taking up stays found and is tried again", async () => {
  const { at, round, told } = platform();
  at.versions = held;
  at.held = [direct("contested", at.now - 5 * day)];
  at.unsettled.add("contested");
  await round();
  assert.deepEqual([at.taken.length, (await told()).versions.map(({ instances }) => instances)], [1, [1]]);
  at.unsettled.clear();
  at.now += 10 * minute;
  await round();
  assert.deepEqual([at.taken.length, (await told()).versions], [2, []]);
});

test("an instance that cannot be recorded is reported and holds up no other, and is tried again in the next round", async () => {
  const { at, step, round, told, error } = platform();
  at.versions = held;
  at.held = [direct("one", at.now - day), direct("refused", at.now - day), direct("two", at.now - day)];
  at.refused.add("refused");
  await step();
  assert.deepEqual(await step(), { again: false, failure: { error } });
  assert.deepEqual([names(at.taken), (await told()).versions.map(({ state, instances }) => [state, instances])], [["one", "two"], [["present", 1]]]);
  at.refused.clear();
  at.now += 10 * minute;
  await round();
  assert.deepEqual([names(at.taken), (await told()).versions], [["one", "refused", "two"], []]);
});

test("found instances whose rows cannot be read hold up no other, however many come first, and each is told and stays missing", async () => {
  const { at, damage, step, round, service } = platform();
  at.versions = held;
  const [cut, foreign] = [Array.from({ length: 120 }, (_, index) => `cut-${String(index).padStart(3, "0")}`), "of another release"];
  at.held = [...cut.map((id) => direct(id, day)), direct(foreign, 2 * day), direct("sound", 3 * day)];
  await step();
  damage("UPDATE unrecorded_instances SET definition_json = '{\"ref\":' WHERE process_instance_id LIKE 'cut-%'");
  damage("UPDATE unrecorded_instances SET definition_json = '{\"kind\":\"later\"}' WHERE process_instance_id = 'of another release'");
  await round();
  assert.deepEqual(names(at.taken), ["sound"]);
  assert.deepEqual([...new Set(at.damaged.map(({ diagnosis, processInstanceId }) => `${String(diagnosis === FailureDiagnosis.InstanceSearchDamaged)} ${String(processInstanceId)}`))],
    [...cut, foreign].map((id) => `true ${id}`));
  assert.equal(await service.hasUnrecorded(), true, "nobody may take the lists for whole");
});

test("the versions and deployments that can be read are told without one that cannot, which is told to be missing", async () => {
  const { at, damage, round, told } = platform();
  at.held = [direct("cut", day, 3), direct("other form", day, 5), ...["one", "two"].map((id) => direct(id, day, 4)), direct("nine", day, 9), direct("ten", day, 10)];
  await round();
  const whole = await told();
  assert.deepEqual([whole.versions.map(({ version }) => version), whole.moreVersions, whole.hasUnreadable], [[3, 4, 5, 9, 10], false, undefined]);
  damage("UPDATE unrecorded_instances SET definition_json = '{' WHERE process_instance_id = 'cut'");
  damage("UPDATE unrecorded_instances SET definition_json = '{\"kind\":\"later\"}' WHERE process_instance_id = 'other form'");
  at.damaged.length = 0;
  const { versions, moreVersions, hasUnreadable } = await told();
  assert.deepEqual([versions.map(({ version, instances }) => [version, instances]), moreVersions, hasUnreadable], [[[4, 2], [9, 1], [10, 1]], false, true]);
  assert.deepEqual(at.damaged.map(({ diagnosis }) => diagnosis), [FailureDiagnosis.InstanceSearchDamaged, FailureDiagnosis.InstanceSearchDamaged]);
  damage("DELETE FROM unrecorded_instances WHERE process_instance_id NOT IN ('cut', 'other form')");
  assert.deepEqual([await told()].map(({ versions, moreVersions, hasUnreadable }) => [versions, moreVersions, hasUnreadable]), [[[], false, true]]);
});

test("a version that arrives wakes the instances that wait for it though the row of another cannot be read", async () => {
  const { at, damage, round } = platform();
  at.held = [direct("cut", at.now - day, 5), direct("waits", at.now - day)];
  await round();
  damage("UPDATE unrecorded_instances SET definition_json = '{' WHERE process_instance_id = 'cut'");
  at.versions = held;
  at.now += 10 * minute;
  await round();
  assert.deepEqual(names(at.taken), ["waits"]);
});

test("what no time is left for is taken up in the next step", async () => {
  const { at, service, step, round } = platform();
  at.versions = held;
  at.held = [direct("one", at.now - day)];
  await step();
  const now = Date.now;
  const began = now();
  at.meanwhile = () => { Date.now = () => began + 60_000; };
  try {
    assert.deepEqual([(await service.step(began + 1_000)).again, at.taken], [true, []]);
  } finally {
    Date.now = now;
  }
  at.meanwhile = () => {};
  await round();
  assert.deepEqual(names(at.taken), ["one"]);
});

test("a time that a backup put back finds what began since, and the rounds look back ten minutes, one a day two whole days", async () => {
  const { at, repository, round, told, state } = platform();
  await round();
  const backup = (await state())!;
  at.now += 5 * day;
  for (let rounds = 0; rounds < 2; rounds += 1) {
    await round();
    at.now += 10 * minute;
  }
  const last = at.now - 10 * minute;
  assert.deepEqual(at.listed.slice(1), [98 * day - 10 * minute, last - 20 * minute]);
  await repository.write((await repository.read()).revision, { state: backup });
  assert.equal((await told()).looking, true, "a store that was put back says so before the first round");
  at.held = [direct("since", at.now - 2 * day)];
  await round();
  assert.equal(at.listed.at(-1), 98 * day - 10 * minute, "a daily round, two days behind the time of the backup and not behind the clock");
  assert.deepEqual((await told()).versions.map(({ instances }) => instances), [1]);
  at.now += day;
  at.listed.length = 0;
  await repository.write((await repository.read()).revision, { state: { ...(await state())!, searchedToEpochMs: at.now - 10 * minute } });
  await round();
  assert.deepEqual(at.listed, [at.now - 2 * day - 20 * minute]);
});

test("a clock of Temporal that is hours behind hides nothing after an old backup either", async () => {
  const { at, round, told } = platform();
  await round();
  const backup = at.now;
  at.now += 5 * day;
  at.held = [direct("since the backup", backup + 30 * minute - 120 * minute)];
  await round();
  assert.deepEqual((await told()).versions.map(({ instances }) => instances), [1]);
});

test("an instance that Temporal lists hours late is found, whenever in the day it began", async () => {
  const { at, round, told } = platform();
  const all: Listed[] = [];
  for (let rounds = 0; rounds < 3 * 24 * 6 + 1; rounds += 1) {
    if (rounds < 2 * 24 * 6) all.push(direct(`began-${String(rounds)}`, at.now - minute));
    at.held = all.filter(({ startedAtEpochMs }) => startedAtEpochMs <= at.now - 6 * 60 * minute);
    await round();
    at.now += 10 * minute;
  }
  assert.deepEqual((await told()).versions.map(({ instances }) => instances), [all.length]);
});

test("a round moves no time where Temporal shows another engine, before it or before its end, and none where it gives no answer", async () => {
  const { at, round, step, told, state, error } = platform();
  await round();
  const searchedTo = at.now;
  const old = direct("elsewhere", at.now + minute);
  for (const look of ["other", "absent", "ended", "unanswered"] as const) {
    for (const before of [true, false]) {
      at.now += 11 * minute;
      at.held = [old];
      at.look = before ? look : "same";
      at.meanwhile = () => { at.look = look; };
      const failure = look === "unanswered" ? { error } : null;
      assert.deepEqual(await step(), { again: false, failure });
      assert.deepEqual([(await state())?.searchedToEpochMs, (await state())?.away, (await told()).looking], [searchedTo, true, true]);
      assert.deepEqual([(await told()).versions, (await told()).undecided], [[], 0], "nothing that a wrong server lists is kept");
    }
  }
  at.look = "same";
  at.meanwhile = () => {};
  at.held = [];
  await round();
  assert.deepEqual([(await state())?.searchedToEpochMs, (await told()).looking], [at.now, false]);
});

test("a look without an answer leaves a round where it is, and another engine or a list that is not given begins it again", async () => {
  const { at, repository, step, error, state } = platform({ pageSize: 1 });
  at.held = [1, 2, 3, 4].map((id) => direct(`lost-${String(id)}`, at.now - day));
  await step();
  at.look = "unanswered";
  assert.deepEqual(await step(), { again: false, failure: { error } }, "the look before the page");
  at.look = "same";
  at.meanwhile = () => { at.look = "unanswered"; };
  await step();
  assert.equal((await repository.due(at.now, 10)).length, 1, "nothing of a page is kept that no look confirmed");
  at.look = "same";
  at.meanwhile = () => {};
  await step();
  assert.deepEqual(at.pages, [null, "1", "1"]);
  at.broken = true;
  assert.deepEqual(await step(), { again: false, failure: { error } });
  at.broken = false;
  await step();
  assert.deepEqual(at.pages.slice(3), ["2", null], "since the page itself may be what the list refuses");
  at.look = "other";
  await step();
  assert.equal((await state())?.round, null);
});

test("with another engine the search begins anew, and the instances of the one before are gone", async () => {
  const { at, round, told, state } = platform();
  at.held = [direct("of the first", at.now - day)];
  await round();
  for (const run of [null, "run-2"]) {
    at.run = run;
    assert.deepEqual(await told(), { looking: true, searchedAt: null, versions: [], deployments: [], moreVersions: false, undecided: 0, takenUp: 0, foreign: 0 }, "before the first step of the new one");
  }
  at.held = [direct("of the second", at.now - 50 * day, 9)];
  at.now += 10 * minute;
  await round();
  assert.equal(at.listed.at(-1), null, "everything is searched");
  assert.deepEqual((await told()).versions.map(({ version }) => version), [9]);
  assert.equal((await state())?.firstRunId, "run-2");
});

test("one that began just now is left alone until the next round, by when it is recorded or told", async () => {
  const { at, round, told } = platform();
  at.held = [direct("recorded later", at.now - minute), direct("never recorded", at.now - minute)];
  await round();
  assert.deepEqual([at.asked, (await told()).undecided], [[], 0]);
  at.recorded.add("recorded later");
  at.now += 10 * minute;
  await round();
  assert.deepEqual([at.asked, (await told()).versions.length], [["never recorded"], 1]);
});

test("an old instance is found though a start that is no record of it stands in its row while the list is read", async () => {
  const { at, step, round, told } = platform();
  at.held = [direct("lost", at.now - 5 * day)];
  at.open.add("lost");
  await step();
  at.open.clear();
  await round();
  for (let days = 0; days < 3; days += 1) {
    at.now += 10 * minute;
    await round();
    assert.deepEqual((await told()).versions.map(({ instances }) => instances), [1], `day ${String(days)}`);
    at.now += day;
  }
});

test("an old instance stays found though such a start stands in its row when it is to be asked for", async () => {
  for (const toldBefore of [false, true]) {
    const { at, step, round, told } = platform();
    at.held = [direct("lost", at.now - 5 * day)];
    if (toldBefore) {
      await round();
      at.now += day;
    }
    await step();
    at.open.add("lost");
    const asked = at.asked.length;
    await round();
    assert.deepEqual([at.asked.length, (await told()).versions.length, (await told()).undecided], [asked, toldBefore ? 1 : 0, 0], "what was told stays told, and nothing else is");
    at.open.clear();
    at.now += 10 * minute;
    await round();
    assert.deepEqual((await told()).versions.map(({ instances }) => instances), [1]);
  }
});

test("a start of the platform that is under way is told at no moment", async () => {
  for (const openRounds of [1, 2, 5]) {
    const { at, repository, step, round, told, state } = platform();
    await round();
    at.held = [direct("own", at.now + minute)];
    at.open.add("own");
    for (let passed = 1; passed <= 80; passed += 1) {
      at.now += minute;
      if (passed === openRounds * 10 + 5) at.recorded.add("own");
      while ((await state())!.restsUntilEpochMs <= at.now) {
        await step();
        const { looking, undecided, versions } = await told();
        assert.deepEqual({ looking, undecided, versions }, { looking: false, undecided: 0, versions: [] }, `${String(openRounds)} rounds, minute ${String(passed)}`);
      }
    }
    assert.deepEqual([at.asked, await repository.due(at.now + day, 10)], [[], []]);
  }
});

test("what the engine begins by itself is no warning at any moment, before it is asked for or while it is", async () => {
  const { at, step, round, told, state } = platform();
  await round();
  const calm = async (when: string) => {
    const { looking, undecided } = await told();
    assert.deepEqual({ looking, undecided }, { looking: false, undecided: 0 }, `${when} at minute ${String((at.now - 100 * day) / minute)}`);
  };
  for (let passed = 1; passed <= 180; passed += 1) {
    at.now += minute;
    if (passed % 7 === 0) at.held.push({ ...direct(`by itself ${String(passed)}`, at.now), definition: null, deploymentId: 7 });
    await calm("before a step");
    while ((await state())!.restsUntilEpochMs <= at.now) {
      await step();
      await calm("after a step");
    }
  }
  assert.ok((await told()).deployments[0]!.instances >= 23);
});

test("no answer says that everything before a time was found while an instance from before it is not told", async () => {
  const { at, step, round, told, state } = platform();
  at.held = [direct("lost", at.now - 5 * minute)];
  await round();
  for (let passed = 0; passed < 30; passed += 1) {
    const { looking, searchedAt, undecided, versions } = await told();
    if (!looking && undecided === 0 && versions.length === 0) assert.ok(Date.parse(searchedAt!) <= at.held[0]!.startedAtEpochMs, `minute ${String(passed)}`);
    at.now += minute;
    // One step at a time, so that the moments between the steps of a round are seen too.
    if ((await state())!.restsUntilEpochMs <= at.now) await step();
  }
  assert.equal((await told()).versions.length, 1);
});

test("the time that is told stays behind an instance not asked for yet, also where two rounds lie further apart", async () => {
  const { at, step, round, told } = platform();
  at.held = [direct("lost", at.now - 5 * minute)];
  await round();
  at.now += 16 * minute;
  await step();
  const { looking, searchedAt, undecided, versions } = await told();
  assert.deepEqual({ looking, undecided, versions }, { looking: false, undecided: 0, versions: [] });
  assert.ok(Date.parse(searchedAt!) <= at.held[0]!.startedAtEpochMs, searchedAt!);
});

test("an older instance is looked for until it was asked, and only then told as one that could not be", async () => {
  const { at, step, told } = platform();
  at.held = [direct("lost", at.now - day)];
  at.starts.set("lost", "undecided");
  await step();
  assert.deepEqual([(await told()).looking, (await told()).undecided], [true, 0]);
  await step();
  assert.deepEqual([(await told()).looking, (await told()).undecided], [false, 1]);
});

test("an instance whose start cannot be told is asked for in each round and holds no time, and one that never began or is gone is left out", async () => {
  const { at, round, told, state } = platform();
  at.held = ["fails for ever", "never began", "went on"].map((id) => direct(id, at.now - day));
  at.starts = new Map([["fails for ever", "undecided"], ["never began", "notCommitted"]]);
  await round();
  assert.deepEqual([(await told()).undecided, (await told()).versions.length], [1, 1]);
  at.held = [];
  for (let rounds = 1; rounds <= 3; rounds += 1) {
    at.now += 10 * minute;
    await round();
    assert.deepEqual([(await state())?.searchedToEpochMs, (await told()).undecided], [at.now, 1]);
  }
  assert.equal(at.asked.filter((id) => id === "fails for ever").length, 4);
  assert.equal(at.asked.filter((id) => id === "went on").length, 1, "one that is told is only looked for once a day");
  at.starts = new Map([["fails for ever", "committed"], ["went on", "missing"]]);
  at.now += day;
  await round();
  assert.deepEqual([(await told()).undecided, (await told()).versions.map(({ instances }) => instances)], [0, [1]]);
});

test("while nobody runs the instances one step is asked for and the others wait for the next round", async () => {
  const { at, round, told } = platform();
  at.held = Array.from({ length: 250 }, (_, index) => direct(`lost-${String(index)}`, at.now - day));
  for (const { processInstanceId } of at.held) at.starts.set(processInstanceId, "undecided");
  await round();
  assert.deepEqual([at.asked.length, (await told()).undecided], [100, 250]);
  at.starts.clear();
  at.now += 10 * minute;
  await round();
  assert.deepEqual([(await told()).undecided, (await told()).versions.map(({ instances }) => instances)], [0, [250]]);
});

test("of two steps at the same time one writes, and the other is due again", async () => {
  const { at, step, state } = platform();
  at.held = [direct("lost", at.now - day)];
  assert.deepEqual((await Promise.all([step(), step()])).map(({ again }) => again), [true, true]);
  assert.equal((await state())?.searchedToEpochMs, at.now);
});

test("a definition or a deployment of another form is counted as foreign", async () => {
  const { at, round, told } = platform();
  at.held = [{ ...direct("odd", at.now - day), definition: { ref: {} } }, { ...direct("fraction", at.now - day), definition: null, deploymentId: 1.5 }];
  await round();
  assert.deepEqual([(await told()).foreign, at.asked], [2, []]);
});

test("local mode's store keeps whole changes of one writer at a time, over a restart", async () => {
  const directory = await mkdtemp(join(tmpdir(), "bpmn-lean-instance-search-"));
  try {
    const file = join(directory, "operate.sqlite");
    const instances = new SqliteProcessInstanceRepository(file);
    const repository = new SqliteInstanceSearchRepository(file);
    await exerciseInstanceSearchRepository(repository, async (id, lost) => { await instances.takeUp(processPublication(id), false, lost); });
    const { state } = await repository.read();
    repository.close();
    const again = new SqliteInstanceSearchRepository(file);
    assert.deepEqual((await again.read()).state, state);
    again.close();
    instances.close();
  } finally {
    await rm(directory, { recursive: true, force: true });
  }
});
