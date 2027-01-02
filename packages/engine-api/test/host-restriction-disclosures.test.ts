/**
 * The host restrictions the Product 2 About page discloses (`model-corpus/host-restrictions.ts`) against their owners:
 * the codes against the host's refused capacity bounds, the engine API's codes for a Call it cannot bind and the kernel status
 * map's Host restrictions table, each limit against the host's capacity table, and each issue against the status map.
 * Product 2 cannot import the host, so this is the guard that keeps its restated values from drifting.
 */
import assert from "node:assert/strict";
import { readdir, readFile } from "node:fs/promises";
import { test } from "node:test";

import { EngineCallRefusalCode, engineHostRefusalCodes, engineProgramChangedCode } from "@bpmn-lean/engine-api";
import {
  CapacityBound, PopulationGoneError, Refuser, calledOvertakenCode, capacityCode, chainCapacity, chainMovedOnCode, configurationConflictCode, deploymentRequestConflictCode, inputSkippedCode,
  endsByItself, historyBudget, keyShardCapacity, populationAbsentCode, populationCapacity, populationEndedCode, registryCapacity,
} from "@bpmn-lean/temporal-host/host";

import { HostLimitTable, HostRestrictionKind, hostRestrictions } from "../../../model-corpus/host-restrictions.ts";

type StatusMapRow = Readonly<{ codes: ReadonlyArray<string>; issue: number }>;

/** The Host restrictions table of the kernel status map: each row's codes and its issue number. */
async function statusMapRows(): Promise<ReadonlyArray<StatusMapRow>> {
  const map = await readFile(new URL("../../../docs/kernel/KERNEL-STATUS-MAP.md", import.meta.url), "utf8");
  const start = map.indexOf("\n### Host restrictions\n");
  assert.notEqual(start, -1, "the status map must keep its Host restrictions section");
  const section = map.slice(start, map.indexOf("\n## ", start));
  const rows = section.split("\n").filter((line) => /^\| PC-/u.test(line)).map((line) => {
    const cells = line.split("|").map((cell) => cell.trim());
    const issue = /\[#(\d+)\]/u.exec(cells[4] ?? "")?.[1];
    assert.ok(issue !== undefined, `status-map row without an issue: ${line}`);
    return { codes: [...(cells[3] ?? "").matchAll(/`(host\.[\w.]+)`/gu)].map((match) => match[1] ?? ""), issue: Number(issue) };
  });
  assert.ok(rows.length > 0, "the Host restrictions table must have rows");
  return rows;
}

const capacityCodes = Object.values(CapacityBound).map(capacityCode);

/**
 * The packages whose sources may emit a `host.` code: every package's `src`, read recursively, the engine API's among
 * them, so a code added anywhere meets this guard.
 */
const packagesRoot = new URL("../../", import.meta.url);

/** One source file, its comments removed and its string literals kept, any quoting. */
type Source = Readonly<{ path: string; text: string }>;

/** String literals of any quoting, then the comments a code would hide in: removing only the comments keeps the strings. */
const tokens = /("(?:[^"\\\n]|\\.)*"|'(?:[^'\\\n]|\\.)*'|`(?:[^`\\]|\\.)*`)|\/\/[^\n]*|\/\*[\s\S]*?\*\//gu;

async function packageSources(): Promise<readonly Source[]> {
  const packages = await readdir(packagesRoot, { withFileTypes: true });
  const sources: Source[] = [];
  for (const entry of packages.filter((each) => each.isDirectory())) {
    const root = new URL(`${entry.name}/src/`, packagesRoot);
    const files = await readdir(root, { recursive: true }).catch(() => []);
    for (const file of files.filter((name) => name.endsWith(".ts"))) {
      const text = (await readFile(new URL(file, root), "utf8")).replaceAll(tokens, (_, literal: string | undefined) => literal ?? "");
      sources.push({ path: `${entry.name}/src/${file}`, text });
    }
  }
  return sources;
}

/**
 * The one place a code is formed rather than written whole: `capacityCode` joins this prefix to a `CapacityBound`,
 * whose every value this guard enumerates (`capacityCodes`).
 */
const formingSites: ReadonlySet<string> = new Set(['temporal-host/src/capacity.ts:"host.capacity."']);

type HostCodes = Readonly<{ emitted: ReadonlySet<string>; unreferenced: ReadonlySet<string>; formed: readonly string[] }>;

/**
 * Every `host.` code the packages' sources can emit: a code is a string literal of any quoting, emitted where it is
 * written in place or, when a constant holds it, only where code beyond its definition names that constant; an import
 * or a re-export names a constant without emitting it. A capacity code is a refused bound's (`capacityCode`). A code
 * a template or a concatenation would form outside `formingSites` is reported, since no scan can read it.
 */
async function hostCodes(): Promise<HostCodes> {
  const sources = await packageSources();
  // A constant is used where code names it: not in an import or a re-export, and not inside a string, whose text may
  // spell the constant's name (a template's expressions stay, since they are code).
  const uses = sources.map(({ text }) => text).join("\n")
    .replaceAll(/^(?:import|export)\s[^;]*?\sfrom\s["'][^"']+["'];/gmsu, "")
    .replaceAll(tokens, (literal: string) => literal.startsWith("`")
      ? [...literal.matchAll(/\$\{([^}]*)\}/gu)].map((expression) => expression[1] ?? "").join(" ") : '""');
  const emitted = new Set(capacityCodes);
  const unreferenced = new Set<string>();
  const formed: string[] = [];
  for (const { path, text } of sources) {
    for (const match of text.matchAll(/(?:\bconst\s+(\w+)\s*(?::[^=]+)?=\s*)?(["'`])(host\.(?:[^"'`\\]|\\.)*)\2/gu)) {
      const [literal, constant, , content] = match;
      if (content === undefined) continue;
      if (!/^host(?:\.[A-Za-z]+)+$/u.test(content)) {
        const site = `${path}:${literal.slice(literal.indexOf(match[2] ?? ""))}`;
        if (!formingSites.has(site)) formed.push(site);
        continue;
      }
      const after = text.slice((match.index ?? 0) + literal.length).trimStart();
      const before = text.slice(0, match.index ?? 0).trimEnd();
      if (after.startsWith("+") || before.endsWith("+")) formed.push(`${path}:${literal}`);
      const named = constant === undefined || (uses.match(new RegExp(`\\b${constant}\\b`, "gu")) ?? []).length > 1;
      (named ? emitted : unreferenced).add(content);
    }
  }
  return { emitted, unreferenced, formed };
}

test("discloses exactly the host codes the packages emit and the status map's host restrictions", async () => {
  const mapCodes = (await statusMapRows()).flatMap(({ codes }) => codes);
  assert.ok(mapCodes.includes(EngineCallRefusalCode.Binding), "the status map lists the engine API's code for a Call to a fixed version");
  const codes = hostRestrictions.map(({ code }) => code);
  assert.equal(new Set(codes).size, codes.length, "one row per code");
  assert.deepEqual(codes.toSorted(), [...new Set([...(await hostCodes()).emitted, ...mapCodes])].sort());
});

// The guard against drift both ways: a code a package gains without a row, and a row whose code no package emits.
test("every host code the packages can emit is disclosed, every disclosed one is still emitted, and none is formed", async () => {
  const { emitted, unreferenced, formed } = await hostCodes();
  assert.ok(emitted.has("host.population.registrationCapacity"), "the scan reads the population's code constants");
  assert.ok(emitted.has(EngineCallRefusalCode.Binding), "the scan reads the engine API");
  const disclosed = new Set(hostRestrictions.map(({ code }) => code));
  assert.deepEqual({
    undisclosed: [...emitted].filter((code) => !disclosed.has(code)).sort(),
    noLongerEmitted: [...disclosed].filter((code) => !emitted.has(code)).sort(),
    declaredOnly: [...unreferenced].sort(),
    formed,
  }, { undisclosed: [], noLongerEmitted: [], declaredOnly: [], formed: [] });
});

/** The host's capacity tables by the names the catalog gives them. */
const tables: Readonly<Record<HostLimitTable, Readonly<Record<string, number>>>> = {
  [HostLimitTable.Chain]: chainCapacity,
  [HostLimitTable.Population]: populationCapacity,
  [HostLimitTable.RegistryShard]: registryCapacity,
  [HostLimitTable.KeyShard]: keyShardCapacity,
  [HostLimitTable.History]: historyBudget,
};

test("a new population is offered only to an engine that no version was ever registered with", () => {
  const told = (code: string): string => hostRestrictions.find((row) => row.code === code)?.restriction ?? "";
  assert.match(new PopulationGoneError(populationAbsentCode, "p").message, /create-population makes once, before the first version is registered/u);
  assert.match(told(populationAbsentCode), /If they are right and no version was ever registered, create it once/u);
  assert.match(told(populationEndedCode), /If they are right and no version was ever registered, set the engine up on another Task Queue/u);
  for (const code of [populationAbsentCode, populationEndedCode]) {
    assert.match(told(code), /First check the address, the Namespace and the Task Queue.*Otherwise a new one knows neither the versions nor the instances: put back Temporal together with the database of whatever uses the engine, each from its backup/u);
  }
});

test("every disclosed limit equals the host's capacity table", () => {
  for (const { code, limit } of hostRestrictions) {
    if (limit === null) continue;
    const table = tables[limit.table];
    assert.ok(Object.hasOwn(table, limit.capacity), `${code}: ${limit.capacity} is not a key of ${limit.table}`);
    assert.equal(limit.value, table[limit.capacity], `${code}: ${limit.table}.${limit.capacity}`);
  }
  // A refused bound's code names its key: `program` reads `programBytes`, `updates` reads `updatesPerRun`.
  // `history` reads the callers' mark, since `historyBytes` is the rollover trigger, which refuses nothing, `handOff`
  // the bound of the inputs that are derived of what a step throws, `scriptRequest` the one of every effect's request, and
  // `publicationBatch` the one of all batches of an input: that of a pair cuts them, and refuses a single micro-step alone.
  for (const bound of Object.values(CapacityBound)) {
    const limit = hostRestrictions.find(({ code }) => code === capacityCode(bound))?.limit;
    assert.ok(limit !== null && limit !== undefined, `${bound} must state its limit`);
    const keys: readonly string[] = bound === CapacityBound.History ? ["callerHistoryBytes"] : bound === CapacityBound.HandOff ? ["stimulusBytes"]
      : bound === CapacityBound.ScriptRequest ? ["effectRequestBytes"] : bound === CapacityBound.PublicationBatch ? ["inputPublicationBytes"] : [bound, `${bound}Bytes`, `${bound}PerRun`];
    assert.ok(limit.table === HostLimitTable.Chain && keys.includes(limit.capacity),
      `${bound} must not read ${limit.table}.${limit.capacity}`);
  }
});

// A caller's error, a refusal that ends on its own or what an operator did not set up is no restriction an issue could lift, so the About page must not
// present it as one; a restriction the status map lists names that row's issue, and one it lacks names its own.
test("every row has a kind, every restriction names its issue, and no other kind names one", async () => {
  const rows = await statusMapRows();
  const kinds: ReadonlySet<unknown> = new Set(Object.values(HostRestrictionKind));
  for (const { code, kind, issue } of hostRestrictions) {
    assert.ok(kinds.has(kind), `${code}: kind ${String(kind)}`);
    const tracking = rows.find(({ codes }) => codes.includes(code));
    if (kind !== HostRestrictionKind.Restriction) {
      assert.equal(issue, null, `${code}: a ${kind} names no issue`);
      assert.equal(tracking, undefined, `${code}: the status map lists restrictions only`);
      continue;
    }
    assert.ok(Number.isInteger(issue) && (issue ?? 0) > 0, `${code}: a restriction names its issue`);
    if (tracking !== undefined) assert.equal(issue, tracking.issue, code);
  }
  const codesOf = (kind: HostRestrictionKind) => hostRestrictions.filter((row) => row.kind === kind).map(({ code }) => code).sort();
  assert.deepEqual(codesOf(HostRestrictionKind.CallerError), [EngineCallRefusalCode.DeploymentLost, EngineCallRefusalCode.Options, configurationConflictCode, deploymentRequestConflictCode, engineProgramChangedCode, calledOvertakenCode,
    "host.population.deploymentLost", "host.population.instanceIdentityInUse", "host.population.receiverUnanswered",
    "host.population.registrationSuperseded"].sort());
  assert.deepEqual(codesOf(HostRestrictionKind.Configuration), [...Object.values(engineHostRefusalCodes), populationAbsentCode, populationEndedCode].sort());
});

// Every code the packages emit has a row and a row one kind, so a new code meets this question: does its refusal end by
// itself, and do the host's clients throw it (`endsByItself`)? The continuation bound is the one code both refusers use,
// a chain for good and an ingress for the moment. No refuser answers that a chain moved on or that a Worker skipped the
// input: the client itself throws these two.
test("the codes disclosed as transient are exactly those whose every refusal the host's clients throw as not taken", () => {
  const refusers = Object.values(Refuser);
  const ends = (code: string) => refusers.filter((refuser) => endsByItself(refuser, code));
  const mixed = capacityCode(CapacityBound.Continuation);
  assert.deepEqual(ends(mixed), [Refuser.Ingress]);
  const ofClient = [chainMovedOnCode, inputSkippedCode];
  assert.deepEqual(ofClient.map(ends), [[], []]);
  assert.deepEqual(hostRestrictions.filter(({ code }) => ofClient.includes(code) || code !== mixed && ends(code).length > 0).map(({ code }) => code).sort(),
    hostRestrictions.filter(({ kind }) => kind === HostRestrictionKind.Transient).map(({ code }) => code).sort());
  assert.equal(hostRestrictions.find(({ code }) => code === mixed)?.kind, HostRestrictionKind.Restriction);
});
