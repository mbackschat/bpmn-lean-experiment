/**
 * The host restrictions the Product 2 About page discloses (`model-corpus/host-restrictions.ts`) against their owners:
 * the codes against the host's refused capacity bounds, the engine API's cross-deployment code and the kernel status
 * map's Host restrictions table, each limit against the host's capacity table, and each issue against the status map.
 * Product 2 cannot import the host, so this is the guard that keeps its restated values from drifting.
 */
import assert from "node:assert/strict";
import { readdir, readFile } from "node:fs/promises";
import { test } from "node:test";

import { engineCrossDeploymentCallCode } from "@bpmn-lean/engine-api";
import {
  CapacityBound, capacityCode, chainCapacity, configurationConflictCode, deploymentRequestConflictCode, handOffsWaitingCode,
  keyShardCapacity, populationCapacity, queueFullCode, registryCapacity,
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

/** The host code families an adopter meets from the population and the chains, which the host's sources own. */
const hostFamily = /^host\.(?:population|capacity)\./u;

type HostCodes = Readonly<{ emitted: ReadonlySet<string>; unreferenced: ReadonlySet<string> }>;

/**
 * Every `host.population.` and `host.capacity.` code the host's sources can emit: a population code is a constant the
 * sources write as a string literal, emitted only where code outside its definition names it, and a capacity code is a
 * refused bound's (`capacityCode`), formed from its name. An import or a re-export names a constant without emitting it.
 */
async function hostCodes(): Promise<HostCodes> {
  const sources = new URL("../../temporal-host/src/", import.meta.url);
  const names = (await readdir(sources)).filter((name) => name.endsWith(".ts"));
  const texts = await Promise.all(names.map(async (name) => readFile(new URL(name, sources), "utf8")));
  const uses = texts.join("\n").replaceAll(/^(?:import|export)\s[^;]*?\sfrom\s"[^"]+";/gmsu, "");
  const emitted = new Set(capacityCodes);
  const unreferenced = new Set<string>();
  for (const [, constant, code] of texts.flatMap((text) =>
    [...text.matchAll(/(?:\bconst\s+(\w+)\s*(?::[^=]+)?=\s*)?"(host\.(?:population|capacity)\.\w+)"/gu)])) {
    if (code === undefined) continue;
    const named = constant === undefined || (uses.match(new RegExp(`\\b${constant}\\b`, "gu")) ?? []).length > 1;
    (named ? emitted : unreferenced).add(code);
  }
  return { emitted, unreferenced };
}

test("discloses exactly the host's population and capacity codes and the status map's host restrictions", async () => {
  const mapCodes = (await statusMapRows()).flatMap(({ codes }) => codes);
  assert.ok(mapCodes.includes(engineCrossDeploymentCallCode), "the status map lists the engine API's cross-deployment code");
  const codes = hostRestrictions.map(({ code }) => code);
  assert.equal(new Set(codes).size, codes.length, "one row per code");
  assert.deepEqual(codes.toSorted(), [...new Set([...(await hostCodes()).emitted, ...mapCodes])].sort());
});

// The guard against drift both ways: a code the host gains without a row, and a row whose code the host dropped.
test("every population and capacity code the host can emit is disclosed, and every disclosed one is still emitted", async () => {
  const { emitted, unreferenced } = await hostCodes();
  assert.ok(emitted.has("host.population.registrationCapacity"), "the scan reads the population's code constants");
  const disclosed = new Set(hostRestrictions.map(({ code }) => code).filter((code) => hostFamily.test(code)));
  assert.deepEqual({
    undisclosed: [...emitted].filter((code) => !disclosed.has(code)).sort(),
    noLongerEmitted: [...disclosed].filter((code) => !emitted.has(code)).sort(),
    declaredOnly: [...unreferenced].sort(),
  }, { undisclosed: [], noLongerEmitted: [], declaredOnly: [] });
});

/** The host's capacity tables by the names the catalog gives them. */
const tables: Readonly<Record<HostLimitTable, Readonly<Record<string, number>>>> = {
  [HostLimitTable.Chain]: chainCapacity,
  [HostLimitTable.Population]: populationCapacity,
  [HostLimitTable.RegistryShard]: registryCapacity,
  [HostLimitTable.KeyShard]: keyShardCapacity,
};

test("every disclosed limit equals the host's capacity table", () => {
  for (const { code, limit } of hostRestrictions) {
    if (limit === null) continue;
    const table = tables[limit.table];
    assert.ok(Object.hasOwn(table, limit.capacity), `${code}: ${limit.capacity} is not a key of ${limit.table}`);
    assert.equal(limit.value, table[limit.capacity], `${code}: ${limit.table}.${limit.capacity}`);
  }
  // A refused bound's code names its key: `program` reads `programBytes`, `updates` reads `updatesPerRun`.
  for (const bound of Object.values(CapacityBound)) {
    const limit = hostRestrictions.find(({ code }) => code === capacityCode(bound))?.limit;
    assert.ok(limit !== null && limit !== undefined, `${bound} must state its limit`);
    assert.ok(limit.table === HostLimitTable.Chain && [bound, `${bound}Bytes`, `${bound}PerRun`].includes(limit.capacity),
      `${bound} must not read ${limit.table}.${limit.capacity}`);
  }
});

// A caller's error or a refusal that ends on its own is no restriction an issue could lift, so the About page must not
// present it as one; a restriction the status map lists names that row's issue, and one it lacks names its own.
test("every row has a kind, every restriction names its issue, and no caller error or transient refusal names one", async () => {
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
  assert.deepEqual(codesOf(HostRestrictionKind.CallerError), [configurationConflictCode, deploymentRequestConflictCode,
    "host.population.instanceIdentityInUse"].sort());
  assert.deepEqual(codesOf(HostRestrictionKind.Transient), [handOffsWaitingCode, queueFullCode].sort());
});
