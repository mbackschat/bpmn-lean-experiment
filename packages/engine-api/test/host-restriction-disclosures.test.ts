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
  CapacityBound, capacityCode, chainCapacity, keyShardCapacity, populationCapacity, registryCapacity,
} from "@bpmn-lean/temporal-host/host";

import { HostLimitTable, hostRestrictions } from "../../../model-corpus/host-restrictions.ts";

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

/**
 * Every `host.population.` and `host.capacity.` code the host's sources hold: a population code is a constant the
 * sources write as a string literal, and a capacity code is a refused bound's (`capacityCode`), formed from its name.
 */
async function emittedCodes(): Promise<ReadonlySet<string>> {
  const sources = new URL("../../temporal-host/src/", import.meta.url);
  const names = (await readdir(sources)).filter((name) => name.endsWith(".ts"));
  const literals = await Promise.all(names.map(async (name) =>
    [...(await readFile(new URL(name, sources), "utf8")).matchAll(/"(host\.(?:population|capacity)\.\w+)"/gu)].map((match) => match[1] ?? "")));
  return new Set([...literals.flat(), ...capacityCodes]);
}

test("discloses exactly the host's population and capacity codes and the status map's host restrictions", async () => {
  const mapCodes = (await statusMapRows()).flatMap(({ codes }) => codes);
  assert.ok(mapCodes.includes(engineCrossDeploymentCallCode), "the status map lists the engine API's cross-deployment code");
  const codes = hostRestrictions.map(({ code }) => code);
  assert.equal(new Set(codes).size, codes.length, "one row per code");
  assert.deepEqual(codes.toSorted(), [...new Set([...await emittedCodes(), ...mapCodes])].sort());
});

// The guard against drift both ways: a code the host gains without a row, and a row whose code the host dropped.
test("every population and capacity code the host can emit is disclosed, and every disclosed one is still emitted", async () => {
  const emitted = await emittedCodes();
  assert.ok(emitted.has("host.population.registrationCapacity"), "the scan reads the population's code constants");
  const disclosed = new Set(hostRestrictions.map(({ code }) => code).filter((code) => hostFamily.test(code)));
  assert.deepEqual({
    undisclosed: [...emitted].filter((code) => !disclosed.has(code)).sort(),
    noLongerEmitted: [...disclosed].filter((code) => !emitted.has(code)).sort(),
  }, { undisclosed: [], noLongerEmitted: [] });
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

test("every row names the issue the status map tracks its restriction under", async () => {
  const rows = await statusMapRows();
  const capacityRow = rows.find(({ codes }) => codes.some((code) => capacityCodes.includes(code)));
  assert.ok(capacityRow !== undefined, "the status map tracks the capacity bounds");
  for (const { code, issue } of hostRestrictions) {
    const tracking: StatusMapRow = rows.find(({ codes }) => codes.includes(code)) ?? capacityRow;
    assert.equal(issue, tracking.issue, code);
  }
});
