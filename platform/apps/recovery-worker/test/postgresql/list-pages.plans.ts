/**
 * Tells what the long statements of the people's servers did, from the plans that PostgreSQL wrote to its log (`auto_explain`, JSON).
 * usage: docker logs <container> 2>&1 | node list-pages.plans.ts
 */
import { readFileSync } from "node:fs";

import { purposeOf } from "./list-pages.server.ts";

type Node = Readonly<Record<string, unknown>> & Readonly<{ Plans?: readonly Node[] }>;
type Told = Readonly<{ name: string; ms: number; plan: Node }>;

/** One entry is a line with the duration and then the plan, each of its lines behind a tab. */
export function plansOf(log: string): readonly Told[] {
  const lines = log.split("\n");
  return lines.flatMap((line, index) => {
    const ms = /duration: ([\d.]+) ms\s+plan:\s*$/u.exec(line)?.[1];
    if (ms === undefined) return [];
    const own: string[] = [];
    for (let next = index + 1; lines[next]?.startsWith("\t") === true; next += 1) own.push(lines[next]!.slice(1));
    try {
      const { "Query Text": text, Plan: plan } = JSON.parse(own.join("\n")) as { "Query Text": string; Plan: Node };
      return [{ name: purposeOf(text)?.name ?? text.replaceAll(/\s+/gu, " ").trim().slice(0, 60), ms: Number(ms), plan }];
    } catch {
      return [{ name: "a plan that cannot be read", ms: Number(ms), plan: {} }];
    }
  });
}
const numberOf = (node: Node, field: string): number => Number(node[field] ?? 0);
/** The time of each step without that of the steps below it, the longest first. */
function ownTimes(node: Node): readonly (readonly [step: string, ms: number])[] {
  const whole = (one: Node): number => numberOf(one, "Actual Total Time") * numberOf(one, "Actual Loops");
  const below = node.Plans ?? [];
  const own = [`${String(node["Node Type"])}${node["Index Name"] === undefined ? "" : ` ${String(node["Index Name"])}`} (${String(numberOf(node, "Actual Rows") * numberOf(node, "Actual Loops"))} rows)`, Math.max(0, whole(node) - below.reduce((sum, one) => sum + whole(one), 0))] as const;
  return [own, ...below.flatMap(ownTimes)];
}

if (import.meta.main) {
  const plans = plansOf(readFileSync(0, "utf8"));
  console.log(`READING the log of PostgreSQL has ${String(plans.length)} plans of statements that ran for 20 ms or longer`);
  for (const [name, some = []] of Object.entries(Object.groupBy(plans, (one) => one.name))) {
    const mean = (of: (one: Told) => number): string => (some.reduce((sum, one) => sum + of(one), 0) / some.length).toFixed(1);
    console.log(`READING PLANS, ${name}: ${String(some.length)}, on average ${mean(({ ms }) => ms)} ms, ${mean(({ plan }) => numberOf(plan, "Shared Hit Blocks"))} pages from memory and ${mean(({ plan }) => numberOf(plan, "Shared Read Blocks"))} read in ${
      mean(({ plan }) => numberOf(plan, "Shared I/O Read Time"))} ms, ${mean(({ plan }) => numberOf(plan, "Shared Dirtied Blocks"))} changed and ${mean(({ plan }) => numberOf(plan, "Shared Written Blocks"))} written in ${
      mean(({ plan }) => numberOf(plan, "Shared I/O Write Time"))} ms, ${mean(({ plan }) => numberOf(plan, "WAL Bytes"))} bytes of log`);
    for (const { ms, plan } of some.toSorted((one, other) => other.ms - one.ms).slice(0, 4)) {
      const steps = ownTimes(plan).toSorted(([, one], [, other]) => other - one).slice(0, 4).map(([step, own]) => `${step} ${own.toFixed(1)} ms`).toString();
      console.log(`READING PLANS, ${name}: ${ms.toFixed(1)} ms, read in ${numberOf(plan, "Shared I/O Read Time").toFixed(1)} ms: ${steps}`);
    }
  }
}
