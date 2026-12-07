/**
 * The CIB-BPMN register's dashboard states, per identifier prefix, how many live entries it records and how many are
 * open candidates, by the rule its own text gives: a status beginning Withdrawn, Superseded, Resolved or Retired is not
 * counted, a status beginning `Candidate` or `… candidate` is an open candidate, and every other entry is recorded.
 * Hand-kept counts drifted twice (the A1 review's N1 and the A1 census, both 2026-12-07), which makes it a guard.
 */
import { registerStatuses } from "./profile-register-selection.ts";

/** The dashboard row of each identifier prefix. */
const lanes: ReadonlyMap<string, string> = new Map([
  ["AGR", "Normative agreement records"],
  ["OP", "Permitted operational details"],
  ["DEV", "Confirmed normative deviations"],
  ["INT", "CIB interpretations of BPMN gaps or inconsistencies"],
  ["EXT", "CIB extension records"],
  ["CFG", "Configuration-specific realizations"],
  ["LIM", "Known CIB limitations within reviewed scope"],
]);

type Count = { recorded: number; candidates: number };

function liveCounts(register: string): Map<string, Count> {
  const counts = new Map<string, Count>();
  for (const [id, status] of registerStatuses(register)) {
    if (/^(?:Withdrawn|Superseded|Resolved|Retired)\b/u.test(status)) continue;
    const lane = id.split("-")[1]!;
    const count = counts.get(lane) ?? { recorded: 0, candidates: 0 };
    if (/^(?:Candidate|\w+ candidate)\b/u.test(status)) count.candidates += 1;
    else count.recorded += 1;
    counts.set(lane, count);
  }
  return counts;
}

/** The disagreements between the dashboard and the entries; empty when every row matches. */
export function dashboardFindings(register: string): string[] {
  const findings: string[] = [];
  const counts = liveCounts(register);
  for (const [prefix, label] of lanes) {
    const escaped = label.replace(/[.*+?^${}()|[\]\\]/gu, "\\$&");
    const row = new RegExp(`^\\| ${escaped} \\| (\\d+) \\| (\\d+) \\|`, "mu").exec(register);
    const live = counts.get(prefix) ?? { recorded: 0, candidates: 0 };
    if (row === null) {
      if (counts.has(prefix)) findings.push(`${label}: no dashboard row`);
      continue;
    }
    const [recorded, candidates] = [Number(row[1]), Number(row[2])];
    if (recorded !== live.recorded || candidates !== live.candidates) {
      findings.push(`${label}: the dashboard says ${recorded} recorded and ${candidates} open candidates, the entries hold ${live.recorded} and ${live.candidates}`);
    }
  }
  for (const prefix of counts.keys()) if (!lanes.has(prefix)) findings.push(`CIB-${prefix}: no dashboard lane`);
  return findings;
}
