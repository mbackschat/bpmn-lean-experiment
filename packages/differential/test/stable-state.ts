/**
 * ENGINEERING-POLICY's stable-state check over a run's host views: a final `running` state either lists an open wait,
 * or what it has left is a reviewed stable leftover, never progress lost silently. The leftover is every occurrence a
 * journal started and none ended, folded over all host views because each view's journal covers one input only. A
 * leftover is stable when it is Ready (PD2's held occurrence, waiting for its InputSet), an arrival parked at a
 * Parallel or Inclusive join (BPMN 2.0.2 Table 13.1 keeps an excess token), or a container (a Sub-Process, Transaction,
 * Call or Multi-Instance body) beside at least one such occurrence. The journal names no enclosure, so a container is
 * accepted beside any Ready or parked occurrence, not only one it encloses.
 *
 * Cancellation is never a resumption: a state whose only way on is `cancelInstance` is still classified here. The
 * reviewed account is the K2 interpretation review of 2026-12-06 (PLAN K2). A Ready leftover counts as stable although
 * BPMN re-evaluates an InputSet once its sources become available, which a variable write can do today (#200).
 */

type OccurrenceJson = Readonly<{ processInstanceId: string; elementId: string; activation: number; role: string }>;
type JournalEntry = Readonly<{
  started: ReadonlyArray<Readonly<{ occurrence: OccurrenceJson; sourceType: string }>>;
  ended: ReadonlyArray<Readonly<{ occurrence: OccurrenceJson }>>;
  ready?: ReadonlyArray<OccurrenceJson>;
}>;
export type HostViewJson = Readonly<{ status: string; openWaits: ReadonlyArray<unknown>; journal: ReadonlyArray<JournalEntry> }>;

const joins = new Set(["parallelGateway", "inclusiveGateway"]);
const containers = new Set(["subProcess", "transaction", "adHocSubProcess", "callActivity"]);
const keyOf = (occurrence: OccurrenceJson): string =>
  `${occurrence.processInstanceId}/${occurrence.elementId}#${String(occurrence.activation)}/${occurrence.role}`;

/** Why the run's final state is not a stable one, or `null` when it ended, waits, or holds only a stable leftover. */
export function unstableFinalState(views: ReadonlyArray<HostViewJson>): string | null {
  const last = views.at(-1);
  if (last === undefined || last.status !== "running" || last.openWaits.length > 0) return null;
  const open = new Map<string, Readonly<{ sourceType: string; role: string }>>();
  const ready = new Set<string>();
  for (const entry of views.flatMap((view) => view.journal)) {
    for (const { occurrence, sourceType } of entry.started) open.set(keyOf(occurrence), { sourceType, role: occurrence.role });
    for (const { occurrence } of entry.ended) open.delete(keyOf(occurrence));
    for (const occurrence of entry.ready ?? []) ready.add(keyOf(occurrence));
  }
  if (open.size === 0) return "running with no open wait and nothing started left";
  const container = ({ sourceType, role }: Readonly<{ sourceType: string; role: string }>): boolean =>
    containers.has(sourceType) || role === "multiInstanceBody";
  const stranded = [...open].filter(([key, fact]) => !ready.has(key) && !joins.has(fact.sourceType) && !container(fact));
  if (stranded.length > 0) return `running with no open wait, leaving ${stranded.map(([key, { sourceType }]) => `${key} (${sourceType})`).join(", ")}`;
  if ([...open.values()].every(container)) return "running with no open wait, leaving only containers";
  return null;
}
