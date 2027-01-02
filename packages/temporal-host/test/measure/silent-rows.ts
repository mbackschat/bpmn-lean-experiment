/** What the Event History of a command tells of its way back from a silent instance (rule 32), and the word on a trial of it. Reads no clock. */
import type { WorkflowHandle } from "@temporalio/client";

type Event = NonNullable<Awaited<ReturnType<WorkflowHandle["fetchHistory"]>>["events"]>[number];
const msOf = ({ eventTime }: Event): number => Number(eventTime?.seconds ?? 0) * 1_000 + (eventTime?.nanos ?? 0) / 1e6;
const read = (data: Uint8Array | null | undefined): unknown => data == null ? null : JSON.parse(new TextDecoder().decode(data)) as unknown;

/** One search of a command: when which Worker began it, and what it found. */
export interface Searched { readonly startedMs: number; readonly worker: string; readonly kind: string; readonly silent: string | null }
export interface Asked { readonly fromMs: number; readonly toMs: number | null; readonly kind: string | null; readonly code: string | null; readonly silent: string | null; readonly searches: readonly Searched[]; readonly events: number }

export function askedOf(events: readonly Event[]): Asked {
  const began = new Map<number, { readonly startedMs: number; readonly worker: string }>();
  const names = new Map<number, string>();
  const searches: Searched[] = [];
  let [toMs, last] = [null as number | null, null as { readonly kind: string; readonly code: string | null; readonly silent?: string } | null];
  for (const event of events) {
    const { activityTaskScheduledEventAttributes: scheduled, activityTaskStartedEventAttributes: started, activityTaskCompletedEventAttributes: completed, workflowExecutionCompletedEventAttributes: ended } = event;
    if (scheduled != null) names.set(Number(event.eventId), scheduled.activityType?.name ?? "");
    else if (started != null) began.set(Number(started.scheduledEventId), { startedMs: msOf(event), worker: started.identity ?? "" });
    else if (completed != null && names.get(Number(completed.scheduledEventId)) === "findReceivers") {
      const found = read(completed.result?.payloads?.[0]?.data) as { readonly kind?: string; readonly silent?: string } | null;
      searches.push({ ...began.get(Number(completed.scheduledEventId)) ?? { startedMs: msOf(event), worker: "" }, kind: found?.kind ?? "", silent: found?.silent ?? null });
    } else if (ended != null) [toMs, last] = [msOf(event), read(ended.result?.payloads?.[0]?.data) as typeof last];
  }
  return { fromMs: events[0] === undefined ? 0 : msOf(events[0]), toMs, kind: last?.kind ?? null, code: last?.code ?? null, silent: last?.silent ?? null, searches, events: events.length };
}

/** The most searches a second over any ten seconds that one Worker began for commands that came back, apart from the last look that each takes at its ten minutes. */
export function mostBack(asked: readonly Asked[], fromMs: number, toMs: number, limitMs = 600_000): number {
  const byWorker = new Map<string, number[]>();
  for (const { fromMs: begun, searches } of asked) for (const { startedMs, worker } of searches.slice(1)) {
    if (startedMs >= fromMs && startedMs < toMs && startedMs - begun < limitMs - 1_000) byWorker.set(worker, [...byWorker.get(worker) ?? [], startedMs]);
  }
  let most = 0;
  for (const times of byWorker.values()) {
    times.sort((left, right) => left - right);
    for (let [at, first] = [0, 0]; at < times.length; at += 1) { while (times[first]! <= times[at]! - 10_000) first += 1; most = Math.max(most, at - first + 1); }
  }
  return most / 10;
}

export interface Halves { readonly messages: readonly [before: number, during: number]; readonly p95Ms: readonly [before: number | null, during: number | null]; readonly finishedAMinute: readonly [before: number, during: number];
  readonly lost: number; readonly foundNobody: number; readonly silentAnswered: number; readonly partLostTasks: number; readonly machinePercent: number }
/** What `INTAKE-5-SHORT.md` refutes by, and what makes an arm say nothing. `mostBackOf` and the refusals are judged only in the arm with the rule. */
export function silentWord(halves: Halves, rule: { readonly mostBackOf: number; readonly allowed: number; readonly refused: readonly Asked[]; readonly openMs: number } | null): { readonly word: string; readonly why: readonly string[] } {
  const { messages, p95Ms: [was, now], finishedAMinute: [before, during], lost, foundNobody, silentAnswered, partLostTasks, machinePercent } = halves;
  const nothing = [...(Math.min(...messages) < 180 ? [`only ${String(Math.min(...messages))} Messages`] : []), ...(silentAnswered > 0 ? [`the silent one answered ${String(silentAnswered)}`] : []),
    ...(machinePercent > 90 ? [`the machine was ${String(machinePercent)} % full`] : []), ...(partLostTasks > 0 ? [`the part lost ${String(partLostTasks)} Tasks`] : [])];
  const late = now === null || was === null ? ["no times"] : [...(now > 5_000 ? [`95th percentile ${String(now)} ms`] : []), ...(now > was * 1.2 && now > was + 500 ? [`from ${String(was)} to ${String(now)} ms`] : [])];
  const why = [...late, ...(during < before * 0.9 ? [`finished a minute from ${String(before)} to ${String(during)}`] : []), ...(lost > 0 ? [`${String(lost)} lost`] : []), ...(foundNobody > 0 ? [`${String(foundNobody)} Messages found nobody`] : []),
    ...(rule === null ? [] : [...(rule.mostBackOf > rule.allowed ? [`${String(rule.mostBackOf)} came back a second in one Worker`] : []),
      ...(rule.refused.some(({ code, silent }) => code !== "no-answer" || silent === null) ? ["a refusal that names no silent instance"] : []),
      ...(rule.openMs > 660_000 ? [`a command open for ${String(Math.round(rule.openMs / 1_000))} s`] : [])])];
  // A healthy one that suffers, or a rule that is broken, refutes even where the part lost a Task; too few Messages with too many unfinished does too.
  if (why.length > 0 && !(silentAnswered > 0 || machinePercent > 90)) return { word: "REFUTED", why: [...why, ...nothing] };
  return nothing.length > 0 ? { word: "SAYS NOTHING", why: [...nothing, ...why] } : { word: "NOT REFUTED", why };
}
