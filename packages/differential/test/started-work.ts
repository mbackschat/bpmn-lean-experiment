/** What a Run of a host chain started of its waits' effects, read from its Event History. */
import type { RunHistory } from "@bpmn-lean/temporal-host/testing";

/** The Activity by which the host asks an effect's handler (`packages/temporal-host/src/protocol.ts`, `HostActivities`). */
const effectActivity = "executeEffect";

/**
 * The Activity identifier of every effect the Run scheduled, whether a Worker serves its handler or not. A history tells
 * what a handler cannot: an effect nobody serves reaches no handler and only waits.
 */
export function startedWork({ events }: RunHistory): readonly string[] {
  return events.flatMap(({ activityTaskScheduledEventAttributes: scheduled }) =>
    scheduled?.activityType?.name === effectActivity ? [scheduled.activityId ?? effectActivity] : []);
}
