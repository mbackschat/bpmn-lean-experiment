/**
 * One reading of a process instance for everything that a copy of it is kept for: its open tasks, what wants attention in it, its
 * committed execution and its flow-node occurrences, for one description and one of each Query. The parts are the answers of the
 * single questions (`observeOpenWork`, `observeEngineProcessIncidents` and the two of `process-publication.ts`), and one that
 * fails takes no other with it.
 */
import { ChainState, type ProcessDescription } from "@bpmn-lean/temporal-host/host";

import { reportUnanswered, type EngineHost } from "./host.js";
import { ObservedKind, observedOf, unanswered, type Observed } from "./process-observation.js";
import { openIncidents, type EngineIncidentObservationResult } from "./process-operations.js";
import {
  EnginePublicationStatus, executionOf, occurrencesOf, publishedPage, snapshot,
  type EngineExecutionPublicationResult, type EngineOccurrenceBatch, type EnginePublicationRequest, type EnginePublicationResult,
} from "./process-publication.js";
import { openWork, type EngineOpenWorkResult } from "./process-work.js";

export type EngineProcessReading = Readonly<{
  workflowId: string;
  /**
   * The mark of the instance before anything else was asked, so all that is told is of that step or a later one: whoever keeps the
   * reading asks again once the list shows another mark (`EngineListedInstance.mark`). `null` where none was told.
   */
  mark: string | null;
  /**
   * Whether the chain still runs, so that the list of running instances shows the instance: one that is over may still owe Signals. The
   * last step leaves no mark, so of a chain that ended the list goes on showing the mark from before until it lacks the instance.
   */
  running: boolean;
  /** The revision through which the instance has published, `null` where nothing told it. */
  revision: number | null;
  /**
   * Whether an Activity is under way or waits for a Worker, which changes without a step and so without a mark. Also `true` where the
   * server's answer lacked something of one.
   */
  activities: boolean;
  /** When to ask again though nothing changed the mark (`HostSnapshot.lookAgainAtMs`), `null` where the host names no time. */
  lookAgainAtMs: number | null;
  work: EngineOpenWorkResult;
  incidents: EngineIncidentObservationResult;
  execution: EngineExecutionPublicationResult;
  occurrences: EnginePublicationResult<EngineOccurrenceBatch>;
}>;

/** `nowEpochMs` decides how long a step has waited for a Worker. */
export async function readEngineProcess(request: EnginePublicationRequest, nowEpochMs: number = Date.now()): Promise<EngineProcessReading> {
  const question = { ...snapshot(request), host: reportingOnce(request.host) };
  const { host, workflowId, processInstanceId } = question;
  let description: ProcessDescription | null;
  try {
    description = await host.processes.describe(workflowId);
  } catch (error) {
    const instance = unanswered(host, error);
    const published = { status: EnginePublicationStatus.Unavailable } as const;
    return { workflowId, mark: null, running: false, revision: null, activities: false, lookAgainAtMs: null, work: openWork(instance), incidents: await openIncidents(host, instance, nowEpochMs),
      execution: published, occurrences: published };
  }
  // Before the state and the revision, which are only so known to be those of its head (`headState`).
  const published = await publishedPage(question, description);
  let revision = "headRevision" in published ? published.headRevision : null;
  const state = once(() => host.processes.observation(workflowId));
  const hostView = once(async () => {
    const view = await host.processes.hostView(workflowId);
    revision = view.revision;
    return view;
  });
  let instance: Observed;
  try {
    instance = await observedOf(description, processInstanceId, async () => ({ state: await state(), values: null }), hostView);
  } catch (error) {
    instance = unanswered(host, error);
  }
  const [incidents, execution] = await Promise.all([openIncidents(host, instance, nowEpochMs), executionOf(published, question, state, hostView)]);
  return {
    workflowId, mark: instance.kind === ObservedKind.Unknown ? null : description?.mark ?? null, running: description?.chain === ChainState.Running, revision,
    activities: description?.chain === ChainState.Running && description.pending?.length !== 0,
    lookAgainAtMs: instance.kind === ObservedKind.Running ? instance.snapshot.lookAgainAtMs ?? null : null,
    work: openWork(instance), incidents, execution, occurrences: occurrencesOf(published),
  };
}

/** The answer to `ask`, which is asked at the first call only. */
function once<Answer>(ask: () => Promise<Answer>): () => Promise<Answer> {
  let answer: Promise<Answer> | undefined;
  return () => answer ??= ask();
}

/** `host` with each failure told once, though several parts of a reading went without the same answer. */
function reportingOnce(host: EngineHost): EngineHost {
  const told = new Set<unknown>();
  return { ...host, reportFailure: (error) => {
    if (told.has(error)) return;
    told.add(error);
    reportUnanswered(host, error);
  } };
}
