import { FlowNodeOccurrenceRole, FlowNodeOccurrenceTerminalKind, parseStoredJson, ProcessStop, UndecodableValueError } from "@bpmn-lean/platform-contracts";
import type { DeployedDefinitionVersion } from "@bpmn-lean/platform-contracts";

import { ExecutionPublicationProjectionStatus } from "./execution-publication-contracts.js";
import type { ExecutionPublicationHead } from "./execution-publication-contracts.js";
import { isFinal } from "./execution-publication-projection.js";
import {
  areWholeAt,
  FlowNodeOccurrenceProjectionStatus,
  isCompleteExecution,
  reachesRetainedState,
} from "./flow-node-occurrence-projection.js";
import type { FlowNodeOccurrenceAddition, FlowNodeOccurrenceHead, FlowNodeOccurrenceProjectionImage, ProjectedFlowNodeOccurrence } from "./flow-node-occurrence-projection.js";

/** How often one step of a diagram was reached and has not ended, was completed, and was cancelled. */
export type StepCounts = readonly [elementId: string, open: number, completed: number, cancelled: number];

/** What one instance adds to the statistics of its definition version. */
export type StepContribution = Readonly<{
  /** The revision of the instance that it was counted at: that of its steps, which the execution may have left behind. */
  headRevision: number;
  /** Whether the engine can add nothing, so that the totals of the version hold the instance. */
  final: boolean;
  stopped: ProcessStop | null;
  /** `null` where what is retained of the steps does not reach the last state of an instance that stopped, and with a `gap`. */
  steps: readonly StepCounts[] | null;
  /** Some steps can no longer be reached (`FlowNodeOccurrenceProjectionStatus.Lost`), so the instance adds none, whatever comes. */
  gap?: true;
  /** An operator released the instance, which the engine did not know. It is one with a `gap` and did not stop. */
  released?: true;
}>;

/** What a released instance adds for good, whatever is stored of its steps. */
export function releasedContribution(headRevision: number): StepContribution {
  return { headRevision, final: true, stopped: null, steps: null, gap: true, released: true };
}

/**
 * The contribution of an instance, from its two stored projections and nothing else, or `null` while they are not whole
 * together. While the steps are behind the execution, the instance counts as it was at the steps' own revision, where it had
 * not ended. An instance that was ended outside the engine and can be read no more counts as final with what is retained of
 * it; a page that the engine answers later all the same makes another contribution.
 *
 * Whoever changes what is counted, here or in `stepCounts`, changes `postgresqlStepCountSql` too and deletes, in a migration, the stored
 * contributions that are not final: recovery carries them on and would mix both ways of counting. It then counts them anew.
 */
export function stepContribution(
  processInstanceId: string,
  execution: ExecutionPublicationHead | null,
  occurrences: FlowNodeOccurrenceProjectionImage | null,
): StepContribution | null {
  const steps = occurrences?.occurrences ?? [];
  return stepContributionOfHeads(execution, occurrences, {
    counts: stepCounts(processInstanceId, steps), anyOpen: steps.some(({ terminal }) => terminal === null),
  });
}

/** What the contribution needs to know of the steps up to their head. `counts` is `null` where nobody has counted them. */
export type CountedSteps = Readonly<{
  counts: readonly StepCounts[] | null;
  /** Whether a step is open, also one that `counts` leaves out: that of a called process or the body of a Multi-Instance. */
  anyOpen: boolean;
}>;

/**
 * What recovery stores of an instance: `stepContribution`, or, where that is `null`, the count of the steps up to their head, so that it need
 * not be made again. Such a one is not final, and the statistics take it for current only where the heads say so. It is `null`
 * where the steps are not counted, and where they contradict the engine.
 */
export function carriedContribution(
  execution: ExecutionPublicationHead | null, occurrences: FlowNodeOccurrenceHead | null, steps: CountedSteps,
): StepContribution | null {
  const contribution = stepContributionOfHeads(execution, occurrences, steps);
  if (contribution !== null || execution === null || steps.counts === null) return contribution;
  if (occurrences === null || occurrences.headRevision === 0 || occurrences.status === FlowNodeOccurrenceProjectionStatus.Gap) return null;
  return { headRevision: occurrences.headRevision, final: false, stopped: null, steps: steps.counts };
}

/** The counts of all steps up to `headRevision`, which a stored contribution need not hold. */
export function countsAt(contribution: StepContribution | null, headRevision: number): readonly StepCounts[] | null {
  if (headRevision === 0) return [];
  return contribution?.headRevision === headRevision ? contribution.steps : null;
}

function stepContributionOfHeads(
  execution: ExecutionPublicationHead | null, occurrences: FlowNodeOccurrenceHead | null, { counts, anyOpen }: CountedSteps,
): StepContribution | null {
  if (execution === null) return null;
  if (execution.status === ExecutionPublicationProjectionStatus.Released) return releasedContribution(execution.headRevision);
  if (occurrences?.status === FlowNodeOccurrenceProjectionStatus.Lost) {
    const ended = execution.status === ExecutionPublicationProjectionStatus.EndedOutside;
    return {
      headRevision: occurrences.headRevision,
      final: ended || isFinal(execution),
      stopped: ended ? ProcessStop.EndedOutsideEngine : execution.current?.stopped ?? null,
      steps: null,
      gap: true,
    };
  }
  const { headRevision } = execution;
  const reaches = reachesRetainedState(occurrences, execution);
  const behind = occurrences !== null && isBehind(occurrences, execution);
  if ((reaches || behind) && counts === null) return null;
  const retained = reaches ? counts : null;
  if (execution.status === ExecutionPublicationProjectionStatus.EndedOutside) {
    return { headRevision, final: true, stopped: ProcessStop.EndedOutsideEngine, steps: retained };
  }
  if (behind) return { headRevision: occurrences.headRevision, final: false, stopped: null, steps: counts };
  if (!isCompleteExecution(execution)) return null;
  const stopped = execution.current?.stopped ?? null;
  if (stopped !== null && occurrences?.status === FlowNodeOccurrenceProjectionStatus.EndedOutside) {
    return { headRevision, final: true, stopped, steps: retained };
  }
  if (occurrences?.status === FlowNodeOccurrenceProjectionStatus.EndedOutside || !areWholeAt(occurrences, headRevision)) return null;
  const final = isFinal(execution) && (stopped !== null || !anyOpen);
  return { headRevision, final, stopped, steps: retained };
}

/** Whether `occurrences` are whole at a revision after which `execution` retains more. */
function isBehind(occurrences: FlowNodeOccurrenceHead, execution: ExecutionPublicationHead): boolean {
  return execution.status === ExecutionPublicationProjectionStatus.Healthy &&
    occurrences.status !== FlowNodeOccurrenceProjectionStatus.EndedOutside &&
    occurrences.headRevision < execution.headRevision && areWholeAt(occurrences, occurrences.headRevision);
}

/**
 * Counts the occurrences of the hosting instance's own diagram, in the order of the steps' ids: a called process's interior
 * runs under its own instance key and stays out, and a Multi-Instance body shares its Activity's element id, so only the
 * instances count as that element's executions.
 */
export function stepCounts(hostingProcessInstanceId: string, occurrences: readonly ProjectedFlowNodeOccurrence[]): StepCounts[] {
  return tallied(hostingProcessInstanceId, [], [[occurrences, 1]]);
}

/** `stepCounts` after a page, from the counts before it. */
export function stepCountsAfter(
  hostingProcessInstanceId: string, counts: readonly StepCounts[], { started, ended }: Pick<FlowNodeOccurrenceAddition, "started" | "ended">,
): StepCounts[] {
  return tallied(hostingProcessInstanceId, counts, [[ended.map(({ before }) => before), -1], [ended.map(({ after }) => after), 1], [started, 1]]);
}

function tallied(
  hostingProcessInstanceId: string, prior: readonly StepCounts[],
  changes: readonly (readonly [occurrences: readonly ProjectedFlowNodeOccurrence[], amount: number])[],
): StepCounts[] {
  const steps = new Map(prior.map(([elementId, ...counts]) => [elementId, counts]));
  for (const [occurrences, amount] of changes) {
    for (const { occurrence, terminal } of occurrences) {
      if (occurrence.processInstanceId !== hostingProcessInstanceId || occurrence.role !== FlowNodeOccurrenceRole.Element) continue;
      const counts = steps.get(occurrence.elementId) ?? [0, 0, 0];
      switch (terminal) {
        case null:
          counts[0] += amount;
          break;
        case FlowNodeOccurrenceTerminalKind.Completed:
          counts[1] += amount;
          break;
        case FlowNodeOccurrenceTerminalKind.Cancelled:
          counts[2] += amount;
          break;
      }
      steps.set(occurrence.elementId, counts);
    }
  }
  return inOrder([...steps].map(([elementId, counts]): StepCounts => [elementId, ...counts]));
}

/** In the order in which the stored text has them. A database's collation may have another one. */
export function inOrder(counts: readonly StepCounts[]): StepCounts[] {
  return counts.toSorted(([left], [right]) => left < right ? -1 : 1);
}

/** The stored form. Every control character is escaped, so that a store without U+0000 in its text takes any id. */
export function encodeStepContribution({ headRevision, final, stopped, steps, gap, released }: StepContribution): string {
  return JSON.stringify({ headRevision, final, stopped, steps, gap, released });
}

export function decodeStepContribution(encoded: unknown): StepContribution {
  const value = parseStoredJson(encoded, "a stored step contribution") as StepContribution | null;
  if (typeof value !== "object" || value === null) throw new UndecodableValueError("stored step contribution is no object");
  const { headRevision, final, stopped, steps, gap, released } = value;
  if (
    !isCount(headRevision) || typeof final !== "boolean" ||
    (stopped !== null && !Object.values(ProcessStop).includes(stopped)) ||
    (gap !== undefined && (gap !== true || steps !== null)) ||
    (released !== undefined && (released !== true || gap !== true || !final || stopped !== null)) ||
    (steps === null ? stopped === null && gap === undefined : !Array.isArray(steps) || !steps.every(isStepCounts)) ||
    encodeStepContribution(value) !== encoded
  ) {
    throw new UndecodableValueError("stored step contribution is invalid");
  }
  return value;
}

/** Requires the counts of an instance that the sums of its version hold, by which alone it can be taken out of them again. */
export function requireCountedContribution(encoded: unknown): void {
  if (!decodeStepContribution(encoded).final) throw new UndecodableValueError("the sums hold an instance by a step contribution that is not final");
}

function isStepCounts(value: unknown): value is StepCounts {
  return Array.isArray(value) && value.length === 4 && typeof value[0] === "string" && value.slice(1).every(isCount);
}

function isCount(value: unknown): value is number {
  return typeof value === "number" && Number.isSafeInteger(value) && value >= 0;
}

/** The tables of one store. */
export type StepStatisticsTables = Readonly<{
  /** One row for each instance: `process_instance_id`, `contribution_json`. */
  contributions: string;
  /** One row for each definition version: how many final instances it has, and how many of them stopped for which reason. */
  population: string;
  /** One row for each step of a definition version: the sums over its final instances. */
  steps: string;
  /** The value of a process's or an instance's id as the store's other tables have it. */
  id: (text: string) => unknown;
}>;

export type StepStatisticsStatement = Readonly<{ text: string; values: readonly unknown[] }>;

/** The column that counts the instances which stopped for each reason. */
export const stoppedColumns: Readonly<Record<ProcessStop, string>> = {
  [ProcessStop.StoppedByEngine]: "stopped_by_engine",
  [ProcessStop.EndedOutsideEngine]: "ended_outside_engine",
  [ProcessStop.StoppedUnknown]: "stopped_unknown",
};

const stepsPerStatement = 1_000;

/**
 * The writes that replace the stored contribution `prior` of one instance by `next`, so that the totals of its version hold
 * exactly the final contributions. They belong in the transaction that writes a projection, under the instance's lock. The
 * totals change by the difference of the two, so a page read twice, a rebuilt history, a stop whose reason arrives late and a
 * gap are one case. The row of the version comes before those of its steps: whoever has it changes them alone, which keeps
 * two instances that finish at once from waiting for each other. The totals come last, to be held as short as possible.
 */
export function replaceStepContribution(
  tables: StepStatisticsTables,
  instance: Readonly<{ processInstanceId: string; definition: DeployedDefinitionVersion }>,
  prior: string | null,
  next: StepContribution | null,
): StepStatisticsStatement[] {
  const encoded = next === null ? null : encodeStepContribution(next);
  if (encoded === prior) return [];
  const id = tables.id(instance.processInstanceId);
  const statements: StepStatisticsStatement[] = [encoded === null
    ? { text: `DELETE FROM ${tables.contributions} WHERE process_instance_id = $1`, values: [id] }
    : {
        text: `
          INSERT INTO ${tables.contributions} (process_instance_id, contribution_json) VALUES ($1, $2)
          ON CONFLICT (process_instance_id) DO UPDATE SET contribution_json = excluded.contribution_json
        `,
        values: [id, encoded],
      }];
  const removed = finalOnly(prior === null ? null : decodeStepContribution(prior));
  const added = finalOnly(next);
  const { processId, version, source } = instance.definition;
  const key = [tables.id(processId), version, source.sha256];
  const instances = difference([populationCounts(removed)], [populationCounts(added)]);
  const steps = difference(removed?.steps ?? [], added?.steps ?? []);
  if (instances.length + steps.length === 0) return statements;
  statements.push(populationAddition(tables.population, key, instances[0] ?? populationCounts(null)));
  for (let index = 0; index < steps.length; index += stepsPerStatement) {
    statements.push(stepAddition(tables.steps, key, steps.slice(index, index + stepsPerStatement)));
  }
  return statements;
}

type Counts = readonly [name: string, ...counts: number[]];

function finalOnly(contribution: StepContribution | null): StepContribution | null {
  return contribution?.final === true ? contribution : null;
}

function populationCounts(contribution: StepContribution | null): Counts {
  const stopped = contribution?.stopped;
  return ["", Number(contribution !== null),
    Number(stopped === ProcessStop.StoppedByEngine), Number(stopped === ProcessStop.EndedOutsideEngine), Number(stopped === ProcessStop.StoppedUnknown),
    Number(contribution !== null && contribution.steps === null && contribution.gap === undefined), Number(contribution?.gap === true),
    Number(contribution?.released === true)];
}

/** What has to be added to `removed` to get `added`, without the names for which that is nothing. */
function difference(removed: readonly Counts[], added: readonly Counts[]): Counts[] {
  const changes = new Map<string, number[]>();
  for (const [counts, sign] of [[removed, -1], [added, 1]] as const) {
    for (const [name, ...values] of counts) {
      const change = changes.get(name) ?? values.map(() => 0);
      changes.set(name, change.map((amount, index) => amount + sign * values[index]!));
    }
  }
  return [...changes].filter(([, change]) => change.some((amount) => amount !== 0)).map(([name, change]): Counts => [name, ...change]);
}

function populationAddition(table: string, key: readonly unknown[], [, ...amounts]: Counts): StepStatisticsStatement {
  return {
    text: `
      INSERT INTO ${table} AS stored (
        process_id, definition_version, source_sha256,
        instances, stopped_by_engine, ended_outside_engine, stopped_unknown, without_steps, with_gap, released
      ) VALUES ($1, $2, $3, $4, $5, $6, $7, $8, $9, $10)
      ON CONFLICT (process_id, definition_version, source_sha256) DO UPDATE SET
        instances = stored.instances + excluded.instances,
        stopped_by_engine = stored.stopped_by_engine + excluded.stopped_by_engine,
        ended_outside_engine = stored.ended_outside_engine + excluded.ended_outside_engine,
        stopped_unknown = stored.stopped_unknown + excluded.stopped_unknown,
        without_steps = stored.without_steps + excluded.without_steps,
        with_gap = stored.with_gap + excluded.with_gap,
        released = stored.released + excluded.released
    `,
    values: [...key, ...amounts],
  };
}

function stepAddition(table: string, key: readonly unknown[], steps: readonly Counts[]): StepStatisticsStatement {
  const rows = steps.map((_, row) => {
    const next = row * 4 + 4;
    return `${row === 0 ? "" : ", "}($1, $2, $3, $${String(next)}, $${String(next + 1)}, $${String(next + 2)}, $${String(next + 3)})`;
  });
  return {
    text: `
      INSERT INTO ${table} AS stored (
        process_id, definition_version, source_sha256, element_id, open_count, completed_count, cancelled_count
      ) VALUES ${rows.join("")}
      ON CONFLICT (process_id, definition_version, source_sha256, element_id) DO UPDATE SET
        open_count = stored.open_count + excluded.open_count,
        completed_count = stored.completed_count + excluded.completed_count,
        cancelled_count = stored.cancelled_count + excluded.cancelled_count
    `,
    values: [...key, ...steps.flatMap(([elementId, ...counts]) => [Buffer.from(elementId, "utf8"), ...counts])],
  };
}
