import { DiagnosedFailure, FailureDiagnosis, UndecodableValueError, parseStoredJson, requirePublicationDefinitionIdentity } from "@bpmn-lean/platform-contracts";
import type { PublicationDefinitionIdentity } from "@bpmn-lean/platform-contracts";

import type { DueInstance, InstanceSearchState, UnrecordedInstancesReading } from "./instance-search.js";
import { requirePostgresqlByteText } from "./process-instance-values.js";

/** The columns of the search's row both stores keep, in the order in which `storedInstanceSearch` gives their values. */
const columns = [
  "rests_until_epoch_ms", "first_run_id", "searched_to_epoch_ms", "daily_at_epoch_ms", "foreign_workflows", "away",
  "round_began_at_epoch_ms", "round_from_epoch_ms", "round_page", "round_foreign_workflows",
] as const;

export const instanceSearchColumns = String(columns);

/** What a write takes from the row it proposes when there is one already, in either store's SQL. */
export const replacedInstanceSearchSql = String(["revision", ...columns].map((column) => `${column} = excluded.${column}`));

/** `flag` is how the store writes true and false. */
export function storedInstanceSearch<Flag>(state: InstanceSearchState, flag: (value: boolean) => Flag): readonly (string | number | null | Flag)[] {
  const { round } = state;
  return [
    state.restsUntilEpochMs, state.firstRunId, state.searchedToEpochMs, state.dailyAtEpochMs, state.foreign, flag(state.away),
    round?.beganAtEpochMs ?? null, round?.fromEpochMs ?? null, round?.page ?? null, round?.foreign ?? null,
  ];
}

/** The row's revision and state; PostgreSQL tells a bigint as text, SQLite a flag as a number. */
export function readInstanceSearchRow(row: Readonly<Record<string, unknown>> | undefined): Readonly<{ revision: number; state: InstanceSearchState | null }> {
  if (row === undefined) return { revision: 0, state: null };
  return { revision: whole(row.revision), state: {
    restsUntilEpochMs: whole(row.rests_until_epoch_ms), firstRunId: textOrNull(row.first_run_id), searchedToEpochMs: wholeOrNull(row.searched_to_epoch_ms),
    dailyAtEpochMs: wholeOrNull(row.daily_at_epoch_ms), foreign: whole(row.foreign_workflows), away: row.away === true || row.away === 1,
    round: row.round_began_at_epoch_ms === null ? null : {
      beganAtEpochMs: whole(row.round_began_at_epoch_ms), fromEpochMs: wholeOrNull(row.round_from_epoch_ms), page: textOrNull(row.round_page),
      foreign: whole(row.round_foreign_workflows),
    },
  } };
}

export function definitionText(definition: PublicationDefinitionIdentity | null): string | null {
  if (definition === null) return null;
  const { ref: { definitionKey, version, sha256 }, profile, sourceOverlay } = definition;
  // One order of the members, since instances of one definition are counted by this text.
  return JSON.stringify({ ref: { definitionKey, version, sha256 }, profile, sourceOverlay: sourceOverlay === null ? null : { id: sourceOverlay.id, sha256: sourceOverlay.sha256 } });
}

/** The versions and deployments that instances wait for, one row each; `passOver` is told of each that cannot be read. */
export function readTold(versions: readonly Row[], deployments: readonly Row[], passOver: PassOver = failAll): Pick<UnrecordedInstancesReading, "versions" | "deployments"> {
  const read = <Read>(rows: readonly Row[], one: (row: Row) => Read): readonly Read[] => rows.flatMap((row) => readableRow(row, one, (cause) => { passOver(unreadableInstance(row, cause)); }));
  return { versions: read(versions, (row) => ({ definition: readDefinition(row.definition_json), instances: whole(row.instances) })), deployments: read(deployments, readDeploymentRow) };
}

function readDefinition(text: unknown): PublicationDefinitionIdentity {
  return requirePublicationDefinitionIdentity(parseStoredJson(text, "the stored definition of an instance"), "the stored definition of an instance");
}

type Row = Readonly<Record<string, unknown>>;
type PassOver = (damaged: DiagnosedFailure) => void;

/** What `read` makes of `row`, nothing for a row that cannot be read, whatever the reason, of which `passOver` is told. */
function readableRow<Read>(row: Row, read: (row: Row) => Read, passOver: (cause: unknown) => void): readonly Read[] {
  try {
    return [read(row)];
  } catch (error: unknown) {
    passOver(error);
    return [];
  }
}

/** The versions and deployments of rows that name one each. Of one that cannot be read `due` tells: each of its instances is due within a day. */
export function readWaiting(rows: readonly Row[]): Readonly<{ definitions: readonly PublicationDefinitionIdentity[]; deploymentIds: readonly number[] }> {
  const untold = (): void => undefined;
  return {
    definitions: rows.filter(({ definition_json }) => definition_json !== null).flatMap((row) => readableRow(row, ({ definition_json }) => readDefinition(definition_json), untold)),
    deploymentIds: rows.filter(({ deployment_id }) => deployment_id !== null).flatMap((row) => readableRow(row, ({ deployment_id }) => whole(deployment_id), untold)),
  };
}

/**
 * The first `limit` rows of the instances due that can be read. `page` gives as many rows from a place on: those that cannot be read stay due and
 * come first in time, and would else take every place. `passOver` is told of each.
 */
export async function readDue(limit: number, page: (from: number) => Promise<readonly Row[]>, passOver: PassOver = failAll): Promise<readonly DueInstance[]> {
  const due: DueInstance[] = [];
  for (let from = 0; ; from += limit) {
    const rows = await page(from);
    due.push(...rows.flatMap((row) => readableRow(row, readDueRow, (cause) => { passOver(unreadableInstance(row, cause)); })));
    if (due.length >= limit || rows.length < limit) return due.slice(0, limit);
  }
}

const failAll = (damaged: DiagnosedFailure): never => { throw damaged; };

const readDueRow = (row: Row): DueInstance => ({
  processInstanceId: requirePostgresqlByteText(row, "process_instance_id"), committed: row.start_state === "committed",
  definition: row.definition_json === null ? null : readDefinition(row.definition_json), deploymentId: wholeOrNull(row.deployment_id), begun: row.begun === true || row.begun === 1,
});

function unreadableInstance(row: Row, cause: unknown): DiagnosedFailure {
  const [processInstanceId] = readableRow(row, (one) => requirePostgresqlByteText(one, "process_instance_id"), () => undefined);
  return new DiagnosedFailure(cause instanceof UndecodableValueError ? FailureDiagnosis.InstanceSearchDamaged : FailureDiagnosis.RecordNotUnderstood, { ...(processInstanceId === undefined ? {} : { processInstanceId }), cause });
}

function readDeploymentRow(row: Row): UnrecordedInstancesReading["deployments"][number] {
  const [processId, sourceSha256] = [textOrNull(row.process_id), textOrNull(row.source_sha256)];
  return { deploymentId: whole(row.deployment_id), source: processId === null || sourceSha256 === null ? null : { processId, sourceSha256 }, instances: whole(row.instances) };
}

export function whole(value: unknown): number {
  const number = typeof value === "string" ? Number(value) : value;
  if (typeof number !== "number" || !Number.isSafeInteger(number) || number < 0) throw new UndecodableValueError("the stored instance search has a value that is no whole number");
  return number;
}

export function wholeOrNull(value: unknown): number | null {
  return value === null ? null : whole(value);
}

function textOrNull(value: unknown): string | null {
  if (value !== null && (typeof value !== "string" || value.length === 0)) throw new UndecodableValueError("the stored instance search has a value that is no text");
  return value;
}
