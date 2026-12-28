import { requirePublicationDefinitionIdentity } from "@bpmn-lean/platform-contracts";
import type { PublicationDefinitionIdentity } from "@bpmn-lean/platform-contracts";

import type { InstanceSearchState, UnrecordedInstancesReading } from "./instance-search.js";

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

export function readVersionRow(row: Readonly<Record<string, unknown>>): Readonly<{ definition: PublicationDefinitionIdentity; instances: number }> {
  return { definition: readDefinition(row.definition_json), instances: whole(row.instances) };
}

export function readDefinition(text: unknown): PublicationDefinitionIdentity {
  return requirePublicationDefinitionIdentity(JSON.parse(String(text)), "the stored definition of an instance");
}

/** The versions and deployments of rows that name one each. */
export function readWaiting(rows: readonly Readonly<Record<string, unknown>>[]): Readonly<{ definitions: readonly PublicationDefinitionIdentity[]; deploymentIds: readonly number[] }> {
  return {
    definitions: rows.filter(({ definition_json }) => definition_json !== null).map(({ definition_json }) => readDefinition(definition_json)),
    deploymentIds: rows.filter(({ deployment_id }) => deployment_id !== null).map(({ deployment_id }) => whole(deployment_id)),
  };
}

export function readDeploymentRow(row: Readonly<Record<string, unknown>>): UnrecordedInstancesReading["deployments"][number] {
  const [processId, sourceSha256] = [textOrNull(row.process_id), textOrNull(row.source_sha256)];
  return { deploymentId: whole(row.deployment_id), source: processId === null || sourceSha256 === null ? null : { processId, sourceSha256 }, instances: whole(row.instances) };
}

export function whole(value: unknown): number {
  const number = typeof value === "string" ? Number(value) : value;
  if (typeof number !== "number" || !Number.isSafeInteger(number) || number < 0) throw new TypeError("the stored instance search has a value that is no whole number");
  return number;
}

export function wholeOrNull(value: unknown): number | null {
  return value === null ? null : whole(value);
}

function textOrNull(value: unknown): string | null {
  if (value !== null && (typeof value !== "string" || value.length === 0)) throw new TypeError("the stored instance search has a value that is no text");
  return value;
}
