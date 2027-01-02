import { DiagnosedFailure, FailureDiagnosis } from "@bpmn-lean/platform-contracts";

export const currentProcessInstanceDatabaseSchemaEpoch = 18;

/** The epoch whose actions all name an incident: it is opened by widening their table, which keeps every action. */
export const incidentOnlyDatabaseSchemaEpoch = 6;

/** The epoch whose actions name an incident or a held step, opened in the same way. */
export const stepOnlyDatabaseSchemaEpoch = 7;

/** The epoch without step statistics, opened by adding their empty tables. */
export const uncountedDatabaseSchemaEpoch = 8;

/** The epoch whose histories have no gaps, opened by adding their table and widening two others, which keeps every row. */
export const gaplessDatabaseSchemaEpoch = 9;

/** The epoch that keeps nothing of the engine it belongs to, opened by adding that table. */
export const unboundDatabaseSchemaEpoch = 10;

/** The epoch without the search for instances that have no record, opened by adding its tables. */
export const unsearchedDatabaseSchemaEpoch = 11;

/** The epoch whose search records none of the instances it finds, opened by adding the table of those that were. */
export const onlyFindingDatabaseSchemaEpoch = 12;

/** The epoch whose search tells what the engine began by itself and takes none of it up, opened by adding the tables for that. */
export const callersOnlyDatabaseSchemaEpoch = 13;

/** The epoch that releases no instance, opened by adding the tables for that and widening two others. */
export const unreleasedDatabaseSchemaEpoch = 14;

/** The epoch without business keys, opened by adding their empty table. */
export const keylessDatabaseSchemaEpoch = 15;

/** The epoch that does not tell when a stop was noticed, opened by adding that table. The stops it holds count as noticed then. */
export const untimedDatabaseSchemaEpoch = 16;

/** The epoch that sends no Message by its name, opened by adding the empty table of those sent. */
export const unsentDatabaseSchemaEpoch = 17;

/** Raised before row access when the complete Operate store needs a pre-release reset. */
export class OperateSchemaResetRequiredError extends DiagnosedFailure {
  constructor() {
    super(FailureDiagnosis.LocalOperateSchema);
    this.name = "OperateSchemaResetRequiredError";
  }
}

/** What this release can open of an earlier Operate store, and how it refuses another. */
export const operateSqliteStore = Object.freeze({
  readableEpochs: Object.freeze([
    incidentOnlyDatabaseSchemaEpoch,
    stepOnlyDatabaseSchemaEpoch,
    uncountedDatabaseSchemaEpoch,
    gaplessDatabaseSchemaEpoch,
    unboundDatabaseSchemaEpoch,
    unsearchedDatabaseSchemaEpoch,
    onlyFindingDatabaseSchemaEpoch,
    callersOnlyDatabaseSchemaEpoch,
    unreleasedDatabaseSchemaEpoch,
    keylessDatabaseSchemaEpoch,
    untimedDatabaseSchemaEpoch,
    unsentDatabaseSchemaEpoch,
    currentProcessInstanceDatabaseSchemaEpoch,
  ]),
  resetRequired: () => new OperateSchemaResetRequiredError(),
});
