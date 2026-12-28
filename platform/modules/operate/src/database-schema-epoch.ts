import { DiagnosedFailure, FailureDiagnosis } from "@bpmn-lean/platform-contracts";

export const currentProcessInstanceDatabaseSchemaEpoch = 9;

/** The epoch whose actions all name an incident: it is opened by widening their table, which keeps every action. */
export const incidentOnlyDatabaseSchemaEpoch = 6;

/** The epoch whose actions name an incident or a held step, opened in the same way. */
export const stepOnlyDatabaseSchemaEpoch = 7;

/** The epoch without step statistics, opened by adding their empty tables. */
export const uncountedDatabaseSchemaEpoch = 8;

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
    currentProcessInstanceDatabaseSchemaEpoch,
  ]),
  resetRequired: () => new OperateSchemaResetRequiredError(),
});
