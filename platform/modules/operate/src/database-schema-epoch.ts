import { DiagnosedFailure, FailureDiagnosis } from "@bpmn-lean/platform-contracts";

export const currentProcessInstanceDatabaseSchemaEpoch = 7;

/** The epoch whose actions all name an incident: it is opened by widening their table, which keeps every action. */
export const incidentOnlyDatabaseSchemaEpoch = 6;

/** Raised before row access when the complete Operate store needs a pre-release reset. */
export class OperateSchemaResetRequiredError extends DiagnosedFailure {
  constructor() {
    super(FailureDiagnosis.LocalOperateSchema);
    this.name = "OperateSchemaResetRequiredError";
  }
}

/** What this release can open of an earlier Operate store, and how it refuses another. */
export const operateSqliteStore = Object.freeze({
  readableEpochs: Object.freeze([incidentOnlyDatabaseSchemaEpoch, currentProcessInstanceDatabaseSchemaEpoch]),
  resetRequired: () => new OperateSchemaResetRequiredError(),
});
