import { DiagnosedFailure, FailureDiagnosis } from "@bpmn-lean/platform-contracts";

export const currentProcessInstanceDatabaseSchemaEpoch = 6;

/** Raised before row access when the complete Operate store needs a pre-release reset. */
export class OperateSchemaResetRequiredError extends DiagnosedFailure {
  constructor() {
    super(FailureDiagnosis.LocalOperateSchema);
    this.name = "OperateSchemaResetRequiredError";
  }
}

/** What this release can open of an earlier Operate store, and how it refuses another. */
export const operateSqliteStore = Object.freeze({
  readableEpochs: Object.freeze([currentProcessInstanceDatabaseSchemaEpoch]),
  resetRequired: () => new OperateSchemaResetRequiredError(),
});
