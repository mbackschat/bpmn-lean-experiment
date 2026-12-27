import { DiagnosedFailure, FailureDiagnosis } from "@bpmn-lean/platform-contracts";

export const currentProcessInstanceDatabaseSchemaEpoch = 6;

/** Raised before row access when the complete Operate store needs a pre-release reset. */
export class OperateSchemaResetRequiredError extends DiagnosedFailure {
  constructor() {
    super(FailureDiagnosis.LocalOperateSchema);
    this.name = "OperateSchemaResetRequiredError";
  }
}
