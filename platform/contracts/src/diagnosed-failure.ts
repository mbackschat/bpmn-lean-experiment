/**
 * The messages of ours that the operator log shows, each for a fact that neither an error's class nor its throw site
 * names well enough.
 *
 * Every other message stays out of the log, because it can quote the stored value that could not be read. So a text here
 * takes no value in.
 */
export const FailureDiagnosis = {
  ExecutionHistoryRefused: "The engine cannot continue the retained execution history",
  IncidentEffectArguments: "The incident's effect has arguments, which Product 2 cannot present",
  IncidentsUnreadable: "The Process instance has incidents that cannot be read",
  OpenTasksUnreadable: "The Process instance has open tasks that cannot be read",
  TaskAssignee: "The User Task carries an assignee, which the Work contract cannot present",
  TaskCandidateUsers: "The User Task carries candidate users, which the Work contract cannot present",
  TaskFormFieldType: "The User Task carries a form field that is neither string nor boolean, which the Work contract cannot present",
  TaskFormKey: "The User Task carries a form key, which the Work contract cannot present",
  TaskFormWithoutGroup: "The User Task carries a form without a candidate group, which the Work contract cannot present",
  TaskSeveralFormFields: "The User Task carries several form fields, which the Work contract cannot present",
  TaskSeveralGroups: "The User Task carries several candidate groups, which the Work contract cannot present",
} as const;

export type FailureDiagnosis = typeof FailureDiagnosis[keyof typeof FailureDiagnosis];

/** A failure whose message the operator log shows, with the Process instance it concerns. */
export class DiagnosedFailure extends Error {
  readonly diagnosis: FailureDiagnosis;
  readonly processInstanceId: string | undefined;

  constructor(
    diagnosis: FailureDiagnosis,
    options: Readonly<{ processInstanceId?: string; cause?: unknown }> = {},
  ) {
    super(diagnosis, Object.hasOwn(options, "cause") ? { cause: options.cause } : undefined);
    this.name = "DiagnosedFailure";
    this.diagnosis = diagnosis;
    this.processInstanceId = options.processInstanceId;
  }
}
