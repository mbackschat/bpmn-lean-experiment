/** When the data of an ended instance was deleted, and for how many days after its end its version keeps one. */
export type InstanceDeletion = Readonly<{ deletedAtEpochMs: number; days: number }>;

/** Why an ended instance whose days are over cannot be deleted yet, or the data of a deleted one not yet be cleared. */
export const DeletionObstacle = Object.freeze({
  /** The records of the instance do not all say that it ended, or another transaction is writing one of them. */
  StateUncertain: "stateUncertain",
  HistoryBeingRead: "historyBeingRead",
  EntryNotCopied: "entryNotCopied",
  /** The two records of the action history name different instances under the number of an entry, so one of them belongs to somebody else. */
  EntriesDisagree: "entriesDisagree",
  ActionUndecided: "actionUndecided",
  /** An operator released the instance, and the engine has not said since, 30 days later or more, that it does not run. */
  EngineNotAsked: "engineNotAsked",
  /** The database refused to decide on the instance or to clear it, or took too long. */
  Failed: "failed",
  /** A Message that reached the instance stays for as long as Temporal can still be sent the same one. Everything else of the instance is gone. */
  MessageKept: "messageKept",
} as const);

export type DeletionObstacle = typeof DeletionObstacle[keyof typeof DeletionObstacle];

/** For how many days at least the note of a deleted instance stays. Then its identity is free, and the same start begins a new instance. */
export const deletionNoteDays = 400;

/** The instance ended and its data was deleted. While there is a note of it its identity is used up, so that nothing begins a second one under it. */
export class InstanceDeletedError extends Error {
  readonly processInstanceId: string;
  readonly deletion: InstanceDeletion;

  constructor(processInstanceId: string, deletion: InstanceDeletion) {
    super(`Process instance ${processInstanceId} was deleted after its end`);
    this.name = "InstanceDeletedError";
    this.processInstanceId = processInstanceId;
    this.deletion = { ...deletion };
  }
}

/** What a request is told of a deleted instance, which `subject` names at the beginning of the sentence. */
export function deletedInstanceWords(subject: string, { deletion: { deletedAtEpochMs, days } }: InstanceDeletedError): string {
  return `${subject} had ended, and its data was deleted on ${new Date(deletedAtEpochMs).toISOString().slice(0, 10)} (UTC). ` +
    `Ended instances of its version are kept for ${days} ${days === 1 ? "day" : "days"}.`;
}
