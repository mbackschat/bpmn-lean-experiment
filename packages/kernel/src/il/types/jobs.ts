/**
 * Job definitions, transcribed from `Kernel/IL/Types/Jobs.lean`: what identifies one of a deployed definition's job
 * definitions at definition level, CIB's `JobDefinition` without its database identity (`JobDefinition.xml:164-226`), and
 * a job definition's overriding priority, which the population's job-definition command writes into every program
 * carrying the definition; CIB reads it before the element's and the process's `Priorities`
 * (`DefaultJobPriorityProvider.java:38-52`, `DefaultPriorityProvider.java:106-119`). Admission refuses it until
 * priorities are admitted (`job.priorityOverride`). Part of `il/types.ts`, which re-exports it.
 */
/**
 * Lean's `JobDefinitionKind`: what a job definition's jobs do, as CIB's job type and configuration name it: an
 * asynchronous continuation before or after its element (`async-continuation`, configured `async-before` or
 * `async-after`), or a Timer's firing (`timer-start-event`, `timer-intermediate-transition`, `timer-transition`).
 */
export enum JobDefinitionKind {
  AsyncBefore = "asyncBefore",
  AsyncAfter = "asyncAfter",
  Timer = "timer",
}

/**
 * Lean's `JobSubject`: the activity a job definition sits on, its element or the Multi-Instance body CIB parses around a
 * looping one (`BpmnParse.java:185`, `X#multiInstanceBody`).
 */
export enum JobSubject {
  Element = "element",
  MultiInstanceBody = "multiInstanceBody",
}

/** One job definition of a deployed definition, by its element's public identifier, its subject and its kind (S14). */
export interface JobDefinitionKey {
  readonly element: string;
  readonly subject: JobSubject;
  readonly kind: JobDefinitionKind;
}

/**
 * A job definition's overriding priority (`ManagementService#setOverridingJobPriorityForJobDefinition`), which CIB reads
 * before the element's or the process's when it creates a job (`DefaultJobPriorityProvider.java:38-46`). `priority` is
 * the decimal text of a Java `long`, since a wire number carries a negative only as an Integer value and no
 * integer past 2^53 (`contracts/README.md`, exact scalar boundary).
 */
export interface JobPriorityOverride {
  readonly definition: JobDefinitionKey;
  readonly priority: string;
}
