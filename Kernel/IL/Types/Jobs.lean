module

/-! # Job definitions

What identifies one of a deployed definition's job definitions at definition level, CIB's `JobDefinition` without its
database identity (`JobDefinition.xml:164-226`), and a job definition's overriding priority, which the population's
job-definition command writes into every program carrying the definition; CIB reads it before the element's and the
process's `Priorities` (`DefaultJobPriorityProvider.java:38-52`, `DefaultPriorityProvider.java:106-119`). Admission
refuses it until priorities are admitted (`job.priorityOverride`). Part of `Kernel.IL.Types`, which re-exports it.
-/

public section

namespace Kernel

/-- What a job definition's jobs do, as CIB's job type and configuration name it: an asynchronous continuation before
or after its element (`async-continuation`, configured `async-before` or `async-after`), or a Timer's firing
(`timer-start-event`, `timer-intermediate-transition`, `timer-transition` and their Event Sub-Process kin). -/
inductive JobDefinitionKind where
  | asyncBefore
  | asyncAfter
  | timer
  deriving DecidableEq

/-- The activity a job definition sits on: its element, or the Multi-Instance body CIB parses around a looping one
(`BpmnParse.java:185`, `X#multiInstanceBody`). -/
inductive JobSubject where
  | element
  | multiInstanceBody
  deriving DecidableEq

/-- One job definition of a deployed definition, by its element's public identifier, its subject and its kind (S14). -/
structure JobDefinitionKey where
  element : String
  subject : JobSubject
  kind : JobDefinitionKind
  deriving DecidableEq

/-- A job definition's overriding priority (`ManagementService#setOverridingJobPriorityForJobDefinition`), which CIB
reads before the element's or the process's when it creates a job (`DefaultJobPriorityProvider.java:38-46`), so whether
the `jobPriority` expression is evaluated at all is decided inside the step. `priority` is the decimal text of a Java
`long`, since a wire number carries a negative only as an Integer value and no integer past 2^53
(`contracts/README.md`, exact scalar boundary). -/
structure JobPriorityOverride where
  definition : JobDefinitionKey
  -- guard-exception(19): refused whole with its override (`job.priorityOverride`), so the value is never read.
  priority : String

end Kernel
