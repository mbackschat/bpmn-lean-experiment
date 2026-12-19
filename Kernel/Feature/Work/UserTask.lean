module

public import Kernel.Hooks
public import Kernel.Feature.Work.Call

/-! # Work: a User Task's published detail and its completion's submission

The fields an open User Task publishes (`userTaskDetail`) and what an update makes of them (`updatedTask`), then the
scope-chain submission rule.

`ProfileOptions.scopeChainSubmissionBytes` selects `NSD-TASK-01` of the
[nested embedded scope data specification](../../../docs/kernel/semantics/DATA-SEMANTICS-SPEC.md)
(CIB-EXT-0020): a User Task completion may name only variables a scope occurrence on the task's chain, its own frame
included (UTL-TASK-01), declares, below the root of its process instance, or, inside a called instance, the names
its Call copies across (`Call.submissionNames`, CVM-TASK-01), each at most once, and the canonical JSON of the
submission may take at most the selected number of UTF-8 bytes. The name restriction is a profile admission
restriction, not CIB behaviour, which would create a root binding for an undeclared name. Anything else is
`rejected` and changes nothing.
-/

public section

namespace Kernel.Feature.Work.Submission

/-- The names the scope occurrences from `scope` up to, but not including, the root of its process instance
declare. -/
def declared (state : State) (scope : ScopeOccurrenceId) : List String :=
  let top := state.instanceRoot scope
  let rec go (fuel : Nat) (current : ScopeOccurrenceId) : List String :=
    match fuel with
    | 0 => []
    | fuel + 1 =>
      if current == top then []
      else
        let own := (state.ownVariables current).map (·.1)
        match (state.scopeOf? current).bind (·.parent) with
        | some parent => own ++ go fuel parent
        | none => own
  go state.scopeMap.size scope

/-- Check a submission to the User Task whose item runs in `scope` against `NSD-TASK-01` with the byte limit
`limit`. -/
def check (ctx : Ctx) (state : State) (scope : ScopeOccurrenceId) (limit : Nat) (values : List (String × Value)) :
    Except Failure Unit :=
  let names := values.map (·.1)
  let known := declared state scope ++ Call.submissionNames ctx state scope
  if names.eraseDups.length != names.length then .error (.rejected "submission-duplicate-name")
  else if names.any (!known.contains ·) then .error (.rejected "submission-undeclared-name")
  else
    match entriesBytes values with
    | none => .error (.rejected "submission-value-domain")
    | some sizes => if arrayBytes sizes ≤ limit then .ok () else .error (.rejected "submission-too-large")

end Kernel.Feature.Work.Submission

namespace Kernel.Feature.Work

/-- A User Task field's value when the task opens: a literal's text, or an expression's value read from the task's own
scope after its input mappings (`UserTaskActivityBehavior.java:54-63`, `TaskDecorator#decorate`). A failing evaluation
throws in CIB, which rolls back the input that opened the task. -/
def fieldValue (ctx : Ctx) (context : EvalContext) : ValueSource → Except Failure Value
  | .literal text => .ok (.string text)
  | .expression body =>
    match ctx.evaluate context body with
    | .value value => .ok value
    | .failure code => .error (.rolledBack code)
    | .unsupported code => .error (.unsupported code)
    | .request request => .error (.request request)

/-- An optional field read by `field`; an absent one is unset. -/
def declaredField {α : Type} (ctx : Ctx) (context : EvalContext) (field : Value → Except Failure (Option α)) :
    Option ValueSource → Except Failure (Option α)
  | none => .ok none
  | some source => do field (← fieldValue ctx context source)

/-- The name or the assignee, which CIB casts to a String (`TaskDecorator.java:66-72`, `:154-158`): `null` leaves it
unset, and another type throws a `ClassCastException`, which rolls back the input that opened the task. -/
def textField (code : String) : Value → Except Failure (Option String)
  | .string text => .ok (some text)
  | .null _ => .ok none
  -- dynamic-only(mechanism PLAN:A3): admission refuses every Double and Date source (`value.double`, `value.date`)
  | .double _ | .date _ => .error (.unsupported "value-kind")
  | .bool _ | .int _ _ | .decimal _ _ | .stringList _ | .list _ | .map _ | .opaque _ => .error (.rolledBack code)

/-- A due or follow-up date (`TaskDecorator.java:82-119`): CIB resolves a String through `DueDateBusinessCalendar`, of
which the kernel publishes only the `utcInstant` form, which CIB reads as that same instant; `null` leaves the date
unset, and a value neither a String nor a `Date` throws, which rolls back the input that opened the task. -/
def dateField (code : String) : Value → Except Failure (Option String)
  | .string text =>
    -- dynamic-only(extension CIB-LIM-0092): a duration from now or a zoned form, resolved against CIB's clock and zone, which a literal date
    -- states statically (`work.user.dueDate`, `work.user.followUpDate`)
    if utcInstant text then .ok (some text) else .error (.unsupported "task-date-text")
  | .null _ => .ok none
  -- dynamic-only(mechanism PLAN:A3): admission refuses every Double and Date source (`value.double`, `value.date`)
  | .double _ | .date _ => .error (.unsupported "value-kind")
  | .bool _ | .int _ _ | .decimal _ _ | .stringList _ | .list _ | .map _ | .opaque _ => .error (.rolledBack code)

/-- The priority (`TaskDecorator.java:121-143`): CIB reads a String through `Integer.parseInt` (`taskPriority?`) and a
Number through `intValue`, which truncates and wraps outside `int`; a failing parse and a value neither a String nor a
Number throw, which rolls back the input that opened the task. -/
def priorityField (value : Value) : Except Failure (Option Int) :=
  let within (n : Int) : Except Failure (Option Int) :=
    -- dynamic-only(extension CIB-LIM-0093): CIB's `intValue` keeps the low 32 bits, a wrapped priority the kernel does not publish
    if withinJavaInt n then .ok (some n) else .error (.unsupported "task-priority-range")
  match value with
  | .string text =>
    -- dynamic-only(extension CIB-LIM-0093): `Integer.parseInt` reads Unicode digits the kernel does not decide
    if !isAscii text then .error (.unsupported "task-priority-text")
    else match taskPriority? text, parseJavaInt? text with
      | some n, _ => .ok (some n)
      -- dynamic-only(extension CIB-LIM-0093): a `+` sign Java reads and the kernel refuses, as for a literal (`work.user.priority`)
      | none, some _ => .error (.unsupported "task-priority-sign")
      | none, none => .error (.rolledBack "task-priority-text")
  | .int n _ => within n
  | .decimal coefficient scale =>
    -- dynamic-only(extension CIB-LIM-0093): CIB's `BigDecimal.intValue` truncates a fraction
    if coefficient % 10 ^ scale != 0 then .error (.unsupported "task-priority-fraction")
    else within (coefficient / 10 ^ scale)
  -- dynamic-only(extension CIB-LIM-0093): CIB keeps its own default priority, which the kernel does not publish
  | .null _ => .error (.unsupported "task-priority-default")
  -- dynamic-only(mechanism PLAN:A3): admission refuses every Double and Date source (`value.double`, `value.date`)
  | .double _ | .date _ => .error (.unsupported "value-kind")
  | .bool _ | .stringList _ | .list _ | .map _ | .opaque _ => .error (.rolledBack "task-priority-type")

/-- One member of a candidate Collection, which CIB casts to a String as it adds it (`TaskEntity.java:797-813`). -/
def candidateMember : Value → Except Failure String
  | .string text => .ok text
  -- dynamic-only(interpretation CIB-LIM-0094): the cast passes `null`, which CIB adds as an identity link naming neither a user nor a group
  | .null _ => .error (.unsupported "task-candidate-null")
  -- dynamic-only(mechanism PLAN:A3): admission refuses every Double and Date source (`value.double`, `value.date`)
  | .double _ | .date _ => .error (.unsupported "value-kind")
  | .bool _ | .int _ _ | .decimal _ _ | .stringList _ | .list _ | .map _
  | .opaque _ => .error (.rolledBack "task-candidate-type")

/-- One candidate entry's identifiers (`TaskDecorator.java:162-200`): a String split by `candidateSplit`, a Collection
taken member by member; `null` and any other value throw, which rolls back the input that opened the task. -/
def candidateField (value : Value) : Except Failure (List String) :=
  match value with
  | .string text => .ok (candidateSplit text)
  | .stringList items => .ok items
  | .list items => items.mapM candidateMember
  -- dynamic-only(mechanism PLAN:A3): admission refuses every Double and Date source (`value.double`, `value.date`)
  | .double _ | .date _ => .error (.unsupported "value-kind")
  | .null _ | .bool _ | .int _ _ | .decimal _ _ | .map _ | .opaque _ => .error (.rolledBack "task-candidate-type")

/-- Every candidate entry's identifiers, in entry order. -/
def candidates (ctx : Ctx) (context : EvalContext) (entries : List ValueSource) : Except Failure (List String) := do
  let found ← entries.mapM fun entry => do candidateField (← fieldValue ctx context entry)
  let found := found.flatten
  -- dynamic-only(interpretation CIB-LIM-0094): CIB publishes an empty entry as a candidate with the empty ID, which the canonical result cannot
  -- hold, as for a literal (`work.user.emptyCandidate`, CIB-EXT-0011)
  if found.any String.isEmpty then .error (.unsupported "task-candidate-empty") else .ok found

/-- What an open User Task publishes, with the inputs it was given: each field read in CIB's order
(`TaskDecorator.java:48-64`, `:145-152`), from `context`, the task's own scope. The description is read only where the
profile publishes it (`TaskDescription.published`, CIB-EXT-0050); an informational one is never evaluated. -/
def userTaskDetail (ctx : Ctx) (context : EvalContext) (task : UserWork) (inputs : List (String × Value)) :
    Except Failure UserTaskDetail := do
  let name ← declaredField ctx context (textField "task-name-type") task.name
  let description ← match ctx.program.options.taskDescription with
    | .published => declaredField ctx context (textField "task-description-type") task.description
    | .informational => .ok none
  let dueDate ← declaredField ctx context (dateField "task-date-type") task.dueDate
  let followUpDate ← declaredField ctx context (dateField "task-date-type") task.followUpDate
  let priority ← declaredField ctx context priorityField task.priority
  let assignee ← declaredField ctx context (textField "task-assignee-type") task.assignee
  let candidateUsers ← candidates ctx context task.candidateUsers
  let candidateGroups ← candidates ctx context task.candidateGroups
  .ok
    { name := name, assignee := assignee, candidateUsers := candidateUsers, candidateGroups := candidateGroups
      formKey := task.form.key.bind ValueSource.literal?, formFields := task.form.fields
      dueDate := dueDate, followUpDate := followUpDate, priority := priority, inputs := inputs, description := description }

/-- What an update makes of a task's detail, as CIB's `TaskService` call of its name changes the task
(`UserTaskUpdate`). Refused under a profile without `TaskOperations.taskService` (`task-operations`). A task of a
suspended instance rejects every update that sets its assignee or owner, as `TaskEntity.setAssignee` and `setOwner`
check (`ensureTaskActive`, `TaskEntity.java:898-947`); a claim by the user who holds the task sets nothing and passes
(`ClaimTaskCmd.java:55-61`). A claim of a task another user holds is rejected (`task-claimed`,
`TaskAlreadyClaimedException`), and so is an owner of `null` (`task-owner-null`,
`AbstractAddIdentityLinkCmd.java:74-82`). A delegation makes the assignee the owner when there is none and assigns the
delegate; a resolution assigns the owner back (`TaskEntity.java:393-404`); CIB asks for no pending delegation before
either, nor before a completion. A resolution's variables, which CIB writes to the execution as a completion's, are
refused (`task-resolve-variables`). The task's own variables change no execution's, so they fire no Conditional Event
(`TaskEntity.java:565-569`); removing a name the task holds none of is no error. No task listener runs, since admission
refuses every one but a timeout's (CIB-LIM-0178). -/
def updatedTask (ctx : Ctx) (task : UserTaskDetail) (update : UserTaskUpdate) (suspended : Bool) :
    Except Failure UserTaskDetail :=
  let active : Except Failure Unit := if suspended then .error (.rejected "task-suspended") else .ok ()
  match ctx.program.options.taskOperations, update with
    -- dynamic-only(extension CIB-EXT-0065): an input, which no admission sees; the standards profile has no task operation
    | .refused, _ => .error (.unsupported "task-operations")
    | .taskService, .assign user => active *> .ok { task with assignee := user }
    | .taskService, .claim (some user) =>
      if task.assignee == some user then .ok task
      else if task.assignee.isSome then .error (.rejected "task-claimed")
      else active *> .ok { task with assignee := some user }
    | .taskService, .claim none => active *> .ok { task with assignee := none }
    | .taskService, .setOwner none => .error (.rejected "task-owner-null")
    | .taskService, .setOwner (some user) => active *> .ok { task with owner := some user }
    | .taskService, .delegate user =>
      active *> .ok { task with delegation := some .pending, owner := task.owner <|> task.assignee, assignee := user }
    | .taskService, .resolve variables =>
      -- dynamic-only(extension CIB-EXT-0065): an input, which no admission sees; a resolution writes no variable yet
      if !variables.isEmpty then .error (.unsupported "task-resolve-variables")
      else active *> .ok { task with delegation := some .resolved, assignee := task.owner }
    | .taskService, .setLocals values =>
      admitValues ctx.program.options.bounds (values.map (·.2)) *>
        .ok { task with locals := task.locals.filter (fun (name, _) => !values.any (·.1 == name)) ++ values }
    | .taskService, .removeLocals names => .ok { task with locals := task.locals.filter fun (name, _) => !names.contains name }

end Kernel.Feature.Work
