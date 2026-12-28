module

public import Kernel.Hooks
public import Kernel.State.Variables
public import Kernel.Step.Begin

/-! # Step: inputs

What every input states besides its payload (`inputHead`), the clock it advances (`advanceClock`), the issuer and
ranking of competing Conditional items it may carry (`admitHead`), the variables a start's root instance begins with
(`startVariables`), a start's form beside its start Event (`startForm`), and the transitions of a command (`command`),
an effect result (`deliverEffectResult`) and a general cancellation (`cancelInstance`) on a running instance.
`Kernel.Step` runs them; the match on `Input` here is `Kernel.Step`'s own, in its submodule.
-/

public section

namespace Kernel.Step

/-- Advance the clock to an input's logical time, `none` leaving it where it is; a time before the clock is rejected,
since logical time never runs backward. -/
def advanceClock (at? : Option Nat) (state : State) : Outcome :=
  match at? with
  | none => .ok state
  | some atMs =>
    if atMs < state.logicalTimeMs then .error (.rejected "logical-time-backward")
    else .ok { state with logicalTimeMs := atMs }

/-- What every input states besides its payload: its tag, its logical time, its ranking of competing Conditional
items, its issuing user and the variables it marks transient. A Timer firing without its own time happens at the deadline it names; a host that wakes
later states the later time. -/
def inputHead : Input → InputTag × Option Nat × List ConditionChoice × Option Issuer × List TransientMark
  | .start payload => (.start, payload.atMs, payload.conditionChoices, payload.issuer, payload.transients)
  | .command payload => (.command, payload.atMs, payload.conditionChoices, payload.issuer, payload.transients)
  | .deliver payload => (.deliver, payload.atMs, payload.conditionChoices, payload.issuer, payload.transients)
  | .timerFire payload =>
    (.timerFire, some (payload.atMs.getD payload.logicalTimeMs), payload.conditionChoices, payload.issuer, [])
  | .effectResult payload => (.effectResult, payload.atMs, payload.conditionChoices, payload.issuer, payload.transients)
  | .cancelInstance payload => (.cancelInstance, payload.atMs, payload.conditionChoices, payload.issuer, [])

/-- The host's answers to script requests an input carries (`Input.answers`), which `issuerContext` gives the evaluator. -/
def inputAnswers : Input → Answers
  | .start payload => payload.answers
  | .command payload => payload.answers
  | .deliver payload => payload.answers
  | .timerFire payload => payload.answers
  | .effectResult payload => payload.answers
  | .cancelInstance payload => payload.answers

/-- The bindings a start input's root instance begins with (`State.initial`): under `Initiator.installsActor` the root
process's initiator variable bound to the issuing user, `null` without one, first, so a start variable of that name
replaces it, as CIB sets it before the start variables (`ExecutionEntity.java:400-406`, `PvmExecutionImpl.java:278-295`).
A Conditional start's predicate reads the submitted variables alone (`Step.admittedStartsFired`), never this one. -/
def startVariables (program : Program) (input : StartInput) : List (String × Value) :=
  if program.options.initiator == .installsActor then
    match program.initiatorOf none with
    | some name => (name, (input.issuer.map (.string ·.userId)).getD (.null .untyped)) :: input.variables
    | none => input.variables
  else input.variables

/-- A start's form beside its start Event: its instantiation instructions and their execution's options
(`StartInput.instructions`). CIB refuses either option without an instruction
(`ProcessInstantiationBuilderImpl.java:152-156`). -/
def startForm (input : StartInput) : Except Failure Unit :=
  if input.instructions.isEmpty then
    if input.skipCustomListeners || input.skipIoMappings then .error (.rejected "start-skip-without-instructions")
    else .ok ()
  -- dynamic-only(mechanism PLAN:G): an input, which no admission sees; skipping custom listeners is R-26's
  else if input.skipCustomListeners then .error (.unsupported "start-skip-custom-listeners")
  -- dynamic-only(mechanism PLAN:G): an input, which no admission sees; skipping input/output mappings is R-26's
  else if input.skipIoMappings then .error (.unsupported "start-skip-io-mappings")
  -- dynamic-only(mechanism PLAN:G): an input, which no admission sees; its instructions run as modification's (R-N1)
  else .error (.unsupported "start-instructions")

/-- Reject an input's issuing user (`Ctx.issuer`) before its transition: any on a Timer firing or an effect result
(`issuer-not-admitted`), which CIB runs in a job or in the command that reached the effect (`Input`); one naming CIB's
reserved identifier `*` as its user or a group (`issuer-reserved-id`, `EnsureUtil.java:339-345`, which
`IdentityService#setAuthentication` applies); and one whose identifiers or groups exceed the text and member bounds a
variable's String List has (`issuer-outside-domain`), rejected whole, never truncated. -/
def admitIssuer (bounds : Bounds) (tag : InputTag) : Option Issuer → Except Failure Unit
  | none => .ok ()
  | some issuer =>
    let ids := issuer.userId :: issuer.groupIds.getD []
    match tag with
    | .timerFire | .effectResult => .error (.rejected "issuer-not-admitted")
    | .start | .command | .deliver | .cancelInstance =>
      if ids.contains "*" then .error (.rejected "issuer-reserved-id")
      else if ids.all (·.utf8ByteSize ≤ bounds.textBytes) &&
          (issuer.groupIds.getD []).length ≤ bounds.containerMembers then .ok ()
      else .error (.rejected "issuer-outside-domain")

/-- Reject what an input states besides its payload before its transition (`inputHead`): a variable marked transient
(`transient-variables-not-admitted`), since no profile selects the mark yet (R-41), then its issuing user
(`admitIssuer`), then its ranking of competing Conditional items: an element listed twice
(`condition-choice-duplicate`; the schema's `uniqueItems` does not reach a caller that decodes without it), or one that
opens no Conditional item (`condition-choice-not-candidate`, `Hooks.competes`), so a ranking never names what no
contest can contain. -/
def admitHead (hooks : Hooks) (ctx : Ctx) (tag : InputTag) (transients : List TransientMark) : Except Failure Unit := do
  if !transients.isEmpty then .error (.rejected "transient-variables-not-admitted")
  admitIssuer ctx.program.options.bounds tag ctx.issuer
  let elements := ctx.conditionChoices.map (·.element)
  if elements.eraseDups.length != elements.length then .error (.rejected "condition-choice-duplicate")
  else if elements.all (hooks.competes ctx) then .ok ()
  else .error (.rejected "condition-choice-not-candidate")

/-- The occurrence with the public identity `ref`, a Multi-Instance body or an instance as the reference's role names: a
begun one, or a reservation an open item holds, as a Conditional arm of an Event-Based Gateway is addressed before it fires
(`conditional-catch/condition-wins`). It is read off the occurrences the reference may name (`Ctx.refOccurrences`), and an
item that holds a reservation off the reservation's key range (`State.ownItems`), never a pass over the occurrences or the
open items (DC21). -/
def occurrenceOf? (ctx : Ctx) (state : State) (ref : OccurrenceRef) : Option Occurrence :=
  (ctx.refOccurrences state ref).find? fun occurrence =>
    (occurrence.begun || (state.ownItems occurrence.id).any (·.id.occurrence == occurrence.id)) && occurrence.role == ref.role && occurrence.activation == .committed ref.activation &&
      ctx.program.publicId occurrence.element == ref.element && (state.instanceOf occurrence.scope).text == ref.processInstanceId

/-- The root scope occurrence of the running process instance `id`, the root instance or a called one; `none` for an
identity no standing instance has. -/
def namedInstanceRoot? (state : State) (id : String) : Option ScopeOccurrenceId :=
  if id == state.instanceId then some State.root
  else (state.scopes.find? fun scope => scope.calledInstance.any fun name => name.text == id).map (·.id)

/-- Whether a write or removal of `name` that begins at `scope` lands on a counter a loop holds (CIB-INT-0018): in the
scope occurrence of its body or of one of its instances. The frame decides, not the name: found anywhere else, the name is
an ordinary variable's. -/
def reachesLoopCounter (ctx : Ctx) (state : State) (scope : ScopeOccurrenceId) (name : String) : Bool :=
  let holder (frame : ScopeOccurrenceId) : Option OccurrenceId := (state.scopeOf? frame).bind (·.occurrence)
  let lands := (ctx.program.itemScope? name).bind (state.declaring? scope) <|> state.owner? scope name
  ctx.program.options.multiInstanceCounters == .cibLocals && multiInstanceCounterNames.contains name && lands.any fun frame =>
    instanceRunning holder state.slots.multiInstanceMap frame ||
      ((holder frame).bind fun body => state.slots.multiInstanceMap[body]?).any (·.scope == frame)

/-- Run `onActivity` on the Activity an open item belongs to. -/
def atActivity (ctx : Ctx) (item : OpenItem) (onActivity : Header → ActivityPayload → Outcome) : Outcome :=
  match (ctx.program.element? item.element).bind (·.activity?) with
  | some (header, payload) => onActivity header payload
  | none => .error (.semanticFailure .invariant "activity-item-without-activity")

/-- A command's transition. Every action but a variable command, a suspension and a modification names an occurrence
(`command-subject-instance`). A variable command acts from the occurrence's own scope outward, its input-mapped locals first (DATA-SEMANTICS-SPEC,
Scope data), as CIB's `setVariables` on the waiting activity's execution does (`AbstractVariableScope#setVariable`);
one addressed to a process instance, the root or a called one, starts at that instance's root scope occurrence
(`namedInstanceRoot?`), as CIB's does on the process instance's execution, which has no parent scope: outward and local are
one there. A local one addressed to an occurrence is refused, whether the occurrence owns the scope occurrence it would
write (`variable-local`, `State.localScope?`, CIB-LIM-0214) or none (`variable-local-without-scope`, CIB-LIM-0099); one that would change a loop's counter is refused whole
(`variable-loop-counter`, `reachesLoopCounter`), which an instance's never does, since no loop holds a counter at its top
level. A User Task's raised Error or Escalation is
refused until H3 (`user-task-raise-error`, `user-task-raise-escalation`). Suspending or activating an instance or a job
is refused until the owner scopes suspension (`suspension-instance`, `suspension-job` for every job kind a wait stands
for, `WaitView.jobSuspension?`; a job no open item holds is `unknown-job`). A modification or a migration names a
process instance (`command-subject-occurrence`) and is refused whatever its instructions or plan (`instance-modification`,
`instance-migration`), a modification that skips custom listeners or input/output mappings by its own code first
(`instance-modification-skip-custom-listeners`, `instance-modification-skip-io-mappings`, R-26).

An operator's job and incident operations (R-32) find their job, occurrence or incident first, so one that names none is
rejected as any other command is, and are then refused: a due date's forms that stay limits under every reading
(`job-due-null`, `job-due-effect`, `job-due-cascade`, `job-due-creation`, CIB-LIM-0138) before the behaviour after K5b
(`job-due-date`, `job-due-recalculate`); a recalculation of a job that is no Timer is rejected as CIB's `checkJobType`
rejects it (`job-not-timer`); deleting a job (`job-delete`, CIB-LIM-0135); creating an incident, on an occurrence or a
process instance, and resolving one (`incident-create`, `incident-create-instance`, `incident-resolve`, CIB-LIM-0137).
A User Task's update finds its task as a completion does and hands it to `Hooks.updateUserTask`. -/
def command (hooks : Hooks) (ctx : Ctx) (input : CommandInput) (state : State) : Outcome :=
  let atOccurrence (act : OccurrenceRef → Outcome) : Outcome :=
    match input.subject with
    | .occurrence ref => act ref
    | .processInstance _ => .error (.rejected "command-subject-instance")
  -- One address for every open incident, an incident item's or a failed job's (`WaitView.openIncident?`): its
  -- occurrence, and its generation, which a command its issuer took from an earlier incident fails to name.
  let incident (resolve : OpenItem → Nat → Bool → Outcome) : Outcome := atOccurrence fun ref =>
    match itemDetail? ctx state ref (·.openIncident?) with
    | none => .error (.rejected "unknown-incident")
    | some (item, (current, cancellable)) => resolve item current cancellable
  let stale : Outcome := .error (.rejected "incident-generation-stale")
  let userTask (act : OpenItem → Outcome) : Outcome := atOccurrence fun ref =>
    match item? ctx state ref (·.userTask) with
    | none => .error (.rejected "unknown-user-task")
    | some item => act item
  let variables (isLocal : Bool) (names : List String) (act : ScopeOccurrenceId → Signal) : Outcome :=
    match input.subject with
    | .processInstance id =>
      match namedInstanceRoot? state id with
      | none => .error (.rejected "unknown-process-instance")
      | some scope => .ok (state.signal (act scope))
    | .occurrence ref =>
      match occurrenceOf? ctx state ref with
      | none => .error (.rejected "unknown-occurrence")
      | some occurrence =>
        if isLocal then
          if (state.localScope? occurrence.id).isSome then
            -- dynamic-only(mechanism CIB-LIM-0214): an input, which no admission sees; it could hide an outer variable from the steps inside
            .error (.unsupported "variable-local")
          else
            -- dynamic-only(mechanism CIB-LIM-0099): an input, which no admission sees; the kernel keeps no per-path frame
            .error (.unsupported "variable-local-without-scope")
        else if names.any (reachesLoopCounter ctx state (state.ownScope occurrence.id occurrence.scope)) then
          -- dynamic-only(extension CIB-LIM-0020): an input, which no admission sees; the engine maintains a loop's counters
          .error (.unsupported "variable-loop-counter")
        else .ok (state.signal (act (state.ownScope occurrence.id occurrence.scope)))
  -- The job an operator's job operation names: a continuation's, a Timer's or an effect's (`WaitView.jobSuspension?`).
  let job (act : OpenItem → Outcome) : Outcome := atOccurrence fun ref =>
    match item? ctx state ref (·.jobSuspension?) with
    | none => .error (.rejected "unknown-job")
    | some item => act item
  let suspension : Outcome :=
    match input.subject with
    -- dynamic-only(mechanism PLAN:P2): an input, which no admission sees; suspension waits for the owner's scope (O-S-2)
    | .processInstance _ => .error (.unsupported "suspension-instance")
    | .occurrence ref =>
      match item? ctx state ref (·.jobSuspension?) with
      | none => .error (.rejected "unknown-job")
      -- dynamic-only(mechanism PLAN:P2): an input, which no admission sees; suspension waits for the owner's scope (O-S-2)
      | some _ => .error (.unsupported "suspension-job")
  match input.action with
  | .completeUserTask values => userTask fun item => atActivity ctx item fun header payload =>
    hooks.completeUserTask ctx header payload item values state
  | .updateUserTask update => atOccurrence fun ref =>
    match itemDetail? ctx state ref (·.userTask) with
    | none => .error (.rejected "unknown-user-task")
    | some (item, task) => hooks.updateUserTask ctx item task update state
  -- A retry runs the failed work once more, at once: no due date, and one retry, which an effect's incident can count
  -- only so (AD8), so a failed job's and a failed Timer's too (R4).
  | .retryIncident generation retries dueMs => incident fun item current _ =>
    if retries != 1 then .error (.rejected "incident-retry-count")
    else if dueMs.isSome then .error (.rejected "incident-retry-due")
    else if generation != current then stale
    else match item.kind.view.incident, item.kind.view.job, item.kind.view.timer with
      | some detail, _, _ => hooks.retryIncident ctx item detail state
      | none, some _, _ | none, none, some _ => hooks.setJobRetries ctx item retries none state
      | none, none, none => .error (.semanticFailure .invariant "incident-without-failure")
  | .cancelIncidentProcess generation => incident fun _ current cancellable =>
    if generation != current then stale
    else if cancellable then hooks.cancelIncidentProcess ctx state
    else .error (.rejected "incident-process-cancellation-unavailable")
  | .setVariables values isLocal =>
    admitValues ctx.program.options.bounds (values.map (·.2)) *> variables isLocal (values.map (·.1)) fun scope =>
      .write scope values { rule := .outward, source := .command }
  | .removeVariables names isLocal => variables isLocal names fun scope => .remove scope names .command
  -- dynamic-only(mechanism PLAN:H3): an input, which no admission sees; a User Task's raised Error is H3's
  | .raiseError .. => userTask fun _ => .error (.unsupported "user-task-raise-error")
  -- dynamic-only(mechanism PLAN:H3): an input, which no admission sees; a User Task's raised Escalation is H3's
  | .raiseEscalation .. => userTask fun _ => .error (.unsupported "user-task-raise-escalation")
  | .suspend | .activate => suspension
  | .modify _ skipCustomListeners skipIoMappings cancellationSourceExternal =>
    match input.subject with
    | .occurrence _ => .error (.rejected "command-subject-occurrence")
    | .processInstance _ =>
      -- dynamic-only(mechanism PLAN:G): an input, which no admission sees; skipping custom listeners is R-26's
      if skipCustomListeners then .error (.unsupported "instance-modification-skip-custom-listeners")
      -- dynamic-only(mechanism PLAN:G): an input, which no admission sees; skipping input/output mappings is R-26's
      else if skipIoMappings then .error (.unsupported "instance-modification-skip-io-mappings")
      -- dynamic-only(mechanism PLAN:G): an input, which no admission sees; an external cancellation's end listeners are R-18's
      else if cancellationSourceExternal then .error (.unsupported "instance-modification-cancellation-source-external")
      -- dynamic-only(mechanism PLAN:G): an input, which no admission sees; its instructions run as deferred tokens (R-N1)
      else .error (.unsupported "instance-modification")
  | .setJobDuedate dueMs cascade => job fun item =>
    -- dynamic-only(extension CIB-LIM-0138): an input, which no admission sees; the kernel's due time is a logical time
    if dueMs.isNone then .error (.unsupported "job-due-null")
    -- dynamic-only(extension CIB-LIM-0138): an input, which no admission sees; an effect's next run is its host's
    else if item.kind.view.effect.isSome then .error (.unsupported "job-due-effect")
    -- dynamic-only(extension CIB-LIM-0138): an input, which no admission sees; a cycle's successor counts from the deadline
    else if !cascade && (item.kind.view.recurrence.bind Timer.periodMs?).isSome then .error (.unsupported "job-due-cascade")
    -- dynamic-only(mechanism PLAN:G): an input, which no admission sees; an operator's due date is R-32's behaviour
    else .error (.unsupported "job-due-date")
  | .recalculateJobDuedate creationDateBased => job fun item =>
    if item.kind.view.timer.isNone then .error (.rejected "job-not-timer")
    -- dynamic-only(extension CIB-LIM-0138): an input, which no admission sees; a Timer keeps no creation time
    else if creationDateBased then .error (.unsupported "job-due-creation")
    -- dynamic-only(mechanism PLAN:G): an input, which no admission sees; an operator's due date is R-32's behaviour
    else .error (.unsupported "job-due-recalculate")
  -- dynamic-only(extension CIB-LIM-0135): an input, which no admission sees; a deleted job would strand its position
  | .deleteJob => job fun _ => .error (.unsupported "job-delete")
  | .createIncident .. =>
    match input.subject with
    -- dynamic-only(extension CIB-LIM-0137): an input, which no admission sees; an incident opens only from a failure
    | .processInstance _ => .error (.unsupported "incident-create-instance")
    | .occurrence ref =>
      match occurrenceOf? ctx state ref with
      | none => .error (.rejected "unknown-occurrence")
      -- dynamic-only(extension CIB-LIM-0137): an input, which no admission sees; an incident opens only from a failure
      | some _ => .error (.unsupported "incident-create")
  -- dynamic-only(extension CIB-LIM-0137): an input, which no admission sees; an incident opens only from a failure
  | .resolveIncident _ => incident fun _ _ _ => .error (.unsupported "incident-resolve")
  | .migrate _ =>
    match input.subject with
    | .occurrence _ => .error (.rejected "command-subject-occurrence")
    -- dynamic-only(mechanism PLAN:G): an input, which no admission sees; the migration's re-key is R-N5's, undesigned
    | .processInstance _ => .error (.unsupported "instance-migration")

/-- An effect result on the open effect it names. A retry cycle moves a failed effect's next run (`EffectDetail.dueMs`),
which CIB's job executor acquires only once due, so a result before then is refused as a job's early firing is
(`Feature.Subscriptions.jobDue`). What the result wrote in place, a Script Task's operations and result (R-48), is
offered to the open Conditional items at once (`offerBegun`), before its queued completion runs, as CIB dispatches a
leaving Activity's variable events before it leaves (`FlowNodeActivityBehavior.java:52`); a firing it queues runs after
the completion, CIB-INT-0042's reading. Where it wrote nothing in place this offers nothing. A loop instance's result is
not offered here: its completion, its sole signal, runs inside the micro-step (`absorb`) and offers it before the loop
goes on (`continueAfter`), so a firing that interrupts the body ends the loop before its next instance or finish. -/
def deliverEffectResult (hooks : Hooks) (ctx : Ctx) (input : EffectInput) (state : State) : Outcome :=
  match item? ctx state input.occurrence (·.effect) with
  | none => .error (.rejected "unknown-effect")
  | some item =>
    if ((item.kind.view.effect.bind (·.dueMs)).any (state.logicalTimeMs < ·)) then .error (.rejected "job-not-due")
    else if (state.occurrence? item.id.occurrence).any (·.continuation.body?.isSome) then hooks.effectResult ctx item input.outcome state
    else hooks.effectResult ctx item input.outcome state >>= offerBegun hooks ctx

/-- A general cancellation ends the process instance the input names as cancelled, whatever it waits for and whether or
not it waits at all, by the one transition an incident's cancellation runs (`Hooks.cancelIncidentProcess`); only the gate
differs, so it asks for no incident, no generation and no profile option (CIB-EXT-0077). It is refused in every form but
the one CIB's REST interface calls when a request sets no option (`ProcessInstanceResourceImpl.java:69-81`): one that
would detach the called instances first by its own code (R-66), then one that would skip custom listeners or input/output
mappings (R-26), then one not marked external, CIB's Java default. A called instance is refused as the target, since CIB
then ends its Call alone and lets the caller go on, and is never exchanged for its root; an identity no standing instance
has is rejected. -/
def cancelInstance (hooks : Hooks) (ctx : Ctx) (input : CancelInstanceInput) (state : State) : Outcome :=
  -- dynamic-only(mechanism PLAN:H3): an input, which no admission sees; detaching called instances is R-66's, undesigned
  if input.skipSubprocesses then .error (.unsupported "cancel-instance-skip-subprocesses")
  -- dynamic-only(mechanism PLAN:G): an input, which no admission sees; skipping custom listeners is R-26's
  else if input.skipCustomListeners then .error (.unsupported "cancel-instance-skip-custom-listeners")
  -- dynamic-only(mechanism PLAN:G): an input, which no admission sees; skipping input/output mappings is R-26's
  else if input.skipIoMappings then .error (.unsupported "cancel-instance-skip-io-mappings")
  -- dynamic-only(extension CIB-EXT-0077): an input, which no admission sees; an operator's cancellation is external
  else if !input.externallyTerminated then .error (.unsupported "cancel-instance-internally-terminated")
  else if input.processInstanceId == state.instanceId then hooks.cancelIncidentProcess ctx state
  else if state.scopes.any fun scope => scope.calledInstance.any fun name => name.text == input.processInstanceId then
    -- dynamic-only(extension CIB-EXT-0077): an input, which no admission sees; CIB ends only that instance's Call
    .error (.unsupported "cancel-instance-called")
  else .error (.rejected "unknown-process-instance")

end Kernel.Step
