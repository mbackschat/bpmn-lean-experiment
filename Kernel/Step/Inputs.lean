module

public import Kernel.Hooks

/-! # Step: inputs

What every input states besides its payload (`inputHead`), the clock it advances (`advanceClock`), the issuer and
ranking of competing Conditional items it may carry (`admitHead`), the variables a start's root instance begins with
(`startVariables`), and the transitions of a command (`command`) and an effect
result (`deliverEffectResult`) on a running instance. `Kernel.Step` runs them; the match on `Input` here is
`Kernel.Step`'s own, in its submodule.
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
items and its issuing user. A Timer firing without its own time happens at the deadline it names; a host that wakes
later states the later time. -/
def inputHead : Input → InputTag × Option Nat × List ConditionChoice × Option Issuer
  | .start payload => (.start, payload.atMs, payload.conditionChoices, payload.issuer)
  | .command payload => (.command, payload.atMs, payload.conditionChoices, payload.issuer)
  | .deliver payload => (.deliver, payload.atMs, payload.conditionChoices, payload.issuer)
  | .timerFire payload =>
    (.timerFire, some (payload.atMs.getD payload.logicalTimeMs), payload.conditionChoices, payload.issuer)
  | .effectResult payload => (.effectResult, payload.atMs, payload.conditionChoices, payload.issuer)
  | .cancelInstance payload => (.cancelInstance, payload.atMs, payload.conditionChoices, payload.issuer)

/-- The host's answers to script requests an input carries (`Input.answers`), which `issuerContext` gives the evaluator. -/
def inputAnswers : Input → Answers
  | .start payload => payload.answers
  | .command payload => payload.answers
  | .deliver payload => payload.answers
  | .timerFire payload => payload.answers
  | .effectResult payload => payload.answers
  | .cancelInstance payload => payload.answers

/-- The `camunda:initiator` the root process names, from whichever of its starts names it, as CIB keeps it on the process
definition (`BpmnParse.java:1006-1012`); admission admits one name per process (`start.initiator.conflicting`). -/
def rootInitiator? (program : Program) : Option String :=
  ((program.children none).filterMap Element.start?).findSome? (·.2.initiator)

/-- The bindings a start input's root instance begins with (`State.initial`): under `Initiator.installsActor` the root
process's initiator variable bound to the issuing user, `null` without one, first, so a start variable of that name
replaces it, as CIB sets it before the start variables (`ExecutionEntity.java:400-406`, `PvmExecutionImpl.java:278-295`).
A Conditional start's predicate reads the submitted variables alone (`Step.admittedStartsFired`), never this one. -/
def startVariables (program : Program) (input : StartInput) : List (String × Value) :=
  if program.options.initiator == .installsActor then
    match rootInitiator? program with
    | some name => (name, (input.issuer.map (.string ·.userId)).getD (.null .untyped)) :: input.variables
    | none => input.variables
  else input.variables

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

/-- Reject what an input states besides its payload before its transition (`inputHead`): its issuing user
(`admitIssuer`), then its ranking of competing Conditional items: an element listed twice
(`condition-choice-duplicate`; the schema's `uniqueItems` does not reach a caller that decodes without it), or one that
opens no Conditional item (`condition-choice-not-candidate`, `Hooks.competes`), so a ranking never names what no
contest can contain. -/
def admitHead (hooks : Hooks) (ctx : Ctx) (tag : InputTag) : Except Failure Unit := do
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

/-- Run `onActivity` on the Activity an open item belongs to. -/
def atActivity (ctx : Ctx) (item : OpenItem) (onActivity : Header → ActivityPayload → Outcome) : Outcome :=
  match (ctx.program.element? item.element).bind (·.activity?) with
  | some (header, payload) => onActivity header payload
  | none => .error (.semanticFailure .invariant "activity-item-without-activity")

def command (hooks : Hooks) (ctx : Ctx) (input : CommandInput) (state : State) : Outcome :=
  let incident (resolve : OpenItem → IncidentDetail → Outcome) : Outcome :=
    match itemDetail? ctx state input.occurrence (·.incident) with
    | none => .error (.rejected "unknown-incident")
    | some (item, detail) => resolve item detail
  -- A variable command acts from the occurrence's own scope outward, its input-mapped locals first (DATA-SEMANTICS-SPEC,
  -- Scope data), as CIB's `setVariables` on the waiting activity's execution does (`AbstractVariableScope#setVariable`).
  let variables (act : ScopeOccurrenceId → Signal) : Outcome :=
    match occurrenceOf? ctx state input.occurrence with
    | none => .error (.rejected "unknown-occurrence")
    | some occurrence => .ok (state.signal (act (state.ownScope occurrence.id occurrence.scope)))
  match input.action with
  | .completeUserTask values =>
    match item? ctx state input.occurrence (·.userTask) with
    | none => .error (.rejected "unknown-user-task")
    | some item => atActivity ctx item fun header payload =>
      hooks.completeUserTask ctx header payload item values state
  | .retryIncident generation retries dueMs => incident fun item detail =>
    -- The kernel holds no job's retry count or due date (AD8): a retry runs the failed work once more, at once.
    if retries != 1 then .error (.rejected "incident-retry-count")
    else if dueMs.isSome then .error (.rejected "incident-retry-due")
    else hooks.retryIncident ctx item detail generation state
  | .cancelIncidentProcess generation => incident fun _ detail => hooks.cancelIncidentProcess ctx detail generation state
  | .setVariables values =>
    admitValues ctx.program.options.bounds (values.map (·.2)) *> variables fun scope => .write scope values .outward
  | .removeVariables names => variables fun scope => .remove scope names

def deliverEffectResult (hooks : Hooks) (ctx : Ctx) (input : EffectInput) (state : State) : Outcome :=
  match item? ctx state input.occurrence (·.effect) with
  | none => .error (.rejected "unknown-effect")
  | some item => hooks.effectResult ctx item input.outcome state

end Kernel.Step
