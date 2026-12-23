module

public import Kernel.Laws.Step.Inputs
public import Kernel.Laws.State.Committed
public import Kernel.Laws.State.Reached
public import Kernel.Laws.State.Tokens
public import Kernel.Laws.Step.CompactKeyed
public import Kernel.Laws.State.Held
public import Kernel.Laws.Step.Kinds

/-! # Laws of the step function: preservation through a step

`Step.step` keeps a state invariant `inv` for hooks that keep their contract (`HookContract`) when the phases of `Step`
keep it (`Phases`), the completion pipeline keeps it (`PipelineKeeps`, which `complete_keeps` gives from the pipeline's
own phases, `PipelinePhases`) and an input's reset keeps it: each body of `Step` keeps it by what `Kernel.Laws.Step` says
the committed body ran, and `Kernel.Laws.Step.Commits` composes them one closure micro-step at a time
(`closureStep_carries`) through the commit (`step_keeps`), so a
proof of an invariant proves the obligations and never opens `Kernel.Step`. The pipeline is a premise of the walk
because an invariant of an input's end facts holds across it only as a unit (`Kernel.Laws.Step.Ends`). It reads no body
itself. Nothing executable imports this module.
-/

public section

namespace Kernel.Laws.Step

variable {le : Issue → Issue → Bool}

open Kernel Kernel.Step

/-! ## The closure from its bodies -/

/-- An invariant that a micro-step's body under its unit as the issuer, its absorbed completion and its transition each
preserve is preserved by the micro-step. -/
theorem microStep_preserves {hooks : Hooks} {ctx : Ctx} {unit : UnitKey} {cause : Cause} {element : Option ElementId}
    {owner : ScopeOccurrenceId} {body : State → Outcome} (invariant : State → Prop)
    (byBody : ∀ state next, invariant state → body { state with issuing := unit, issueNext := 0 } = .ok next →
      invariant next)
    (byAbsorb : ∀ before state next, invariant state → absorb hooks ctx before state = .ok next → invariant next)
    (byConclude : ∀ state next, invariant state → conclude hooks ctx unit cause element owner state = .ok next →
      invariant next)
    {state after : State} (holds : invariant state)
    (ran : microStep hooks ctx unit cause element owner body state = .ok after) : invariant after := by
  obtain ⟨_, _, next, ⟨absorbed, body_, absorbed_, concluded⟩⟩ := microStep_ok ran
  exact byConclude _ _ (byAbsorb _ _ _ (byBody _ _ holds body_) absorbed_) concluded

section Keeps

variable {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites} {inv : Program → State → Prop} {pick : Pick}

/-! ### The bodies of `Step`

Each phase keeps `inv` when the hooks and state operations it runs keep their obligations, read from what
`Kernel.Laws.Step` says each committed body ran. -/

theorem advanceClock_keeps (phases : BodyPhases inv pick) {program : Program} {at? : Option Nat} {state after : State}
    (holds : inv program state) (ran : advanceClock at? state = .ok after) : inv program after := by
  rcases advanceClock_ok ran with same | ⟨atMs, moved⟩
  · exact same ▸ holds
  · exact moved ▸ phases.clock _ _ _ holds

theorem continueAfter_keeps {src : Program → State → Prop} (contract : HookContract hooks hookWrites inv src)
    (offers : ∀ program state count, inv program state → inv program { state with draft := { state.draft with offered := count } })
    {ctx : Ctx} {occurrence : Occurrence} {leave : Leave} {writes : List (String × Value)} {state after : State}
    (holds : inv ctx.program state) (stands : ScopeStands state occurrence.scope)
    (continues : Laws.Flow.LeavesFrom (src ctx.program) ctx.program state occurrence leave)
    (ran : continueAfter hooks ctx occurrence leave writes state = .ok after) : inv ctx.program after := by
  have offered : ∀ {interrupted offered}, InstanceOffered hooks ctx occurrence state offered interrupted →
      inv ctx.program offered ∧ ScopeStands offered occurrence.scope := fun ⟨_, evaluation, marked⟩ => by
    obtain ⟨made, frame⟩ := contract.evaluateTaken _ _ _ _ _ _ holds evaluation
    obtain ⟨entry, inside, named⟩ := stands
    exact marked ▸ by rw [markOffered_ran]; exact ⟨offers _ _ _ made, entry, by simpa [frame.scopes] using inside, named⟩
  rcases continueAfter_ok ran with same | ⟨unraised, flowed⟩ | ⟨_, _, ⟨made, rfl, -⟩ | ⟨made, done⟩⟩ | ⟨_, ended⟩ | done | ended
  · exact same ▸ holds
  · exact contract.outflow _ _ _ _ _ holds stands unraised.1 unraised.2 continues flowed
  · exact (offered made).1
  · exact contract.instanceCompleted _ _ _ _ _ _ (offered made).1 (offered made).2 done
  · exact contract.instanceEnded _ _ _ _ _ holds stands ended
  · exact contract.handlerCompleted _ _ _ _ holds stands done
  · exact contract.handlerEnded _ _ _ _ holds stands ended

/-- The completion pipeline keeps `inv`: its continuation comes from where the completion did, read off the states
it ran through, which keep the scope occurrences and add no instance entry. -/
theorem complete_keeps (contract : HookContract hooks hookWrites inv) (phases : BodyPhases inv pick) (pipeline : PipelinePhases inv)
    (facts : StateFacts) : PipelineKeeps hooks inv := by
  intro ctx id leave writes rule offers state after holds free unstaged source origin ran
  obtain ⟨occurrence, sourceType, caught, rest₀⟩ := complete_ok ran
  obtain ⟨cut, found, _, rest₀⟩ := rest₀
  obtain ⟨catching, rest⟩ := rest₀
  obtain ⟨member, named⟩ := facts.found _ _ _ found
  obtain ⟨begunMember, begunFlag, begunId, reservation⟩ := facts.startReserved state occurrence sourceType member
  obtain ⟨begunScope, reservedScopes, begunElement, begunContinuation, reservedInstances⟩ := reservation
  have closedHolds := pipeline.startReserved _ state occurrence sourceType holds member ⟨named ▸ free, unstaged occurrence member named⟩
    (named ▸ origin)
  rw [named] at closedHolds
  obtain ⟨closedFrame, closedFree⟩ := facts.closeOwnItems (state.startReserved occurrence sourceType).1 id
    (Laws.State.startReserved_openItems state occurrence sourceType ▸ phases.keyed _ _ holds)
  have inClosed := closedFrame.begun _ begunMember begunFlag
  obtain ⟨caughtHolds, caughtFrame, caughtHung⟩ : inv ctx.program caught ∧
      BeginFrame ((state.startReserved occurrence sourceType).1.closeOwnItems id) caught ∧
      Hung ((state.startReserved occurrence sourceType).1.closeOwnItems id) caught := by
    rcases offerCaught_ok catching with ⟨-, rfl, -⟩ | evaluated
    · exact ⟨closedHolds, .refl _, fun item inside => ⟨item, inside, rfl, rfl⟩⟩
    · exact (fun ⟨kept, frame, hung, _⟩ => ⟨kept, frame, hung⟩)
        (contract.evaluateBegun _ _ _ _ _ _ _ _ closedHolds evaluated)
  rcases rest with ⟨-, rfl⟩ | ⟨begun, left, selected, rest⟩
  · exact caughtHolds
  obtain ⟨leaving, made, choosing, heard⟩ := rest
  subst made
  have inCaught := caughtFrame.occurrences _ inClosed
  obtain ⟨leftHolds, leftFrame, detached⟩ := contract.leave _ _ _ _ caughtHolds inCaught leaving
  have begunLeft := leftFrame.begun _ inCaught begunFlag
  rcases heard with out | ⟨offered, heard⟩
  · exact listensOut_keeps contract phases.offered leftHolds begunLeft begunFlag out
  obtain ⟨_, written, through, heard⟩ := heard
  obtain ⟨_, writing, finishes⟩ := heard
  obtain ⟨offeredHolds, offeredFrame, hung⟩ := listensThrough_keeps contract phases.offered leftHolds begunLeft begunFlag through
  have stands : ScopeStands offered (state.startReserved occurrence sourceType).2.scope := by
    obtain ⟨entry, inside, same⟩ := phases.housed _ state occurrence holds member
    refine ⟨entry, ?_, same.trans begunScope.symm⟩
    rw [offeredFrame.scopes, leftFrame.scopes, caughtFrame.scopes, closedFrame.scopes, reservedScopes]
    exact inside
  obtain ⟨writtenHolds, writtenFrame⟩ := contract.writeOutputs _ _ _ _ _ _ offeredHolds stands writing
  have identity : (state.startReserved occurrence sourceType).2.id = id := begunId.trans named
  have free : ∀ (frame : State), (∀ item ∈ itemList frame.openItems, item ∈ itemList offered.openItems) →
      ∀ item ∈ itemList frame.openItems, item.id.occurrence ≠ (state.startReserved occurrence sourceType).2.id ∧
        item.attachedTo ≠ some (state.startReserved occurrence sourceType).2.id := fun frame within item member => by
    rw [identity]
    obtain ⟨old, inLeft, same, on⟩ := hung item (within item member)
    rw [← same, ← on]
    obtain ⟨older, inClosed, same', -⟩ := caughtHung old (leftFrame.items old inLeft)
    exact ⟨by rw [← same']; exact closedFree older inClosed, identity ▸ detached old inLeft⟩
  have inWritten := writtenFrame.begun _ (offeredFrame.occurrences _ begunLeft) begunFlag
  -- The source, carried from the state the completion ran on to every later state of the pipeline.
  have toWritten : ∀ (later : State), (Laws.State.Keyed.Sub later.slots.instances written.slots.instances) →
      (∀ entry ∈ later.scopes, entry ∈ written.scopes) →
      Laws.Flow.LeavesFrom (inv ctx.program) ctx.program later (state.startReserved occurrence sourceType).2 selected :=
    fun later instances scopes => ((source occurrence member named).chosen
      (by rw [← begunElement]; exact contract.select _ _ _ _ _ choosing)).shrink
      (by
        have := closedFrame.instances.trans ((caughtFrame.slots ▸ leftFrame.instances).trans
          ((offeredFrame.slots ▸ writtenFrame.instances).trans instances))
        rwa [reservedInstances] at this)
      (fun entry inside => by
        have := scopes entry inside
        rwa [writtenFrame.scopes, offeredFrame.scopes, leftFrame.scopes, caughtFrame.scopes, closedFrame.scopes,
          reservedScopes] at this)
      begunId begunElement begunScope begunContinuation
  cases finishes with
  | raised continuing =>
    obtain ⟨removedHolds, removedStands⟩ := pipeline.removeOccurrence _ ctx.positionLe written _ writtenHolds inWritten
      (free written writtenFrame.items)
    rw [identity] at removedHolds removedStands
    obtain ⟨entry, inside, named⟩ := removedStands
    obtain ⟨removedScopes, removedInstances⟩ := facts.removeOccurrence written ctx.positionLe id
    obtain ⟨endedScopes, endedInstances⟩ := facts.recordEnd (written.removeOccurrence ctx.positionLe id) (written.keyOf
      (state.startReserved occurrence sourceType).2) .cancelled
    exact continueAfter_keeps contract phases.offered (pipeline.recordEnd _ _ _ _ removedHolds)
      ⟨entry, endedScopes.symm ▸ inside, named⟩
      (toWritten _ (fun k v found => removedInstances k v (endedInstances ▸ found))
        (fun entry member => removedScopes entry (endedScopes ▸ member))) continuing
  | left _ retaining continuing =>
    obtain ⟨retainedHolds, retainedFrame⟩ := contract.completed _ _ _ _ writtenHolds inWritten retaining
    obtain ⟨removedHolds, removedStands⟩ := pipeline.removeOccurrence _ ctx.positionLe _ _ retainedHolds
      (retainedFrame.begun _ inWritten begunFlag)
      (free _ fun item member => writtenFrame.items item (retainedFrame.items item member))
    rw [identity] at removedHolds removedStands
    obtain ⟨removedScopes, removedInstances⟩ := facts.removeOccurrence _ ctx.positionLe id
    exact pipeline.recordEnd _ _ _ _ (continueAfter_keeps contract phases.offered removedHolds removedStands
      (toWritten _ (retainedFrame.instances.trans removedInstances)
        (fun entry member => retainedFrame.scopes ▸ removedScopes entry member)) continuing)

theorem fireItem_keeps (contract : HookContract hooks hookWrites inv) {ctx : Ctx} {item : OpenItem} {fired : Fired}
    {state after : State} (holds : inv ctx.program state) (open_ : item ∈ itemList state.openItems)
    (first : ∀ at_, fired = .timer at_ → Laws.State.InputStart state)
    (ran : fireItem hooks ctx item fired state = .ok after) : inv ctx.program after := by
  rcases fireItem_ok ran with ⟨_, _, activity, ran⟩ | ran
  · exact contract.triggerActivity _ _ _ _ _ _ _ holds open_ activity ran
  · exact contract.trigger _ _ _ _ _ holds open_ first ran

/-- An entry that leaves no Timers of its own keeps a begin's frame where its Timers would open. -/
theorem untimed_keeps {program : Program} (state : State) : ∀ opened timed, inv program opened → BeginFrame state opened →
    (.ok opened : Outcome) = .ok timed → inv program timed ∧ BeginFrame opened timed :=
  fun _ _ holds _ same => by cases same; exact ⟨holds, .refl _⟩

/-- The stages after a begin's entry keep `inv`: the opening, the start listeners that did not raise and the outer
dispatch with the first evaluation keep the begin's frame (`HookContract.evaluateBegun`, `HookContract.openBegun`, `HookContract.listen`),
the Timers the entry leaves do (`times`), a raising listener keeps `inv`, and a behaviour that keeps `inv` from any state
the frame reaches from the entered one keeps it after. -/
theorem afterEntry_keeps (contract : HookContract hooks hookWrites inv) (phases : BodyPhases inv pick)
    {ctx : Ctx} {occurrence : Occurrence} {next : Proceeds} {state after : State} (holds : inv ctx.program state)
    (member : occurrence ∈ state.occurrences) (begun : occurrence.begun = true)
    (standing : ScopeStands state occurrence.scope)
    (opens : Opens ctx.program occurrence state next.boundaries next.opened)
    (times : ∀ opened timed, inv ctx.program opened → BeginFrame state opened → next.timers opened = .ok timed →
      inv ctx.program timed ∧ BeginFrame opened timed)
    (behaves : ∀ armed after, inv ctx.program armed → BeginFrame state armed → next.behave armed = .ok after →
      inv ctx.program after)
    (ran : afterEntry hooks ctx occurrence next state = .ok after) : inv ctx.program after := by
  obtain ⟨opened, timed, heard, rest⟩ := afterEntry_ok ran
  obtain ⟨listened, opening, timing, rest⟩ := rest
  obtain ⟨listening, rest⟩ := rest
  have ⟨openedHolds, openedFrame⟩ : inv ctx.program opened ∧ BeginFrame state opened := by
    rcases opening with rfl | opening
    · exact ⟨holds, .refl _⟩
    exact (contract.openBegun _ _ _ _ _ _ holds member begun standing opens opening).imp_right And.left
  obtain ⟨timedHolds, timedFrame⟩ := times _ _ openedHolds openedFrame timing
  have framed := openedFrame.trans timedFrame
  obtain ⟨heardHolds, heardFrame⟩ := contract.listen _ _ _ _ _ _ _ timedHolds (framed.occurrences _ member) begun listening
  rcases rest with ⟨_, rfl⟩ | ⟨unraised, rest⟩
  · exact heardHolds
  have heardFramed := framed.trans (heardFrame unraised).1
  rcases rest with behaved | ⟨evaluated, interrupted, evaluation, rest⟩
  · exact behaves _ _ heardHolds heardFramed behaved
  obtain ⟨evaluatedHolds, evaluatedFrame, -⟩ := contract.evaluateBegun _ _ _ _ _ _ _ _ heardHolds evaluation
  rcases rest with rfl | behaved
  · exact phases.offered _ _ _ evaluatedHolds
  · refine behaves _ _ ?_ ?_ behaved
    · exact phases.offered _ _ _ evaluatedHolds
    · exact (heardFramed.trans evaluatedFrame).trans
        (BeginFrame.of_eqs rfl rfl rfl rfl rfl rfl rfl (Laws.State.instanceOf_congr rfl rfl) rfl rfl)

/-- An instance start's unit keeps `inv` and a begin's frame: its process listeners and its first evaluation do
(`HookContract.processListen`, `HookContract.evaluateRoot`), and marking the writes offered changes nothing else. -/
theorem openInstance_keeps (contract : HookContract hooks hookWrites inv) (phases : BodyPhases inv pick) {ctx : Ctx}
    {root : ScopeOccurrenceId} {state started : State} {interrupted : Bool} (holds : inv ctx.program state)
    (ran : openInstance hooks ctx root state = .ok (started, interrupted)) :
    inv ctx.program started ∧ BeginFrame state started := by
  rw [openInstance_eq] at ran
  obtain ⟨heard, listened, ran⟩ := bind_ok ran
  obtain ⟨⟨evaluated, cut⟩, evaluation, ran⟩ := bind_ok ran
  obtain ⟨heardHolds, heardFrame⟩ := contract.processListen _ _ _ _ _ holds listened
  obtain ⟨evaluatedHolds, evaluatedFrame⟩ := contract.evaluateRoot _ _ _ _ _ heardHolds evaluation
  have framed := heardFrame.trans evaluatedFrame
  cases cut <;> simp only [Bool.false_eq_true, ↓reduceIte] at ran <;> cases ran
  · exact ⟨evaluatedHolds, framed⟩
  · rw [markOffered_ran]
    exact ⟨phases.offered _ _ _ evaluatedHolds, framed.trans
      (BeginFrame.of_eqs rfl rfl rfl rfl rfl rfl rfl (Laws.State.instanceOf_congr rfl rfl) rfl rfl)⟩

/-- A start Event that starts its instance (`startsInstance`) begins in a scope occurrence that stands. -/
theorem startsInstance_stands {state : State} {scope : ScopeOccurrenceId} (starts : startsInstance state scope = true) :
    ScopeStands state scope := by
  obtain ⟨entry, found⟩ := startsInstance_found starts
  obtain ⟨inside, named⟩ := Laws.State.scopeOf?_some found
  exact ⟨entry, inside, named⟩

/-- An Activity's begin keeps `inv` for an occurrence `Step.begin` has just begun, owning no scope occurrence yet. -/
theorem beginActivity_keeps (contract : HookContract hooks hookWrites inv) (phases : BodyPhases inv pick) {ctx : Ctx} {header : Header}
    {payload : ActivityPayload} {occurrence : Occurrence} {state after : State} (holds : inv ctx.program state)
    (member : occurrence ∈ state.occurrences) (begun : occurrence.begun = true)
    (unstarted : (ctx.program.element? occurrence.element).bind (·.start?) = none) (role : occurrence.role = .element)
    (unowned : ∀ scope ∈ state.scopes, scope.occurrence ≠ some occurrence.id) (named : header.id = occurrence.element)
    (activity : (ctx.program.element? occurrence.element).bind (·.activity?) = some (header, payload))
    (ran : runStages hooks ctx occurrence (activityEntry hooks ctx header payload occurrence) state = .ok after) : inv ctx.program after := by
  obtain ⟨entered, _, entering, stages⟩ := runStages_ok ran
  obtain ⟨inputs, entry, rfl⟩ := activityEntry_ok entering
  obtain ⟨enteredHolds, proceeds⟩ := contract.enterActivity _ _ _ _ _ _ _ holds member begun named
    (unscoped_of activity?_scope? (by rw [activity]; rfl)) unowned entry
  rcases stages with ⟨_, rfl⟩ | ⟨next, proceeding, staged⟩
  · exact enteredHolds
  obtain ⟨inputs, rfl, rfl⟩ := Option.map_eq_some_iff.mp proceeding
  obtain ⟨stands, standing, framed⟩ := proceeds rfl
  refine afterEntry_keeps contract phases enteredHolds stands begun standing
    ⟨fun opens => .inr (by rw [Laws.IL.activity_envelope activity]; exact opensBoundaries_single opens), fun _ none_ => by cases none_⟩
    (fun _ _ openedHolds frame timing => (contract.openTimers _ _ _ _ _ _ openedHolds (frame.occurrences _ stands) begun
      (frame.scopeStands standing) activity timing).imp_right And.left)
    (fun armed _ armedHolds frame behaved => ?_) staged
  exact contract.behaveActivity _ _ _ _ _ _ _ _ armedHolds (frame.occurrences _ stands) begun unstarted role
    (framed.of_scopes fun _ inside => frame.scopes ▸ inside) named activity behaved

/-- A Scope's begin keeps `inv` for an occurrence `Step.begin` has just begun, its start Event's reservation beginnable
in, and lying in, the scope occurrence it began in, and unclaimed: the entry places it in the entered scope occurrence,
and the start values and the opening keep it there (`BeginFrame.ready`). -/
theorem beginScope_keeps (contract : HookContract hooks hookWrites inv) (phases : BodyPhases inv pick) (facts : StateFacts) {ctx : Ctx} {header : Header} {payload : ScopePayload}
    {occurrence : Occurrence} {entry : ScopeEntry} {writes : List (String × Value)} {state after : State}
    (holds : inv ctx.program state) (member : occurrence ∈ state.occurrences) (begun : occurrence.begun = true)
    (role : occurrence.role = .element) (named : header.id = occurrence.element)
    (unowned : Laws.Flow.OwnsNone state occurrence.id)
    (enveloped : (ctx.program.element? occurrence.element).bind (·.envelope?) = some payload.envelope)
    (inner : ∀ id ∈ entry.inner.toList, Laws.State.Beginnable state occurrence.scope id ∧ Laws.State.Unclaimed state id ∧
      ∀ found ∈ state.occurrences, found.id = id → found.scope = occurrence.scope)
    (ran : runStages hooks ctx occurrence (scopeEntry hooks ctx header payload occurrence entry writes) state = .ok after) : inv ctx.program after := by
  obtain ⟨written, _, entering, stages⟩ := runStages_ok ran
  obtain ⟨entered, scope?, entry_, rest⟩ := scopeEntry_ok entering
  obtain ⟨enteredHolds, proceeds⟩ := contract.enterSubProcess _ _ _ _ _ _ _ _ holds member begun named unowned inner entry_
  rcases rest with ⟨_, rfl, rfl⟩ | ⟨scope, rfl, write, rfl⟩
  · rcases stages with ⟨_, rfl⟩ | ⟨_, proceeding, _⟩
    · exact phases.holdWrites _ _ _ _ enteredHolds
    · cases proceeding
  rcases stages with ⟨absent, _⟩ | ⟨_, proceeding, staged⟩
  · cases absent
  cases proceeding
  obtain ⟨stands, standing, isEntered, ready⟩ := proceeds scope rfl
  have wrote : inv ctx.program written ∧ BeginFrame entered written := by
    rcases writeStart_ok write with ⟨_, rfl⟩ | ⟨_, local_, owned, wrote⟩
    · exact ⟨enteredHolds, BeginFrame.refl _⟩
    · exact ⟨(contract.writeOutputs _ _ _ _ _ _ enteredHolds (facts.localScope _ _ _ owned) wrote).1,
        contract.writeFrame _ _ _ _ _ _ wrote⟩
  obtain ⟨writtenHolds, writtenFrame⟩ := wrote
  refine afterEntry_keeps contract phases writtenHolds (writtenFrame.occurrences _ stands) begun
    (writtenFrame.scopeStands standing)
    ⟨fun opens => .inr (by rw [enveloped]; exact opensBoundaries_single opens),
      fun _ same => by cases same; exact ⟨role, writtenFrame.entered isEntered⟩⟩ (untimed_keeps _)
    (fun armed _ armedHolds frame behaved => ?_) staged
  dsimp only at behaved
  rw [scopeBehave_eq] at behaved
  obtain ⟨installed, install, behaved⟩ := bind_ok behaved
  have armedEntered := frame.entered (writtenFrame.entered isEntered)
  have ⟨installedHolds, installFrame⟩ : inv ctx.program installed ∧ BeginFrame armed installed := by
    rcases installLocals_ok install with rfl | wrote
    · exact ⟨armedHolds, BeginFrame.refl _⟩
    · exact ⟨(contract.writeOutputs _ _ _ _ _ _ armedHolds armedEntered.stands wrote).1, contract.writeFrame _ _ _ _ _ _ wrote⟩
  split at behaved
  · exact contract.standBefore _ _ _ _ _ _ installedHolds (installFrame.entered armedEntered).stands
      (fun _ same => by cases same) behaved
  · exact contract.behaveSubProcess _ _ _ _ _ _ _ _ installedHolds named
      (installFrame.occurrences _ (frame.occurrences _ (writtenFrame.occurrences _ stands))) role (installFrame.entered armedEntered)
      (installFrame.ready (frame.ready (writtenFrame.ready ready))) behaved

/-- A Multi-Instance body's begin keeps `inv` for a body occurrence `Step.begin` has just begun, its start the draft's
newest and no running body keyed by it, which its behaviour reads of the begun state. -/
theorem beginBody_keeps (contract : HookContract hooks hookWrites inv) (phases : BodyPhases inv pick) {ctx : Ctx} {header : Header} {envelope : Envelope}
    {loop : MultiInstance} {occurrence : Occurrence} {state after : State} (holds : inv ctx.program state)
    (member : occurrence ∈ state.occurrences) (begun : occurrence.begun = true)
    (body : occurrence.role = .multiInstanceBody) (named : header.id = occurrence.element)
    (looped : ((ctx.program.element? header.id).bind (·.envelope?)).bind (·.multiInstance) = some loop)
    (newest : state.draft.started.getLast?.map (·.occurrence) = some (Laws.State.key state occurrence))
    (unentered : Laws.Flow.Unentered state occurrence.id)
    (ran : runStages hooks ctx occurrence (bodyEntry hooks ctx header envelope loop occurrence) state = .ok after) : inv ctx.program after := by
  obtain ⟨entered, _, entering, stages⟩ := runStages_ok ran
  obtain ⟨scope, entry, rfl⟩ := bodyEntry_ok entering
  obtain ⟨enteredHolds, proceeds⟩ :=
    contract.enterBody _ _ _ _ _ _ _ _ holds member begun body named looped newest unentered entry
  rcases stages with ⟨_, rfl⟩ | ⟨next, proceeding, staged⟩
  · exact enteredHolds
  obtain ⟨scope, rfl, rfl⟩ := Option.map_eq_some_iff.mp proceeding
  obtain ⟨stands, standing⟩ := proceeds scope rfl
  exact afterEntry_keeps contract phases enteredHolds stands begun standing ⟨fun _ => .inl body, fun _ none_ => by cases none_⟩ (untimed_keeps _)
    (fun armed _ armedHolds frame behaved => contract.behaveBody _ _ _ _ _ _ _ _ _ _ armedHolds
      (frame.occurrences _ stands) begun body named looped holds member newest unentered entry frame behaved) staged

/-- A begun occurrence's dispatch to its element's hook keeps `inv`; one numbered as a body is of an element with a
Multi-Instance envelope, so any hook but `Hooks.enterBody` gets one of the element role, a throw's hook
gets one begun from a state that kept `inv`, and an Activity's one that owns no scope occurrence yet. -/
theorem dispatch_keeps (contract : HookContract hooks hookWrites inv) (phases : BodyPhases inv pick) (facts : StateFacts) {ctx : Ctx} {occurrence : Occurrence} {entry : ScopeEntry}
    {state after : State} (holds : inv ctx.program state) (member : occurrence ∈ state.occurrences)
    (begun : occurrence.begun = true) (standing : ScopeStands state occurrence.scope) (inner : ∀ id ∈ entry.inner.toList,
      Laws.State.Beginnable state occurrence.scope id ∧ Laws.State.Unclaimed state id ∧
        ∀ found ∈ state.occurrences, found.id = id → found.scope = occurrence.scope)
    (bodied : occurrence.role = .multiInstanceBody →
      (((ctx.program.element? occurrence.element).bind (·.envelope?)).bind (·.multiInstance)).isSome = true)
    (newest : state.draft.started.getLast?.map (·.occurrence) = some (Laws.State.key state occurrence))
    (unrun : ∀ run ∈ state.slots.multiInstances, run.occurrence ≠ occurrence.id)
    (unowned : ∀ scope ∈ state.scopes, scope.occurrence ≠ some occurrence.id)
    (begunFrom : occurrence.role = .element → Laws.State.BegunFrom (inv ctx.program) state occurrence)
    (flowNode : occurrence.role.isFlowNode = true) {writes : List (String × Value)}
    (ran : dispatch hooks ctx occurrence entry writes state = .ok after) : inv ctx.program after := by
  rcases dispatch_unstarted ran with ⟨header, payload, ran⟩ | ⟨_, _, _, body⟩ | ⟨unstarted, single, arrives⟩
  · obtain ⟨_, _, entering, stages⟩ := runStages_ok ran
    rw [startEntry_eq] at entering
    have arrives : ∀ (base : State) behave, (behave = hooks.arriveStart ctx header payload occurrence ∨
        behave = offerDelayed hooks ctx occurrence (hooks.arriveStart ctx header payload occurrence)) →
        occurrence ∈ base.occurrences → ∀ armed after, inv ctx.program armed → BeginFrame base armed →
        behave armed = .ok after → inv ctx.program after := by
      intro base behave which present armed _ armedHolds frame behaved
      rcases which with rfl | rfl
      · exact contract.arriveStart _ _ _ _ _ _ armedHolds (frame.occurrences _ present) begun behaved
      rw [offerDelayed_eq] at behaved
      obtain ⟨⟨offered, cut⟩, offering, behaved⟩ := bind_ok behaved
      obtain ⟨offeredHolds, offeredFrame⟩ := offerEntry_keeps contract phases.offered armedHolds offering
      dsimp only at behaved
      split at behaved
      · cases behaved; exact offeredHolds
      · exact contract.arriveStart _ _ _ _ _ _ offeredHolds ((frame.trans offeredFrame).occurrences _ present) begun behaved
    have proceed : ∀ (base : State) behave, inv ctx.program base → occurrence ∈ base.occurrences →
        ScopeStands base occurrence.scope → (behave = hooks.arriveStart ctx header payload occurrence ∨
        behave = offerDelayed hooks ctx occurrence (hooks.arriveStart ctx header payload occurrence)) →
        afterEntry hooks ctx occurrence { behave } base = .ok after → inv ctx.program after :=
      fun base _ baseHolds present stands which staged => afterEntry_keeps contract phases baseHolds present begun stands
        .nothing (untimed_keeps _) (arrives base _ which present) staged
    split at entering
    · cases entering
      rcases stages with ⟨absent, _⟩ | ⟨_, proceeding, staged⟩
      · cases absent
      cases proceeding
      exact proceed _ _ holds member standing (.inl rfl) staged
    split at entering
    · cases entering
      rcases stages with ⟨absent, _⟩ | ⟨_, proceeding, staged⟩
      · cases absent
      cases proceeding
      exact proceed _ _ holds member standing (.inr rfl) staged
    obtain ⟨⟨started, interrupted⟩, starting, entering⟩ := bind_ok entering
    obtain ⟨startedHolds, startedFrame⟩ := openInstance_keeps contract phases holds starting
    cases interrupted <;> simp only [Bool.false_eq_true, ↓reduceIte] at entering <;> cases entering
    · rcases stages with ⟨absent, _⟩ | ⟨_, proceeding, staged⟩
      · cases absent
      cases proceeding
      exact proceed _ _ startedHolds (startedFrame.occurrences _ member) (startedFrame.scopeStands standing) (.inr rfl) staged
    · rcases stages with ⟨_, rfl⟩ | ⟨_, proceeding, _⟩
      · exact startedHolds
      · cases proceeding
  · obtain ⟨body, named, looped, ran⟩ := body
    exact beginBody_keeps contract phases holds member begun body named looped newest ⟨unowned, unrun⟩ ran
  have role : occurrence.role = .element := by
    cases body : occurrence.role
    · rfl
    · simpa [single body] using bodied body
    · simp [body] at flowNode
    · simp [body] at flowNode
  cases arrives with
  | atActivity named activity ran =>
    exact beginActivity_keeps contract phases holds member begun unstarted role unowned named activity ran
  | atScope named inScope ran =>
    exact beginScope_keeps contract phases facts holds member begun role named unowned (Laws.IL.scope_envelope inScope) inner ran
  | atGateway named ran =>
    obtain ⟨element, found, gateway⟩ := Option.bind_eq_some_iff.mp named
    obtain ⟨_, _, entering, stages⟩ := runStages_ok ran
    rw [gatewayEntry_eq] at entering
    cases entering
    rcases stages with ⟨absent, _⟩ | ⟨_, proceeding, staged⟩
    · cases absent
    cases proceeding
    exact afterEntry_keeps contract phases holds member begun standing
      ⟨fun _ => .inr (by rw [Laws.IL.gateway_envelope named]; rfl), fun _ none_ => by cases none_⟩ (untimed_keeps _)
      (fun _ _ armedHolds frame arrived => contract.arriveGateway _ _ _ _ _ _ armedHolds
        (frame.occurrences _ member) begun ⟨element, gateway, .inl found⟩ arrived) staged
  | atCatch named reservable caught isCatch ran =>
    obtain ⟨_, _, entering, stages⟩ := runStages_ok ran
    obtain ⟨⟨between, order⟩, rfl⟩ := eventEntry_catch isCatch entering
    obtain ⟨entry, inside, entryNamed⟩ := standing
    have unscoped := unscoped_of event?_scope? (Option.isSome_of_isSome_bind caught)
    have present : occurrence.scope ∈ Laws.State.scopeIds state := List.mem_map.mpr ⟨entry, inside, entryNamed⟩
    -- Either order keeps `inv`, the occurrence and its scope occurrence standing.
    obtain ⟨enteredHolds, stands, still⟩ : inv ctx.program _ ∧ occurrence ∈ _ ∧ occurrence.scope ∈ Laws.State.scopeIds _ := by
      rcases order with ⟨entered, opening⟩ | ⟨opening, entered⟩
      · obtain ⟨framed, framedStands, kept⟩ := contract.enterEvent _ _ _ _ _ _ holds member begun named unscoped unowned entered
        obtain ⟨opened, openedStands, scopes⟩ :=
          contract.openCatch _ _ _ _ _ framed framedStands begun unstarted role reservable caught opening
        exact ⟨opened, openedStands, by rw [Laws.State.scopeIds, scopes]; exact kept.stand _ present⟩
      · obtain ⟨opened, openedStands, scopes⟩ :=
          contract.openCatch _ _ _ _ _ holds member begun unstarted role reservable caught opening
        obtain ⟨framed, framedStands, kept⟩ := contract.enterEvent _ _ _ _ _ _ opened openedStands begun named unscoped
          (Laws.Flow.OwnsNone.of_scopes unowned fun _ inside => scopes ▸ inside) entered
        exact ⟨framed, framedStands, kept.stand _ (by rw [Laws.State.scopeIds, scopes]; exact present)⟩
    rcases stages with ⟨absent, _⟩ | ⟨_, proceeding, staged⟩
    · cases absent
    cases proceeding
    exact afterEntry_keeps contract phases enteredHolds stands begun (List.mem_map.mp still)
      .nothing (untimed_keeps _)
      (fun _ _ armedHolds _ behaved => contract.behaveCatch _ _ _ _ armedHolds behaved) staged
  | atThrow named event isThrow ran =>
    obtain ⟨_, _, entering, stages⟩ := runStages_ok ran
    obtain ⟨entered, rfl⟩ := eventEntry_throw isThrow entering
    obtain ⟨enteredHolds, stands, kept⟩ := contract.enterEvent _ _ _ _ _ _ holds member begun named
      (unscoped_of event?_scope? (by rw [event]; rfl)) unowned entered
    rcases stages with ⟨absent, _⟩ | ⟨_, proceeding, staged⟩
    · cases absent
    cases proceeding
    obtain ⟨entry, inside, entryNamed⟩ := standing
    exact afterEntry_keeps contract phases enteredHolds stands begun
      (List.mem_map.mp (kept.stand _ (List.mem_map.mpr ⟨entry, inside, entryNamed⟩))) .nothing
      (untimed_keeps _)
      (fun _ _ armedHolds frame thrown => contract.arriveThrow _ _ _ _ _ _ _ armedHolds (frame.occurrences _ stands)
        begun unstarted role named event (Laws.IL.throw?_throw isThrow) (((begunFrom role).stages kept stands).stages frame.kept (frame.occurrences _ stands))
        thrown) staged
  | atLink named isLink ran =>
    obtain ⟨_, _, entering, stages⟩ := runStages_ok ran
    rw [eventEntry_link isLink] at entering
    cases entering
    rcases stages with ⟨absent, _⟩ | ⟨_, proceeding, staged⟩
    · cases absent
    cases proceeding
    exact afterEntry_keeps contract phases holds member begun standing .nothing (untimed_keeps _)
      (fun _ _ armedHolds frame linked => contract.arriveLink _ _ _ _ _ _ armedHolds (frame.occurrences _ member)
        begun named linked) staged

/-- A begin keeps `inv`: it begins only in a scope occurrence that stands, hands the begun occurrence on and writes its
start's values from a scope occurrence that stands. -/
theorem begin_keeps (contract : HookContract hooks hookWrites inv) (phases : BodyPhases inv pick) (facts : StateFacts) {ctx : Ctx}
    {request : BeginRequest} {state after : State} (holds : inv ctx.program state) (admitted : Admitted state request)
    (origin : BeginOrigin pick inv ctx.program state request) (ran : begin hooks ctx request state = .ok after) :
    inv ctx.program after := by
  obtain ⟨sourceType, begun, occurrence, ⟨_, made, dispatched⟩⟩ := begin_ok ran
  -- No begin names a job's anchor (`Laws.State.Beginnable`), and a fresh one numbers under `roleOf`, never a job's.
  have flowNode : occurrence.role.isFlowNode = true := by
    have named : (state.beginOccurrence request (roleOf ctx.program request) sourceType).2 = occurrence := by rw [made]
    cases found : request.reserved.bind state.occurrence? with
    | none => rw [← named, Laws.State.beginOccurrence_role_fresh _ _ found]; exact roleOf_isFlowNode
    | some reserved =>
      obtain ⟨id, reservedId, lookup⟩ := Option.bind_eq_some_iff.mp found
      obtain ⟨member, sameId⟩ := Laws.State.occurrence?_some lookup
      rw [← named, Laws.State.beginOccurrence_role_reserved _ _ found]
      exact ((admitted.2.1 id (by simp [Laws.State.names, reservedId])).1.2 reserved member sameId).2.2.2
  have begunHolds := phases.begin _ state request (roleOf ctx.program request) sourceType holds (begin_scope ran) admitted
    roleOf_event (fun body => (roleOf_body.mp body).1) rfl origin
  have begunMember := facts.begun state request (roleOf ctx.program request) sourceType
  have newest := phases.newest _ state request (roleOf ctx.program request) sourceType holds
  have unrun := phases.unrun _ state request (roleOf ctx.program request) sourceType holds (begin_scope ran) admitted
  have unowned := phases.unowned _ state request (roleOf ctx.program request) sourceType holds (begin_scope ran)
    admitted
  simp only [made] at begunHolds begunMember newest unrun unowned
  obtain ⟨entry, standing, named⟩ := begin_scope ran
  have begunStands : ScopeStands begun occurrence.scope :=
    ⟨entry, begunMember.2.2.2 ▸ standing, named.trans begunMember.2.2.1.symm⟩
  have throws : occurrence.role = .element → Laws.State.BeginsThrow state request occurrence := fun role =>
    ⟨List.mem_map.mpr ⟨entry, standing, named⟩,
      fun id reserved => (admitted.2.1 id (by simp [Laws.State.names, reserved])).1, role⟩
  exact dispatch_keeps contract phases facts begunHolds.1 begunMember.1 begunMember.2.1 begunStands begunHolds.2
    (phases.bodied _ _ _ begunHolds.1 begunMember.1) newest unrun unowned
    (fun role => ⟨_, ⟨state, request, _, sourceType, holds, throws role, made⟩, .refl _, begunMember.1⟩) flowNode dispatched

/-- A release keeps `inv`: it changes nothing, or takes its occurrence's held entry off, runs its Activity's or Scope's
arrival again for the occurrence, which stands begun, of the element role and owning no scope occurrence, and records
its activation. -/
theorem releaseHeld_keeps (contract : HookContract hooks hookWrites inv) (phases : BodyPhases inv pick) (facts : StateFacts) {ctx : Ctx}
    {id : OccurrenceId} {state after : State} (holds : inv ctx.program state)
    (ran : releaseHeld hooks ctx id state = .ok after) : inv ctx.program after := by
  rcases releaseHeld_ok ran with rfl | ⟨_, occurrence, next, rest⟩
  · exact holds
  obtain ⟨_, found, rest⟩ := rest
  obtain ⟨begun, role, listed, rest⟩ := rest
  obtain ⟨arrived, rfl⟩ := rest
  have unowned := phases.ownsListed _ _ id holds listed
  have taken := phases.takeHeld _ _ id holds
  have steady := Laws.State.takeHeld_steady state id
  obtain ⟨member, named⟩ := facts.found _ _ _ found
  have stands : occurrence ∈ (state.takeHeld id).occurrences := by rw [steady.occurrences]; exact member
  have owns : ∀ scope ∈ (state.takeHeld id).scopes, scope.occurrence ≠ some occurrence.id := by
    rw [steady.scopes, named]; exact unowned
  refine phases.recordActivation _ _ _ ?_
  rcases rearrive_ok arrived with ⟨header, payload, activity, ran⟩ | ⟨header, payload, inScope, ran⟩
  · exact beginActivity_keeps contract phases taken stands begun (activity_named activity).2 role owns
      (activity_named activity).1 activity ran
  · exact beginScope_keeps contract phases facts taken stands begun role (scope_named inScope) owns (Laws.IL.scope_envelope inScope)
      (fun _ inner => by cases inner) ran

/-- A request an arrival or a start makes names no reservation. -/
theorem admitted_fresh {state : State} {element : ElementId} {scope : ScopeOccurrenceId} {incoming : Option FlowId} :
    Admitted state { element, scope, incoming } :=
  ⟨by simp [Laws.State.names], by simp [Laws.State.names], by simp [Laws.State.InnerPlaced],
    ⟨.flow, fun _ => .flow⟩, by simp [Laws.State.names]⟩

/-- A committed queued begin of a staged instance's release ran where its reservation stands (`Step.gone`). -/
theorem dispatchBegin_stands {ctx : Ctx} {request : BeginRequest} {state after : State}
    (ran : dispatchSignal hooks ctx (.begin request) state = .ok after) : ReleaseStands state request := fun _ _ on named => by
  obtain ⟨_, present, _⟩ := perform_ok (dispatchSignal_eq ▸ ran)
  obtain ⟨_, found⟩ := occurrence_of_present present (release_acts on named)
  obtain ⟨member, same⟩ := Laws.State.occurrence?_some found
  exact ⟨_, member, same⟩

/-- A queued signal the closure takes under `pick` keeps `inv`: its work runs only once what it names stands, or
changes nothing (`Laws.Step`'s queued work whose target is gone). -/
theorem signal_keeps (contract : HookContract hooks hookWrites inv) (phases : BodyPhases inv pick) (facts : StateFacts)
    (pipeline : PipelineKeeps hooks inv) {ctx : Ctx}
    {queue : State} {next : Signal} {unit : UnitKey} {after : State} (holds : inv ctx.program queue)
    (issuer : queue.issuing = unit) (picked : pick.TakesSignal queue.queuedSignals unit next)
    (ran : dispatchSignal hooks ctx next { queue with queuedSignals := queue.queuedSignals.erase unit } = .ok after) :
    inv ctx.program after := by
  have popped : inv ctx.program { queue with queuedSignals := queue.queuedSignals.erase unit } :=
    phases.unqueue _ _ _ issuer holds
  have found := picked.queued
  have head : next ∈ Laws.State.allSignals queue := Laws.State.mem_allSignals_of found
  have stands : ∀ id, (∃ occurrence, State.occurrence? { queue with queuedSignals := queue.queuedSignals.erase unit } id =
      some occurrence) → OccurrenceStands { queue with queuedSignals := queue.queuedSignals.erase unit } id :=
      fun id ⟨_, found⟩ => by
    obtain ⟨member, same⟩ := facts.found _ _ _ found
    exact ⟨_, member, same⟩
  cases dispatchSignal_ok ran with
  | onRaise ran wrote =>
    obtain ⟨raisable, settled⟩ := phases.raisable _ _ _ _ _ holds found
    have raised := contract.raise _ _ _ _ _ _ popped raisable settled ⟨queue, unit, holds, found, rfl⟩ ran
    rcases wrote with rfl | wrote
    · exact raised
    · exact contract.written _ _ _ _ raised wrote
  | onBegin begun =>
    exact begin_keeps contract phases facts popped (phases.admittedSignal _ _ _ _ holds found)
      (.inr ⟨queue, holds, .inl ⟨unit, picked, rfl⟩, dispatchBegin_stands ran⟩) begun
  | onComplete ran =>
    exact pipeline _ _ _ _ _ _ _ _ popped (fun request queued => (phases.completeQueued _ _ _ _ _ _ holds head).1
      request (Laws.State.Queued.shrink (before := queue)
        (after := { queue with queuedSignals := queue.queuedSignals.erase unit })
        Laws.State.allSignals_unqueue (fun _ inside => inside) queued))
      (phases.completeQueued _ _ _ _ _ _ holds head).2
      (fun occurrence member named => ⟨queue, holds, fun _ _ kept => kept, fun _ kept => kept,
        .inl ⟨⟨occurrence, member, rfl, rfl, rfl, rfl⟩, fun selected same flow inside => .inr ⟨selected, _, _, inside,
          by rw [named, ← same]; exact head⟩⟩⟩) (.inl ⟨queue, holds, ⟨_, _, _, head⟩, _, _, rfl⟩) ran
  | onWrite stands ran => exact (contract.writeOutputs _ _ _ _ _ _ popped stands ran).1
  | onRemove stands ran => exact contract.removeVariables _ _ _ _ _ _ popped stands ran
  | onOccur stands ran =>
    obtain ⟨reserved, free⟩ := phases.reserve _ _ _ _ popped stands ⟨queue, holds, .inl ⟨_, _, _, _, _, head⟩⟩
      ⟨_, _, _, _, queue, unit, holds, found, rfl⟩
    obtain ⟨occurrences, element, scope, placed⟩ :=
      facts.reserve { queue with queuedSignals := queue.queuedSignals.erase unit } _ _
    obtain ⟨fresh, scopes, instances, flows⟩ := placed
    refine pipeline _ _ _ _ _ _ _ _ reserved free (fun occurrence member named staged => ?_) (fun occurrence member named => ?_)
      (.inr ⟨_, _, _, popped, stands, rfl, rfl, _, _, _, _, queue, unit, holds, found, rfl⟩) ran
    · rcases occurrences _ member with old | new
      · have := phases.issued _ _ _ popped old
        rw [named] at this
        exact (fresh (phases.issuer _ _ popped) stands.mem this).elim
      · obtain ⟨-, -, body, continues⟩ := staged
        rw [new, flows] at continues
        cases continues
    rcases occurrences _ member with old | new
    · have := phases.issued _ _ _ popped old
      rw [named] at this
      exact (fresh (phases.issuer _ _ popped) stands.mem this).elim
    rw [new]
    exact ⟨queue, holds, fun _ _ kept => instances ▸ kept, fun entry kept => scopes ▸ kept,
      .inr ⟨_, _, _, _, by rw [element, scope]; exact head, flows, fun selected same flow inside =>
        .inr ⟨selected, same, inside⟩⟩⟩
  | onCancel => exact phases.cancel _ _ _ _ popped ⟨queue, unit, holds, found, rfl⟩
  | onFire fired =>
    rcases fired with ⟨item, open_, ran⟩ | same
    · exact fireItem_keeps contract popped open_ (fun at_ same => absurd same (phases.fireUntimed _ _ _ _ holds head at_)) ran
    · exact same ▸ popped
  | onEndInstance => exact phases.endInstance _ _ _ _ _ popped (phases.endRecorded _ queue _ _ holds head)
  | onCompensate stands ran =>
    exact contract.compensate _ _ _ _ _ _ _ _ popped stands (fun _ same => (phases.resumable _ _ _ _ _ _ _ _ holds
      (same ▸ found)).1) (fun _ _ _ same => ⟨queue, holds, .inr (.inl ⟨_, _, _, _, _, _, same ▸ head⟩)⟩)
      (fun code message decided same => (phases.resumable _ _ _ _ _ _ _ _ holds (same ▸ found)).2 code message decided rfl)
      ⟨queue, unit, holds, found, rfl⟩ ran
  | onCompensationReady stands ran =>
    exact contract.compensationReady _ _ _ _ _ _ popped stands ⟨queue, unit, holds, found, rfl⟩ ran
  | onRelease ran => exact releaseHeld_keeps contract phases facts popped ran

theorem completeIdleScope_keeps (contract : HookContract hooks hookWrites inv) (facts : StateFacts) {ctx : Ctx}
    {scope : ScopeOccurrence} {state after : State} (holds : inv ctx.program state) (member : scope ∈ state.scopes)
    (ran : completeIdleScope hooks ctx scope state = .ok after) : inv ctx.program after := by
  obtain ⟨_, occurrence, link, ⟨found, completed⟩⟩ := completeIdleScope_ok ran
  obtain ⟨owned, named⟩ := facts.found _ _ _ found
  rw [← named] at link
  rcases completed with ⟨_, _, ran⟩ | ⟨_, _, ran⟩ | ⟨_, _, _, ran⟩
  · exact contract.completeScope _ _ _ _ _ _ _ holds member owned link ran
  · exact contract.completeCall _ _ _ _ _ _ _ holds member owned link ran
  · exact contract.completeBody _ _ _ _ _ _ _ holds owned ran

/-- An offer of a parked arrival's join slot that fires keeps `inv`: its gateway's hook ran on the state the closure
reached under the offer's unit as the issuer, for an occurrence that stands. -/
theorem offer_keeps (contract : HookContract hooks hookWrites inv) (phases : BodyPhases inv pick) (facts : StateFacts) {ctx : Ctx}
    {state : State} {waiting : Parked} {slot : List Parked} {gateway : ElementId} {scope : ScopeOccurrenceId}
    {named : OccurrenceId} {offered : State} {unit : UnitKey} (listed : ∀ w ∈ slot, w ∈ state.slots.parked)
    (holds : inv ctx.program { state with issuing := unit, issueNext := 0 })
    (ran : offerParked hooks ctx state waiting slot = .ok (some (gateway, scope, named, offered)))
    (keyed : UnitKey.offerUnit? named (offerRound state named) = some unit) : inv ctx.program offered := by
  obtain ⟨_, occurrence, _, rest⟩ := offerParked_ok listed ran
  obtain ⟨_, ⟨waiting, parked, named, gateway⟩, found, ⟨same, offerUnit, keyedOffer, offering⟩⟩ := rest
  subst same
  obtain rfl : offerUnit = unit := Option.some.inj (keyedOffer.symm.trans keyed)
  obtain ⟨element, targeted, isGateway⟩ := gateway
  obtain ⟨member, same⟩ := facts.found _ _ _ found
  exact contract.arriveGateway _ _ _ _ _ _ holds member
    (phases.parkedBegun _ _ _ _ holds parked member (same.trans named.symm))
    ⟨element, isGateway, .inr ⟨waiting, parked, named.trans same.symm, targeted⟩⟩ offering

theorem transition_keeps (contract : HookContract hooks hookWrites inv) (phases : BodyPhases inv pick) {ctx : Ctx}
    {transition : State → Outcome} (runs : RunsTransition hooks ctx transition) {state after : State}
    (holds : inv ctx.program state) (first : Laws.State.InputStart state) (ran : transition state = .ok after) :
    inv ctx.program after := by
  rcases runs with ⟨data, same⟩ | ⟨data, same⟩ | ⟨data, _, _, same⟩ | fires
  · subst same
    cases command_ok ran with
    | completeUserTask open_ task activity ran => exact contract.completeUserTask _ _ _ _ _ _ _ holds open_ task activity ran
    | updateUserTask open_ task ran => exact contract.updateUserTask _ _ _ _ _ _ holds open_ task ran
    | retryIncident open_ incident ran => exact contract.retryIncident _ _ _ _ _ holds open_ incident ran
    | retryJob open_ ran => exact contract.setJobRetries _ _ _ _ _ _ holds open_ ran
    | cancelIncidentProcess ran => exact contract.cancelIncidentProcess _ _ _ holds ran
    | write queued => exact queued ▸ phases.queueWrite _ _ _ _ _ holds
    | remove queued => exact queued ▸ phases.queueRemove _ _ _ _ _ holds
  · subst same
    obtain ⟨_, open_, effect, resulted⟩ := deliverEffectResult_ok ran
    obtain ⟨_, ran, same | offering⟩ := resulted
    · exact same ▸ contract.effectResult _ _ _ _ _ holds open_ effect ran
    exact (offerBegun_keeps contract phases.offered (contract.effectResult _ _ _ _ _ holds open_ effect ran) offering).1
  · subst same
    obtain ⟨item, _, failure⟩ := jobFailure_ok ran
    obtain ⟨_, found, ran⟩ := failure
    have open_ : item ∈ itemList state.openItems := by
      rcases found with ⟨_, found⟩ | ⟨_, found⟩ <;> exact Laws.Hooks.itemDetail?_mem found
    exact contract.setJobRetries _ _ _ _ _ _ holds open_ ran
  · obtain ⟨_, _, picked, fired⟩ := fires _ _ ran
    rcases picked with ⟨open_, -⟩ | ⟨_, delivered⟩
    · exact fireItem_keeps contract holds open_ (fun _ _ => first) fired
    · exact fireItem_keeps contract holds (contract.delivered _ _ _ _ _ delivered) (fun _ _ => first) fired

/-! ### The closure -/

/-- A fold whose every step keeps `inv` keeps it. -/
theorem foldlM_keeps {α : Type} {program : Program} {f : State → α → Outcome}
    (each : ∀ state a after, inv program state → f state a = .ok after → inv program after) :
    ∀ (items : List α) (state after : State), inv program state → items.foldlM f state = .ok after → inv program after
  | [], state, after, holds, ran => by
    simp only [List.foldlM_nil] at ran
    exact (Except.ok.inj ran) ▸ holds
  | a :: rest, state, after, holds, ran => by
    simp only [List.foldlM_cons] at ran
    obtain ⟨mid, stepped, ran⟩ := bind_ok ran
    exact foldlM_keeps each rest mid after (each _ _ _ holds stepped) ran

/-- A property every cancelled end listener and process listener keeps, a conclusion's notices keep. -/
theorem notified_keeps {ctx : Ctx} {P : State → Prop}
    (cancelled : ∀ occurrence state after, P state → hooks.cancelled ctx occurrence state = .ok after → P after)
    (listened : ∀ event state after, P state → hooks.processListen ctx event State.root state = .ok after → P after)
    {state folded : State} (holds : P state) (notified : Notified hooks ctx state folded) : P folded := by
  obtain ⟨_, fold, ended⟩ := notified.parts
  have kept := foldlM_keeps (inv := fun _ => P) (program := ctx.program) (fun _ _ _ held ran => cancelled _ _ _ held ran)
    _ _ _ holds fold
  rcases processEnd_ok ended with rfl | ⟨_, ran⟩
  · exact kept
  · exact listened _ _ _ kept ran

/-- `Step.absorb` takes off only the sole completion it runs, never readiness work. -/
theorem unqueues_take {state : State} {before : Nat} {occurrence : OccurrenceId} {leave : Leave}
    {writes : Outputs} {rule : WriteRule}
    (sole : state.batchSignals.drop before = [.complete occurrence leave writes rule]) :
    Unqueues state (state.batchSignals.take before) :=
  ⟨List.take_sublist _ _, fun _ _ _ member => by
    rw [← List.take_append_drop before state.batchSignals, sole] at member
    simpa using member⟩

theorem absorb_keeps (phases : BodyPhases inv pick) (pipeline : PipelineKeeps hooks inv) {ctx : Ctx} {before : Nat}
    {state after : State} (holds : inv ctx.program state) (ran : absorb hooks ctx before state = .ok after) :
    inv ctx.program after := by
  rcases absorb_ok ran with same | ⟨_, _, _, absorbed⟩
  · exact same ▸ holds
  · obtain ⟨_, sole, completed⟩ := absorbed
    have queued : _ ∈ Laws.State.allSignals state :=
      List.mem_append_right _ (List.mem_of_mem_drop (i := before) (sole ▸ List.mem_singleton_self _))
    exact pipeline _ _ _ _ _ _ _ _ (phases.dequeue _ _ _ holds (unqueues_take sole))
      (fun request inQueue => (phases.completeQueued _ _ _ _ _ _ holds queued).1 request
        (Laws.State.Queued.shrink (before := state) (after := { state with batchSignals := state.batchSignals.take before })
          (Laws.State.allSignals_batch (List.take_sublist _ _)) (fun _ inside => inside) inQueue))
      (phases.completeQueued _ _ _ _ _ _ holds queued).2
      (fun occurrence member named => ⟨state, holds, fun _ _ kept => kept, fun _ kept => kept,
        .inl ⟨⟨occurrence, member, rfl, rfl, rfl, rfl⟩, fun selected same flow inside => .inr ⟨selected, _, _, inside,
          by rw [named, ← same]; exact queued⟩⟩⟩) (.inl ⟨state, holds, ⟨_, _, _, queued⟩, _, _, rfl⟩) completed

/-! ### The issuer between micro-steps (DC12)

A micro-step's body runs under its unit as the issuer (`ClosurePhases.enterUnit`), and its conclusion makes the seed the
issuer again (`ClosurePhases.leaveUnit`). Both resets need what `inv` does not say: the unit has not run, and the issue
table holds no issue of the issuer replaced. Between micro-steps the closure keeps `Between`; through a body and its
conclusion the hooks keep the transitions and the issuer the body started from beside a base invariant every `inv`
implies (`Framed`), for every start (`Framing`), so every walk runs that second track beside its own `inv`. -/

/-- `base` of a state with the transitions and the issuer of `b`, queuing no token `b` does not and reporting what it
leaves idle and what a parked join slot's offer reads that it changes: what a micro-step's body and the hooks its
conclusion runs keep of the state the body started from. -/
abbrev Framed (base : Program → State → Prop) (b : State) (program : Program) (s : State) : Prop :=
  base program s ∧ (s.transitions = b.transitions ∧ s.issuing = b.issuing) ∧ Laws.State.QueuedFrom b s ∧
    Laws.State.IdleReported b s ∧ Laws.State.Reported b s

/-- What the hooks and phases keep of `base` and, beside it, of the transitions and the issuer a body starts from, for
every start; and that `State.queueBatch` moves neither (`Laws.State.queueBatch_grouped_eq`, which this module cannot read). -/
structure Framing (hooks : Hooks) (hookWrites : Laws.Step.PipelineWrites) (base : Program → State → Prop) : Prop where
  phases : ClosurePhases base
  contract : ∀ b, HookContract hooks hookWrites (Framed base b)
  body : ∀ b, BodyPhases (Framed base b)
  pipeline : ∀ b, PipelineKeeps hooks (Framed base b)
  queueBatch : ∀ (s : State) unit grouped, (s.queueBatch unit grouped).transitions = s.transitions ∧
    (s.queueBatch unit grouped).issuing = s.issuing
  /-- `State.queueBatch` reports what it unmarks under the issuer. -/
  queueIdle : ∀ (b s : State) unit grouped, Laws.State.IdleReported b s →
    Laws.State.IdleReported b (s.queueBatch unit grouped)
  /-- `State.queueBatch` parks and reports nothing. -/
  queueParked : ∀ (b s : State) unit grouped, Laws.State.ParkedReported b s →
    Laws.State.ParkedReported b (s.queueBatch unit grouped)
  /-- `State.queueBatch` reports the scope occurrences of the reach entries it unmarks. -/
  queueReach : ∀ (b s : State) unit grouped, Laws.State.Reported b s → Laws.State.ReachReported b (s.queueBatch unit grouped)
  /-- `base` holds the state well-formed, whose fresh positions the idle index ranks by (`Laws.Step.IdleIndexed`). -/
  formed : ∀ program s, base program s → Laws.State.WellFormed program s
  /-- `State.queueBatch` leaves no running batch (`Laws.State.queueBatch_unbatched`), so a closure offers its parked
  joins between micro-steps from a state whose signals a refusal leaves empty. -/
  queueUnbatched : ∀ (s : State) unit grouped, Unbatched (s.queueBatch unit grouped)
  /-- A gateway hook's refusal of a parked occurrence reads only what `OfferStable` names, so the offer queue
  (`Step.OfferQueue`) keeps a refused join slot out until a micro-step reports its scope occurrence. -/
  offers : OfferStable hooks

/-- Journalling a unit other than `other` adds no transition of `other`. -/
theorem contains_insert_ne {m : TreeMap UnitKey Transition compare} {unit other : UnitKey} {transition : Transition}
    (ne : unit ≠ other) (absent : m.contains other = false) : (m.insert unit transition).contains other = false := by
  rw [Std.ExtTreeMap.contains_insert, absent, Bool.or_false]
  simpa using ne

section Walk

variable {base : Program → State → Prop}

/-- The hooks a conclusion runs once it journalled `unit` keep `Framed` from the journalled state. -/
theorem Framing.written (framing : Framing hooks hookWrites base) {ctx : Ctx} {unit : UnitKey} {transition : Transition}
    {state written : State}
    (based : base ctx.program
      { state with transitions := state.transitions.insert unit transition, offerRounds := state.offerCounted unit, draft := {}, writes := [] })
    (writing : Offers hooks ctx (state.writes.drop state.draft.offered) state.writes
      { state with transitions := state.transitions.insert unit transition, offerRounds := state.offerCounted unit, draft := {}, writes := [] }
      written) :
    Framed base
      { state with transitions := state.transitions.insert unit transition, offerRounds := state.offerCounted unit, draft := {}, writes := [] }
      ctx.program written :=
  writing.keeps (fun _ wrote => (framing.contract _).written _ _ _ _ ⟨based, ⟨rfl, rfl⟩, .refl _, .refl _, .refl _⟩ wrote)
    fun _ _ kept => (framing.body _).queueRelease _ _ _ kept

/-- The hooks a conclusion runs once it journalled `unit` keep its transition, so `State.queueBatch` then moves the
batches under a journalled unit (`Laws.State.Journalled`). -/
theorem Framing.journalled (framing : Framing hooks hookWrites base) {ctx : Ctx} {unit : UnitKey} {transition : Transition}
    {state written : State}
    (based : base ctx.program
      { state with transitions := state.transitions.insert unit transition, offerRounds := state.offerCounted unit, draft := {}, writes := [] })
    (writing : Offers hooks ctx (state.writes.drop state.draft.offered) state.writes
      { state with transitions := state.transitions.insert unit transition, offerRounds := state.offerCounted unit, draft := {}, writes := [] }
      written) : Laws.State.Journalled written unit :=
  .ran (by rw [(framing.written based writing).2.1.1]; exact Std.ExtTreeMap.contains_insert_self)

/-- A micro-step's conclusion from a state that keeps `inv`, and beside `base` the transitions and the issuer of the
state `b` its body started from, keeps `inv` and leaves the closure `Between` micro-steps: it journals the unit, which
`b` has not run, and makes the seed the issuer again, whose issues the table cannot hold, since the seed's unit never
runs. -/
theorem conclude_carries (contract : HookContract hooks hookWrites inv) (phases : ClosurePhases inv) (framing : Framing hooks hookWrites base)
    {ctx : Ctx} {unit : UnitKey} {cause : Cause} {element : Option ElementId} {owner : ScopeOccurrenceId}
    {b state after : State} (issuing : b.issuing = unit) (unrun : b.transitions.contains unit = false)
    (unseeded : unit ≠ .ofRoot .seed) (seed : b.transitions.contains (.ofRoot .seed) = false)
    (holds : inv ctx.program state) (framed : Framed base b ctx.program state)
    (ran : conclude hooks ctx unit cause element owner state = .ok after) : inv ctx.program after ∧ Between after := by
  obtain ⟨folded, written, grouped, ⟨fold, writing, ⟨groups, grouping⟩, rfl⟩⟩ := conclude_ok ran
  have foldKept := notified_keeps (fun _ _ _ kept ran => contract.cancelled _ _ _ _ kept ran)
    (fun _ _ _ kept ran => (contract.processListen _ _ _ _ _ kept ran).1) holds fold
  obtain ⟨based, ⟨transitions, issuer⟩, -⟩ := notified_keeps (P := Framed base b ctx.program)
    (fun _ _ _ kept ran => (framing.contract b).cancelled _ _ _ _ kept ran)
    (fun _ _ _ kept ran => ((framing.contract b).processListen _ _ _ _ _ kept ran).1) framed fold
  have fresh : folded.transitions.contains unit = false := by rw [transitions]; exact unrun
  let transition : Transition := folded.draft.transition cause element owner
  have journalled := phases.journal _ folded unit transition foldKept (Laws.State.getElem?_of_contains fresh)
    (by simp [transition]) (by simp [transition])
  have journalledBase := framing.phases.journal _ folded unit transition based (Laws.State.getElem?_of_contains fresh)
    (by simp [transition]) (by simp [transition])
  have kept := writing.keeps (fun _ wrote => contract.written _ _ _ _ journalled wrote)
    fun _ _ kept => phases.queueRelease _ _ _ kept
  have framedWritten := framing.written journalledBase writing
  have queued := phases.queueBatch _ _ unit grouped groups grouping
    (.ran (by rw [framedWritten.2.1.1]; exact Std.ExtTreeMap.contains_insert_self)) kept
  obtain ⟨queuedTransitions, queuedIssuing⟩ := framing.queueBatch written unit grouped
  have recorded : (written.queueBatch unit grouped).transitions = folded.transitions.insert unit transition :=
    queuedTransitions.trans framedWritten.2.1.1
  have issued : (written.queueBatch unit grouped).issuing = unit :=
    queuedIssuing.trans (framedWritten.2.1.2.trans (issuer.trans issuing))
  have seedAbsent : (written.queueBatch unit grouped).transitions.contains (.ofRoot .seed) = false := by
    rw [recorded]
    exact contains_insert_ne unseeded (by rw [transitions]; exact seed)
  have untabled : ∀ index, (written.queueBatch unit grouped).issued[Issue.fresh (.ofRoot .seed) index]? = none := fun index => by
    cases tabled : (written.queueBatch unit grouped).issued[Issue.fresh (.ofRoot .seed) index]? with
    | none => rfl
    | some slot =>
      rcases (phases.issuer _ _ queued).ran _ index slot tabled with contains | same
      · rw [seedAbsent] at contains
        cases contains
      · exact absurd (same.trans issued).symm unseeded
  have closed : (written.queueBatch unit grouped).transitions.contains (written.queueBatch unit grouped).issuing = true := by
    rw [recorded, issued]
    exact Std.ExtTreeMap.contains_insert_self
  exact ⟨phases.leaveUnit _ _ queued closed untabled, untabled, seedAbsent, rfl⟩

/-- A micro-step whose body keeps `inv` and a side invariant concludes from a state that keeps both. -/
theorem microStep_concludes {side : Program → State → Prop} (phases : BodyPhases inv pick) (pipeline : PipelineKeeps hooks inv)
    (sidePhases : BodyPhases side) (sidePipeline : PipelineKeeps hooks side) {ctx : Ctx} {unit : UnitKey}
    {cause : Cause} {element : Option ElementId} {owner : ScopeOccurrenceId} {body : State → Outcome} {state after : State}
    (byBody : ∀ next, body { state with issuing := unit, issueNext := 0 } = .ok next →
      inv ctx.program next ∧ side ctx.program next)
    (ran : microStep hooks ctx unit cause element owner body state = .ok after) :
    ∃ mid, (inv ctx.program mid ∧ side ctx.program mid) ∧ conclude hooks ctx unit cause element owner mid = .ok after := by
  obtain ⟨_, _, next, ⟨absorbed, body_, absorbed_, concluded⟩⟩ := microStep_ok ran
  have kept := byBody _ body_
  exact ⟨absorbed, ⟨absorb_keeps phases pipeline kept.1 absorbed_, absorb_keeps sidePhases sidePipeline kept.2 absorbed_⟩,
    concluded⟩

/-- **Multiplicity of the journal and the queues** (K0.14): a micro-step's conclusion adds one transition, and grows
the token queue, the signal queue and the outboxes by exactly the batches of `written`, the state its own runs of the
hooks leave from `mid` (`conclude_ok`). Those runs fix `written`, so the sizes are no identity any `after` meets. The
law holds when the body began at `state`, whose queue keys belong to units that ran (`Laws.State.QueuesKeyed`), under a
unit that had not run and is not the seed's. `written` queues under no key `state` does not (`Laws.State.QueuedFrom`): the body and the
hooks keep the transitions (`Framed`) and queue only into the batches, so the unit's keys stay absent, and the group
roots are fresh (`GroupsFresh`) and apart from every unit's signal step (`GroupsApart`). -/
theorem conclude_grows (framing : Framing hooks hookWrites base) {ctx : Ctx} {unit : UnitKey} {cause : Cause}
    {element : Option ElementId} {owner : ScopeOccurrenceId} {state mid after : State}
    (framedMid : Framed base { state with issuing := unit, issueNext := 0 } ctx.program mid)
    (keyed : Laws.State.QueuesKeyed state) (unrun : state.transitions.contains unit = false)
    (unseeded : unit ≠ .ofRoot .seed) (concluded : conclude hooks ctx unit cause element owner mid = .ok after) :
    after.transitions.size = state.transitions.size + 1 ∧
    ∃ (folded written : State) (grouped : Nat → Option UnitKey),
      Notified hooks ctx mid folded ∧
      Offers hooks ctx (folded.writes.drop folded.draft.offered) folded.writes
        { folded with
          transitions := folded.transitions.insert unit
            (folded.draft.transition cause element owner),
          offerRounds := folded.offerCounted unit, draft := {}, writes := [] } written ∧
      after = { written.queueBatch unit grouped with issuing := .ofRoot .seed, issueNext := 0 } ∧
      Laws.State.QueuedFrom state written ∧
      after.queuedTokens.size = written.queuedTokens.size + written.batchTokens.length ∧
      after.queuedSignals.size = written.queuedSignals.size + written.batchSignals.length ∧
      after.outboxes.size = written.outboxes.size + if written.batchIntents.isEmpty then 0 else 1 := by
  obtain ⟨folded, written, grouped, ⟨fold, writing, ⟨-, ⟨apart, fresh, -⟩⟩, rfl⟩⟩ := conclude_ok concluded
  obtain ⟨based, ⟨transitions, _⟩, queuedMid, -⟩ := notified_keeps (P := Framed base _ ctx.program)
    (fun _ _ _ kept ran => (framing.contract _).cancelled _ _ _ _ kept ran)
    (fun _ _ _ kept ran => ((framing.contract _).processListen _ _ _ _ _ kept ran).1) framedMid fold
  have unrunMid : folded.transitions.contains unit = false := by rw [transitions]; exact unrun
  let transition : Transition := folded.draft.transition cause element owner
  have journalled := framing.phases.journal _ folded unit transition based (Laws.State.getElem?_of_contains unrunMid)
    (Laws.State.transition_started ..) (Laws.State.transition_ended ..)
  have queuedWritten := (framing.written journalled writing).2.2.1
  have absent := keyed.absent unrun unseeded
  have journal : (written.queueBatch unit grouped).transitions.size = state.transitions.size + 1 := by
    rw [Laws.State.queueBatch_grouped_eq, (framing.written journalled writing).2.1.1, ← transitions]
    exact Laws.State.Keyed.size_insert_fresh (Laws.State.getElem?_of_contains unrunMid)
  have queuedState : Laws.State.QueuedFrom state written := queuedMid.trans queuedWritten
  refine ⟨journal, folded, written, grouped, fold, writing, rfl, queuedState,
    Laws.State.queueBatch_tokens_size grouped fun index inside => absent.1 index (queuedState.keys.1 _ inside),
    Laws.State.queueBatch_signals_size (fun index _ => ?_) fun i _ j _ same => ?_,
    Laws.State.queueBatch_outboxes_size grouped fun inside => absent.2.2 (queuedState.2.2 _ inside)⟩
  · cases found : grouped index with
    | none => exact fun inside => absent.2.1 _ (queuedState.keys.2.1 _ (Laws.State.batchKey_none found ▸ inside))
    | some root => exact Laws.State.batchKey_some found ▸ fresh.1 index root found
  · cases foundI : grouped i <;> cases foundJ : grouped j <;>
      simp only [Laws.State.batchKey, foundI, foundJ, Option.getD_none, Option.getD_some] at same
    · exact Laws.State.signalPlace_inj foundI foundJ (Laws.State.UnitKey.signalUnit_inj.mp same).2
    · exact absurd same.symm (apart j _ foundJ unit _)
    · exact absurd same (apart i _ foundI unit _)
    · exact fresh.2 i j _ foundI (same ▸ foundJ)

/-- A micro-step whose body keeps every invariant its hooks and phases keep keeps `inv`, and leaves the closure
`Between` micro-steps, from a state that keeps `inv` between them. -/
theorem microStep_carries (contract : HookContract hooks hookWrites inv) (phases : ClosurePhases inv)
    (pipeline : PipelineKeeps hooks inv) (framing : Framing hooks hookWrites base) (based : ∀ program s, inv program s → base program s)
    {ctx : Ctx} {unit : UnitKey} {cause : Cause} {element : Option ElementId} {owner : ScopeOccurrenceId}
    {body : State → Outcome} {state after : State} (holds : inv ctx.program state) (between : Between state)
    (byBody : ∀ {pick : Pick} (keep : Program → State → Prop), HookContract hooks hookWrites keep → BodyPhases keep pick →
      keep ctx.program { state with issuing := unit, issueNext := 0 } →
      ∀ next, body { state with issuing := unit, issueNext := 0 } = .ok next → keep ctx.program next)
    (ran : microStep hooks ctx unit cause element owner body state = .ok after) :
    inv ctx.program after ∧ Between after := by
  obtain ⟨unrun, unseeded, -⟩ := microStep_ok ran
  have entered := phases.enterUnit _ _ _ holds unrun unseeded between
  have framed : Framed base { state with issuing := unit, issueNext := 0 } ctx.program
      { state with issuing := unit, issueNext := 0 } :=
    ⟨framing.phases.enterUnit _ _ _ (based _ _ holds) unrun unseeded between, ⟨rfl, rfl⟩,
      .refl _, .refl _, .refl _⟩
  obtain ⟨mid, ⟨kept, framedMid⟩, concluded⟩ := microStep_concludes phases.toBodyPhases pipeline (framing.body _)
    (framing.pipeline _) (fun next ran => ⟨byBody _ contract phases.toBodyPhases entered next ran,
      byBody _ (framing.contract _) (framing.body _) framed next ran⟩) ran
  exact conclude_carries (b := { state with issuing := unit, issueNext := 0 }) contract phases framing rfl unrun unseeded
    between.seed kept framedMid concluded

end Walk

/-- What a root start runs before its start Event begins or stands as a job keeps `inv` and every scope occurrence. -/
theorem rootOpened_keeps (contract : HookContract hooks hookWrites inv) (phases : BodyPhases inv pick)
    {ctx : Ctx} {payload : StartPayload} {trigger : StartTrigger} {state opened : State}
    (holds : inv ctx.program state) (stands : ScopeStands state State.root)
    (ran : RootOpened hooks ctx payload trigger state opened) :
    inv ctx.program opened ∧ opened.scopes = state.scopes := by
  obtain ⟨started, values, written, rest⟩ := ran
  obtain ⟨valued, wrote, opens⟩ := rest
  obtain ⟨atMs, rfl⟩ := contract.startValues _ _ _ _ _ _ valued
  have clocked := phases.clock _ _ atMs holds
  have rootStarted : ScopeStands { state with logicalTimeMs := atMs } State.root := stands
  have writtenHolds := (contract.writeOutputs _ _ _ _ _ _ clocked rootStarted wrote).1
  have writes := contract.writeFrame _ _ _ _ _ _ wrote
  obtain ⟨openedHolds, frame⟩ := contract.openRoot _ _ _ writtenHolds (writes.scopeStands rootStarted) opens
  exact ⟨openedHolds, frame.scopes.trans writes.scopes⟩

/-- The state a start input's work begins on is the fresh instance's at the input's time, whose root holds no element and
calls no instance. -/
theorem fresh_bare {at_ : Option Nat} {instanceId : String} {variables : List (String × Value)} {businessKey : Option String}
    {fresh : State} (clocked : advanceClock at_
      ((State.initial instanceId variables businessKey).queueBatch (.ofRoot .seed)) = .ok fresh) :
    ∀ entry ∈ fresh.scopes, entry.element = none ∧ entry.calledInstance = none := by
  have scopes : fresh.scopes = (State.initial instanceId variables businessKey).scopes := by
    rcases advanceClock_ok clocked with rfl | ⟨_, rfl⟩ <;> rw [Laws.State.queueBatch_grouped_eq] <;>
      exact Laws.State.scopes_congr rfl
  exact fun entry inside => Laws.State.initial_bare _ _ _ entry (scopes ▸ inside)

/-- A start stood as a job keeps `inv`: the root still stands where the job, which no flow opens, stands. -/
theorem standRoot_keeps (contract : HookContract hooks hookWrites inv) (phases : BodyPhases inv pick)
    {ctx : Ctx} {start : ElementId} {payload : StartPayload} {trigger : StartTrigger} {state after : State}
    (holds : inv ctx.program state) (ran : standRoot hooks ctx start payload trigger state = .ok after) :
    inv ctx.program after := by
  obtain ⟨stands, opened, rooted, stood⟩ := standRoot_ok ran
  obtain ⟨openedHolds, scopes⟩ := rootOpened_keeps contract phases holds stands rooted
  have ⟨entry, inside, named⟩ := stands
  have markedHolds : inv ctx.program (markOffered .ran opened opened) := by
    rw [markOffered_ran]; exact phases.offered _ _ _ openedHolds
  exact contract.standBefore _ _ _ _ _ _ markedHolds ⟨entry, by rw [markOffered_ran]; exact scopes ▸ inside, named⟩
    (fun _ same => by cases same) stood

/-- A root start is an element of the root's children by its own name; it splits on `Element`, which `Laws.Step` may match. -/
theorem rootStart?_declared {program : Program} {id : ElementId} {payload : StartPayload}
    (rooted : program.rootStart? id = some payload) : ∃ child ∈ program.children none, child.header.id = id := by
  obtain ⟨child, member, started⟩ := Laws.IL.rootStart?_child rooted
  obtain ⟨header, carried, typed, named⟩ := started
  refine ⟨child, member, ?_⟩
  cases child <;> simp_all [Laws.IL.start?_start, Laws.IL.header_start, Laws.IL.start?_activity, Laws.IL.start?_event, Laws.IL.start?_scope,
    Laws.IL.start?_gateway]

/-- A start input's work keeps `inv`: the start's job, or the root's first evaluation once the root is open and then,
unless it interrupted the root, the start's begin, a fresh begin of a start the root declares. -/
theorem beginRoot_keeps (contract : HookContract hooks hookWrites inv) (phases : BodyPhases inv pick) (facts : StateFacts)
    {ctx : Ctx} {start : ElementId} {trigger : StartTrigger} {state after : State} (holds : inv ctx.program state)
    (ran : beginRoot hooks ctx start trigger state = .ok after) : inv ctx.program after := by
  rcases beginRoot_ok ran with ⟨payload, stood⟩ | ⟨payload, opened, began⟩
  · exact standRoot_keeps contract phases holds stood
  · obtain ⟨rooted, stands, rootOpened, rest⟩ := began
    obtain ⟨heard, evaluated, interrupted, rest⟩ := rest
    obtain ⟨listened, evaluation, finished⟩ := rest
    have evaluatedHolds := (contract.evaluateRoot _ _ _ _ _
      (contract.processListen _ _ _ _ _ (rootOpened_keeps contract phases holds stands rootOpened).1 listened).1 evaluation).1
    rcases finished with rfl | begun
    · rw [markOffered_ran]; exact phases.offered _ _ _ evaluatedHolds
    · exact begin_keeps contract phases facts evaluatedHolds admitted_fresh
        (.inl ⟨rfl, rfl, .inr ⟨rfl, rfl, rootStart?_declared rooted⟩⟩) begun

/-- A flow token's arrival keeps `inv`: its take ends it, or it goes on to the target's job or begin from a state in
which the take kept the token's taking (`TakenFlow`). -/
theorem arrive_keeps (contract : HookContract hooks hookWrites inv) (phases : BodyPhases inv pick) (facts : StateFacts)
    {ctx : Ctx} {flow : FlowId} {scope : ScopeOccurrenceId} {source : Option FlowSource} {state next : State}
    (holds : inv ctx.program state) (present : TakenFlow (inv ctx.program) ctx.program flow scope source state)
    (ran : arrive hooks ctx flow scope source state = .ok next) : inv ctx.program next := by
  obtain ⟨target, ends, ⟨taken, goes, took, rest⟩⟩ := arrive_ok ran
  obtain ⟨kept, frame⟩ := tookTo_keeps contract phases.offered holds ends present took
  rcases rest with ⟨_, rfl⟩ | ⟨going, ⟨_, stands, opened⟩ | ⟨_, begun⟩⟩
  · exact kept
  · exact contract.standBefore _ _ _ _ _ _ kept stands (fun _ same => by cases same; exact ends) opened
  · have moved := frame going
    exact begin_keeps contract phases facts kept admitted_fresh
      (.inl ⟨rfl, rfl, .inl ⟨flow, source, ⟨ends, rfl⟩, present.step moved.scopes moved.slots⟩⟩) begun

/-- A moved token's micro-step concludes from a state that keeps `inv` and a side invariant, each under the unit as the
issuer, the token taken under `pick`. -/
theorem moveToken_concludes {side : Program → State → Prop} (contract : HookContract hooks hookWrites inv)
    (phases : BodyPhases inv pick) (pipeline : PipelineKeeps hooks inv) (sideContract : HookContract hooks hookWrites side)
    (sidePhases : BodyPhases side) (sidePipeline : PipelineKeeps hooks side) (facts : StateFacts) {ctx : Ctx}
    {unit : UnitKey} {token : Token} {state after : State} (holds : inv ctx.program { state with issuing := unit, issueNext := 0 })
    (sideHolds : side ctx.program { state with issuing := unit, issueNext := 0 })
    (admitted : ∀ request, token = .begin request → Admitted { state with issuing := unit, issueNext := 0 } request)
    (queue : State) (held : inv ctx.program queue) (sideHeld : side ctx.program queue)
    (taken : TokenTaken pick ctx.program queue token { state with issuing := unit, issueNext := 0 })
    (ran : moveToken hooks ctx unit token state = .ok after) :
    ∃ mid cause element owner, (inv ctx.program mid ∧ side ctx.program mid) ∧
      conclude hooks ctx unit cause element owner mid = .ok after := by
  cases token with
  | flow flow scope left =>
    obtain ⟨mid, kept, concluded⟩ := microStep_concludes phases pipeline sidePhases sidePipeline (fun next arrived =>
      ⟨arrive_keeps contract phases facts holds ⟨queue, _, held, taken.free, rfl, rfl⟩ arrived,
        arrive_keeps sideContract sidePhases facts sideHolds ⟨queue, _, sideHeld, taken.free, rfl, rfl⟩ arrived⟩)
      (moveToken_flow ran)
    exact ⟨mid, _, _, _, kept, concluded⟩
  | begin request =>
    obtain ⟨mid, kept, concluded⟩ := microStep_concludes phases pipeline sidePhases sidePipeline
      (fun _ dispatched => ⟨begin_keeps contract phases facts holds (admitted request rfl)
          (.inr ⟨queue, held, .inr taken, dispatchBegin_stands dispatched⟩) (dispatchBegin_ok dispatched),
        begin_keeps sideContract sidePhases facts sideHolds (admitted request rfl)
          (.inr ⟨queue, sideHeld, .inr taken.free, dispatchBegin_stands dispatched⟩) (dispatchBegin_ok dispatched)⟩)
      (moveToken_begin ran)
    exact ⟨mid, _, _, _, kept, concluded⟩
  | deferred scope action =>
    obtain ⟨_, _, ran⟩ := (microStep_ok (moveToken_deferred ran)).2.2
    exact absurd ran.1 runDeferred_refused

/-- A moved token's micro-step runs a unit the closure has not run and that is not the seed's (`Step.microStep`, DC4). -/
theorem moveToken_fresh {ctx : Ctx} {unit : UnitKey} {token : Token} {state after : State}
    (ran : moveToken hooks ctx unit token state = .ok after) :
    state.transitions.contains unit = false ∧ unit ≠ .ofRoot .seed := by
  cases token with
  | flow => exact ⟨(microStep_ok (moveToken_flow ran)).1, (microStep_ok (moveToken_flow ran)).2.1⟩
  | begin => exact ⟨(microStep_ok (moveToken_begin ran)).1, (microStep_ok (moveToken_begin ran)).2.1⟩
  | deferred => exact ⟨(microStep_ok (moveToken_deferred ran)).1, (microStep_ok (moveToken_deferred ran)).2.1⟩

/-- **`Step.settle`'s micro-step is one under any pick**: its signal is the head in breadth-first key order, which is
queued, its token the next by the run log, which is queued, and its idle check, offer and completion are ones `FireStep`
admits without their guards. -/
theorem ClosureStep.fire {ctx : Ctx} {log : RunLog} {unit : UnitKey} {state after : State}
    (step : ClosureStep hooks ctx log unit state after) : FireStep pick hooks (settleCtx ctx log state) unit state after := by
  cases step with
  | signal _ heads ran =>
    refine .signal ?_ ran
    cases pick with
    | settle => exact heads
    | free => exact firstBreadth_mem heads
  | token _ quiet next ran =>
    refine .token quiet ?_ ran
    cases pick with
    | settle => exact ⟨log, (nextToken_mem next).2⟩
    | free => exact (nextToken_mem next).1
  | idle _ _ _ idle keyed ran => exact .idle (idleScope_mem idle) keyed ran
  | join _ fires keyed ran =>
    obtain ⟨waiting, parked, stepped⟩ := offerSlot_offered fires
    exact .offer (fun _ member => List.mem_singleton.mp member ▸ parked) stepped keyed ran
  | finish _ _ _ _ _ _ _ ran => exact .finish ran

/-- A join of a round that fires in its turn is a micro-step under any pick: the offer of one parked arrival. -/
theorem fireStep_join {pick : Pick} {hooks : Hooks} {ctx : Ctx} {slot : SlotKey} {unit : UnitKey} {state after : State}
    (fired : fireJoin hooks ctx slot state = .ok (unit, after)) : FireStep pick hooks ctx unit state after := by
  cases fireJoin_ok fired with
  | intro fires keyed ran =>
    obtain ⟨waiting, parked, offered⟩ := offerSlot_offered fires
    exact .offer (fun _ member => List.mem_singleton.mp member ▸ parked) offered keyed ran

/-- A micro-step of the closure runs a unit the closure has not run and that is not the seed's (`Step.microStep`, DC4). -/
theorem fireStep_fresh {ctx : Ctx} {unit : UnitKey} {state after : State} (step : FireStep pick hooks ctx unit state after) :
    state.transitions.contains unit = false ∧ unit ≠ .ofRoot .seed := by
  cases step with
  | signal _ ran => exact ⟨(microStep_ok ran).1, (microStep_ok ran).2.1⟩
  | token _ _ ran =>
    have fresh := moveToken_fresh ran
    rw [Laws.State.takeToken_eq] at fresh
    exact fresh
  | idle _ _ ran => exact ⟨(microStep_ok ran).1, (microStep_ok ran).2.1⟩
  | offer _ _ _ ran => exact ⟨(microStep_ok ran).1, (microStep_ok ran).2.1⟩
  | finish ran => exact ⟨(microStep_ok ran).1, (microStep_ok ran).2.1⟩

/-- A closure micro-step runs a unit the closure has not run and that is not the seed's (`Step.microStep`, DC4). -/
theorem closureStep_fresh {ctx : Ctx} {log : RunLog} {unit : UnitKey} {state after : State}
    (step : ClosureStep hooks ctx log unit state after) :
    state.transitions.contains unit = false ∧ unit ≠ .ofRoot .seed :=
  fireStep_fresh (pick := .free) step.fire

/-- **The walk**: a micro-step of the closure under `pick` concludes, under its unit, from a state that keeps `inv`,
whose phases hold under `pick`, and a side invariant, whose phases hold whichever unit runs, under the unit as the
issuer: a queued signal's, a moved token's, an idle scope occurrence's completion, a parked arrival's offer and the
instance's completion. -/
theorem fireStep_concludes {side : Program → State → Prop} (contract : HookContract hooks hookWrites inv)
    (phases : BodyPhases inv pick) (pipeline : PipelineKeeps hooks inv) (sideContract : HookContract hooks hookWrites side)
    (sidePhases : BodyPhases side) (sidePipeline : PipelineKeeps hooks side) (facts : StateFacts) {ctx : Ctx}
    {unit : UnitKey} {state after : State} (holds : inv ctx.program { state with issuing := unit, issueNext := 0 })
    (sideHolds : side ctx.program { state with issuing := unit, issueNext := 0 })
    (step : FireStep pick hooks ctx unit state after) :
    ∃ mid cause element owner, (inv ctx.program mid ∧ side ctx.program mid) ∧
      conclude hooks ctx unit cause element owner mid = .ok after := by
  cases step with
  | signal picked ran =>
    obtain ⟨mid, kept, concluded⟩ := microStep_concludes phases pipeline sidePhases sidePipeline
      (fun _ dispatched => ⟨signal_keeps contract phases facts pipeline holds rfl picked dispatched,
        signal_keeps (pick := .free) sideContract sidePhases facts sidePipeline sideHolds rfl picked.queued dispatched⟩) ran
    exact ⟨mid, _, _, _, kept, concluded⟩
  | token quiet picked ran =>
    have taken : TokenTaken pick ctx.program { state with issuing := unit, issueNext := 0 } _
        { (state.takeToken unit) with issuing := unit, issueNext := 0 } :=
      ⟨quiet, unit, picked, by rw [Laws.State.takeToken_eq, Laws.State.takeToken_eq] <;> simp only [Laws.State.reachReported_def]⟩
    exact moveToken_concludes contract phases pipeline sideContract sidePhases sidePipeline facts
      (Laws.State.takeToken_issuing state unit unit 0 ▸ phases.untoken _ _ _ rfl holds)
      (Laws.State.takeToken_issuing state unit unit 0 ▸ sidePhases.untoken _ _ _ rfl sideHolds)
      (fun request same => phases.admittedToken _ _ _ _ holds (same ▸ taken.free)) _ holds sideHolds taken ran
  | idle member _ ran =>
    obtain ⟨mid, kept, concluded⟩ := microStep_concludes phases pipeline sidePhases sidePipeline
      (fun _ completed => ⟨completeIdleScope_keeps contract facts holds member completed,
        completeIdleScope_keeps sideContract facts sideHolds member completed⟩) ran
    exact ⟨mid, _, _, _, kept, concluded⟩
  | offer listed offered keyed ran =>
    obtain ⟨mid, kept, concluded⟩ := microStep_concludes phases pipeline sidePhases sidePipeline (fun next made => by
      simp only [Except.ok.injEq] at made
      subst made
      exact ⟨offer_keeps contract phases facts listed holds offered keyed,
        offer_keeps sideContract sidePhases facts listed sideHolds offered keyed⟩) ran
    exact ⟨mid, _, _, _, kept, concluded⟩
  | finish ran =>
    obtain ⟨mid, kept, concluded⟩ := microStep_concludes phases pipeline sidePhases sidePipeline (fun next ended => by
      simp only [Except.ok.injEq] at ended
      subst ended
      exact ⟨phases.endInstance _ _ _ _ _ holds (by simp [Laws.State.completed_ne_failed]),
        sidePhases.endInstance _ _ _ _ _ sideHolds (by simp [Laws.State.completed_ne_failed])⟩) ran
    exact ⟨mid, _, _, _, kept, concluded⟩

/-- A closure micro-step concludes, under its unit, from a state that keeps `inv` and a side invariant under the unit as
the issuer: the walk (`fireStep_concludes`) under any pick, `Step.settle`'s order among them (`ClosureStep.fire`). -/
theorem closureStep_concludes {side : Program → State → Prop} (contract : HookContract hooks hookWrites inv)
    (phases : BodyPhases inv pick) (pipeline : PipelineKeeps hooks inv) (sideContract : HookContract hooks hookWrites side)
    (sidePhases : BodyPhases side) (sidePipeline : PipelineKeeps hooks side) (facts : StateFacts) {ctx : Ctx}
    {log : RunLog} {unit : UnitKey} {state after : State}
    (holds : inv ctx.program { state with issuing := unit, issueNext := 0 })
    (sideHolds : side ctx.program { state with issuing := unit, issueNext := 0 })
    (step : ClosureStep hooks ctx log unit state after) :
    ∃ mid cause element owner, (inv ctx.program mid ∧ side ctx.program mid) ∧
      conclude hooks (settleCtx ctx log state) unit cause element owner mid = .ok after :=
  fireStep_concludes (ctx := settleCtx ctx log state) contract phases pipeline sideContract sidePhases sidePipeline facts
    holds sideHolds step.fire

section Walk

variable {base : Program → State → Prop}

/-- A micro-step of the closure, whichever unit it runs, keeps `inv` between micro-steps. -/
theorem fireStep_carries (contract : HookContract hooks hookWrites inv) (phases : ClosurePhases inv) (facts : StateFacts)
    (pipeline : PipelineKeeps hooks inv) (framing : Framing hooks hookWrites base)
    (based : ∀ program s, inv program s → base program s) {ctx : Ctx} {unit : UnitKey}
    {state after : State} (holds : inv ctx.program state) (between : Between state)
    (step : FireStep .free hooks ctx unit state after) : inv ctx.program after ∧ Between after := by
  obtain ⟨unrun, unseeded⟩ := fireStep_fresh step
  have framed : Framed base { state with issuing := unit, issueNext := 0 } ctx.program
      { state with issuing := unit, issueNext := 0 } :=
    ⟨framing.phases.enterUnit _ _ _ (based _ _ holds) unrun unseeded between, ⟨rfl, rfl⟩,
      .refl _, .refl _, .refl _⟩
  obtain ⟨mid, _, _, ⟨_, ⟨kept, framedMid⟩, concluded⟩⟩ := fireStep_concludes contract phases.toBodyPhases pipeline
    (framing.contract _) (framing.body _) (framing.pipeline _) facts
    (phases.enterUnit _ _ _ holds unrun unseeded between) framed step
  exact conclude_carries (b := { state with issuing := unit, issueNext := 0 }) contract phases framing rfl unrun unseeded
    between.seed kept framedMid concluded

/-- A closure micro-step keeps `inv` between micro-steps. -/
theorem closureStep_carries (contract : HookContract hooks hookWrites inv) (phases : ClosurePhases inv) (facts : StateFacts)
    (pipeline : PipelineKeeps hooks inv) (framing : Framing hooks hookWrites base)
    (based : ∀ program s, inv program s → base program s) {ctx : Ctx} {log : RunLog} {unit : UnitKey}
    {state after : State} (holds : inv ctx.program state) (between : Between state)
    (step : ClosureStep hooks ctx log unit state after) : inv ctx.program after ∧ Between after :=
  fireStep_carries (ctx := settleCtx ctx log state) contract phases facts pipeline framing based holds between step.fire

/-- The closure keeps `inv` between micro-steps. -/
theorem settle_carries (contract : HookContract hooks hookWrites inv) (phases : ClosurePhases inv) (facts : StateFacts)
    (pipeline : PipelineKeeps hooks inv) (framing : Framing hooks hookWrites base)
    (based : ∀ program s, inv program s → base program s) {ctx : Ctx} :
    ∀ (fuel work : Nat) (log : RunLog) (round : List SlotKey) (state : State) (after : State × RunLog), inv ctx.program state →
      Between state → settle hooks ctx fuel work log round state = .ok after → inv ctx.program after.1 ∧ Between after.1 :=
  fun fuel work log round state after holds between ran =>
    settle_induction (fun s => inv ctx.program s ∧ Between s)
      (fun _ _ _ _ holds step => closureStep_carries contract phases facts pipeline framing based holds.1 holds.2 step)
      (fun _ holds => ⟨phases.unreport _ _ holds.1, holds.2.untabled, holds.2.seed, holds.2.seeded⟩) fuel work log round
      state after ⟨holds, between⟩ ran

/-- An input's start on a running instance holds no issue and no transition when the before-state is committed. -/
theorem reset_between {before : State} (committed : Laws.State.Committed before) :
    Between { before with journal := [], intents := [], transitions := ∅, offerRounds := ∅, outboxes := ∅, draft := {}, writes := [], completionBase := before.nextOrder } :=
  ⟨fun index => by simp [committed.issued], by simp, committed.seeded⟩

/-- The clock moves neither the issue table nor the transitions. -/
theorem advanceClock_between {at? : Option Nat} {state after : State} (between : Between state)
    (ran : advanceClock at? state = .ok after) : Between after := by
  rcases advanceClock_ok ran with rfl | ⟨_, rfl⟩
  · exact between
  · exact ⟨between.untabled, between.seed, between.seeded⟩

/-- An input's micro-step and the closure after it keep `inv` between micro-steps, from a start that keeps it. -/
theorem input_carries (contract : HookContract hooks hookWrites inv) (phases : ClosurePhases inv) (facts : StateFacts)
    (pipeline : PipelineKeeps hooks inv) (framing : Framing hooks hookWrites base)
    (based : ∀ program s, inv program s → base program s) {ctx : Ctx} {transition : State → Outcome}
    (runs : RunsTransition hooks ctx transition) {cause : Cause} {start moved : State} {settled : State × RunLog}
    (started : inv ctx.program start) (between : Between start) (first : Laws.State.InputStart start)
    (stepped : microStep hooks ctx (.ofRoot .input) cause none State.root transition start = .ok moved)
    (settling : settle hooks ctx (closureBound ctx) (closureWorkBound ctx) (RunLog.record {} (.ofRoot .input)) [] moved = .ok settled) :
    inv ctx.program settled.1 ∧ Between settled.1 :=
  have movedHolds := microStep_carries contract phases pipeline framing based started between
    (fun _ keeps keepPhases kept _ transitioned => transition_keeps keeps keepPhases runs kept first transitioned) stepped
  settle_carries contract phases facts pipeline framing based _ _ _ _ _ _ movedHolds.1 movedHolds.2 settling

end Walk

end Keeps

/-! ## Reservations of a fresh instance and across the commit -/

/-- A fresh instance has no reservation still to be made. -/
theorem occurPending_initial (instanceId : String) (variables : List (String × Value)) (businessKey : Option String)
    (element : ElementId) : ¬ OccurPending (State.initial instanceId variables businessKey) element := by
  obtain ⟨_, signals, _, runs⟩ := Laws.State.initial_empty instanceId variables businessKey
  rintro (queued | resumed | ⟨_, member, _⟩)
  · have reserved := mem_occursOf.mpr (Or.inl queued)
    simp [signals, occursOf] at reserved
  · have reserved := mem_occursOf.mpr (Or.inr resumed)
    simp [signals, occursOf] at reserved
  · simp [runs] at member

/-- A reservation still to be made after the commit was one before it: the commit queues nothing, and a held
compensation run keeps the element its resume reserves. -/
theorem orderJournal_occurPending {schedule : BranchSchedule} {program : Program} {start state after : State} {log : RunLog}
    (formed : Laws.State.WellFormed program state) (counted : Laws.State.CountersFrom start state)
    (batches : state.batchSignals = [] ∧ state.batchTokens = [] ∧ state.batchIntents = [])
    (made : orderJournal schedule start (.ok (state, log)) = .ok after) {element : ElementId}
    (pending : OccurPending after element) : OccurPending state element := by
  have ran := orderJournal_spec formed counted batches made
  have moved := ordered_moved (schedule := schedule) (log := log) formed counted batches
  have facts := ordered_facts log formed counted batches
  have quietSignals := facts.quietSignals
  have quietTokens := facts.quietTokens
  have quiet := (compact_quiet ran ⟨quietSignals, quietTokens⟩).1
  simp only [OccurPending, quiet, List.not_mem_nil, exists_false, false_or] at pending
  obtain ⟨run, member, resume⟩ := pending
  obtain ⟨at_, leave, resumed⟩ := resume
  obtain ⟨run, runIn, rfl⟩ := compact_runs_of ran moved member
  rw [Laws.State.renamedRun_resume] at resumed
  obtain ⟨old, was, renamed⟩ := Option.map_eq_some_iff.mp resumed
  obtain ⟨scope, rfl, -⟩ := Laws.State.renameResume_occurs.mp renamed
  exact .inr (.inr ⟨run, runIn, scope, leave, was⟩)

end Kernel.Laws.Step
