module

public import Kernel.Hooks
public import Kernel.Laws.Except
public import Kernel.Laws.Hooks
public import Kernel.Laws.Propagation.Rules
public import Kernel.Laws.Propagation.Candidates
public import Kernel.Feature.Propagation
import all Kernel.Feature.Propagation
public import Kernel.Feature.Propagation.Throws
import all Kernel.Feature.Propagation.Throws
import Kernel.Laws.State
import Kernel.Laws.State.Held
import Kernel.Laws.Step.Triggers

/-! # Laws of propagation: the feature's hooks

What `Kernel.Feature.Propagation`'s hooks keep and do, read from their bodies and stated in the vocabulary of
`Kernel.Laws.Propagation.Rules`, which holds the laws of the
[propagation semantics](../../docs/kernel/semantics/PROPAGATION-SEMANTICS-SPEC.md#finding-the-catcher); their witnesses
are in `Kernel.Laws.Propagation.Witnesses`, and what a level of the search offers is
`Kernel.Laws.Propagation.Candidates`'s. Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Laws.Propagation

open Kernel
open Kernel.Laws.State (Steady BegunFrom RaisesFrom RollsBack Popped)

/-! ## The state invariant under Propagation's throws and raises

Propagation's share of the proof wave's state-invariant lane (P2) for `Hooks.arriveThrow` and `Hooks.raise`, stated over
`PropagationOps` and, for the hooks a raise's search takes, `SearchHooks`, generic in `inv`; `Kernel.Proofs.Step` fills
both for `Laws.State.WellFormed` and the registered hooks. A throw completes its own begun occurrence, raises from it,
fires the receivers of a Signal, opens a Message throw's effect item or queues the compensation that completes it; a
Terminate End first clears its scope occurrence, keeping itself. A raise reads two facts of the state the closure takes it
off the queue in, which its steps keep (`Laws.State.Steady`): a raising Activity, its host, is settled, so its
Error-path leave may complete it (`HostSettled`); and an Event's occurrences its origin names have begun, so
`throwerLeaves` completes a begun one (`Thrown`). The records that queue a trigger (a throw's compensation and raise, a
caught Cancel's rollback) are handed where it comes from (`Laws.State.BegunFrom`, `RaisesFrom`, `RollsBack`), which an
invariant over the queued triggers reads. -/

/-- What a raise needs of the hooks its search takes (`Feature.Propagation.PropagationHooks`), for an invariant `inv` of
an instance under `ctx`: each keeps `inv` and is `Steady`. A Call's outputs pass at a called root the search found
standing (`Feature.Propagation.passCallOutputs`). -/
structure SearchHooks (ctx : Ctx) (inv : State → Prop) (hooks : Feature.Propagation.PropagationHooks) : Prop where
  mappedErrorOutputs : ∀ origin installed state after, inv state →
    hooks.mappedErrorOutputs ctx origin installed state = .ok after → inv after ∧ Steady state after ∧
      after.slots.instances = state.slots.instances
  writeCaught : ∀ scope writes state after, inv state → hooks.writeCaught ctx scope writes state = .ok after →
    inv after ∧ Steady state after ∧ after.slots.instances = state.slots.instances
  callOutputs : ∀ root state after, inv state → root ∈ state.scopes → hooks.callOutputs ctx root state = .ok after →
    inv after ∧ Steady state after ∧ after.slots.instances = state.slots.instances
  dropRuns : ∀ scope state, inv state →
    inv (hooks.dropRuns ctx scope state) ∧ Steady state (hooks.dropRuns ctx scope state) ∧
      (hooks.dropRuns ctx scope state).slots.instances = state.slots.instances
  /-- The job a caught boundary marked `asyncBefore` stands in a scope occurrence that stands (R-37). -/
  standBefore : ∀ element scope state after, inv state → (∃ entry ∈ state.scopes, entry.id = scope) →
    hooks.standBefore ctx element none scope state = .ok after → inv after

/-- A throw leaves by its element's own outgoing flows or by none. -/
theorem throwLeave_unnamed (payload : EventPayload) :
    ∀ selected, Feature.Propagation.throwLeave payload = .flows selected → selected = [] := by
  unfold Feature.Propagation.throwLeave
  split <;> intro _ same <;> cases same <;> rfl

/-- `Hooks.arriveThrow` keeps `inv`: a raise names the thrower's element (`Laws.Step.HookContract.arriveThrow`). -/
theorem arriveThrow_keeps {inv : State → Prop} {ctx : Ctx} (ops : PropagationOps ctx.program inv) {header : Header}
    {payload : EventPayload} {thrown : Throw} {occurrence : Occurrence} {state after : State} (holds : inv state)
    (member : occurrence ∈ state.occurrences) (begun : occurrence.begun = true)
    (unstarted : (ctx.program.element? occurrence.element).bind (·.start?) = none) (role : occurrence.role = .element)
    (named : header.id = occurrence.element) (event : ((ctx.program.element? occurrence.element).bind (·.event?)).isSome = true)
    (thrownAt : Laws.IL.ThrowsAt ctx.program occurrence.element thrown) (begunFrom : BegunFrom inv state occurrence)
    (ran : Feature.Propagation.arriveThrow ctx header payload thrown occurrence state = .ok after) : inv after := by
  have complete := ops.complete state occurrence (Feature.Propagation.throwLeave payload) (.values []) .outward holds member begun
    (throwLeave_unnamed payload)
  have left : occurrence ∈ (state.signal (.complete occurrence.id (Feature.Propagation.throwLeave payload) (.values []) .outward)).occurrences := by
    rw [ops.signalOccurrences]; exact member
  unfold Feature.Propagation.arriveThrow at ran
  cases thrown with
  | none => cases ran; exact complete
  | terminate =>
    cases ran
    obtain ⟨cleared, stays⟩ := ops.terminate ctx.positionLe state occurrence holds member begun
    have left := ops.complete _ _ (.flows []) (.values []) .outward cleared stays begun fun _ same => by cases same; rfl
    split
    · exact ops.endInstance _ _ _ left (by simp [Laws.State.terminated_ne_failed])
    · exact left
  | error record =>
    obtain ⟨_ | code, message⟩ := record
    · cases ran
    · cases ran; rw [named]; exact ops.raise _ _ _ complete left begun ⟨state, begunFrom, .inr ⟨_, rfl⟩⟩
        (by simp [Laws.State.isCancel_error])
  | escalation record =>
    obtain ⟨_ | code⟩ := record
    · cases ran
    · cases ran; rw [named]; exact ops.raise _ _ _ holds member begun ⟨state, begunFrom, .inl rfl⟩
        (by simp [Laws.State.isCancel_escalation])
  | message record =>
    dsimp only at ran
    unfold Feature.Propagation.throwMessage at ran
    simp only [bind, Except.bind] at ran
    repeat' split at ran
    all_goals try cases ran
    · exact complete
    · exact ops.openEffect _ _ _ holds member begun unstarted role event
  | signal record =>
    dsimp only at ran
    unfold Feature.Propagation.throwSignal at ran
    simp only [bind, Except.bind] at ran
    repeat' split at ran
    all_goals try cases ran
    obtain ⟨fired, same⟩ := fireAll_keeps ops _ _ _ (Feature.Propagation.ownReceivers ctx state _) state holds
      fun item inside => by
        unfold Feature.Propagation.ownReceivers at inside
        obtain ⟨member, signalled⟩ := List.mem_filter.mp (List.mem_mergeSort.mp inside)
        exact ⟨member, Option.isSome_of_any (Bool.and_eq_true_iff.mp signalled).1⟩
    exact ops.complete _ _ _ _ _ (ops.batchIntents _ _ fired) (same ▸ member) begun (throwLeave_unnamed payload)
  | compensation record =>
    dsimp only at ran
    unfold Feature.Propagation.throwCompensation at ran
    split at ran
    · cases ran
    · cases ran
      exact ops.compensate _ _ _ _ _ _ holds member begun begunFrom (throwLeave_unnamed payload) (by rw [named]; rfl)
        ⟨_, thrownAt⟩
  | cancel => cases ran; rw [named]; exact ops.raise _ _ _ complete left begun ⟨state, begunFrom, .inr ⟨_, rfl⟩⟩ fun _ => thrownAt
  | unlisted _ => cases ran

/-- **A Signal throw reaches every open subscription to its Signal in its State of an instance not suspended**: one
address, under `SignalNames.identifier` the thrown `signalRef`, and a queued firing of each open item that waits for it, in
whichever called instance it stands; the throw itself closes and opens none, and fires no receiver of a suspended
instance (`ownReceivers_active`). What a firing then takes is
`Laws.Subscriptions.trigger_takes`'s, and no token moves before the queued firings ran (CIB-LIM-0061). Admission counts
on it where it takes a broadcast to leave no such subscription standing (`Laws.Flow.Taken`). -/
theorem throwSignal_reaches {ctx : Ctx} {payload : EventPayload} {record : SignalThrow} {origin : Origin}
    {occurrence : Occurrence} {state after : State}
    (ran : Feature.Propagation.throwSignal ctx payload record origin occurrence state = .ok after) :
    ∃ address variables,
      (ctx.program.options.signalNames = .identifier → ∃ ref, record.signalRef = some ref ∧ address = .qualified ref) ∧
      after.openItems = state.openItems ∧
      ∀ item ∈ itemList state.openItems, item.kind.view.signal.any (address.matches ·.address) = true →
        state.instanceSuspended item.scope = false →
        Signal.fire item.id (.signal (Feature.Propagation.thrownFiring address variables record.asynchronous)) ∈
          after.batchSignals := by
  unfold Feature.Propagation.throwSignal at ran
  obtain ⟨businessKey, -, ran⟩ := Laws.ok_bind ran
  obtain ⟨variables, -, ran⟩ := Laws.ok_bind ran
  obtain ⟨address, named, ran⟩ := Laws.ok_bind ran
  have queued : ∀ (items : List OpenItem) (s : State) (made : OpenItem → Signal),
      items.foldl (fun state item => state.signal (made item)) s = { s with batchSignals := s.batchSignals ++ items.map made } := by
    intro items
    induction items with
    | nil => exact fun s made => by rw [List.map_nil, List.append_nil]; rfl
    | cons first rest ih =>
      intro s made
      rw [List.foldl_cons, ih, Laws.State.signal_eq]
      simp only [List.map_cons, List.append_assoc, List.singleton_append]
  split at ran
  · cases ran
  · obtain ⟨issuer, -, ran⟩ := Laws.ok_bind ran
    cases ran
    refine ⟨address, variables, fun identified => ?_, by rw [queued, Laws.State.signal_eq], fun item member waits active => ?_⟩
    · unfold Feature.Propagation.thrownAddress at named
      rw [identified] at named
      split at named <;> first | (cases named; done) | skip
      all_goals simp_all
    · rw [queued, Laws.State.signal_eq]
      refine List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨item, ?_, rfl⟩))
      unfold Feature.Propagation.ownReceivers
      exact List.mem_mergeSort.mpr (List.mem_filter.mpr ⟨member, by simp [waits, active]⟩)

/-- **A Signal throw fires no receiver of a suspended instance** (R-31): every item `ownReceivers` returns stands in an
instance not suspended, as CIB's query of a Signal's subscriptions joins an active execution
(`EventSubscription.xml:138-147`). -/
theorem ownReceivers_active {ctx : Ctx} {state : State} {address : SignalAddress} {item : OpenItem}
    (inside : item ∈ Feature.Propagation.ownReceivers ctx state address) : state.instanceSuspended item.scope = false := by
  unfold Feature.Propagation.ownReceivers at inside
  obtain ⟨-, selected⟩ := List.mem_filter.mp (List.mem_mergeSort.mp inside)
  simpa using (Bool.and_eq_true_iff.mp selected).2

/-! ### The search -/

/-- An Escalation's thrower leaves once the search has decided: the occurrence it finds has begun. -/
theorem throwerLeaves_keeps {inv : State → Prop} {ctx : Ctx} (ops : PropagationOps ctx.program inv) {origin : Origin}
    {state : State} (holds : inv state) (thrown : Thrown ctx.program origin state) :
    inv (Feature.Propagation.throwerLeaves ctx origin state) := by
  unfold Feature.Propagation.throwerLeaves
  dsimp only
  cases found : origin.thrower.bind state.occurrence? with
  | none => exact holds
  | some occurrence =>
    cases event : (ctx.program.element? origin.element).bind (·.event?) with
    | none => exact holds
    | some pair =>
      obtain ⟨thrower, named, found⟩ := Option.bind_eq_some_iff.mp found
      obtain ⟨member, same⟩ := Laws.State.occurrence?_some found
      exact ops.complete _ _ _ _ _ holds member
        (thrown (by rw [event]; rfl) occurrence member (by rw [named, same])) (throwLeave_unnamed _)

/-- The leave a raising Activity queues keeps `inv` for a settled host and moves nothing a raise's search reads. -/
theorem raisedLeave_keeps {program : Program} {inv : State → Prop} (ops : PropagationOps program inv) {host : OccurrenceId} {state : State}
    (holds : inv state) (settled : Laws.State.Settled state host) :
    inv (Feature.Propagation.raisedLeave host state) ∧ Steady state (Feature.Propagation.raisedLeave host state) ∧
      (Feature.Propagation.raisedLeave host state).slots.instances = state.slots.instances := by
  unfold Feature.Propagation.raisedLeave
  exact ⟨ops.hostLeave _ _ holds settled, Laws.Step.steady_complete _ _ _ _ _⟩

theorem hostLeaves_keeps {inv : State → Prop} {ctx : Ctx} {hooks : Feature.Propagation.PropagationHooks}
    (ops : PropagationOps ctx.program inv) (search : SearchHooks ctx inv hooks) {origin : Origin}
    {removed : Option ScopeOccurrenceId} {state after : State} (holds : inv state) (settled : HostSettled origin state)
    (ran : Feature.Propagation.hostLeaves hooks ctx origin removed state = .ok after) :
    inv after ∧ Steady state after ∧ after.slots.instances = state.slots.instances := by
  unfold Feature.Propagation.hostLeaves at ran
  split at ran
  · cases ran
    exact ⟨holds, .refl _, rfl⟩
  · rename_i host hosted
    split at ran
    · cases ran
      exact ⟨holds, .refl _, rfl⟩
    obtain ⟨written, wrote, made⟩ := ok_map ran
    subst made
    obtain ⟨kept, steady, instances⟩ := search.mappedErrorOutputs _ _ _ _ holds wrote
    split
    · exact ⟨kept, steady, instances⟩
    · obtain ⟨left, leaving, same⟩ := raisedLeave_keeps ops kept ((settled.steady steady) host hosted)
      exact ⟨left, steady.trans leaving, same.trans instances⟩

theorem catchDecided_keeps {inv : State → Prop} {ctx : Ctx} {hooks : Feature.Propagation.PropagationHooks}
    (ops : PropagationOps ctx.program inv) (search : SearchHooks ctx inv hooks) {origin : Origin}
    {scope : ScopeOccurrenceId} {writes : List (String × Value)} {removed : Option ScopeOccurrenceId}
    {state after : State} (holds : inv state) (settled : HostSettled origin state)
    (ran : Feature.Propagation.catchDecided hooks ctx origin scope writes removed state = .ok after) :
    inv after ∧ Steady state after ∧ after.slots.instances = state.slots.instances := by
  unfold Feature.Propagation.catchDecided at ran
  dsimp only at ran
  split at ran
  · exact hostLeaves_keeps ops search holds settled (by simpa [bind, Except.bind] using ran)
  · obtain ⟨written, wrote, ran⟩ := ok_bind ran
    obtain ⟨kept, steady, instances⟩ := search.writeCaught _ _ _ _ holds wrote
    obtain ⟨left, more, moreInstances⟩ := hostLeaves_keeps ops search kept (settled.steady steady) ran
    exact ⟨left, steady.trans more, moreInstances.trans instances⟩

theorem passCallOutputs_keeps {inv : State → Prop} {ctx : Ctx} {hooks : Feature.Propagation.PropagationHooks}
    (search : SearchHooks ctx inv hooks) {origin : Origin} {catches : Bool} {occurrence : ScopeOccurrence}
    {state after : State} (holds : inv state) (present : occurrence ∈ state.scopes)
    (ran : Feature.Propagation.passCallOutputs hooks ctx origin catches occurrence state = .ok after) :
    inv after ∧ Steady state after ∧ after.slots.instances = state.slots.instances := by
  unfold Feature.Propagation.passCallOutputs at ran
  repeat' split at ran
  all_goals first | (simp at ran; done) | (cases ran; exact ⟨holds, .refl _, rfl⟩) |
    exact search.callOutputs _ _ _ holds present ran

theorem exhausted_keeps {inv : State → Prop} {ctx : Ctx} {hooks : Feature.Propagation.PropagationHooks}
    (ops : PropagationOps ctx.program inv) (search : SearchHooks ctx inv hooks) {raised : Raised} {origin : Origin}
    {handler : Option ScopeOccurrenceId} {state after : State} (holds : inv state) (settled : HostSettled origin state)
    (thrown : Thrown ctx.program origin state)
    (ran : Feature.Propagation.exhausted hooks ctx raised origin handler state = .ok after) : inv after := by
  unfold Feature.Propagation.exhausted at ran
  split at ran
  · obtain ⟨left, leaves, ran⟩ := ok_bind ran
    obtain ⟨related, -, ran⟩ := ok_bind ran
    cases ran
    exact ops.endInstance _ _ _ (hostLeaves_keeps ops search holds settled leaves).1 (by simp)
  · unfold Feature.Propagation.unhandledError at ran
    split at ran
    · obtain ⟨left, leaves, made⟩ := ok_map ran
      subst made
      exact ops.endInstance _ _ _ (hostLeaves_keeps ops search holds settled leaves).1 (by simp)
    · obtain ⟨left, leaves, ran⟩ := ok_bind ran
      split at ran
      · simp at ran
      · split at ran
        · cases ran
          exact (hostLeaves_keeps ops search holds settled leaves).1
        · simp at ran
  · obtain ⟨left, leaves, made⟩ := ok_map ran
    subst made
    obtain ⟨kept, steady, -⟩ := hostLeaves_keeps ops search holds settled leaves
    exact throwerLeaves_keeps ops kept (thrown.steady steady.occurrences)
  · simp at ran

/-- An Error whose search stops at a compensation handler's context writes what its host leaves, queueing no leave for a
host the ending instance removes, and then queues the failed end of the instance, naming what `hooks.handlerFailed` reads of the state the search stopped in. -/
theorem exhausted_handler {ctx : Ctx} {hooks : Feature.Propagation.PropagationHooks} {code : String} {message : Option String}
    {origin : Origin} {handler : ScopeOccurrenceId} {state after : State}
    (ran : Feature.Propagation.exhausted hooks ctx (.error code message) origin (some handler) state = .ok after) :
    ∃ left related, Feature.Propagation.hostLeaves hooks ctx origin (some State.root) state = .ok left ∧
      hooks.handlerFailed ctx handler origin state = .ok related ∧
      after = left.signal (.endInstance .failed (some
        { code, message, occurrence := Feature.Propagation.throwerRef left origin, related })) := by
  unfold Feature.Propagation.exhausted at ran
  obtain ⟨left, leaves, ran⟩ := ok_bind ran
  obtain ⟨related, named, ran⟩ := ok_bind ran
  cases ran
  exact ⟨left, related, leaves, named, rfl⟩

/-- The scope occurrence a caught Cancel rolls back stands. -/
theorem cancelledScope_stands {origin : Origin} {occurrence : ScopeOccurrence} {state : State}
    (present : occurrence ∈ state.scopes) :
    ∃ entry ∈ state.scopes, entry.id = Feature.Propagation.cancelledScope origin occurrence state := by
  unfold Feature.Propagation.cancelledScope
  suffices walk : ∀ fuel current, ∃ entry ∈ state.scopes,
      entry.id = Feature.Propagation.cancelledScope.nearest occurrence state fuel current from walk _ _
  intro fuel
  induction fuel with
  | zero => intro current; exact ⟨occurrence, present, by simp [Feature.Propagation.cancelledScope.nearest]⟩
  | succ fuel ih =>
    intro current
    unfold Feature.Propagation.cancelledScope.nearest
    split
    · exact ⟨occurrence, present, rfl⟩
    · rename_i entry found
      split
      · exact ⟨entry, (Laws.State.scopeOf?_some found).1, rfl⟩
      · cases parent : entry.parent with
        | none => exact ⟨occurrence, present, rfl⟩
        | some outer => simpa using ih outer

theorem interruptedOutputs_keeps {inv : State → Prop} {ctx : Ctx} (ops : PropagationOps ctx.program inv)
    {occurrence : ScopeOccurrence} {parent : ScopeOccurrenceId} {state after : State} (holds : inv state)
    (ran : Feature.Propagation.interruptedOutputs ctx occurrence parent state = .ok after) :
    inv after ∧ after.scopes = state.scopes := by
  unfold Feature.Propagation.interruptedOutputs at ran
  dsimp only at ran
  repeat' split at ran
  all_goals first | (cases ran; exact ⟨holds, rfl⟩) | skip
  all_goals
    obtain ⟨outputs, _, made⟩ := ok_map ran
    subst made
    exact ⟨ops.write _ _ _ _ holds, (ops.signalFrame _ _).1⟩

/-- An Error exit's detour records the catch it was taken at (R-22): the compensation it queues resumes by re-raising
toward `catcher` and `element`, the scope occurrence and the catcher the search decided at, which a re-raise is offered
alone (`decidedOnly_decided`), so every detour of one throw records the catch its first search decided. -/
theorem exitDetour_records {ctx : Ctx} {hooks : Feature.Propagation.PropagationHooks} {raised : Raised}
    {origin : Origin} {catcher : ScopeOccurrenceId} {element : ElementId} {inclusive : Bool} {state after : State}
    (ran : Feature.Propagation.exitDetour hooks ctx raised origin catcher element inclusive state = some after) :
    ∃ code message, raised = .error code message ∧ ∃ level owner,
      ((hooks.dropRuns ctx level state).withdrawHeld level).exitOwner? level = some owner ∧
      after = ((hooks.dropRuns ctx level state).withdrawHeld level).failExit ctx.positionLe level owner code message
        { scope := catcher, element } := by
  unfold Feature.Propagation.exitDetour at ran
  split at ran
  · simp at ran
  · split at ran
    · obtain ⟨level, -, ran⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨owner, found, made⟩ := Option.map_eq_some_iff.mp ran
      exact ⟨_, _, rfl, level, owner, found, made.symm⟩
    all_goals simp at ran

/-- An Error exit takes a detour under one profile value alone. -/
theorem exitDetour_option {ctx : Ctx} {hooks : Feature.Propagation.PropagationHooks} {raised : Raised}
    {origin : Origin} {catcher : ScopeOccurrenceId} {element : ElementId} {inclusive : Bool} {state after : State}
    (ran : Feature.Propagation.exitDetour hooks ctx raised origin catcher element inclusive state = some after) :
    ctx.program.options.errorExitCompensation = .compensatesContained := by
  unfold Feature.Propagation.exitDetour at ran
  split at ran
  · simp at ran
  · assumption

/-- An Error exit's detour keeps what Propagation's operations keep, its catcher standing. -/
theorem exitDetour_keeps {inv : State → Prop} {ctx : Ctx} {hooks : Feature.Propagation.PropagationHooks}
    (ops : PropagationOps ctx.program inv) (search : SearchHooks ctx inv hooks) {raised : Raised} {origin : Origin}
    {catcher : ScopeOccurrenceId} {element : ElementId} {inclusive : Bool} {state after : State} (holds : inv state)
    (standing : catcher ∈ Laws.State.scopeIds state)
    (ran : Feature.Propagation.exitDetour hooks ctx raised origin catcher element inclusive state = some after) :
    inv after := by
  have compensates := exitDetour_option ran
  obtain ⟨code, message, -, records⟩ := exitDetour_records ran
  obtain ⟨level, owner, found, rfl⟩ := records
  obtain ⟨dropped, steady, -⟩ := search.dropRuns level state holds
  have steady := steady.trans (Laws.State.withdrawHeld_steady _ level)
  exact ops.failScope _ _ _ _ _ _ _ (ops.withdrawHeld _ level dropped) found
    (by simp only [Laws.State.scopeIds, steady.scopes] at standing ⊢; exact standing) compensates

/-- `Feature.Propagation.standCaught` keeps `inv`: the job stands only in a scope occurrence that stands. -/
theorem standCaught_keeps {inv : State → Prop} {ctx : Ctx} {hooks : Feature.Propagation.PropagationHooks}
    (search : SearchHooks ctx inv hooks) {boundary : Boundary} {scope : ScopeOccurrenceId} {state after : State}
    (holds : inv state) (ran : Feature.Propagation.standCaught hooks ctx boundary scope state = .ok after) : inv after := by
  unfold Feature.Propagation.standCaught at ran
  split at ran
  · rename_i standing
    obtain ⟨entry, found⟩ := Option.isSome_iff_exists.mp (by rwa [Laws.State.stands_eq] at standing)
    exact search.standBefore _ _ _ _ holds
      ⟨entry, (Laws.State.scopeOf?_some found).1, (Laws.State.scopeOf?_some found).2⟩ ran
  · cases ran

/-- `Feature.Propagation.uncarried` commits what its outcome commits, carrying nothing to a begin. -/
theorem uncarried_ok {outcome : Outcome} {after : State} {carried : Bool}
    (ran : Feature.Propagation.uncarried outcome = .ok (after, carried)) : outcome = .ok after ∧ carried = false := by
  unfold Feature.Propagation.uncarried at ran
  cases outcome <;> simp_all [Except.map]

/-- `Feature.Propagation.uncarried` fails exactly as its outcome fails. -/
theorem uncarried_error {outcome : Outcome} {failure : Failure}
    (ran : Feature.Propagation.uncarried outcome = .error failure) : outcome = .error failure := by
  unfold Feature.Propagation.uncarried at ran
  cases outcome <;> simp_all [Except.map]

/-- `Feature.Propagation.cancelHost` keeps `inv`. -/
theorem cancelHost_keeps {inv : State → Prop} {program : Program} (ops : PropagationOps program inv)
    {host : Option OccurrenceId} {state : State} (holds : inv state) : inv (Feature.Propagation.cancelHost host state) := by
  unfold Feature.Propagation.cancelHost
  split
  · exact ops.cancel _ _ holds
  · exact holds

theorem leaveOccurrence_keeps {inv : State → Prop} {ctx : Ctx} {hooks : Feature.Propagation.PropagationHooks}
    (ops : PropagationOps ctx.program inv) (search : SearchHooks ctx inv hooks) {raised : Raised} {origin : Origin}
    {occurrence : ScopeOccurrence} {parent : ScopeOccurrenceId} {boundary : Boundary} {writes : List (String × Value)}
    {base state after : State} {carried : Bool} (holds : inv state) (settled : HostSettled origin state)
    (thrown : Thrown ctx.program origin state) (popped : Popped inv (.raise raised origin) base) (steady : Steady base state)
    (standing : origin.scope ∈ Laws.State.scopeIds base) (present : occurrence ∈ state.scopes)
    (attached : ∃ element, occurrence.element = some element ∧ occurrence.parent = some parent ∧
      boundary ∈ Feature.Propagation.boundariesOf ctx element)
    (searched : ∃ searched, inv searched ∧ searched.scopes = state.scopes ∧ scopeRole searched occurrence.id = .ordinary)
    (ran : Feature.Propagation.leaveOccurrence hooks ctx raised origin occurrence parent boundary writes state =
      .ok (after, carried)) :
    inv after := by
  obtain ⟨element, named, parented, member⟩ := attached
  have bounded := boundariesOf_boundaryOf member
  have offers : OffersBoundary ctx.program inv state occurrence boundary.id :=
    have ⟨envelope, found, inside⟩ := boundariesOf_envelope member
    ⟨⟨element, envelope, named, found, boundary, inside, rfl⟩, searched⟩
  obtain ⟨linked, listed⟩ := boundariesOf_sourced member
  have entered : ∀ t, occurrence ∈ t.scopes → Laws.Flow.Anchored inv ctx.program t boundary.id parent :=
    fun _ inside => ⟨element, linked, .inl (.inr (.inl ⟨occurrence, inside, named, .inl parented⟩))⟩
  have flows : ∀ selected, Leave.flows boundary.outgoing = .flows selected → ∀ flow ∈ selected,
      Laws.Flow.Lists ctx.program boundary.id flow := fun _ same flow inside => by cases same; exact listed flow inside
  unfold Feature.Propagation.leaveOccurrence at ran
  split at ran
  · rename_i cancels
    split at ran
    · cases ran
    cases ran
    obtain ⟨entry, inside, same⟩ := cancelledScope_stands (origin := origin) present
    repeat' split
    all_goals first
      | exact ops.rollBack _ _ _ _ _ _ _ _ holds ⟨entry, inside, same⟩ ⟨occurrence, present, parented, rfl, offers⟩ bounded
          ⟨base, raised, origin, state, popped, standing, cancels, steady, .inl rfl, rfl⟩ (entered _ present) flows
      | exact ops.rollBack _ _ _ _ _ _ _ _ (ops.disarm _ _ holds).1 ⟨entry, (ops.disarm _ _ holds).2 ▸ inside, same⟩
          ⟨occurrence, (ops.disarm _ _ holds).2 ▸ present, parented, rfl, offers.scopes (ops.disarm _ _ holds).2⟩
          bounded ⟨base, raised, origin, state, popped, standing, cancels, steady, .inr ⟨_, rfl⟩, rfl⟩
          (entered _ ((ops.disarm _ _ holds).2 ▸ present)) flows
  · split at ran
    · split at ran
      · rename_i detoured detour
        cases ran
        exact exitDetour_keeps ops search holds (List.mem_map.mpr ⟨occurrence, present, rfl⟩) detour
      obtain ⟨dropped, steady, -⟩ := search.dropRuns occurrence.id state holds
      have steady := steady.trans (Laws.State.withdrawHeld_steady _ occurrence.id)
      have dropped := ops.withdrawHeld _ occurrence.id dropped
      obtain ⟨decided, decision, ran⟩ := ok_bind ran
      obtain ⟨kept, decidedSteady, -⟩ := catchDecided_keeps ops search dropped (settled.steady steady) decision
      split at ran
      · obtain ⟨outputs, out, ran⟩ := ok_bind (uncarried_ok ran).1
        exact standCaught_keeps search (cancelHost_keeps ops (interruptedOutputs_keeps ops kept out).1) ran
      obtain ⟨outputs, out, made⟩ := ok_map ran
      cases made
      obtain ⟨written, scopes⟩ := interruptedOutputs_keeps ops kept out
      exact (boundaryFire_keeps ops _ _ _ _ _ (ops.carry _ origin.offers written) bounded (entered _ (by
        rw [(carryUnoffered_steady _ _).scopes, scopes, decidedSteady.scopes, steady.scopes]; exact present)) listed).1
    · obtain ⟨decided, decision, ran⟩ := ok_bind ran
      obtain ⟨kept, steady, -⟩ := catchDecided_keeps ops search holds settled decision
      split at ran
      · exact standCaught_keeps search (throwerLeaves_keeps ops kept (thrown.steady steady.occurrences)) (uncarried_ok ran).1
      cases ran
      obtain ⟨fired, same⟩ := boundaryFire_keeps ops boundary occurrence.occurrence parent [] _ kept bounded
        (entered _ (steady.scopes ▸ present)) listed
      exact throwerLeaves_keeps ops fired (thrown.steady (same.trans steady.occurrences))

theorem contextFires_keeps {inv : State → Prop} {ctx : Ctx} {hooks : Feature.Propagation.PropagationHooks}
    (ops : PropagationOps ctx.program inv) (search : SearchHooks ctx inv hooks) {origin : Origin}
    {scope : ScopeOccurrenceId} {boundary : Boundary} {writes : List (String × Value)} {subject : ElementId}
    {state after : State} {carried : Bool} (holds : inv state)
    (settled : HostSettled origin state) (thrown : Thrown ctx.program origin state)
    (member : boundary ∈ Feature.Propagation.boundariesOf ctx subject) (stands : ∃ entry ∈ state.scopes, entry.id = scope)
    (declared : ∃ child ∈ state.childrenOf ctx.program scope, child.header.id = subject)
    (ran : Feature.Propagation.contextFires hooks ctx origin scope boundary writes state = .ok (after, carried)) :
    inv after := by
  unfold Feature.Propagation.contextFires at ran
  obtain ⟨decided, decision, ran⟩ := ok_bind ran
  obtain ⟨kept, steady, instances⟩ := catchDecided_keeps ops search holds settled decision
  split at ran
  · exact standCaught_keeps search (throwerLeaves_keeps ops kept (thrown.steady steady.occurrences)) (uncarried_ok ran).1
  cases ran
  obtain ⟨linked, listed⟩ := boundariesOf_sourced member
  have anchored : Laws.Flow.Anchored inv ctx.program decided boundary.id scope :=
    Laws.Flow.Anchored.held holds steady.grows (fun _ inside => steady.scopes ▸ inside)
      (fun _ _ inside => instances ▸ inside) linked (.inl (.inr (.inr (.inl ⟨stands, declared⟩))))
  obtain ⟨fired, same⟩ := boundaryFire_keeps ops boundary none scope [] _ kept (boundariesOf_boundaryOf member) anchored listed
  exact throwerLeaves_keeps ops fired (thrown.steady (same.trans steady.occurrences))

/-! ### A caught boundary's job stands where the catch decided (R-37)

`Feature.Propagation.standCaught` fails as `boundary-scope-gone` only where the scope occurrence it stands the job in
is gone. Every stage of a catch before it keeps the scope occurrences (`Steady`), so at the two catches of a search,
which hand it a scope occurrence that stands, the failure is an earlier stage's or the job's own. A raising host's own
boundary (`Feature.Propagation.raise`) stands its job in the raise's scope occurrence, which no state fact places. -/

/-- `standCaught` in a keyed state with the scope occurrences of one where its scope occurrence stands fails as
`boundary-scope-gone` only as the job does. -/
theorem standCaught_stands {ctx : Ctx} {hooks : Feature.Propagation.PropagationHooks} {boundary : Boundary}
    {scope : ScopeOccurrenceId} {s t : State} (keyed : Laws.State.ScopesKeyed t.scopeMap) (same : t.scopes = s.scopes)
    (present : scope ∈ Laws.State.scopeIds s)
    (gone : Feature.Propagation.standCaught hooks ctx boundary scope t =
      .error (.semanticFailure .invariant "boundary-scope-gone")) :
    hooks.standBefore ctx boundary.id none scope t = .error (.semanticFailure .invariant "boundary-scope-gone") := by
  obtain ⟨entry, inside, rfl⟩ := List.mem_map.mp present
  unfold Feature.Propagation.standCaught at gone
  simpa only [Laws.State.stands_of_mem keyed (same ▸ inside), ↓reduceIte] using gone

theorem throwerLeaves_scopeMap (ctx : Ctx) (origin : Origin) (state : State) :
    (Feature.Propagation.throwerLeaves ctx origin state).scopeMap = state.scopeMap := by
  unfold Feature.Propagation.throwerLeaves; dsimp only; split <;> simp [Laws.State.signal_eq]

theorem cancelHost_scopeMap (host : Option OccurrenceId) (state : State) :
    (Feature.Propagation.cancelHost host state).scopeMap = state.scopeMap := by
  unfold Feature.Propagation.cancelHost; split <;> simp [Laws.State.signal_eq]

/-- **A boundary's catch never fails as `boundary-scope-gone`** (R-37, `Feature.Propagation.leaveOccurrence`): the
host's parent, which stands, still stands once the catch's writes, the host's leave, its outputs and its cancellation
ran, so the failure is theirs or the job's. -/
theorem leaveOccurrence_stands {inv : State → Prop} {ctx : Ctx} {hooks : Feature.Propagation.PropagationHooks}
    (ops : PropagationOps ctx.program inv) (search : SearchHooks ctx inv hooks)
    (keyed : ∀ s, inv s → Laws.State.ScopesKeyed s.scopeMap) {raised : Raised} {origin : Origin}
    {occurrence : ScopeOccurrence} {parent : ScopeOccurrenceId} {boundary : Boundary} {writes : List (String × Value)}
    {state : State} (holds : inv state) (settled : HostSettled origin state) (standing : parent ∈ Laws.State.scopeIds state)
    (gone : Feature.Propagation.leaveOccurrence hooks ctx raised origin occurrence parent boundary writes state =
      .error (.semanticFailure .invariant "boundary-scope-gone")) :
    (∃ host removed s, Feature.Propagation.catchDecided hooks ctx origin host writes removed s =
      .error (.semanticFailure .invariant "boundary-scope-gone")) ∨
    (∃ s, Feature.Propagation.interruptedOutputs ctx occurrence parent s =
      .error (.semanticFailure .invariant "boundary-scope-gone")) ∨
    ∃ s, hooks.standBefore ctx boundary.id none parent s = .error (.semanticFailure .invariant "boundary-scope-gone") := by
  unfold Feature.Propagation.leaveOccurrence at gone
  split at gone
  · split at gone <;> simp at gone
  split at gone
  · split at gone
    · simp at gone
    dsimp only at gone
    obtain ⟨dropped, steady, -⟩ := search.dropRuns occurrence.id state holds
    have steady := steady.trans (Laws.State.withdrawHeld_steady _ occurrence.id)
    have dropped := ops.withdrawHeld _ occurrence.id dropped
    cases decision : Feature.Propagation.catchDecided hooks ctx origin _ writes (some occurrence.id)
        ((hooks.dropRuns ctx occurrence.id state).withdrawHeld occurrence.id) with
    | error e => rw [decision] at gone; cases gone; exact .inl ⟨_, _, _, decision⟩
    | ok decided =>
      rw [decision] at gone
      obtain ⟨kept, decidedSteady, -⟩ := catchDecided_keeps ops search dropped (settled.steady steady) decision
      simp only [bind, Except.bind] at gone
      cases out : Feature.Propagation.interruptedOutputs ctx occurrence parent decided with
      | error e => rw [out] at gone; split at gone <;> cases gone <;> exact .inr (.inl ⟨_, out⟩)
      | ok written =>
        rw [out] at gone
        split at gone
        · obtain ⟨written, scopes⟩ := interruptedOutputs_keeps ops kept out
          refine .inr (.inr ⟨_, standCaught_stands (s := state) (by rw [cancelHost_scopeMap]; exact keyed _ written)
            ?_ standing (uncarried_error gone)⟩)
          rw [Laws.State.scopes_eq, cancelHost_scopeMap, ← Laws.State.scopes_eq, scopes, decidedSteady.scopes,
            steady.scopes]
        · simp [Except.map] at gone
  · cases decision : Feature.Propagation.catchDecided hooks ctx origin parent writes none state with
    | error e => rw [decision] at gone; cases gone; exact .inl ⟨_, _, _, decision⟩
    | ok decided =>
      rw [decision] at gone
      obtain ⟨kept, steady, -⟩ := catchDecided_keeps ops search holds settled decision
      simp only [bind, Except.bind] at gone
      split at gone
      · refine .inr (.inr ⟨_, standCaught_stands (s := state) (by rw [throwerLeaves_scopeMap]; exact keyed _ kept) ?_
          standing (uncarried_error gone)⟩)
        rw [Laws.State.scopes_eq, throwerLeaves_scopeMap, ← Laws.State.scopes_eq, steady.scopes]
      · simp at gone

/-- **A compensated subject's boundary caught at its handler's context never fails as `boundary-scope-gone`** (R-37,
`Feature.Propagation.contextFires`): the scope occurrence holding the subject's record, which stands
(`contextCatcher_some`), still stands once the catch's writes and the host's leave ran. -/
theorem contextFires_stands {inv : State → Prop} {ctx : Ctx} {hooks : Feature.Propagation.PropagationHooks}
    (ops : PropagationOps ctx.program inv) (search : SearchHooks ctx inv hooks)
    (keyed : ∀ s, inv s → Laws.State.ScopesKeyed s.scopeMap) {origin : Origin} {scope : ScopeOccurrenceId}
    {boundary : Boundary} {writes : List (String × Value)} {state : State} (holds : inv state)
    (settled : HostSettled origin state) (stands : ∃ entry ∈ state.scopes, entry.id = scope)
    (gone : Feature.Propagation.contextFires hooks ctx origin scope boundary writes state =
      .error (.semanticFailure .invariant "boundary-scope-gone")) :
    (∃ s, Feature.Propagation.catchDecided hooks ctx origin scope writes none s =
      .error (.semanticFailure .invariant "boundary-scope-gone")) ∨
    ∃ s, hooks.standBefore ctx boundary.id none scope s = .error (.semanticFailure .invariant "boundary-scope-gone") := by
  obtain ⟨entry, inside, rfl⟩ := stands
  unfold Feature.Propagation.contextFires at gone
  cases decision : Feature.Propagation.catchDecided hooks ctx origin entry.id writes none state with
  | error e => rw [decision] at gone; cases gone; exact .inl ⟨_, decision⟩
  | ok decided =>
    rw [decision] at gone
    obtain ⟨kept, steady, -⟩ := catchDecided_keeps ops search holds settled decision
    simp only [bind, Except.bind] at gone
    split at gone
    · refine .inr ⟨_, standCaught_stands (s := state) (by rw [throwerLeaves_scopeMap]; exact keyed _ kept) ?_
        (List.mem_map_of_mem inside) (uncarried_error gone)⟩
      rw [Laws.State.scopes_eq, throwerLeaves_scopeMap, ← Laws.State.scopes_eq, steady.scopes]
    · simp at gone

theorem searchScopes_keeps {inv : State → Prop} {ctx : Ctx} {hooks : Feature.Propagation.PropagationHooks}
    (ops : PropagationOps ctx.program inv) (search : SearchHooks ctx inv hooks) {raised : Raised} {origin : Origin}
    {base : State} {carried : Bool} (popped : Popped inv (.raise raised origin) base) :
    ∀ fuel jumped current (state after : State), inv state → HostSettled origin state → Thrown ctx.program origin state →
      Steady base state → (current = some origin.scope ∨ origin.scope ∈ Laws.State.scopeIds base) →
      Feature.Propagation.searchScopes hooks ctx raised origin state fuel jumped current = .ok (after, carried) → inv after
  | 0, _, _, _, _, holds, settled, thrown, _, _, ran => exhausted_keeps ops search holds settled thrown (uncarried_ok (by
      simpa [Feature.Propagation.searchScopes] using ran)).1
  | _ + 1, _, none, _, _, holds, settled, thrown, _, _, ran => exhausted_keeps ops search holds settled thrown
      (uncarried_ok (by simpa [Feature.Propagation.searchScopes] using ran)).1
  | fuel + 1, jumped, some current, state, after, holds, settled, thrown, walked, reached, ran => by
    unfold Feature.Propagation.searchScopes at ran
    split at ran
    · simp at ran
    · rename_i occurrence found
      have present := (Laws.State.scopeOf?_some found).1
      have standing : origin.scope ∈ Laws.State.scopeIds base := by
        rcases reached with same | standing
        · have named : occurrence.id = current := (Laws.State.scopeOf?_some found).2
          rw [← Option.some.inj same, ← named]
          exact List.mem_map.mpr ⟨occurrence, walked.scopes ▸ present, rfl⟩
        · exact standing
      dsimp only at ran
      split at ran
      · split at ran
        · exact exhausted_keeps ops search holds settled thrown (uncarried_ok ran).1
        · split at ran
          · simp at ran
          · obtain ⟨caught, catcher, ran⟩ := ok_bind ran
            cases caught with
            | some fired =>
              obtain ⟨boundary, writes⟩ := fired
              obtain ⟨member, -, -, placed⟩ := contextCatcher_some catcher
              exact contextFires_keeps ops search holds settled thrown member placed.1 placed.2.1 ran
            | none => exact searchScopes_keeps ops search popped fuel _ _ _ _ holds settled thrown walked (.inr standing) ran
      · obtain ⟨passed, pass, ran⟩ := ok_bind ran
        obtain ⟨kept, steady, passedInstances⟩ := passCallOutputs_keeps search holds present pass
        split at ran
        · rename_i element start interrupting writes handled
          cases detourCase : (if interrupting then Feature.Propagation.exitDetour hooks ctx raised origin occurrence.id element
              false passed else none) with
          | some detoured =>
            simp only [detourCase] at ran
            cases ran
            split at detourCase
            · exact exitDetour_keeps ops search kept (List.mem_map.mpr ⟨occurrence, steady.scopes ▸ present, rfl⟩)
                detourCase
            · cases detourCase
          | none =>
          simp only [detourCase] at ran
          have dropped : inv (if interrupting then (hooks.dropRuns ctx occurrence.id passed).withdrawHeld occurrence.id else passed) ∧
              Steady passed (if interrupting then (hooks.dropRuns ctx occurrence.id passed).withdrawHeld occurrence.id else passed) ∧
              (if interrupting then (hooks.dropRuns ctx occurrence.id passed).withdrawHeld occurrence.id else passed).slots.instances =
                passed.slots.instances := by
            split
            · obtain ⟨kept, steady, instances⟩ := search.dropRuns occurrence.id _ kept
              exact ⟨ops.withdrawHeld _ _ kept, steady.trans (Laws.State.withdrawHeld_steady _ _),
                (Laws.State.withdrawHeld_instances _ _).trans instances⟩
            · exact ⟨kept, .refl _, rfl⟩
          obtain ⟨decided, decision, ran⟩ := ok_bind ran
          obtain ⟨decidedKept, decidedSteady, decidedInstances⟩ :=
            catchDecided_keeps ops search dropped.1 (settled.steady (steady.trans dropped.2.1)) decision
          cases ran
          obtain ⟨carriedKept, carriedSteady, carriedInstances⟩ := carriedIf_keeps ops interrupting origin.offers decidedKept
          have chain := ((steady.trans dropped.2.1).trans decidedSteady).trans carriedSteady
          have instances := ((carriedInstances.trans decidedInstances).trans dropped.2.2).trans passedInstances
          have anchored := Laws.Flow.Anchored.held holds chain.grows (fun _ inside => chain.scopes ▸ inside)
              (fun _ _ inside => instances ▸ inside) (.inl rfl) (.inl (.inr (.inr (.inl
                ⟨⟨occurrence, present, rfl⟩, levelCandidates_children (decidedOnly_mem (best?_mem handled))⟩))))
          cases interrupting
          · exact throwerLeaves_keeps ops (ops.begin _ _ _ _ _ carriedKept ⟨occurrence, chain.scopes ▸ present, rfl⟩ anchored)
              (thrown.steady ((ops.signalOccurrences _ _).trans chain.occurrences))
          · exact ops.begin _ _ _ _ _ carriedKept ⟨occurrence, chain.scopes ▸ present, rfl⟩ anchored
        · have inside := decidedOnly_mem (best?_mem ‹Feature.Propagation.best? _ _ _ _ = some _›)
          refine leaveOccurrence_keeps ops search kept (settled.steady steady) (thrown.steady steady.occurrences) popped
            (walked.trans steady) standing (steady.scopes ▸ present) ?_ ⟨state, holds, steady.scopes.symm, ?_⟩ ran
          · split at inside
            · split at inside
              · simp at inside
              · exact ⟨_, by assumption, by assumption, inside⟩
            · simp at inside
          -- The search offers a boundary only where it found no loop's instance, past its handler-context case.
          · split at inside
            · split at inside
              · simp at inside
              · cases role : scopeRole state occurrence.id <;> simp_all
            · simp at inside
        · exact searchScopes_keeps ops search popped fuel _ _ _ _ kept (settled.steady steady)
            (thrown.steady steady.occurrences) (walked.trans steady) (.inr standing) ran

/-- The search starts at the raise's scope occurrence, or, from a Scope's own scope occurrence (`ownStart?`), while that
raise's scope occurrence stands. -/
theorem ownStart_reached (ctx : Ctx) (origin : Origin) (state : State) :
    some ((Feature.Propagation.ownStart? ctx origin state).getD origin.scope) = some origin.scope ∨
      origin.scope ∈ Laws.State.scopeIds state := by
  cases start : Feature.Propagation.ownStart? ctx origin state with
  | none => exact .inl rfl
  | some own =>
    unfold Feature.Propagation.ownStart? at start
    split at start
    · cases start
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at start
    obtain ⟨_, _, rest⟩ := start
    obtain ⟨_, _, rest⟩ := rest
    obtain ⟨entry, found, _⟩ := rest
    have ⟨inside, named⟩ := Laws.State.scopeOf?_some found
    exact .inr (List.mem_map.mpr ⟨entry, inside, named⟩)

/-- **An Error exit's re-raise searches from its own scope occurrence alone**: a raise whose catch its throw decided
(`Origin.decided`) never starts inside the Scope that raises it, whose level the Error left; only a listener raise,
which carries no decided catch, does (D3). -/
theorem ownStart?_decided {ctx : Ctx} {origin : Origin} {state : State} (decided : origin.decided.isSome) :
    Feature.Propagation.ownStart? ctx origin state = none := by
  unfold Feature.Propagation.ownStart?
  split
  · rfl
  · rename_i none_
    rw [none_] at decided
    cases decided

/-- `Hooks.raise`: a raise from a host one of whose boundaries catches it fires that boundary, or stands its job where
the boundary is marked `asyncBefore` (R-37), after the host's Error-path writes and its leave, and the host ran as no
instance of its loop, whose boundaries are its body's; any other raise searches outward from its scope occurrence. -/
theorem raise_spec {hooks : Feature.Propagation.PropagationHooks} {ctx : Ctx} {raised : Raised} {origin : Origin}
    {state after : State} {carried : Bool} (ran : Feature.Propagation.raise hooks ctx raised origin state = .ok (after, carried)) :
    (∃ boundary writes host left, (origin.host = some host ∧ boundary ∈ Feature.Propagation.boundariesOf ctx origin.element ∧
        runsAsInstance state origin.element origin.scope = false) ∧
      hooks.mappedErrorOutputs ctx origin (lastWrites writes) state = .ok left ∧
      (after = boundary.fire none none origin.scope [] (left.carryUnoffered origin.offers).2
          (Feature.Propagation.raisedLeave host (left.carryUnoffered origin.offers).1) ∨
        Feature.Propagation.standCaught hooks ctx boundary origin.scope (Feature.Propagation.raisedLeave host left) =
          .ok after)) ∨
    Feature.Propagation.searchScopes hooks ctx raised origin state (state.scopeMap.size + 1) none
      (some ((Feature.Propagation.ownStart? ctx origin state).getD origin.scope)) = .ok (after, carried) := by
  unfold Feature.Propagation.raise at ran
  dsimp only at ran
  split at ran
  · have inside := decidedOnly_mem (best?_mem ‹Feature.Propagation.best? _ _ _ _ = some _›)
    split at inside
    · simp at inside
    · have ordinary := (Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr ‹¬ _›)).1
      split at ran
      · obtain ⟨left, leaves, ran⟩ := ok_bind (uncarried_ok ran).1
        exact .inl ⟨_, _, _, left, ⟨‹origin.host = some _›, inside, ordinary⟩, leaves, .inr ran⟩
      · obtain ⟨left, leaves, made⟩ := ok_map ran
        exact .inl ⟨_, _, _, left, ⟨‹origin.host = some _›, inside, ordinary⟩, leaves, .inl (Prod.mk.inj made).1⟩
  · exact .inr ran

/-! ## Cancellation

The cancellation lane's (P3) share: what a Terminate End's arrival does, from which
`Kernel.Proofs.Cancellation.Registered` proves `Laws.Scopes.TerminateClears` of the registered hooks. -/

/-- A Terminate End's arrival clears its scope occurrence, keeping its own occurrence, then completes it on no flow and,
where that ends the instance, ends it terminated. -/
theorem arriveThrow_terminate (ctx : Ctx) (header : Header) (payload : EventPayload) (occurrence : Occurrence)
    (state : State) : Feature.Propagation.arriveThrow ctx header payload .terminate occurrence state =
      let left := (state.clearInside ctx.positionLe occurrence.scope [occurrence.id]).signal
        (.complete occurrence.id (.flows []) (.values []) .outward)
      .ok (if ctx.endsInstance occurrence.scope then left.signal (.endInstance .terminated none) else left) := by
  unfold Feature.Propagation.arriveThrow
  rfl

/-! ## Cancel and the failure of a compensation handler

The compensation lane's (P5) share: what a Cancel End's arrival and the raise it queues do, and where a raise's search
stops at a compensation handler's context, from which the lane proves the Cancel and failure statements of
`Kernel.Proofs.Compensation` for the registered hooks. Before a search decides at a scope occurrence it has passed the
Call outputs of every called root on its way (`passCallOutputs`); these lemmas name what those passes keep by a `motive`
the caller chooses (`PassesKeep`), and read the state operations whose bodies only `Kernel.Laws.State` opens through
`RaiseFacts`. -/

/-- Every Call output pass moves nothing a raise reads (`Laws.State.Steady`) and keeps `motive` of a state it holds
of. -/
def PassesKeep (ctx : Ctx) (hooks : Feature.Propagation.PropagationHooks) (motive : State → Prop) : Prop :=
  ∀ root state after, hooks.callOutputs ctx root state = .ok after → Steady state after ∧ (motive state → motive after)

theorem passCallOutputs_motive {ctx : Ctx} {hooks : Feature.Propagation.PropagationHooks} {motive : State → Prop}
    (passes : PassesKeep ctx hooks motive) {origin : Origin} {catches : Bool} {occurrence : ScopeOccurrence}
    {state after : State} (ran : Feature.Propagation.passCallOutputs hooks ctx origin catches occurrence state = .ok after) :
    Steady state after ∧ (motive state → motive after) := by
  unfold Feature.Propagation.passCallOutputs at ran
  repeat' split at ran
  all_goals first | (simp at ran; done) | (cases ran; exact ⟨.refl _, id⟩) | exact passes _ _ _ ran

/-! ### A Cancel -/

/-- A Cancel End's arrival queues its own leave and then a Cancel raise from its occurrence, which names no host; it
changes nothing else. -/
theorem arriveThrow_cancel (ctx : Ctx) (header : Header) (payload : EventPayload) (occurrence : Occurrence)
    (state : State) : Feature.Propagation.arriveThrow ctx header payload .cancel occurrence state =
      .ok ((state.signal (.complete occurrence.id (Feature.Propagation.throwLeave payload) (.values []) .outward)).signal
        (.raise .cancel {
          element := header.id, scope := occurrence.scope, activation := occurrence.activation,
          thrower := some occurrence.id })) := by
  unfold Feature.Propagation.arriveThrow
  rfl

/-- A Cancel caught by `boundary` on `occurrence`, held in `parent`, rolls back the scope occurrence
`Propagation.cancelledScope` names: it disarms the items attached to `occurrence`'s Activity when that is `occurrence`
itself, clears its interior and queues its compensation, whose resume takes the boundary. -/
theorem leaveOccurrence_cancel {ctx : Ctx} {hooks : Feature.Propagation.PropagationHooks} {raised : Raised}
    {origin : Origin} {occurrence : ScopeOccurrence} {parent : ScopeOccurrenceId} {boundary : Boundary}
    {writes : List (String × Value)} {state after : State} {carried : Bool} (cancelled : raised.isCancel = true)
    (ran : Feature.Propagation.leaveOccurrence hooks ctx raised origin occurrence parent boundary writes state =
      .ok (after, carried)) :
    ∃ terminating, (terminating = state ∨ ∃ activity, occurrence.occurrence = some activity ∧
        terminating = state.disarm activity) ∧
      after = (terminating.clearInside ctx.positionLe (Feature.Propagation.cancelledScope origin occurrence state)).signal
        (.compensate (Feature.Propagation.cancelledScope origin occurrence state) none
          { processInstanceId := state.instanceOf origin.scope, element := origin.element, activation := origin.activation, role := origin.role }
          occurrence.occurrence (some (.occur boundary.id parent (.flows boundary.outgoing)))) := by
  unfold Feature.Propagation.leaveOccurrence at ran
  simp only [cancelled, ↓reduceIte] at ran
  split at ran
  · cases ran
  cases ran
  refine ⟨_, ?_, rfl⟩
  split
  · split
    · exact .inr ⟨_, ‹_›, rfl⟩
    · exact .inl rfl
  · exact .inl rfl

/-- A Cancel's search that finds no catcher fails: admission keeps every Cancel caught. -/
theorem exhausted_cancel {ctx : Ctx} {hooks : Feature.Propagation.PropagationHooks} {origin : Origin}
    {handler : Option ScopeOccurrenceId} {state after : State} :
    Feature.Propagation.exhausted hooks ctx .cancel origin handler state ≠ .ok after := fun ran => by
  unfold Feature.Propagation.exhausted at ran
  cases handler <;> simp at ran

/-- A Cancel's search, where no Event Sub-Process start catches a Cancel, commits only at a boundary that catches it
(`CancelTaken`), in the state the Call output passes on its way left, `Steady` from where it started. -/
theorem searchScopes_cancel {ctx : Ctx} {hooks : Feature.Propagation.PropagationHooks} {origin : Origin}
    {motive : State → Prop} {carried : Bool} (passes : PassesKeep ctx hooks motive) (unstarted : NoCancelStart ctx)
    (cancelled : Raised.cancel.isCancel = true) :
    ∀ fuel jumped current (state after : State), motive state →
      Feature.Propagation.searchScopes hooks ctx .cancel origin state fuel jumped current = .ok (after, carried) →
      ∃ passed, Steady state passed ∧ motive passed ∧ CancelTaken ctx origin passed after
  | 0, _, _, _, _, _, ran =>
    (exhausted_cancel (uncarried_ok (by simpa [Feature.Propagation.searchScopes] using ran)).1).elim
  | _ + 1, _, none, _, _, _, ran =>
    (exhausted_cancel (uncarried_ok (by simpa [Feature.Propagation.searchScopes] using ran)).1).elim
  | fuel + 1, jumped, some current, state, after, holds, ran => by
    unfold Feature.Propagation.searchScopes at ran
    split at ran
    · simp at ran
    · rename_i occurrence found
      have present := (Laws.State.scopeOf?_some found).1
      dsimp only at ran
      split at ran
      · split at ran
        · exact (exhausted_cancel (uncarried_ok ran).1).elim
        · split at ran
          · simp at ran
          · obtain ⟨caught, catcher, ran⟩ := ok_bind ran
            cases caught with
            | some fired =>
              obtain ⟨boundary, writes⟩ := fired
              have uncancelled := (contextCatcher_some catcher).2.2.1
              simp [uncancelled] at cancelled
            | none => exact searchScopes_cancel passes unstarted cancelled fuel _ _ _ _ holds ran
      · obtain ⟨passed, pass, ran⟩ := ok_bind ran
        obtain ⟨steady, keeps⟩ := passCallOutputs_motive passes pass
        split at ran
        · rename_i element start interrupting writes _ chosen
          have caught := best?_catches chosen
          obtain ⟨child, inside, rest⟩ := eventSubProcesses_mem (levelCandidates_mem (decidedOnly_mem (best?_mem chosen)))
          obtain ⟨header, payload, isScope, started⟩ := rest
          simp [unstarted state occurrence.id child inside header payload _ _ isScope started.1] at caught
        · rename_i boundary writes parent _ bounded parentIs
          have inside := decidedOnly_mem (best?_mem bounded)
          have caught := best?_catches bounded
          obtain ⟨terminating, disarmed, made⟩ := leaveOccurrence_cancel cancelled ran
          have stands : occurrence ∈ passed.scopes := steady.scopes ▸ present
          obtain ⟨entry, entryIn, named⟩ := cancelledScope_stands (origin := origin) stands
          refine ⟨passed, steady, keeps holds, occurrence, stands, parent, boundary, parentIs, ?_, _, terminating,
            ⟨entry, entryIn, named⟩, disarmed, made⟩
          split at inside
          · rename_i element _ elementIs _
            split at inside
            · simp at inside
            · obtain ⟨envelope, located, member⟩ := boundariesOf_envelope inside
              exact ⟨element, elementIs, envelope, located, member, caught⟩
          · simp at inside
        · obtain ⟨searched, further, kept, taken⟩ :=
            searchScopes_cancel passes unstarted cancelled fuel _ _ _ _ (keeps holds) ran
          exact ⟨searched, steady.trans further, kept, taken⟩

/-! ### Where a search stops -/

/-- At a compensation handler's context the search stops unless the profile selects `propagatesFromHandler`: it is
exhausted there, naming the context (COMPH-FAIL-01). -/
theorem searchScopes_stops {ctx : Ctx} {hooks : Feature.Propagation.PropagationHooks} {raised : Raised}
    {origin : Origin} {state : State} {fuel : Nat} {jumped : Option (Option ElementId)} {current : ScopeOccurrenceId}
    {occurrence : ScopeOccurrence} (found : state.scopeOf? current = some occurrence)
    (handler : scopeRole state occurrence.id = .compensationHandler)
    (stopping : ctx.program.options.compensationHandlerFailure ≠ .propagatesFromHandler) :
    Feature.Propagation.searchScopes hooks ctx raised origin state (fuel + 1) jumped (some current) =
      Feature.Propagation.uncarried (Feature.Propagation.exhausted hooks ctx raised origin (some occurrence.id) state) := by
  cases option : ctx.program.options.compensationHandlerFailure <;>
    simp_all [Feature.Propagation.searchScopes, Feature.Propagation.propagatesFromHandler]

/-- At a scope occurrence that is no compensation handler's context the search offers its candidates, its Event
Sub-Processes (`levelCandidates`: every one right after a handler's context, else `handlerCandidates`) and the
boundaries on its element unless it is a Multi-Instance instance's; when none of them catches, it passes the
occurrence's Call outputs and goes on from its parent. -/
theorem searchScopes_onward {ctx : Ctx} {hooks : Feature.Propagation.PropagationHooks} {raised : Raised}
    {origin : Origin} {state passed : State} {fuel : Nat} {jumped : Option (Option ElementId)}
    {current : ScopeOccurrenceId} {occurrence : ScopeOccurrence}
    (found : state.scopeOf? current = some occurrence)
    (ordinary : scopeRole state occurrence.id ≠ .compensationHandler)
    (unhandled : Feature.Propagation.best? ctx raised (·.2.1.trigger)
      (Feature.Propagation.levelCandidates ctx origin state occurrence jumped) = none)
    (unbounded : ∀ element parent, occurrence.element = some element → occurrence.parent = some parent →
      scopeRole state occurrence.id ≠ .multiInstanceInstance →
      Feature.Propagation.best? ctx raised (·.subscription.trigger) (Feature.Propagation.boundariesOf ctx element) = none)
    (pass : Feature.Propagation.passCallOutputs hooks ctx origin false occurrence state = .ok passed) :
    Feature.Propagation.searchScopes hooks ctx raised origin state (fuel + 1) jumped (some current) =
      Feature.Propagation.searchScopes hooks ctx raised origin passed fuel none occurrence.parent := by
  have goesOn : (scopeRole state occurrence.id == .compensationHandler) = false := by
    cases role : scopeRole state occurrence.id <;> simp_all
  simp only [Feature.Propagation.searchScopes, found, goesOn, best?_decidedOnly unhandled, Option.isSome_none, pass,
    bind, Except.bind, Bool.false_eq_true, ↓reduceIte]
  cases elementIs : occurrence.element with
  | none => simp [best?_decidedOnly best?_nil]
  | some element =>
    cases parentIs : occurrence.parent with
    | none => simp [best?_decidedOnly best?_nil]
    | some parent =>
      by_cases instance_ : scopeRole state occurrence.id = .multiInstanceInstance
      · simp [instance_, best?_decidedOnly best?_nil]
      · simp [instance_, best?_decidedOnly (unbounded element parent elementIs parentIs instance_)]

/-- At a compensation handler's context under `propagatesFromHandler` the search reads the record whose handler or
group runs there (`PropagationHooks.handlerRecord`) and offers what `contextCatcher` offers of its completed subject;
when nothing there catches it goes on from the scope occurrence holding that record, never from the context's parent,
the trigger's scope occurrence, passing on the handler the raise runs in: the record's own, or for a group the one the
search reached it from (#159, CIB-INT-0038). -/
theorem searchScopes_context {ctx : Ctx} {hooks : Feature.Propagation.PropagationHooks} {raised : Raised}
    {origin : Origin} {state : State} {fuel : Nat} {jumped : Option (Option ElementId)} {current : ScopeOccurrenceId}
    {occurrence : ScopeOccurrence} {record : Compensable}
    (found : state.scopeOf? current = some occurrence)
    (context : scopeRole state occurrence.id = .compensationHandler)
    (selected : Feature.Propagation.propagatesFromHandler ctx = true)
    (read : hooks.handlerRecord ctx occurrence.id state = some record)
    (unhandled : Feature.Propagation.contextCatcher ctx raised state record
      (record.handler.orElse fun _ => jumped.join) = .ok none) :
    Feature.Propagation.searchScopes hooks ctx raised origin state (fuel + 1) jumped (some current) =
      Feature.Propagation.searchScopes hooks ctx raised origin state fuel
        (some (record.handler.orElse fun _ => jumped.join)) (some record.scope) := by
  simp only [Feature.Propagation.searchScopes, found, context, selected, read, unhandled, beq_self_eq_true,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind, Except.bind]

/-- Under `CompensationHandlerFailure.propagatesFromHandler` the search passes a compensation handler's context. -/
theorem propagatesFromHandler_selected {ctx : Ctx}
    (selected : ctx.program.options.compensationHandlerFailure = .propagatesFromHandler) :
    Feature.Propagation.propagatesFromHandler ctx = true := by
  simp [Feature.Propagation.propagatesFromHandler, selected]

/-- Under `CompensationHandlerFailure.failsInstance` the search stops at a compensation handler's context. -/
theorem propagatesFromHandler_failsInstance {ctx : Ctx}
    (selected : ctx.program.options.compensationHandlerFailure = .failsInstance) :
    Feature.Propagation.propagatesFromHandler ctx = false := by
  simp [Feature.Propagation.propagatesFromHandler, selected]

/-! ### What a raise queues -/

/-- The hooks a raise's search takes queue only signals `quiet` admits, and dropping runs queues nothing. -/
structure QuietHooks (ctx : Ctx) (quiet : Signal → Prop) (hooks : Feature.Propagation.PropagationHooks) : Prop where
  mappedErrorOutputs : ∀ origin installed state after,
    hooks.mappedErrorOutputs ctx origin installed state = .ok after → Appends quiet state after
  writeCaught : ∀ scope writes state after,
    hooks.writeCaught ctx scope writes state = .ok after → Appends quiet state after
  callOutputs : ∀ root state after, hooks.callOutputs ctx root state = .ok after → Appends quiet state after
  dropRuns : ∀ scope state, Laws.State.allSignals (hooks.dropRuns ctx scope state) = Laws.State.allSignals state
  standBefore : ∀ element scope state after, hooks.standBefore ctx element none scope state = .ok after →
    Appends quiet state after

/-- `signal` is the failed end of the instance that a search stopping at a compensation handler's context queues, naming
what `hooks.handlerFailed` reads there: only when the profile does not select `propagatesFromHandler`, and only at a
scope occurrence `scopeRole` calls a compensation handler's context in a state `motive` holds of, the state
`hooks.handlerFailed` read. -/
def HandlerFailed (ctx : Ctx) (hooks : Feature.Propagation.PropagationHooks) (motive : State → Prop) (origin : Origin)
    (signal : Signal) : Prop :=
  Feature.Propagation.propagatesFromHandler ctx = false ∧ ∃ handler stopped failure,
    signal = .endInstance .failed (some failure) ∧ motive stopped ∧ scopeRole stopped handler = .compensationHandler ∧
      hooks.handlerFailed ctx handler origin stopped = .ok failure.related

section Queues

variable {quiet : Signal → Prop} {ctx : Ctx} {hooks : Feature.Propagation.PropagationHooks}
  (facts : RaiseFacts) (steps : QuietSteps quiet) (calm : QuietHooks ctx quiet hooks)

include facts steps in
theorem throwerLeaves_quiet (origin : Origin) (state : State) :
    Appends quiet state (Feature.Propagation.throwerLeaves ctx origin state) := by
  unfold Feature.Propagation.throwerLeaves
  dsimp only
  split
  · exact (Appends.refl _).signal facts (steps.complete _ _ _ _)
  · exact .refl _

include facts steps in
theorem fire_quiet (boundary : Boundary) (host : Option OccurrenceId) (scope : ScopeOccurrenceId)
    (writes : List (String × Value)) (offers : List WriteEvent) (state : State) :
    Appends quiet state (boundary.fire host none scope writes offers state) := by
  rw [Laws.Hooks.fire_eq]
  have interrupted : Appends quiet state
      (if boundary.interrupting then host.elim state (state.signal <| .cancel ·) else state) := by
    split
    · cases host with
      | none => exact .refl _
      | some owner => exact (Appends.refl _).signal facts (steps.cancel _)
    · exact .refl _
  exact interrupted.signal facts (steps.occur _ _ _ _ _ _)

include calm in
theorem standCaught_quiet {boundary : Boundary} {scope : ScopeOccurrenceId} {state after : State}
    (ran : Feature.Propagation.standCaught hooks ctx boundary scope state = .ok after) : Appends quiet state after := by
  unfold Feature.Propagation.standCaught at ran
  split at ran
  · exact calm.standBefore _ _ _ _ ran
  · cases ran

include facts steps in
theorem cancelHost_quiet (host : Option OccurrenceId) (state : State) :
    Appends quiet state (Feature.Propagation.cancelHost host state) := by
  unfold Feature.Propagation.cancelHost
  split
  · exact (Appends.refl _).signal facts (steps.cancel _)
  · exact .refl _

include facts steps in
theorem raisedLeave_quiet (host : OccurrenceId) (state : State) :
    Appends quiet state (Feature.Propagation.raisedLeave host state) :=
  (Appends.refl _).signal facts (steps.complete _ _ _ _)

include facts steps calm in
theorem hostLeaves_quiet {origin : Origin} {removed : Option ScopeOccurrenceId} {state after : State}
    (ran : Feature.Propagation.hostLeaves hooks ctx origin removed state = .ok after) : Appends quiet state after := by
  unfold Feature.Propagation.hostLeaves at ran
  split at ran
  · cases ran
    exact .refl _
  · split at ran
    · cases ran
      exact .refl _
    obtain ⟨written, wrote, made⟩ := ok_map ran
    subst made
    have quieted := calm.mappedErrorOutputs _ _ _ _ wrote
    split
    · exact quieted
    · exact quieted.trans (raisedLeave_quiet facts steps _ _)

include facts steps calm in
theorem catchDecided_quiet {origin : Origin} {scope : ScopeOccurrenceId} {writes : List (String × Value)}
    {removed : Option ScopeOccurrenceId} {state after : State}
    (ran : Feature.Propagation.catchDecided hooks ctx origin scope writes removed state = .ok after) :
    Appends quiet state after := by
  unfold Feature.Propagation.catchDecided at ran
  dsimp only at ran
  split at ran
  · exact hostLeaves_quiet facts steps calm (by simpa [bind, Except.bind] using ran)
  · obtain ⟨written, wrote, ran⟩ := ok_bind ran
    exact (calm.writeCaught _ _ _ _ wrote).trans (hostLeaves_quiet facts steps calm ran)

include calm in
theorem passCallOutputs_quiet {origin : Origin} {catches : Bool} {occurrence : ScopeOccurrence} {state after : State}
    (ran : Feature.Propagation.passCallOutputs hooks ctx origin catches occurrence state = .ok after) :
    Appends quiet state after := by
  unfold Feature.Propagation.passCallOutputs at ran
  repeat' split at ran
  all_goals first | (simp at ran; done) | (cases ran; exact .refl _) | exact calm.callOutputs _ _ _ ran

include facts steps in
theorem interruptedOutputs_quiet {occurrence : ScopeOccurrence} {parent : ScopeOccurrenceId} {state after : State}
    (ran : Feature.Propagation.interruptedOutputs ctx occurrence parent state = .ok after) : Appends quiet state after := by
  unfold Feature.Propagation.interruptedOutputs at ran
  dsimp only at ran
  repeat' split at ran
  all_goals first | (cases ran; exact .refl _) | skip
  all_goals
    obtain ⟨outputs, _, made⟩ := ok_map ran
    subst made
    exact (Appends.refl _).signal facts (steps.write _ _ _)

include facts steps calm in
/-- An Error exit's detour appends no observable fact but its compensation's signal. -/
theorem exitDetour_quiet {raised : Raised} {origin : Origin} {catcher : ScopeOccurrenceId} {element : ElementId}
    {inclusive : Bool} {state after : State}
    (ran : Feature.Propagation.exitDetour hooks ctx raised origin catcher element inclusive state = some after) :
    Appends quiet state after := by
  unfold Feature.Propagation.exitDetour at ran
  split at ran
  · simp at ran
  · split at ran
    · obtain ⟨level, -, ran⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨owner, -, made⟩ := Option.map_eq_some_iff.mp ran
      subst made
      rw [Laws.State.failExit_eq]
      refine (Appends.same ?_).signal facts (steps.compensate _ _ _ _ _)
      rw [Laws.State.activate_eq, Laws.State.issue_eq]
      exact (facts.cleared _ _ _).trans ((facts.disarmed _ _).trans
        ((Laws.State.withdrawHeld_allSignals _ _).trans (calm.dropRuns _ _)))
    all_goals simp at ran

include facts steps calm in
theorem leaveOccurrence_quiet {raised : Raised} {origin : Origin} {occurrence : ScopeOccurrence}
    {parent : ScopeOccurrenceId} {boundary : Boundary} {writes : List (String × Value)} {state after : State}
    {carried : Bool}
    (ran : Feature.Propagation.leaveOccurrence hooks ctx raised origin occurrence parent boundary writes state =
      .ok (after, carried)) :
    Appends quiet state after := by
  unfold Feature.Propagation.leaveOccurrence at ran
  split at ran
  · split at ran
    · cases ran
    cases ran
    refine (Appends.same ?_).signal facts (steps.compensate _ _ _ _ _)
    rw [facts.cleared]
    split
    · split
      · exact facts.disarmed _ _
      · rfl
    · rfl
  · split at ran
    · split at ran
      · rename_i detoured detour
        cases ran
        exact exitDetour_quiet facts steps calm detour
      obtain ⟨decided, decision, ran⟩ := ok_bind ran
      have dropped := (Appends.same ((Laws.State.withdrawHeld_allSignals _ _).trans
        (calm.dropRuns occurrence.id state))).trans (catchDecided_quiet facts steps calm decision)
      split at ran
      · obtain ⟨outputs, out, ran⟩ := ok_bind (uncarried_ok ran).1
        exact ((dropped.trans (interruptedOutputs_quiet facts steps out)).trans (cancelHost_quiet facts steps _ _)).trans
          (standCaught_quiet calm ran)
      obtain ⟨outputs, out, made⟩ := ok_map ran
      cases made
      exact (dropped.trans (interruptedOutputs_quiet facts steps out)).trans
        ((Appends.same (carryUnoffered_allSignals _ _)).trans (fire_quiet facts steps _ _ _ _ _ _))
    · obtain ⟨decided, decision, ran⟩ := ok_bind ran
      split at ran
      · exact ((catchDecided_quiet facts steps calm decision).trans (throwerLeaves_quiet facts steps _ _)).trans
          (standCaught_quiet calm (uncarried_ok ran).1)
      cases ran
      exact ((catchDecided_quiet facts steps calm decision).trans (fire_quiet facts steps _ _ _ _ _ _)).trans
        (throwerLeaves_quiet facts steps _ _)

include facts steps calm in
theorem contextFires_quiet {origin : Origin} {scope : ScopeOccurrenceId} {boundary : Boundary}
    {writes : List (String × Value)} {state after : State} {carried : Bool}
    (ran : Feature.Propagation.contextFires hooks ctx origin scope boundary writes state = .ok (after, carried)) :
    Appends quiet state after := by
  unfold Feature.Propagation.contextFires at ran
  obtain ⟨decided, decision, ran⟩ := ok_bind ran
  split at ran
  · exact ((catchDecided_quiet facts steps calm decision).trans (throwerLeaves_quiet facts steps _ _)).trans
      (standCaught_quiet calm (uncarried_ok ran).1)
  cases ran
  exact ((catchDecided_quiet facts steps calm decision).trans (fire_quiet facts steps _ _ _ _ _ _)).trans
    (throwerLeaves_quiet facts steps _ _)

include facts steps calm in
/-- A search exhausted at `handler` queues a compensation handler's failure only at a context it stopped at. -/
theorem exhausted_queues {motive : State → Prop} {raised : Raised} {origin : Origin}
    {handler : Option ScopeOccurrenceId} {state after : State}
    (stopped : ∀ scope, handler = some scope → Feature.Propagation.propagatesFromHandler ctx = false ∧
      motive state ∧ scopeRole state scope = .compensationHandler)
    (ran : Feature.Propagation.exhausted hooks ctx raised origin handler state = .ok after) :
    Appends (fun signal => quiet signal ∨ HandlerFailed ctx hooks motive origin signal) state after := by
  have leftQuiet : ∀ {removed left}, Feature.Propagation.hostLeaves hooks ctx origin removed state = .ok left →
      Appends (fun signal => quiet signal ∨ HandlerFailed ctx hooks motive origin signal) state left :=
    fun leaves => (hostLeaves_quiet facts steps calm leaves).mono fun _ => Or.inl
  unfold Feature.Propagation.exhausted at ran
  split at ran
  · rename_i context
    obtain ⟨left, leaves, ran⟩ := ok_bind ran
    obtain ⟨related, named, ran⟩ := ok_bind ran
    cases ran
    obtain ⟨stops, kept, role⟩ := stopped context rfl
    exact (leftQuiet leaves).signal facts (.inr ⟨stops, context, state, _, rfl, kept, role, named⟩)
  · unfold Feature.Propagation.unhandledError at ran
    split at ran
    · obtain ⟨left, leaves, made⟩ := ok_map ran
      subst made
      exact (leftQuiet leaves).signal facts (.inl (steps.fail _ _ _))
    · obtain ⟨left, leaves, ran⟩ := ok_bind ran
      split at ran
      · simp at ran
      · split at ran
        · cases ran
          exact leftQuiet leaves
        · simp at ran
  · obtain ⟨left, leaves, made⟩ := ok_map ran
    subst made
    exact (leftQuiet leaves).trans ((throwerLeaves_quiet facts steps _ _).mono fun _ => Or.inl)
  · simp at ran

include facts steps calm in
/-- What a search queues: signals `quiet` admits, and a compensation handler's failure only where it stopped
(`HandlerFailed`), in a state the Call output passes on its way left. -/
theorem searchScopes_queues {motive : State → Prop} {raised : Raised} {origin : Origin} {carried : Bool}
    (passes : PassesKeep ctx hooks motive) :
    ∀ fuel jumped current (state after : State), motive state →
      Feature.Propagation.searchScopes hooks ctx raised origin state fuel jumped current = .ok (after, carried) →
      Appends (fun signal => quiet signal ∨ HandlerFailed ctx hooks motive origin signal) state after
  | 0, _, _, _, _, _, ran => exhausted_queues facts steps calm (handler := none) (fun _ named => nomatch named)
      (uncarried_ok (by simpa [Feature.Propagation.searchScopes] using ran)).1
  | _ + 1, _, none, _, _, _, ran => exhausted_queues facts steps calm (handler := none) (fun _ named => nomatch named)
      (uncarried_ok (by simpa [Feature.Propagation.searchScopes] using ran)).1
  | fuel + 1, jumped, some current, state, after, holds, ran => by
    unfold Feature.Propagation.searchScopes at ran
    split at ran
    · simp at ran
    · rename_i occurrence found
      dsimp only at ran
      split at ran
      · rename_i role
        simp only [beq_iff_eq] at role
        split at ran
        · rename_i stopping
          simp only [Bool.not_eq_true'] at stopping
          exact exhausted_queues facts steps calm (fun _ named => by
            cases named
            exact ⟨stopping, holds, role⟩) (uncarried_ok ran).1
        · split at ran
          · simp at ran
          · obtain ⟨caught, _, ran⟩ := ok_bind ran
            cases caught with
            | some fired =>
              obtain ⟨boundary, writes⟩ := fired
              exact (contextFires_quiet facts steps calm ran).mono fun _ => Or.inl
            | none => exact searchScopes_queues passes fuel _ _ _ _ holds ran
      · obtain ⟨passed, pass, ran⟩ := ok_bind ran
        have lift : Appends (fun signal => quiet signal ∨ HandlerFailed ctx hooks motive origin signal) state passed :=
          (passCallOutputs_quiet calm pass).mono fun _ => Or.inl
        have keeps := (passCallOutputs_motive passes pass).2
        split at ran
        · rename_i element start interrupting writes _
          cases detourCase : (if interrupting then Feature.Propagation.exitDetour hooks ctx raised origin occurrence.id element
              false passed else none) with
          | some detoured =>
            simp only [detourCase] at ran
            cases ran
            split at detourCase
            · exact lift.trans ((exitDetour_quiet facts steps calm detourCase).mono fun _ => Or.inl)
            · cases detourCase
          | none =>
          simp only [detourCase] at ran
          obtain ⟨decided, decision, ran⟩ := ok_bind ran
          cases ran
          have dropped : Appends quiet passed
              (if interrupting then (hooks.dropRuns ctx occurrence.id passed).withdrawHeld occurrence.id else passed) := by
            split
            · exact .same ((Laws.State.withdrawHeld_allSignals _ _).trans (calm.dropRuns _ _))
            · exact .refl _
          have begun := (dropped.trans (catchDecided_quiet facts steps calm decision)).trans
            (.same (carriedIf_allSignals interrupting origin.offers decided))
          refine lift.trans (Appends.mono (fun _ => Or.inl) ?_)
          cases interrupting
          · exact (begun.signal facts (steps.begin _)).trans (throwerLeaves_quiet facts steps _ _)
          · exact begun.signal facts (steps.begin _)
        · exact lift.trans ((leaveOccurrence_quiet facts steps calm ran).mono fun _ => Or.inl)
        · exact lift.trans (searchScopes_queues passes fuel _ _ _ _ (keeps holds) ran)

end Queues

/-! ## A Signal throw reads only the names its element declares -/

open Kernel.Laws.IL (SameAt)
open Kernel.Laws.Hooks (Declared)

section Reads

variable {ctx : Ctx} {context : EvalContext} {variables : List (String × Value)}

/-- **The name a Signal throw broadcasts to reads only its expression's names.** -/
theorem thrownAddress_reads (declared : Declared ctx) {record : SignalThrow}
    (same : SameAt (valuesRead record.name.toList) context.variables variables) :
    Feature.Propagation.thrownAddress ctx { context with variables } record = Feature.Propagation.thrownAddress ctx context record := by
  cases name : record.name with
  | none =>
    simp only [Feature.Propagation.thrownAddress, name]
    cases ctx.program.options.signalNames <;> cases record.signalRef <;> rfl
  | some value =>
    cases value with
    | literal text =>
      simp only [Feature.Propagation.thrownAddress, name]
      cases ctx.program.options.signalNames <;> cases record.signalRef <;> rfl
    | expression body =>
      have read := declared.expression (Laws.IL.valuesRead_member (value := .expression body) same (by simp [name])).computed
      simp only [Feature.Propagation.thrownAddress, name]
      cases ctx.program.options.signalNames <;> cases record.signalRef <;> simp only [read]

/-- **A Signal throw's payload reads only `copyReads`**, the visible variables a `variables="all"` entry copies whole
among them. -/
theorem signalPayload_reads (declared : Declared ctx) {record : SignalThrow}
    (same : SameAt (copyReads record.payload) context.variables variables) :
    Feature.Propagation.signalPayload ctx { context with variables } variables record =
      Feature.Propagation.signalPayload ctx context context.variables record := by
  unfold Feature.Propagation.signalPayload
  rw [Laws.Hooks.spliceCopies_reads declared same]

end Reads

end Kernel.Laws.Propagation
