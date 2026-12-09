module

public import Kernel.Step.Release
public import Kernel.Laws.Step.Ran
public import Kernel.Laws.Step.Jobs
public import Kernel.Laws.State
public import Kernel.Laws.State.Subtree
public import Kernel.Laws.IL
public import Kernel.Laws.Hooks
import all Kernel.Step.Release

/-! # Laws of the release of held occurrences

What `Kernel.Step.Release` queues and runs, read as equations the step laws use: the releases a micro-step's writes
queue are `release` signals appended to its batch (`queueReleases_eq`), none without writes; a release that commits
changed nothing, or ran its occurrence's Activity or Scope arrival again from the state without its held entry, for a
begun occurrence of the element role that owns no scope occurrence, and recorded its activation (`releaseHeld_ok`). A write
of any name an element's availability evaluation reads, its input mappings' sources and a Call's copied inputs'
(`Feature.Work.arriveActivity`, `Feature.Work.Call.invoke`, `Feature.Scopes.enter`), triggers the release of a held
occurrence of it (`triggers_of_inputs`, `triggers_of_callInputs`); `recordActivation` is the one writer of `Draft.activated`
(`recordActivation_activated`), which holding leaves alone (`hold_activated`).
-/

@[expose] public section

namespace Kernel.Laws.Step

open Kernel Kernel.Step

theorem releases_nil (ctx : Ctx) (state : State) : releases ctx [] state = [] := by
  simp [releases]

/-- Nothing held, nothing released. -/
theorem releases_unheld {ctx : Ctx} {writes : List WriteEvent} {state : State} (unheld : state.slots.heldMap = ∅) :
    releases ctx writes state = [] := by
  have none_ : ∀ scope, state.heldWithin scope = [] := fun scope => by
    rw [Laws.State.heldWithin_eq, unheld, Laws.State.heldList_empty]; rfl
  have nothing : ∀ l : List WriteEvent, l.flatMap (fun _ => ([] : List OccurrenceId)) = [] := fun l => by
    induction l <;> simp_all
  simp [releases, none_, nothing, List.eraseDups]

/-- The releases queued are `release` signals appended to the batch, in the order `releases` finds them. -/
theorem queueReleases_eq (ctx : Ctx) (writes : List WriteEvent) (state : State) :
    queueReleases ctx writes state =
      { state with batchSignals := state.batchSignals ++ (releases ctx writes state).map (.release ·.id) } := by
  unfold queueReleases
  generalize releases ctx writes state = found
  induction found generalizing state with
  | nil => simp
  | cons occurrence rest ih =>
    simp only [List.foldl_cons, List.map_cons]
    rw [ih, Laws.State.signal_eq]
    simp

theorem queueReleases_nil (ctx : Ctx) (state : State) : queueReleases ctx [] state = state := by
  rw [queueReleases_eq, releases_nil]; simp

/-- Any property each queued `release` signal keeps, queuing the releases keeps. -/
theorem queueReleases_induction (motive : State → Prop)
    (step : ∀ t occurrence, motive t → motive (t.signal (.release occurrence))) (ctx : Ctx) (writes : List WriteEvent)
    (state : State) (holds : motive state) : motive (queueReleases ctx writes state) := by
  unfold queueReleases
  generalize releases ctx writes state = found
  induction found generalizing state with
  | nil => exact holds
  | cons occurrence rest ih => exact ih _ (step _ _ holds)

/-- **The triggers cover an element's input mappings** (R2): a write of a name its input mappings read, or of any name
when they read every name, triggers the release of a held occurrence of the element. -/
theorem triggers_of_inputs {program : Program} {id : ElementId} {element : Element} (found : program.element? id = some element)
    {envelope : Envelope} (enveloped : element.envelope? = some envelope) {name : String}
    (reads : (mappingReads envelope.inputs).all = true ∨ name ∈ (mappingReads envelope.inputs).names) :
    triggers program id name = true := by
  simp only [triggers, found, Option.any_some]
  exact Laws.IL.NameSet.meets_of_holds (Laws.IL.releaseReads_holds_inputs program enveloped reads)
    (.inr (List.mem_singleton_self _))

/-- **The triggers cover a Call's copied inputs** (R2): a write of a name they read triggers the release of a held
occurrence of the Call. -/
theorem triggers_of_callInputs {program : Program} {id : ElementId} {element : Element}
    (found : program.element? id = some element) {work : CallWork}
    (call : (element.activity?.bind fun (_, payload) => payload.work.call?) = some work) {name : String}
    (reads : (mappingReads (copiedMappings work.inputs)).all = true ∨ name ∈ (mappingReads (copiedMappings work.inputs)).names) :
    triggers program id name = true := by
  simp only [triggers, found, Option.any_some]
  exact Laws.IL.NameSet.meets_of_holds (Laws.IL.releaseReads_holds_callInputs program call reads)
    (.inr (List.mem_singleton_self _))

theorem recordActivation_eq (state : State) (occurrence : Occurrence) :
    recordActivation state occurrence =
      { state with draft := { state.draft with activated := state.draft.activated ++ [state.keyOf occurrence] } } := by
  simp only [recordActivation]

/-- `recordActivation` appends its occurrence's key to `Draft.activated` and nothing else. -/
theorem recordActivation_activated (state : State) (occurrence : Occurrence) :
    (recordActivation state occurrence).draft.activated = state.draft.activated ++ [state.keyOf occurrence] := by
  rw [recordActivation_eq]

/-- Holding an occurrence leaves `Draft.activated` alone: a release that holds again journals no activation. -/
theorem hold_activated (state : State) (occurrence : Occurrence) :
    (state.hold occurrence).draft.activated = state.draft.activated := by
  rw [Laws.Hooks.hold_eq, Laws.State.putHeld_eq]

/-- What a conclusion makes of the writes `writes` from the state `notified`: `Hooks.written` offers them, then the
releases they may make are queued behind its firings (`Step.queueReleases`). -/
abbrev Offers (hooks : Hooks) (ctx : Ctx) (writes : List WriteEvent) (notified written : State) : Prop :=
  ∃ offered, hooks.written ctx writes notified = .ok offered ∧ written = queueReleases ctx writes offered

/-- What a conclusion makes of its writes keeps a property `Hooks.written` and each queued release keep. -/
theorem Offers.keeps {P : State → Prop} {hooks : Hooks} {ctx : Ctx} {writes : List WriteEvent}
    {notified written : State} (offers : Offers hooks ctx writes notified written)
    (offered : ∀ after, hooks.written ctx writes notified = .ok after → P after)
    (queued : ∀ t occurrence, P t → P (t.signal (.release occurrence))) : P written := by
  obtain ⟨_, wrote, rfl⟩ := offers
  exact queueReleases_induction P queued ctx writes _ (offered _ wrote)

/-- An Activity's lookup names its element by its header and finds no start Event. -/
theorem activity_named {program : Program} {id : ElementId} {header : Header} {payload : ActivityPayload}
    (found : (program.element? id).bind (·.activity?) = some (header, payload)) :
    header.id = id ∧ (program.element? id).bind (·.start?) = none := by
  cases known : program.element? id with
  | none => rw [known] at found; cases found
  | some element =>
    rw [known] at found
    cases element with
    | activity h p =>
      rw [Option.bind_some, Laws.IL.activity?_activity] at found
      cases found
      exact ⟨Laws.IL.header_activity header payload ▸ Laws.IL.element?_header known, by simp [Laws.IL.start?_activity]⟩
    | start h p => simp [Laws.IL.activity?_start] at found
    | scope h p => simp [Laws.IL.activity?_scope] at found
    | event h p => simp [Laws.IL.activity?_event] at found
    | gateway h p => simp [Laws.IL.activity?_gateway] at found

/-- A Scope's lookup names its element by its header. -/
theorem scope_named {program : Program} {id : ElementId} {header : Header} {payload : ScopePayload}
    (found : (program.element? id).bind (·.scope?) = some (header, payload)) : header.id = id := by
  cases known : program.element? id with
  | none => rw [known] at found; cases found
  | some element =>
    rw [known] at found
    cases element with
    | scope h p =>
      rw [Option.bind_some, Laws.IL.scope?_scope] at found
      cases found
      exact Laws.IL.header_scope header payload ▸ Laws.IL.element?_header known
    | start h p => simp [Laws.IL.scope?_start] at found
    | activity h p => simp [Laws.IL.scope?_activity] at found
    | event h p => simp [Laws.IL.scope?_event] at found
    | gateway h p => simp [Laws.IL.scope?_gateway] at found

/-- A released occurrence's arrival is its Activity's or its Scope's, on the element it names. -/
theorem rearrive_ok {hooks : Hooks} {ctx : Ctx} {occurrence : Occurrence} {state after : State}
    (ran : rearrive hooks ctx occurrence state = .ok after) :
    (∃ header payload, (ctx.program.element? occurrence.element).bind (·.activity?) = some (header, payload) ∧
      hooks.arriveActivity ctx header payload occurrence state = .ok after) ∨
    (∃ header payload, (ctx.program.element? occurrence.element).bind (·.scope?) = some (header, payload) ∧
      hooks.arriveScope ctx header payload occurrence {} state = .ok after) := by
  unfold rearrive at ran
  split at ran
  · exact .inl ⟨_, _, ‹_›, ran⟩
  · split at ran
    · cases ran
    · exact .inr ⟨_, _, ‹_›, ran⟩
  · cases ran

/-- A committed release changed nothing, or ran its held occurrence's arrival again (`rearrive`) from the state without
its held entry, the occurrence begun, of the element role and owning no scope occurrence, and recorded its activation. -/
theorem releaseHeld_ok {hooks : Hooks} {ctx : Ctx} {id : OccurrenceId} {state after : State}
    (ran : releaseHeld hooks ctx id state = .ok after) :
    after = state ∨ ∃ occurrence next, state.occurrence? id = some occurrence ∧ occurrence.begun = true ∧
      occurrence.role = .element ∧ (∀ scope ∈ state.scopes, scope.occurrence ≠ some id) ∧
      rearrive hooks ctx occurrence (state.takeHeld id) = .ok next ∧ after = recordActivation next occurrence := by
  unfold releaseHeld at ran
  simp only [bind, Except.bind] at ran
  split at ran
  rotate_left
  · exact .inl (Except.ok.inj ran).symm
  split at ran
  rotate_left
  · cases ran
  rename_i occurrence found
  split at ran
  · cases ran
  rename_i ready
  simp only [Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq, List.any_eq_true, beq_iff_eq, not_or,
    not_exists, not_and] at ready
  obtain ⟨⟨begun, role⟩, unowned⟩ := ready
  split at ran
  · cases ran
  rename_i next deferredOk
  split at ran
  · exact .inl (Except.ok.inj ran).symm
  · refine .inr ⟨occurrence, next, found, by simpa using begun, by simpa using role, fun scope inside same => unowned
      scope inside same, ?_, (Except.ok.inj ran).symm⟩
    exact deferred_ok deferredOk

end Kernel.Laws.Step
