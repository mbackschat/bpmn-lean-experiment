module

public import Kernel.Hooks
public import Kernel.Laws.Except
public import Kernel.Feature.Listeners
import Kernel.Laws.State.Removal
import all Kernel.Feature.Listeners

/-! # Laws: listeners

What an invariant needs to survive an occurrence's start or end listeners, stated in `Kernel.State`'s vocabulary: their
variable operations, which Data applies, each answer's keeping it and a frame relation the caller chooses (`Writes`,
`Frames`), for every operation list (R-48, R-67), and one queued
raise of a begun occurrence as its own host, or of a flow's take where its token stood (`ListenersOps`). A request for a
host's answer is no outcome, so it keeps everything. A program that declares no listener runs none (`listen_silent`,
`take_silent`): today's admission fact (listener design D9), under which every execution listener is refused. K5b
states its listener units generic over the listener list; the silence premise serves only proofs that rest on today's
admission, such as `Proofs.Step.registered_callInputsAvailable`.
-/

@[expose] public section

namespace Kernel.Laws.Listeners

open Kernel

/-- What Listeners needs of the state operations it applies, for an invariant `inv`; `taken` is what the caller knows of
a state in which a flow's token, left by an occurrence it names (`FlowSource`), was taken in a scope occurrence. -/
structure ListenersOps (program : Program) (inv : State → Prop)
    (taken : FlowId → ScopeOccurrenceId → Option FlowSource → State → Prop) : Prop where
  /-- A BPMN error raised from a begun occurrence that stands, its own host, carrying `carried` before the writes no
  stage offered. -/
  raise : ∀ state occurrence code message (marked : Bool) (carried : List WriteEvent), inv state →
    occurrence ∈ state.occurrences → occurrence.begun = true →
    inv ((if marked then state.markEndRaised occurrence.id else state).raiseCarrying (.error code message)
      { element := occurrence.element, scope := occurrence.scope, activation := occurrence.activation,
        thrower := some occurrence.id, host := some occurrence.id, offers := carried })
  /-- A BPMN error a flow's take listener raised where the flow's token stood: the occurrence that left by the flow is
  gone, so the raise has no host and no thrower. -/
  raiseTaken : ∀ state flow record scope (source : FlowSource) code message, inv state → program.flow? flow = some record →
    taken flow scope (some source) state →
    inv (state.raiseCarrying (.error code message)
      { element := record.source, scope, activation := source.activation, thrower := none, role := source.role })

/-- A frame relation the listeners' writes compose: reflexive, transitive, keeping every occurrence. -/
structure Frames (frame : State → State → Prop) : Prop where
  refl : ∀ state, frame state state
  trans : ∀ {a b c}, frame a b → frame b c → frame a c
  occurrences : ∀ {before after}, frame before after → ∀ occurrence ∈ before.occurrences, occurrence ∈ after.occurrences

/-- A listener answer's variable operations, applied from the scope occurrence `place` names in a state where `here`
holds, whatever they are, wherever their own target lies and whatever removed frames they pass: they keep `inv` and
`frame`. -/
def WritesAt (inv : State → Prop) (frame : State → State → Prop) (ctx : Ctx) (hooks : Feature.Listeners.ListenersHooks)
    (place : State → Feature.Listeners.ListenerPlace) (here : State → Prop) : Prop :=
  ∀ held own source operations chain state after, inv state → here state →
    hooks.apply held ctx (place state).scope own source operations chain state = .ok after → inv after.2 ∧ frame state after.2

theorem runAt_keeps {inv : State → Prop} {frame : State → State → Prop} {ctx : Ctx}
    {hooks : Feature.Listeners.ListenersHooks} {place : State → Feature.Listeners.ListenerPlace} {here : State → Prop}
    (frames : Frames frame) (writes : WritesAt inv frame ctx hooks place here)
    (stays : ∀ {before after}, frame before after → here before → here after) {event : ListenerEvent} :
    ∀ (chain : List RemovedFrame) (position : Nat) (listeners : List ExecutionListener) (state after : State) raised,
      inv state → here state →
      Feature.Listeners.runAt hooks ctx place event chain position listeners state = .ok (after, raised) →
      inv after ∧ frame state after
  | _, _, [], _, _, _, holds, _, ran => by
    unfold Feature.Listeners.runAt at ran
    cases ran
    exact ⟨holds, frames.refl _⟩
  | chain, position, _ :: rest, state, after, raised, holds, present, ran => by
    unfold Feature.Listeners.runAt at ran
    obtain ⟨⟨written, error⟩, _, ran⟩ := Laws.ok_bind ran
    obtain ⟨⟨chain, next⟩, wrote, ran⟩ := Laws.ok_bind ran
    obtain ⟨kept, moved⟩ := writes _ _ _ _ _ _ _ holds present wrote
    dsimp only at ran
    split at ran
    · cases ran
      exact ⟨kept, moved⟩
    · obtain ⟨more, onward⟩ := runAt_keeps frames writes stays _ (position + 1) rest _ _ _ kept (stays moved present) ran
      exact ⟨more, frames.trans moved onward⟩

/-- A listener answer's variable operations, which Data applies from the occurrence's own scope occurrence, else its
scope occurrence: they keep `inv` and `frame`. -/
def Writes (inv : State → Prop) (frame : State → State → Prop) (ctx : Ctx) (hooks : Feature.Listeners.ListenersHooks)
    (occurrence : Occurrence) : Prop :=
  ∀ held own source operations chain state after, inv state → occurrence ∈ state.occurrences →
    hooks.apply held ctx ((state.localScope? occurrence.id).getD occurrence.scope) own source operations chain state =
      .ok after → inv after.2 ∧ frame state after.2

theorem runListeners_keeps {inv : State → Prop} {frame : State → State → Prop} {ctx : Ctx}
    {hooks : Feature.Listeners.ListenersHooks} {occurrence : Occurrence} (frames : Frames frame)
    (writes : Writes inv frame ctx hooks occurrence) {event : ListenerEvent} (position : Nat)
    (listeners : List ExecutionListener) (state after : State) raised (holds : inv state)
    (member : occurrence ∈ state.occurrences)
    (ran : Feature.Listeners.runListeners hooks ctx occurrence event position listeners state = .ok (after, raised)) :
    inv after ∧ frame state after :=
  runAt_keeps (place := Feature.Listeners.occurrencePlace hooks ctx occurrence) (here := (occurrence ∈ ·.occurrences)) frames
    (fun held own source operations chain state after holds member wrote => writes held own source operations chain state after holds member wrote)
    (fun moved present => frames.occurrences moved _ present) [] position listeners state after raised holds member ran

theorem listen_keeps {program : Program} {inv : State → Prop} {taken : FlowId → ScopeOccurrenceId → Option FlowSource → State → Prop}
    {frame : State → State → Prop} {ctx : Ctx}
    {hooks : Feature.Listeners.ListenersHooks} {occurrence : Occurrence} (ops : ListenersOps program inv taken) (frames : Frames frame)
    (writes : Writes inv frame ctx hooks occurrence) {leave : Option Leave} {carried : List WriteEvent} {state after : State}
    {outcome : Listened} (holds : inv state) (member : occurrence ∈ state.occurrences) (begun : occurrence.begun = true)
    (ran : Feature.Listeners.listen hooks ctx occurrence leave carried state = .ok (after, outcome)) :
    inv after ∧ (outcome ≠ .raised → frame state after) := by
  unfold Feature.Listeners.listen at ran
  split at ran
  · cases ran
    exact ⟨holds, fun _ => frames.refl _⟩
  obtain ⟨⟨next, raised, _⟩, went, ran⟩ := Laws.ok_bind ran
  obtain ⟨kept, moved⟩ := runListeners_keeps frames writes _ _ _ _ _ holds member went
  cases raised with
  | none => cases ran; exact ⟨kept, fun _ => moved⟩
  | some error =>
    cases home : occurrence.continuation.home?.isSome
    · simp only [home, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at ran
      cases ran
      exact ⟨ops.raise _ _ _ _ _ _ kept (frames.occurrences moved _ member) begun, fun not => (not rfl).elim⟩
    · revert ran
      simp only [home, Bool.and_true]
      split <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> intro ran <;> cases ran
      exact ⟨ops.raise _ _ _ _ false _ kept (frames.occurrences moved _ member) begun, fun not => (not rfl).elim⟩

/-- A flow's take listeners keep `inv`, and where none raised `frame`, from a state the caller's `taken` describes, which
their writes keep: they write at the token's scope occurrence, and a raise is `ListenersOps.raiseTaken`'s. -/
theorem take_keeps {inv : State → Prop} {taken : FlowId → ScopeOccurrenceId → Option FlowSource → State → Prop}
    {frame : State → State → Prop} {ctx : Ctx} {hooks : Feature.Listeners.ListenersHooks}
    (ops : ListenersOps ctx.program inv taken) (frames : Frames frame) {flow : FlowId} {scope : ScopeOccurrenceId}
    {source : Option FlowSource}
    (writes : ∀ held own source' operations chain state after, inv state → taken flow scope source state →
      hooks.apply held ctx scope own source' operations chain state = .ok after → inv after.2 ∧ frame state after.2)
    (stays : ∀ {before after}, frame before after → taken flow scope source before → taken flow scope source after)
    {state after : State} {outcome : Listened} (holds : inv state) (present : taken flow scope source state)
    (ran : Feature.Listeners.take hooks ctx flow scope source state = .ok (after, outcome)) :
    inv after ∧ (outcome ≠ .raised → frame state after) := by
  unfold Feature.Listeners.take at ran
  split at ran
  · cases ran
    exact ⟨holds, fun _ => frames.refl _⟩
  rename_i record found
  split at ran
  · cases ran
    exact ⟨holds, fun _ => frames.refl _⟩
  cases source with
  | none => cases ran
  | some activation =>
    obtain ⟨⟨next, raised, _⟩, went, ran⟩ := Laws.ok_bind ran
    obtain ⟨kept, moved⟩ := runAt_keeps (here := taken flow scope (some activation)) frames
      (fun _ _ _ _ _ _ _ held at_ wrote => writes _ _ _ _ _ _ _ held at_ wrote) stays _ _ _ _ _ _ holds present went
    cases raised with
    | none => cases ran; exact ⟨kept, fun _ => moved⟩
    | some error =>
      cases ran
      exact ⟨ops.raiseTaken _ _ _ _ _ _ _ kept found (stays moved present), fun not => (not rfl).elim⟩

/-- Keeping the occurrences is a frame. -/
theorem occurrencesFrames : Frames fun before after => after.occurrences = before.occurrences :=
  ⟨fun _ => rfl, fun one two => two.trans one, fun same _ member => same ▸ member⟩

/-- A cancelled occurrence's end listeners keep `inv` and `frame`, of which `rewrite` gives the frames their writes
leave in the draft; a raise rolls back. -/
theorem cancelledEnds_keeps {inv : State → Prop} {frame : State → State → Prop} {ctx : Ctx}
    {hooks : Feature.Listeners.ListenersHooks} {occurrence : Occurrence} (frames : Frames frame)
    (writes : ∀ scope held own source operations chain state after, inv state →
      hooks.apply held ctx scope own source operations chain state = .ok after → inv after.2 ∧ frame state after.2)
    (rewrite : ∀ state chain, inv state → inv (state.rewriteFrames chain) ∧ frame state (state.rewriteFrames chain))
    {state after : State} (holds : inv state)
    (ran : Feature.Listeners.cancelledEnds hooks ctx occurrence state = .ok after) : inv after ∧ frame state after := by
  unfold Feature.Listeners.cancelledEnds at ran
  dsimp only at ran
  obtain ⟨called, first, ran⟩ := Laws.ok_bind ran
  obtain ⟨heldCalled, movedCalled⟩ : inv called ∧ frame state called := by
    unfold Feature.Listeners.calledEnds at first
    split at first
    · obtain ⟨⟨next, raised, chain⟩, went, first⟩ := Laws.ok_bind first
      obtain ⟨kept, moved⟩ := runAt_keeps (here := fun _ => True) frames
        (fun _ _ _ _ _ _ _ held _ wrote => writes _ _ _ _ _ _ _ _ held wrote) (fun _ _ => trivial) _ _ _ _ _ _ holds
        trivial went
      cases raised with
      | none =>
        cases first
        obtain ⟨rewritten, onward⟩ := rewrite next chain kept
        exact ⟨rewritten, frames.trans moved onward⟩
      | some _ => cases first
    · cases first; exact ⟨holds, frames.refl _⟩
  split at ran
  · cases ran; exact ⟨heldCalled, movedCalled⟩
  split at ran
  · cases ran; exact ⟨heldCalled, movedCalled⟩
  obtain ⟨⟨next, raised, chain⟩, went, ran⟩ := Laws.ok_bind ran
  obtain ⟨kept, moved⟩ := runAt_keeps (here := fun _ => True) frames
    (fun _ _ _ _ _ _ _ held _ wrote => writes _ _ _ _ _ _ _ _ held wrote) (fun _ _ => trivial) _ _ _ _ _ _ heldCalled
    trivial went
  cases raised with
  | none =>
    cases ran
    obtain ⟨rewritten, onward⟩ := rewrite next chain kept
    exact ⟨rewritten, frames.trans movedCalled (frames.trans moved onward)⟩
  | some _ => cases ran

/-- A process's listeners at its root `root` keep `inv` and `frame` where their writes, made outward from that root, do;
a raise rolls the input back. -/
theorem listenProcess_keeps {inv : State → Prop} {frame : State → State → Prop} {ctx : Ctx}
    {hooks : Feature.Listeners.ListenersHooks} (frames : Frames frame) {root : ScopeOccurrenceId}
    (writes : ∀ held own source operations chain state after, inv state →
      hooks.apply held ctx root own source operations chain state = .ok after → inv after.2 ∧ frame state after.2)
    {text : String} {listeners : List ExecutionListener} {event : ListenerEvent} {state after : State} (holds : inv state)
    (ran : Feature.Listeners.listenProcess hooks ctx text listeners event root state = .ok after) :
    inv after ∧ frame state after := by
  unfold Feature.Listeners.listenProcess at ran
  obtain ⟨⟨next, raised, _⟩, went, ran⟩ := Laws.ok_bind ran
  obtain ⟨kept, moved⟩ := runAt_keeps (here := fun _ => True) frames
    (fun _ _ _ _ _ _ _ held _ wrote => writes _ _ _ _ _ _ _ held wrote) (fun _ _ => trivial) _ _ _ _ _ _ holds trivial went
  cases raised with
  | none => cases ran; exact ⟨kept, moved⟩
  | some _ => cases ran

/-- A process's listeners at the instance root `root` keep `inv` and `frame` where their writes, made outward from that
root, do. -/
theorem processListen_keeps {inv : State → Prop} {frame : State → State → Prop} {ctx : Ctx}
    {hooks : Feature.Listeners.ListenersHooks} (frames : Frames frame) {root : ScopeOccurrenceId}
    (writes : ∀ held own source operations chain state after, inv state →
      hooks.apply held ctx root own source operations chain state = .ok after → inv after.2 ∧ frame state after.2)
    {event : ListenerEvent} {state after : State} (holds : inv state)
    (ran : Feature.Listeners.processListen hooks ctx event root state = .ok after) : inv after ∧ frame state after := by
  unfold Feature.Listeners.processListen at ran
  split at ran
  · rename_i same
    cases beq_iff_eq.mp same
    exact listenProcess_keeps frames writes holds ran
  · split at ran
    · exact listenProcess_keeps frames writes holds ran
    · cases ran; exact ⟨holds, frames.refl _⟩

/-- A called process's listeners keep `inv` and `frame` where their writes, made outward from the called root, do. -/
theorem calledListen_keeps {inv : State → Prop} {frame : State → State → Prop} {ctx : Ctx}
    {hooks : Feature.Listeners.ListenersHooks} (frames : Frames frame) {root : ScopeOccurrenceId}
    (writes : ∀ held own source operations chain state after, inv state →
      hooks.apply held ctx root own source operations chain state = .ok after → inv after.2 ∧ frame state after.2)
    {process : CalledProcess} {event : ListenerEvent} {state after : State} (holds : inv state)
    (ran : Feature.Listeners.calledListen hooks ctx process event root state = .ok after) : inv after ∧ frame state after :=
  listenProcess_keeps frames writes holds ran

/-- A called process that declares no start listener runs none as its instance starts: the premise
`Proofs.Former.CallInstallsSnapshot` states its Call's begin under (D9). -/
theorem calledStart_silent {ctx : Ctx} {hooks : Feature.Listeners.ListenersHooks} {process : CalledProcess}
    {root : ScopeOccurrenceId} {state : State} (none : ∀ listener ∈ process.listeners, listener.event ≠ some "start") :
    Feature.Listeners.calledListen hooks ctx process .start root state = .ok state := by
  have empty : process.listeners.filter (·.event == some "start") = [] :=
    List.filter_eq_nil_iff.mpr fun listener member => by simpa using none listener member
  unfold Feature.Listeners.calledListen Feature.Listeners.listenProcess
  simp only [empty, Feature.Listeners.runAt]
  rfl

/-- A called process that declares no end listener runs none as its instance ends: the premise
`Proofs.Former.ReturnContinuesCaller` states its Call's return under (D9). -/
theorem calledEnd_silent {ctx : Ctx} {hooks : Feature.Listeners.ListenersHooks} {process : CalledProcess}
    {cancelled : Bool} {root : ScopeOccurrenceId} {state : State}
    (none : ∀ listener ∈ process.listeners, listener.event ≠ some "end") :
    Feature.Listeners.calledListen hooks ctx process (.end cancelled) root state = .ok state := by
  have empty : process.listeners.filter (·.event == some "end") = [] :=
    List.filter_eq_nil_iff.mpr fun listener member => by simpa using none listener member
  unfold Feature.Listeners.calledListen Feature.Listeners.listenProcess
  simp only [empty, Feature.Listeners.runAt]
  rfl

/-- A flow that declares no take listener runs none, so its arrival is what it was: the premise of the proofs that rest
on today's admission (D9), which each arrival discharges here. -/
theorem take_silent {ctx : Ctx} {hooks : Feature.Listeners.ListenersHooks} {flow : FlowId} {scope : ScopeOccurrenceId}
    {source : Option FlowSource} {state : State} (none : ∀ flow record, ctx.program.flow? flow = some record → record.listeners = []) :
    Feature.Listeners.take hooks ctx flow scope source state = .ok (state, .silent) := by
  unfold Feature.Listeners.take
  split
  · rfl
  · rename_i record found
    rw [none _ _ found]
    rfl

/-- Listeners is silent for a program that declares no listener: the premise of the proofs that rest on today's
admission (D9), which each begin and completion discharges here. -/
theorem listen_silent {ctx : Ctx} {hooks : Feature.Listeners.ListenersHooks} {occurrence : Occurrence}
    {leave : Option Leave} {carried : List WriteEvent} {state : State} (none : ∀ id, ctx.program.executionListeners id = []) :
    Feature.Listeners.listen hooks ctx occurrence leave carried state = .ok (state, .silent) := by
  unfold Feature.Listeners.listen Feature.Listeners.listenersAt
  split
  · rfl
  · rename_i heard
    exfalso
    split at heard <;> (try split at heard) <;> simp_all

/-- An occurrence of no element role, a Multi-Instance body's, runs no listener of its own, whatever the program
declares: a body's listeners are its instances' (`Feature.Listeners.listenersAt`), so a body's begin is silent between
its entry and its behaviour. -/
theorem listen_silent_body {ctx : Ctx} {hooks : Feature.Listeners.ListenersHooks} {occurrence : Occurrence}
    {leave : Option Leave} {carried : List WriteEvent} {state : State} (body : occurrence.role.isElement = false) :
    Feature.Listeners.listen hooks ctx occurrence leave carried state = .ok (state, .silent) := by
  unfold Feature.Listeners.listen Feature.Listeners.listenersAt
  simp [body]

/-- A program none of whose processes declares a listener runs none at a process's start or end. -/
theorem processListen_silent {ctx : Ctx} {hooks : Feature.Listeners.ListenersHooks} {event : ListenerEvent}
    {root : ScopeOccurrenceId} {state : State} (own : ctx.program.listeners = [])
    (called : ∀ process ∈ ctx.program.processes, process.listeners = []) :
    Feature.Listeners.processListen hooks ctx event root state = .ok state := by
  unfold Feature.Listeners.processListen
  split
  · unfold Feature.Listeners.listenProcess
    simp only [own, List.filter_nil, Feature.Listeners.runAt]; rfl
  · split
    · rename_i process found
      have listed := Laws.State.calledProcessAt?_mem found
      unfold Feature.Listeners.listenProcess
      simp only [called process listed, List.filter_nil, Feature.Listeners.runAt]; rfl
    · rfl

/-- **A cancelled occurrence that hears nothing changes at most the draft's removed frames**: a Call's called root is copied
back into them although no listener wrote it, so the state itself need not be the same. -/
theorem cancelledEnds_silent {ctx : Ctx} {hooks : Feature.Listeners.ListenersHooks} {occurrence : Occurrence} {state after : State}
    (none : ∀ id, ctx.program.executionListeners id = [])
    (called : ∀ element process, hooks.calledProcess ctx element = some process → process.listeners = [])
    (ran : Feature.Listeners.cancelledEnds hooks ctx occurrence state = .ok after) :
    ∃ frames, after = { state with draft := { state.draft with frames } } := by
  unfold Feature.Listeners.cancelledEnds at ran
  dsimp only at ran
  obtain ⟨ended, calls, ran⟩ := Laws.ok_bind ran
  have same : after = ended := by
    split at ran
    · exact (Except.ok.inj ran).symm
    · simp only [none, List.filter_nil] at ran; exact (Except.ok.inj ran).symm
  subst same
  unfold Feature.Listeners.calledEnds at calls
  split at calls
  · rename_i process _ found
    simp only [called _ _ found, List.filter_nil, Feature.Listeners.runAt] at calls
    rw [← Except.ok.inj calls]
    rw [Laws.State.rewriteFrames_eq]; exact ⟨_, rfl⟩
  · rw [← Except.ok.inj calls]; exact ⟨_, rfl⟩

/-- A cancellation in a program whose elements and called processes declare no listener returns, and changes at most the
draft's removed frames. -/
theorem cancelledEnds_unheard {ctx : Ctx} {hooks : Feature.Listeners.ListenersHooks} (executions : ∀ id, ctx.program.executionListeners id = [])
    (called : ∀ element process, hooks.calledProcess ctx element = some process → process.listeners = []) (occurrence : Occurrence) (state : State) :
    ∃ frames, Feature.Listeners.cancelledEnds hooks ctx occurrence state = .ok { state with draft := { state.draft with frames } } := by
  have own : (ctx.program.executionListeners occurrence.element).filter (·.event == some "end") = [] := by rw [executions]; rfl
  unfold Feature.Listeners.cancelledEnds Feature.Listeners.calledEnds
  split
  · rename_i frame name process _ resolved
    refine ⟨(state.rewriteFrames [frame]).draft.frames, ?_⟩
    simp only [called _ _ resolved, List.filter_nil, Feature.Listeners.runAt, bind, Except.bind, own]
    split <;> simp [Laws.State.rewriteFrames_eq]
  · refine ⟨state.draft.frames, ?_⟩
    simp only [bind, Except.bind, own]
    split <;> rfl

end Kernel.Laws.Listeners
