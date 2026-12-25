module

public import Tallied
public import Writes
public import Strangers
import all Tallied
import all Writes
import all Strangers
import all Siblings
import all Passes
import all Counts
import all Settles
import all Removes
import all Works
import all Cancels
import all Crosses
import all Fired
import all Signalled
import all Stages
import all Unit
import all Leaves
import all Mixed
import all Lineage
import all EqualWrite
import all EqualNames
import all Kernel.State
import all Kernel.State.Items
import all Kernel.State.Wait
import all Kernel.State.Token
import all Kernel.State.Removal
import all Kernel.State.Busy
import all Kernel.State.Draft
import all Kernel.Hooks
import all Kernel.IL.Types
import all Kernel.Step
import all Kernel.Step.Begin
import all Kernel.Step.Stale
import all Kernel.Step.Outputs
import all Kernel.Step.Release
import all Kernel.Registry
import all Kernel.Feature.Flow
import all Kernel.Feature.Data
import all Kernel.Feature.Compensation
import all Kernel.Feature.Subscriptions
import all Kernel.Laws.Step
import all Kernel.Step.Finish
import all Kernel.State.Tree
import all Kernel.Feature.Scopes
import all Kernel.Laws.Hooks

/-! # Spike (K5b, third pilot): the idle check that completes a Sub-Process with outputs

The one kind of unit here that writes: the scope occurrence of an embedded Sub-Process is idle, so the Sub-Process completes in the idle check's own
unit, its output mappings write variables around it, its scope occurrence goes and its tokens leave. -/

@[expose] public section

namespace K5bClosers

open Kernel Kernel.Step Kernel.Feature.Flow Kernel.Proofs.Concurrency.Equal K5bOffered K5bUnit K5bTallied
open Kernel.Laws.State hiding ordered HangsOn Fired
open Kernel.State (atOrBelow below)
open K5bCancels (cancelArea cancelCells cancel_covers without_runs Gone Departed)
open K5bBegins (runs_answer)
open K5bWipes (WipeWrites WipeReads)
open K5bSignalled (Rim Brim Filled)
open K5bWrites (targets held_targets)
open K5bAccuracy (Wired)

local instance waitsClosers : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t u : State} {v w : UnitKey} {x : ScopeOccurrenceId} {entry : ScopeOccurrence} {o : Occurrence} {header : Header} {payload : ScopePayload} {type_ : String}
  {writes : List (String × Value)} {flows : List FlowId}

/-- What the model says of the Sub-Process: it is embedded, in no loop, writes `writes`, and leaves by tokens on `flows`; no InputSet of the program waits
for a write. A condition may. -/
structure Frame (ctx : Ctx) (o : Occurrence) (header : Header) (payload : ScopePayload) (type_ : String) (writes : List (String × Value)) (flows : List FlowId) : Prop where
  declared : ctx.program.element? o.element = some (.scope header payload)
  unstarted : ctx.eventStart payload = none
  unhandled : payload.envelope.compensationHandlers = []
  typed : ctx.program.sourceType? o.element = some type_
  role : o.role = .element
  begun : o.begun = true
  continues : o.continuation = .flow
  jobless : leavesByJobs ctx o = false
  /-- Its output mappings read nothing of the state: literals. -/
  resolves : ∀ (u : State) y, u.interrupted.contains y = false → resolveOutputs ctx o (.scope y) u = .ok writes
  selects : ∀ context, ownFlows ctx (.scope header payload) context = .ok flows
  ordered : ∀ s id, ctx.takeOrder s id = .declared
  unreleased : ∀ events u, releases ctx events u = []

/-- And no condition waits for a write. -/
structure Model (ctx : Ctx) (o : Occurrence) (header : Header) (payload : ScopePayload) (type_ : String) (writes : List (String × Value)) (flows : List FlowId) : Prop
    extends Frame ctx o header payload type_ writes flows where
  deaf : Unoffered Registry.hooks ctx

/-- What the unit starts from. -/
structure Closes (ctx : Ctx) (v : UnitKey) (x : ScopeOccurrenceId) (entry : ScopeOccurrence) (o : Occurrence) (s : State) : Prop where
  rest : Rested ctx.program s
  idles : Idles ctx v x entry o s
  bare : Bare x (some o.id) s
  bound : VarsBound s

/-- Who writes: the Sub-Process's occurrence, named as the unit began. -/
abbrev penned (ref : OccurrenceKey) : Writer := { rule := .outward, source := .occurrence ref }

theorem penned_plain (ref : OccurrenceKey) : Plain (penned ref) := ⟨rfl, rfl, rfl⟩

/-- The outputs written, from where the Sub-Process stands. -/
def wrote (ctx : Ctx) (o : Occurrence) (writes : List (String × Value)) (ref : OccurrenceKey) (u : State) : Outcome := Registry.hooks.writeOutputs ctx o.scope writes (penned ref) u

/-- The unit's end once its scope occurrence is gone: its tokens and its key are recorded and the draft closed. -/
def finishes (ctx : Ctx) (v : UnitKey) (x : ScopeOccurrenceId) (entry : ScopeOccurrence) (o : Occurrence) (flows : List FlowId) (ref : OccurrenceKey) (u : State) : State :=
  K5bTallied.closing v (.idle x) entry.element x ((u.emit (queued ctx false flows) o.scope (leaveSource o)).recordEnd ref .completed)

/-- What the unit does once it wrote. -/
def closed (ctx : Ctx) (v : UnitKey) (x : ScopeOccurrenceId) (entry : ScopeOccurrence) (o : Occurrence) (flows : List FlowId) (ref : OccurrenceKey) (u : State) : State :=
  finishes ctx v x entry o flows ref ((u.withoutRecord o.id).leaveScope ctx.positionLe x)

/-- A write changes the bindings, the write log and the draft alone. -/
structure Penned (s t : State) : Prop where
  same : ∃ variables events facts, t = { s with variables, writes := events, draft := { s.draft with writes := facts } }

theorem Penned.refl (s : State) : Penned s s := ⟨_, _, _, rfl⟩
theorem Penned.trans {s t u : State} (one : Penned s t) (two : Penned t u) : Penned s u := by
  obtain ⟨_, _, _, rfl⟩ := one.same; obtain ⟨_, _, _, rfl⟩ := two.same; exact ⟨_, _, _, rfl⟩

theorem write_penned {writer : Writer} (plain : Plain writer) {base : ScopeOccurrenceId} {binding : String × Value} (ran : Feature.Data.write ctx writer base s binding = .ok t) : Penned s t := by
  obtain ⟨name, value⟩ := binding
  rw [write_landing ctx plain] at ran
  split at ran
  · cases ran
  cases lands : landing ctx base name s with
  | error e => rw [lands] at ran; cases ran
  | ok target =>
    rw [lands] at ran
    simp only [bind, Except.bind] at ran
    split at ran
    · cases ran
    · cases ran; exact ⟨_, _, _, rfl⟩

theorem wrote_penned {ref : OccurrenceKey} (ran : wrote ctx o writes ref s = .ok t) : Penned s t := by
  unfold wrote at ran
  rw [Laws.Registry.hooks_writeOutputs] at ran
  unfold Feature.Data.writeOutputs at ran
  induction writes generalizing s with
  | nil => cases ran; exact .refl _
  | cons first rest ih =>
    rw [List.foldlM_cons] at ran
    cases one : Feature.Data.write ctx (penned ref) o.scope s first with
    | error e => rw [one] at ran; cases ran
    | ok m => rw [one] at ran; exact (write_penned (penned_plain ref) one).trans (ih ran)

/-! ## The unit in one piece -/

/-- How any unit ends that queues tokens alone, whatever it wrote, where nothing waits for a write. -/
theorem closes_written (unlistened : Unlistened ctx) (deaf : Unoffered Registry.hooks ctx) (unreleased : ∀ events u, releases ctx events u = []) {cause : Cause} {element : Option ElementId} {owner : ScopeOccurrenceId}
    (signals : t.batchSignals = []) :
    (conclude Registry.hooks ctx v cause element owner t).map (fun u => { u with reporting := [] }) = .ok (K5bTallied.closing v cause element owner t) := by
  have none_ : ∀ events u, queueReleases ctx events u = u := fun events u => by simp [queueReleases, unreleased]
  have queued : (journalDraft v cause element owner t).batchSignals = [] := by simp [Laws.Step.journalDraft_eq, signals]
  have silent : ∀ (gone : List Occurrence) (u : State), ∃ frames, gone.foldlM (fun state occurrence => Registry.hooks.cancelled ctx occurrence state) u = .ok { u with draft := { u.draft with frames } } := fun gone => by
    clear none_ queued signals
    induction gone with
    | nil => exact fun u => ⟨u.draft.frames, rfl⟩
    | cons o rest ih =>
      intro u
      obtain ⟨frames, one⟩ := unlistened.cancelled o u
      obtain ⟨frames', two⟩ := ih { u with draft := { u.draft with frames } }
      exact ⟨frames', by rw [List.foldlM_cons, one]; exact two⟩
  obtain ⟨u, silent, unframed⟩ : ∃ u, t.draft.cancelled.foldlM (fun state occurrence => Registry.hooks.cancelled ctx occurrence state) t = .ok u ∧
      journalDraft v cause element owner u = journalDraft v cause element owner t := by
    obtain ⟨frames, silent⟩ := silent t.draft.cancelled t
    exact ⟨_, silent, by simp only [Laws.Step.journalDraft_eq, Draft.transition, State.offerCounted]⟩
  unfold conclude
  simp only [silent, unframed, pure, Except.pure, bind, Except.bind, unlistened.processEnd, deaf _ _, none_, queued, List.mapM_nil]
  simp [Except.map, K5bTallied.closing, groupsFresh, writeAheadOfEnd]

/-- The Sub-Process completes. -/
theorem completes (wired : Wired ctx) (model : Frame ctx o header payload type_ writes flows) (idles : Idles ctx v x entry o s) :
    complete Registry.hooks ctx o.id .outgoing (.scope x) .outward [] (begins v s) =
      (wrote ctx o writes (key s o) (begins v s)).map fun u =>
        ((((u.withoutRecord o.id).leaveScope ctx.positionLe x).emit (queued ctx false flows) o.scope (leaveSource o)).recordEnd (key s o) .completed) := by
  obtain ⟨base, restB, itemsB, attachedB, runB⟩ := idles.rest
  have found : (begins v s).occurrence? o.id = some o := by simp [State.occurrence?, idles.record, model.begun, Option.filter]
  have unlistened := K5bSilent.silent wired.stage.admitted
  have deferred_ := fun a b => Laws.Step.deferred_unmarked (K5bThrown.unmarked wired) a b
  have started : (begins v s).startReserved o type_ = (begins v s, o) := by simp [State.startReserved, model.begun]
  obtain ⟨closes, disarms⟩ := K5bPasses.bare_same (s := base) (itemsB ▸ idles.bare) restB.formed (t := begins v s) itemsB.symm attachedB.symm
  unfold complete
  simp only [found, model.typed, started, offerCaught, List.isEmpty_nil, ite_true, closes, bind, Except.bind, pure, Except.pure, Bool.false_eq_true, ite_false]
  rw [Laws.Registry.hooks_leave]
  unfold Feature.Subscriptions.leave
  simp only [disarms, K5bLeaves.select_idle wired, listenEnd, unlistened.listen, bind, Except.bind, pure, Except.pure]
  rw [ite_eq_right (by decide +kernel), ite_eq_left (by decide +kernel)]
  have ref : (begins v s).keyOf o = key s o := by rw [keyOf_eq]; exact begins_key
  simp only [Bool.not_true, Bool.false_eq_true, ite_false, model.resolves (begins v s) x idles.uninterrupted, ref]
  have view : Registry.hooks.writeOutputs ctx o.scope writes { rule := .outward, source := .occurrence (key s o) } (begins v s) = wrote ctx o writes (key s o) (begins v s) := rfl
  rw [view]
  cases ran : wrote ctx o writes (key s o) (begins v s) with
  | error e => rfl
  | ok r =>
    obtain ⟨variables, events, facts, shape⟩ := (wrote_penned ran).same
    have keys : r.keyOf o = key s o := by rw [← ref, shape, keyOf_eq, keyOf_eq]; exact key_congr (instanceOf_seen (base := o.scope) (fun c chain => by cases chain; rfl) rfl)
    have owned : (r.ownedBy o.id).map (·.id) = [x] := by rw [shape]; exact idles.owned
    have calm : r.interruptedIn o.id = false := by
      unfold State.interruptedIn State.localScope?
      cases seat : (r.ownedBy o.id).find? (·.calledInstance.isNone) with
      | none => rfl
      | some one =>
        have : one.id ∈ (r.ownedBy o.id).map (·.id) := List.mem_map.mpr ⟨one, List.mem_of_find?_eq_some seat, rfl⟩
        rw [owned, List.mem_singleton] at this
        simp only [Option.map_some, Option.any_some, this]
        rw [shape]; exact idles.uninterrupted
    have nothing : Registry.hooks.completed ctx o r = .ok r := by
      rw [Laws.Registry.hooks_completed]
      unfold Feature.Compensation.completed
      cases placed : Feature.Compensation.placement ctx o r with
      | none => rfl
      | some at_ =>
        obtain ⟨handler, target⟩ := at_
        have unhandled : handler = none := by
          unfold Feature.Compensation.placement at placed
          simp only [model.declared, Option.bind_some, Element.envelope?, model.unhandled, List.head?_nil] at placed
          split at placed
          · cases placed
          · split at placed
            · split at placed <;> cases placed; rfl
            · split at placed
              · cases placed
              · split at placed <;> cases placed <;> rfl
        obtain ⟨one, list, same⟩ := List.map_eq_singleton_iff.mp owned
        subst unhandled
        have unretained : r.slots.compensation.retainedWithin [x] = [] := by rw [shape]; exact idles.unretained
        have inner : ((((Feature.Compensation.ownedScope? ctx o r).map fun scope => r.slots.compensation.retainedWithin [scope.id]).getD []).mergeSort (Feature.Compensation.retainedBefore ctx)) = [] := by
          unfold Feature.Compensation.ownedScope?
          rw [list]
          split
          · simp only [List.head?_cons, Option.map_some, Option.getD_some, same, unretained, List.mergeSort_nil]
          · simp only [Option.map_none, Option.getD_none, List.mergeSort_nil]
        simp only [inner, Option.isNone_none, List.isEmpty_nil, Bool.and_self, ite_true]
    have removed : r.removeOccurrence ctx.positionLe o.id = (r.withoutRecord o.id).leaveScope ctx.positionLe x := by
      unfold State.removeOccurrence
      have : (r.withoutRecord o.id).ownedBy o.id = r.ownedBy o.id := by simp only [State.ownedBy, withoutRecord_eq]
      simp only [this]
      obtain ⟨one, list, rfl⟩ := List.map_eq_singleton_iff.mp owned
      rw [list, List.mergeSort_singleton]; rfl
    simp only [keys, nothing, calm, Bool.false_eq_true, ite_false, removed, deferred_]
    unfold continueAfter
    simp only [model.continues, Bool.false_eq_true, ite_false]
    rw [Laws.Registry.hooks_outflow]
    unfold outflow leaveBy
    simp only [model.declared, K5bLeaves.rerun_none wired, Bool.and_false, Bool.false_eq_true, ite_false, model.selects, model.ordered, model.jobless, lastFirst, bind, Except.bind, pure, Except.pure]
    rfl

/-- What the unit is at once its Sub-Process completed: what `conclude` takes. -/
def parted (ctx : Ctx) (x : ScopeOccurrenceId) (o : Occurrence) (flows : List FlowId) (ref : OccurrenceKey) (u : State) : State :=
  (((u.withoutRecord o.id).leaveScope ctx.positionLe x).emit (queued ctx false flows) o.scope (leaveSource o)).recordEnd ref .completed

/-- The completion the idle check queues, which its own unit runs. -/
abbrev soleOf (o : Occurrence) (x : ScopeOccurrenceId) : Signal := .complete o.id .outgoing (.scope x) .outward

/-- How the unit goes: it fails as its writes do, or it queues its completion, runs that at once and concludes from what that leaves. -/
structure Stepped (ctx : Ctx) (v : UnitKey) (x : ScopeOccurrenceId) (entry : ScopeOccurrence) (o : Occurrence) (writes : List (String × Value)) (flows : List FlowId) (s : State) : Prop where
  fails : ∀ e, wrote ctx o writes (key s o) (begins v s) = .error e → ∃ e', tally ctx v x entry s = .error e'
  idle : completeIdleScope Registry.hooks ctx entry (begins v s) = .ok ((begins v s).signal (soleOf o x))
  done : ∀ m, wrote ctx o writes (key s o) (begins v s) = .ok m → absorb Registry.hooks ctx 0 ((begins v s).signal (soleOf o x)) = .ok (parted ctx x o flows (key s o) m) ∧
    ∃ h : Failure → Failure, tally ctx v x entry s =
      ((conclude Registry.hooks ctx v (.idle x) entry.element x (parted ctx x o flows (key s o) m)).map fun u => { u with reporting := [] }).mapError h

theorem closer_steps (wired : Wired ctx) (model : Frame ctx o header payload type_ writes flows) (idles : Idles ctx v x entry o s) : Stepped ctx v x entry o writes flows s := by
  obtain ⟨base, restB, itemsB, attachedB, runB⟩ := idles.rest
  have run := runB.symm.trans restB.running
  simp only [runningOf, Prod.mk.injEq] at run
  have found : (begins v s).occurrence? o.id = some o := by simp [State.occurrence?, idles.record, model.begun, Option.filter]
  have unlistened := K5bSilent.silent wired.stage.admitted
  have deferred_ := fun a b => Laws.Step.deferred_unmarked (K5bThrown.unmarked wired) a b
  let sole : Signal := .complete o.id .outgoing (.scope x) .outward
  have queued_ : completeIdleScope Registry.hooks ctx entry (begins v s) = .ok ((begins v s).signal sole) := by
    unfold completeIdleScope
    have unlooping : bodyLoop? (.scope header payload) o = none := by simp [bodyLoop?, model.role]
    simp only [idles.owner, Option.bind_some, found, model.declared, unlooping]
    rw [Laws.Registry.hooks_completeScope]
    unfold Feature.Scopes.completeScope
    have calm : s.interrupted.contains x = false := idles.uninterrupted
    simp only [idles.named, calm, model.unstarted, Feature.Scopes.leaveOf, Option.any_none, Bool.false_and, Bool.false_eq_true, ite_false]
    rfl
  have before : (begins v s).batchSignals = [] := run.2.2.2.1
  have done := completes wired model idles
  have batch : ((begins v s).signal sole).batchSignals.drop 0 = [sole] := by
    show (s.batchSignals ++ [sole]).drop 0 = [sole]
    rw [run.2.2.2.1]; rfl
  have back : { (begins v s).signal sole with batchSignals := ((begins v s).signal sole).batchSignals.take 0 } = begins v s := by
    have same : { begins v s with batchSignals := (begins v s).batchSignals } = begins v s := rfl
    rw [before] at same
    exact same
  have plain : (finishOf? ctx ((begins v s).signal sole) (signalWork Registry.hooks ctx sole)).isNone = true := by
    have none_ : ((begins v s).signal sole).slots.multiInstanceMap[o.id]? = none := idles.unlooped
    unfold finishOf?
    simp only [wired.stage.invariant]
    simp only [signalWork, sole, none_, Option.map_none, Option.isNone_none]
  have fresh : offerFiring ctx ((begins v s).signal sole) = false := idles.unoffered _ rfl
  have standing : stale (begins v s) (signalWork Registry.hooks ctx sole) = false := by simp [stale, signalWork, SignalWork.occurrences, sole, found]
  have ungone : gone (begins v s) (signalWork Registry.hooks ctx sole) = none := by simp [gone, signalWork, sole, found]
  obtain ⟨h, absorbed⟩ : ∃ h : Failure → Failure, absorb Registry.hooks ctx 0 ((begins v s).signal sole) =
      (complete Registry.hooks ctx o.id .outgoing (.scope x) .outward [] (begins v s)).mapError h := by
    refine ⟨locate (((begins v s).occurrence? o.id).map (·.element)), ?_⟩
    unfold absorb
    rw [batch]
    simp only [back, plain, fresh]
    unfold SignalWork.perform
    rw [standing, ungone]
    rfl
  have seeds : (v == UnitKey.ofRoot .seed) = false := by simpa using idles.unseeded
  have none_ : (begins v s).batchSignals.length = 0 := by rw [before]; rfl
  rw [done] at absorbed
  obtain ⟨g, whole⟩ : ∃ g : Failure → Failure, tally ctx v x entry s = (((absorb Registry.hooks ctx 0 ((begins v s).signal sole)).bind
      (conclude Registry.hooks ctx v (.idle x) entry.element x)).mapError g).map fun u => { u with reporting := [] } := by
    refine ⟨locate (entry.element <|> v.parent?.bind fun (parent, _) => s.transitions[parent]?.bind (·.element)), ?_⟩
    unfold tally microStep
    simp only [idles.unrun, seeds, Bool.or_self, Bool.false_eq_true, ite_false, deferred_, bind, Except.bind, queued_, none_]
  refine ⟨fun e ran => ?_, queued_, fun m ran => ?_⟩
  · rw [whole, absorbed, ran]; exact ⟨_, rfl⟩
  · have made : absorb Registry.hooks ctx 0 ((begins v s).signal sole) = .ok (parted ctx x o flows (key s o) m) := by rw [absorbed, ran]; rfl
    refine ⟨made, g, ?_⟩
    rw [whole, made]
    simp only [Except.bind]
    cases conclude Registry.hooks ctx v (.idle x) entry.element x (parted ctx x o flows (key s o) m) <;> rfl

/-- Nothing is batched where the completion has gone but its tokens. -/
theorem parted_quiet {ref : OccurrenceKey} (rest : runningOf s = (.ofRoot .seed, 0, [], [], [], [], {})) (ran : wrote ctx o writes ref (begins v s) = .ok t) :
    (parted ctx x o flows ref t).batchSignals = [] := by
  simp only [runningOf, Prod.mk.injEq] at rest
  obtain ⟨variables, events, facts, rfl⟩ := (wrote_penned ran).same
  unfold parted
  rw [recordEnd_eq, emit_eq]
  show (State.leaveScope _ ctx.positionLe x).batchSignals = []
  rw [(leave_kept _ _ _).1, withoutRecord_eq]; exact rest.2.2.2.1

/-- **The unit in one piece**: its outputs are written, or it fails as they do; then the rest is a function. -/
theorem closer_eq (wired : Wired ctx) (model : Model ctx o header payload type_ writes flows) (idles : Idles ctx v x entry o s) :
    ∃ h : Failure → Failure, tally ctx v x entry s = ((wrote ctx o writes (key s o) (begins v s)).map (closed ctx v x entry o flows (key s o))).mapError h := by
  have steps := closer_steps wired model.toFrame idles
  cases ran : wrote ctx o writes (key s o) (begins v s) with
  | error e => obtain ⟨e', failed⟩ := steps.fails e ran; exact ⟨fun _ => e', failed⟩
  | ok m =>
    obtain ⟨-, h, same⟩ := steps.done m ran
    obtain ⟨base, restB, -, -, runB⟩ := idles.rest
    refine ⟨h, ?_⟩
    rw [same, closes_written (v := v) (K5bSilent.silent wired.stage.admitted) model.deaf model.unreleased (cause := .idle x) (element := entry.element) (owner := x) (parted_quiet (runB.symm.trans restB.running) ran)]
    rfl

end K5bClosers
