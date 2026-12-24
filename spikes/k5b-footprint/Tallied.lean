module

public import Siblings
public import Passes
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
import all Kernel.Registry
import all Kernel.Feature.Flow
import all Kernel.Feature.Compensation
import all Kernel.Feature.Subscriptions
import all Kernel.Laws.Step

import all Kernel.Step.Finish
import all Kernel.State.Tree
import all Kernel.State.MultiInstanceRun
import all Kernel.Feature.Scopes
import all Kernel.Feature.MultiInstance
import all Kernel.Feature.Subscriptions.Conditions
import all Kernel.Laws.Hooks

/-! # Spike (K5b, second trial): the idle check that counts an instance

The unit two instances of one loop meet in: the scope occurrence of a Sub-Process an instance ran is idle, so the Sub-Process completes, its
scope occurrence and the instance's are left, and the loop counts it. -/

@[expose] public section

namespace K5bTallied

open Kernel Kernel.Step Kernel.Proofs.Concurrency.Equal K5bOffered K5bSiblings K5bInstances K5bPasses
open Kernel.Laws.State hiding ordered HangsOn Fired
open Kernel.State (atOrBelow below)
open K5bCancels (cancelCells cancel_covers without_runs)
open K5bBegins (runs_answer)
open K5bSignalled (Rim Filled)
open K5bAccuracy (Wired)

local instance : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t u : State} {v : UnitKey} {body : OccurrenceId} {y : ScopeOccurrenceId} {entry : ScopeOccurrence} {o : Occurrence} {loop : MultiInstance} {index : Nat} {record : MultiInstanceRecord} {header : Header} {payload : ScopePayload} {type_ : String}

/-- What the model says of the Sub-Process: it is embedded, brings the loop nothing, stands no job at its end and has no compensation handler. -/
structure Counted (ctx : Ctx) (o : Occurrence) (loop : MultiInstance) (body : OccurrenceId) (header : Header) (payload : ScopePayload) (type_ : String) : Prop where
  declared : ctx.program.element? o.element = some (.scope header payload)
  /-- It is no Event Sub-Process, as `Ctx` reads one. -/
  unstarted : ctx.eventStart payload = none
  unmapped : payload.envelope.outputs = []
  unhandled : payload.envelope.compensationHandlers = []
  typed : ctx.program.sourceType? o.element = some type_
  role : o.role = .element
  begun : o.begun = true
  continues : o.continuation = .multiInstance body
  unconditional : loop.completionCondition = none
  outputless : loop.outputDataItem = none
  jobless : loop.asyncAfter = false

/-- What the unit starts from. -/
structure Idles (ctx : Ctx) (v : UnitKey) (y : ScopeOccurrenceId) (entry : ScopeOccurrence) (o : Occurrence) (s : State) : Prop where
  /-- Its items are a well-formed state's, whatever its loops' records are. -/
  rest : ∃ base, Rested ctx.program base ∧ base.openItems = s.openItems ∧ base.attached = s.attached ∧ runningOf base = runningOf s
  unrun : s.transitions.contains v = false
  unseeded : v ≠ .ofRoot .seed
  unoffered : ∀ s' : State, s'.issuing = v → offerFiring ctx s' = false
  named : entry.id = y
  owner : entry.occurrence = some o.id
  element : entry.element = some o.element
  record : s.occurrenceMap[o.id]? = some o
  bare : ∀ item ∈ itemList s.openItems, item.id.occurrence ≠ o.id ∧ item.attachedTo ≠ some o.id
  owned : (s.ownedBy o.id).map (·.id) = [y]
  uninterrupted : s.interrupted.contains y = false
  unretained : s.slots.compensation.retainedWithin [y] = []
  unlooped : s.slots.multiInstanceMap[o.id]? = none

/-- The state its body starts in. -/
abbrev begins (v : UnitKey) (s : State) : State := { s with issuing := v, issueNext := 0 }

/-- What the Sub-Process's completion leaves for the loop to count. -/
def leftFor (ctx : Ctx) (v : UnitKey) (y : ScopeOccurrenceId) (o : Occurrence) (s : State) : State :=
  let w := ((begins v s).withoutRecord o.id).leaveScope ctx.positionLe y
  { w with draft := { w.draft with offered := 0 } }

/-- How any unit that queues nothing ends. -/
def closing (v : UnitKey) (cause : Cause) (element : Option ElementId) (owner : ScopeOccurrenceId) (t : State) : State :=
  { (journalDraft v cause element owner t).queueBatch v (fun _ => none) with issuing := .ofRoot .seed, issueNext := 0, reporting := [] }

theorem closes (unlistened : Unlistened ctx) {cause : Cause} {element : Option ElementId} {owner : ScopeOccurrenceId} (signals : t.batchSignals = []) (unwritten : t.writes = []) :
    (conclude Registry.hooks ctx v cause element owner t).map (fun u => { u with reporting := [] }) = .ok (closing v cause element owner t) := by
  have quiet : Registry.hooks.written ctx [] (journalDraft v cause element owner t) = .ok (journalDraft v cause element owner t) := by
    rw [Laws.Registry.hooks_written]
    unfold Feature.Subscriptions.offerWrites Feature.Subscriptions.offerBeside
    rfl
  have none_ : ∀ u, queueReleases ctx ([] : List WriteEvent) u = u := fun u => by simp [queueReleases, releases]
  have queued : (journalDraft v cause element owner t).batchSignals = [] := by simp [Laws.Step.journalDraft_eq, signals]
  have silent : ∀ (gone : List Occurrence) (u : State), ∃ frames, gone.foldlM (fun state occurrence => Registry.hooks.cancelled ctx occurrence state) u = .ok { u with draft := { u.draft with frames } } := fun gone => by
    clear quiet none_ queued signals unwritten
    induction gone with
    | nil => exact fun u => ⟨u.draft.frames, rfl⟩
    | cons o rest ih =>
      intro u
      obtain ⟨frames, one⟩ := unlistened.cancelled o u
      obtain ⟨frames', two⟩ := ih { u with draft := { u.draft with frames } }
      exact ⟨frames', by rw [List.foldlM_cons, one]; exact two⟩
  obtain ⟨u, silent, unframed, unwritten⟩ : ∃ u, t.draft.cancelled.foldlM (fun state occurrence => Registry.hooks.cancelled ctx occurrence state) t = .ok u ∧
      journalDraft v cause element owner u = journalDraft v cause element owner t ∧ u.writes = [] := by
    obtain ⟨frames, silent⟩ := silent t.draft.cancelled t
    exact ⟨_, silent, by simp only [Laws.Step.journalDraft_eq, Draft.transition, State.offerCounted], unwritten⟩
  unfold conclude
  simp only [silent, unframed, pure, Except.pure, bind, Except.bind, unlistened.processEnd, unwritten, List.drop_nil, quiet, none_, queued, List.mapM_nil]
  simp [Except.map, closing, groupsFresh, writeAheadOfEnd]

/-- Leaving a scope occurrence keeps every loop whose body lies outside it. -/
theorem cleared_apart {le : Issue → Issue → Bool} (apart : ∀ z, atOrBelow y z = true → record.scope ≠ z) (stands : s.slots.multiInstanceMap[body]? = some record) :
    (s.leaveScope le y).slots.multiInstanceMap[body]? = some record := by
  show (clearRuns _ s.slots.multiInstanceMap (s.subtree le y))[body]? = some record
  have inside : ∀ z ∈ s.subtree le y, record.scope ≠ z := fun z member => apart z (by
    rcases (mem_subtree s le y z).mp member with rfl | nested
    · simp [atOrBelow]
    · simp [atOrBelow, ((mem_nestedKeys s y z).mp nested).2])
  generalize s.slots.multiInstanceMap = runs at stands
  generalize s.subtree le y = scopes at inside
  unfold clearRuns
  induction scopes generalizing runs with
  | nil => exact stands
  | cons z rest ih =>
    refine ih _ ?_ fun z' member => inside z' (.tail _ member)
    rw [clearRun_at, stands]
    simp [inside z (.head _)]

/-- The Sub-Process completes, and its loop counts it. -/
theorem completes (wired : Wired ctx) (counted : Counted ctx o loop body header payload type_) (idles : Idles ctx v y entry o s) (counting : Counting ctx body o.scope loop index record)
    (stands : s.slots.multiInstanceMap[body]? = some record) (outside : ¬ atOrBelow y record.scope = true) :
    complete Registry.hooks ctx o.id .outgoing (.scope y) .outward [] (begins v s) =
      .ok ((put body ((Ending.completed none).on index record) (some ()) ((leftFor ctx v y o s).leaveScope ctx.positionLe o.scope)).recordEnd ((begins v s).keyOf o) .completed) := by
  obtain ⟨base, restB, itemsB, attachedB, runB⟩ := idles.rest
  have run := runB.symm.trans restB.running
  simp only [runningOf, Prod.mk.injEq] at run
  have found : (begins v s).occurrence? o.id = some o := by simp [State.occurrence?, idles.record, counted.begun, Option.filter]
  have unlistened := K5bSilent.silent wired.stage.admitted
  have deferred_ := fun a b => Laws.Step.deferred_unmarked (K5bThrown.unmarked wired) a b
  have started : (begins v s).startReserved o type_ = (begins v s, o) := by simp [State.startReserved, counted.begun]
  obtain ⟨closes, disarms⟩ := bare_same (s := base) (itemsB ▸ idles.bare) restB.formed (t := begins v s) itemsB.symm attachedB.symm
  unfold complete
  simp only [found, counted.typed, started, offerCaught, List.isEmpty_nil, ite_true, closes, bind, Except.bind, pure, Except.pure, Bool.false_eq_true, ite_false]
  rw [Laws.Registry.hooks_leave]
  unfold Feature.Subscriptions.leave
  simp only [disarms, K5bLeaves.select_idle wired, listenEnd, unlistened.listen, bind, Except.bind, pure, Except.pure]
  rw [ite_eq_right (by decide +kernel), ite_eq_left (by decide +kernel)]
  have outputs : resolveOutputs ctx o (.scope y) (begins v s) = .ok [] := by
    unfold resolveOutputs
    simp only [idles.uninterrupted, Bool.false_eq_true, ite_false, counted.declared, Option.bind_some, Element.envelope?, Option.map_some, Option.getD_some, counted.unmapped, Ctx.requireMappingsWith, Ctx.evaluateMappingsWith, List.foldlM_nil, bind, Except.bind, pure, Except.pure, ite_true, lastWrites, keyed, List.foldr_nil, List.mergeSort_nil]
  have written : ∀ writer, Registry.hooks.writeOutputs ctx o.scope [] writer (begins v s) = .ok (begins v s) := fun writer => by rw [Laws.Registry.hooks_writeOutputs]; rfl
  have owned : ((begins v s).ownedBy o.id).map (·.id) = [y] := idles.owned
  have calm : (begins v s).interruptedIn o.id = false := by
    unfold State.interruptedIn State.localScope?
    cases seat : ((begins v s).ownedBy o.id).find? (·.calledInstance.isNone) with
    | none => rfl
    | some one =>
      have : one.id ∈ ((begins v s).ownedBy o.id).map (·.id) := List.mem_map.mpr ⟨one, List.mem_of_find?_eq_some seat, rfl⟩
      rw [owned, List.mem_singleton] at this
      simp only [Option.map_some, Option.any_some, this]
      exact idles.uninterrupted
  have nothing : Registry.hooks.completed ctx o (begins v s) = .ok (begins v s) := by
    rw [Laws.Registry.hooks_completed]
    unfold Feature.Compensation.completed
    cases placed : Feature.Compensation.placement ctx o (begins v s) with
    | none => rfl
    | some at_ =>
      obtain ⟨handler, target⟩ := at_
      have unhandled : handler = none := by
        unfold Feature.Compensation.placement at placed
        simp only [counted.declared, Option.bind_some, Element.envelope?, counted.unhandled, List.head?_nil] at placed
        split at placed
        · cases placed
        · split at placed
          · split at placed <;> cases placed; rfl
          · split at placed
            · cases placed
            · split at placed <;> cases placed <;> rfl
      obtain ⟨one, list, same⟩ := List.map_eq_singleton_iff.mp owned
      subst unhandled
      have inner : ((((Feature.Compensation.ownedScope? ctx o (begins v s)).map fun scope => s.slots.compensation.retainedWithin [scope.id]).getD []).mergeSort (Feature.Compensation.retainedBefore ctx)) = [] := by
        unfold Feature.Compensation.ownedScope?
        rw [list]
        split
        · simp only [List.head?_cons, Option.map_some, Option.getD_some, same, idles.unretained, List.mergeSort_nil]
        · simp only [Option.map_none, Option.getD_none, List.mergeSort_nil]
      simp only [inner, Option.isNone_none, List.isEmpty_nil, Bool.and_self, ite_true]
  have removed : (begins v s).removeOccurrence ctx.positionLe o.id = ((begins v s).withoutRecord o.id).leaveScope ctx.positionLe y := by
    unfold State.removeOccurrence
    have : ((begins v s).withoutRecord o.id).ownedBy o.id = (begins v s).ownedBy o.id := by simp only [State.ownedBy, withoutRecord_eq]
    simp only [this]
    obtain ⟨one, list, rfl⟩ := List.map_eq_singleton_iff.mp owned
    rw [list, List.mergeSort_singleton]; rfl
  simp only [Bool.not_true, Bool.false_eq_true, ite_false, outputs, written, nothing, calm, removed, deferred_]
  unfold continueAfter
  simp only [counted.continues, Bool.false_eq_true, ite_false, Laws.Registry.hooks_evaluateTaken]
  generalize made : ((begins v s).withoutRecord o.id).leaveScope ctx.positionLe y = w
  have unwritten : w.writes = [] := by rw [← made]; exact run.2.2.2.2.2.1
  have still : w.slots.multiInstanceMap[body]? = some record := by
    rw [← made]
    exact cleared_apart (s := (begins v s).withoutRecord o.id) (fun z inside at_ => outside (at_ ▸ inside)) stands
  have dropped : w.writes.drop w.draft.offered = [] := by rw [unwritten]; exact List.drop_nil
  have marked : markOffered .ran w w = { w with draft := { w.draft with offered := 0 } } := by simp [markOffered, unwritten]
  simp only [dropped, Feature.Subscriptions.evaluateTaken, Feature.Subscriptions.offerBeside, List.foldlM_nil, bind, Except.bind, pure, Except.pure, List.any_nil, Bool.false_eq_true, ite_false, marked]
  rw [completed_counts wired (kept := []) (u := { w with draft := { w.draft with offered := 0 } }) counting counted.unconditional (.inr ⟨by rw [counted.role]; rfl, counted.jobless, rfl⟩) still]
  have checked : ∀ u, Feature.MultiInstance.checkInstance ctx loop (record.asRun body) index o.scope [] (Feature.MultiInstance.resultNames ctx loop (record.asRun body) []) u = .ok none := fun u => by
    simp [Feature.MultiInstance.checkInstance, Feature.MultiInstance.submitted, Feature.MultiInstance.resultNames, Feature.MultiInstance.holdsCounts, uncounted wired, counted.outputless, bind, Except.bind]
  rw [checked]
  subst made
  rfl

theorem leave_kept (u : State) (le : Issue → Issue → Bool) (z : ScopeOccurrenceId) : (u.leaveScope le z).batchSignals = u.batchSignals ∧ (u.leaveScope le z).writes = u.writes := ⟨rfl, rfl⟩
theorem put_kept (id : OccurrenceId) (r : MultiInstanceRecord) (touched : Option Unit) (u : State) : (put id r touched u).batchSignals = u.batchSignals ∧ (put id r touched u).writes = u.writes := ⟨rfl, rfl⟩
theorem ended_kept (u : State) (key : OccurrenceKey) (state : Terminal) : (u.recordEnd key state).batchSignals = u.batchSignals ∧ (u.recordEnd key state).writes = u.writes := by rw [recordEnd_eq]; exact ⟨rfl, rfl⟩

/-- **The unit**, as its cells see it. -/
def tally (ctx : Ctx) (v : UnitKey) (y : ScopeOccurrenceId) (entry : ScopeOccurrence) (s : State) : Outcome :=
  (microStep Registry.hooks ctx v (.idle y) entry.element y (completeIdleScope Registry.hooks ctx entry) s).map fun t => { t with reporting := [] }

/-- What the unit leaves, `record` being what the loop's record was. -/
def tallied (ctx : Ctx) (v : UnitKey) (y : ScopeOccurrenceId) (entry : ScopeOccurrence) (o : Occurrence) (body : OccurrenceId) (index : Nat) (record : MultiInstanceRecord) (s : State) : State :=
  closing v (.idle y) entry.element y
    ((put body ((Ending.completed none).on index record) (some ()) ((leftFor ctx v y o s).leaveScope ctx.positionLe o.scope)).recordEnd ((begins v s).keyOf o) .completed)

/-- **The unit in one piece.** -/
theorem tally_eq (wired : Wired ctx) (counted : Counted ctx o loop body header payload type_) (idles : Idles ctx v y entry o s) (counting : Counting ctx body o.scope loop index record)
    (stands : s.slots.multiInstanceMap[body]? = some record) (outside : ¬ atOrBelow y record.scope = true) : tally ctx v y entry s = .ok (tallied ctx v y entry o body index record s) := by
  obtain ⟨base, restB, itemsB, attachedB, runB⟩ := idles.rest
  have run := runB.symm.trans restB.running
  simp only [runningOf, Prod.mk.injEq] at run
  have found : (begins v s).occurrence? o.id = some o := by simp [State.occurrence?, idles.record, counted.begun, Option.filter]
  have unlistened := K5bSilent.silent wired.stage.admitted
  have deferred_ := fun a b => Laws.Step.deferred_unmarked (K5bThrown.unmarked wired) a b
  let sole : Signal := .complete o.id .outgoing (.scope y) .outward
  have queued : completeIdleScope Registry.hooks ctx entry (begins v s) = .ok ((begins v s).signal sole) := by
    unfold completeIdleScope
    have unlooping : bodyLoop? (.scope header payload) o = none := by simp [bodyLoop?, counted.role]
    simp only [idles.owner, Option.bind_some, found, counted.declared, unlooping]
    rw [Laws.Registry.hooks_completeScope]
    unfold Feature.Scopes.completeScope
    have calm : s.interrupted.contains y = false := idles.uninterrupted
    simp only [idles.named, calm, counted.unstarted, Feature.Scopes.leaveOf, Option.any_none, Bool.false_and, Bool.false_eq_true, ite_false]
    rfl
  have before : (begins v s).batchSignals = [] := run.2.2.2.1
  have done := completes wired counted idles counting stands outside
  generalize left : (put body ((Ending.completed none).on index record) (some ()) ((leftFor ctx v y o s).leaveScope ctx.positionLe o.scope)).recordEnd ((begins v s).keyOf o) .completed = w at done
  have quiet : w.batchSignals = [] ∧ w.writes = [] := by
    rw [← left]
    have one := leave_kept ((begins v s).withoutRecord o.id) ctx.positionLe y
    have two := leave_kept (leftFor ctx v y o s) ctx.positionLe o.scope
    have start : (leftFor ctx v y o s).batchSignals = [] ∧ (leftFor ctx v y o s).writes = [] := ⟨one.1.trans run.2.2.2.1, one.2.trans run.2.2.2.2.2.1⟩
    exact ⟨((ended_kept _ _ _).1.trans (put_kept _ _ _ _).1).trans (two.1.trans start.1), ((ended_kept _ _ _).2.trans (put_kept _ _ _ _).2).trans (two.2.trans start.2)⟩
  have absorbed : absorb Registry.hooks ctx 0 ((begins v s).signal sole) = .ok w := by
    unfold absorb
    have batch : ((begins v s).signal sole).batchSignals.drop 0 = [sole] := by
      show (s.batchSignals ++ [sole]).drop 0 = [sole]
      rw [run.2.2.2.1]; rfl
    have same : { begins v s with batchSignals := (begins v s).batchSignals } = begins v s := rfl
    have back : { (begins v s).signal sole with batchSignals := ((begins v s).signal sole).batchSignals.take 0 } = begins v s := by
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
    rw [batch]
    simp only [back, plain, fresh]
    unfold SignalWork.perform
    rw [standing, ungone]
    show (if (true && true && !false) = true then (complete Registry.hooks ctx o.id .outgoing (.scope y) .outward [] (begins v s)).mapError _ else _) = _
    rw [done]; rfl
  have after := closes (v := v) unlistened (cause := .idle y) (element := entry.element) (owner := y) quiet.1 quiet.2
  unfold tally microStep tallied
  rw [left]
  have seeds : (v == UnitKey.ofRoot .seed) = false := by simpa using idles.unseeded
  have none_ : (begins v s).batchSignals.length = 0 := by rw [before]; rfl
  simp only [idles.unrun, seeds, Bool.or_self, Bool.false_eq_true, ite_false, deferred_, bind, Except.bind, queued, none_, absorbed]
  cases concluded : conclude Registry.hooks ctx v (.idle y) entry.element y w with
  | error _ => rw [concluded] at after; cases after
  | ok _ => rw [concluded] at after; exact after

/-- Another record in the loop changes nothing the unit starts from. -/
theorem Idles.puts (idles : Idles ctx v y entry o s) (other : o.id ≠ body) (r : MultiInstanceRecord) (touched : Option Unit) : Idles ctx v y entry o (put body r touched s) where
  rest := idles.rest
  unrun := idles.unrun
  unseeded := idles.unseeded
  unoffered := idles.unoffered
  named := idles.named
  owner := idles.owner
  element := idles.element
  record := idles.record
  bare := idles.bare
  owned := idles.owned
  uninterrupted := idles.uninterrupted
  unretained := idles.unretained
  unlooped := by
    show (s.slots.multiInstanceMap.insert body r)[o.id]? = none
    rw [Std.ExtTreeMap.getElem?_insert]; simp [Ne.symm other, idles.unlooped]

/-- The end of a unit does not read the loop's record. -/
theorem closing_put {cause : Cause} {element : Option ElementId} {owner : ScopeOccurrenceId} (r r' : MultiInstanceRecord) (key : OccurrenceKey) (w : State) :
    closing v cause element owner ((put body r (some ()) w).recordEnd key .completed) = put body r (some ()) (closing v cause element owner ((put body r' (some ()) w).recordEnd key .completed)) := by
  have twice := put_put (body := body) r r' (some ()) (some ()) w
  simp only [closing, recordEnd_eq, Laws.Step.journalDraft_eq, State.queueBatch] at *
  rw [← twice]
  rfl

theorem leftFor_same (r : MultiInstanceRecord) (touched : Option Unit) : Same body (leftFor ctx v y o (put body r touched s)) (leftFor ctx v y o s) := by
  have start : Same body (begins v (put body r touched s)) (begins v s) := by
    obtain ⟨runs, marks, same, one, two⟩ := put_same (body := body) r touched s
    exact ⟨runs, marks, by rw [show begins v (put body r touched s) = { put body r touched s with issuing := v, issueNext := 0 } from rfl, same], one, two⟩
  obtain ⟨runs, marks, same, one, two⟩ := (start.forgets o.id).leave ctx.positionLe y
  exact ⟨runs, marks, by unfold leftFor; dsimp only; rw [same], one, two⟩

/-- What the loop's record must say for the unit to count in it. -/
structure Fits (ctx : Ctx) (body : OccurrenceId) (o : Occurrence) (y : ScopeOccurrenceId) (loop : MultiInstance) (index : Nat) (record : MultiInstanceRecord) : Prop where
  counting : Counting ctx body o.scope loop index record
  outside : ¬ atOrBelow y record.scope = true

/-- **The whole unit is even**: whatever its loop has counted, it does the same and counts one more. -/
theorem tally_even (wired : Wired ctx) (counted : Counted ctx o loop body header payload type_) (idles : Idles ctx v y entry o s) (other : o.id ≠ body) (fits : Fits ctx body o y loop index record)
    (stands : s.slots.multiInstanceMap[body]? = some record) : Even body (Fits ctx body o y loop index) ((Ending.completed none).on index) (lift (tally ctx v y entry)) s := by
  intro r touched fits'
  have keys : (begins v (put body r touched s)).keyOf o = (begins v s).keyOf o := by
    obtain ⟨runs, marks, same, -, -⟩ := put_same (body := body) r touched s
    rw [show begins v (put body r touched s) = swap runs marks (begins v s) by rw [show begins v (put body r touched s) = { put body r touched s with issuing := v, issueNext := 0 } from rfl, same]]
    exact swap_key ..
  unfold lift
  rw [tally_eq wired counted idles fits.counting stands fits.outside, tally_eq wired counted (idles.puts other r touched) fits'.counting (by simp [put]) fits'.outside]
  simp only [Except.map, tallied, keys, ((leftFor_same (ctx := ctx) (v := v) (y := y) (o := o) (body := body) (s := s) r touched).leave ctx.positionLe o.scope).puts]
  rw [closing_put _ ((Ending.completed none).on index record)]

/-! ## The cells it runs in -/

/-- The state its scope occurrence is left in, and the one the loop counts in. -/
abbrev first (o : Occurrence) (v : UnitKey) (s : State) : State := (begins v s).withoutRecord o.id

/-- What the unit touches: the record of the Sub-Process, what its scope occurrence and the instance's hold, the loop's record and its own ends. -/
def tallyCells (ctx : Ctx) (v : UnitKey) (y : ScopeOccurrenceId) (o : Occurrence) (body : OccurrenceId) (s : State) : Kernel.Proofs.Concurrency.Equal.Footprint where
  reads c := Rim v c ∨ (cancelCells o.id y o (begins v s)).reads c ∨ LeaveReads y (first o v s) c ∨ LeaveReads o.scope (leftFor ctx v y o s) c ∨ OfLoop body c
  writes c := Rim v c ∨ (cancelCells o.id y o (begins v s)).writes c ∨ Leaves y (first o v s) c ∨ Leaves o.scope (leftFor ctx v y o s) c ∨ OfLoop body c

theorem tally_covers (c : Cell) (written : (tallyCells ctx v y o body s).writes c) (keyed : ¬ c.Scan) : (tallyCells ctx v y o body s).reads c := by
  rcases written with own | gone | one | two | loop
  · exact .inl own
  · exact .inr (.inl (cancel_covers c gone keyed))
  · exact .inr (.inr (.inl (.left one keyed)))
  · exact .inr (.inr (.inr (.inl (.left two keyed))))
  · exact .inr (.inr (.inr (.inr loop)))

/-- The states the unit runs in, `s` being the one its cells are named at. -/
structure Tallying (ctx : Ctx) (v : UnitKey) (y : ScopeOccurrenceId) (entry : ScopeOccurrence) (o : Occurrence) (body : OccurrenceId) (loop : MultiInstance) (index : Nat) (record : MultiInstanceRecord) (s u : State) : Prop where
  idles : Idles ctx v y entry o u
  fits : Fits ctx body o y loop index record
  stands : u.slots.multiInstanceMap[body]? = some record
  one : Clearable y (first o v s) (first o v u)
  two : Clearable o.scope (leftFor ctx v y o s) (leftFor ctx v y o u)

/-- A step that changes only what every unit's own run is. -/
theorem running_runs {Holds : State → Prop} {f : State → State} (alike : ∀ u u', Cell.running.Agree u u' → Cell.running.Agree (f u) (f u')) (else_ : ∀ (u : State) (c : Cell), c ≠ .running → c.Agree u (f u)) (t : State) :
    Runs Holds (fun u => .ok (f u, ())) (tallyCells ctx v y o body s) t := by
  refine ⟨LocalAt.step tally_covers fun u _ agree => ⟨rfl, fun c => ?_⟩, fun _ _ _ _ failed => by cases failed⟩
  by_cases run : c = .running
  · subst run; exact .inl ⟨.inl .running, fun _ => alike _ _ (agree _ (.inl .running))⟩
  · exact .inr ⟨else_ _ _ run, else_ _ _ run⟩

theorem putting_runs {Holds : State → Prop} (r : MultiInstanceRecord) (t : State) : Runs Holds (fun u => .ok (put body r (some ()) u, ())) (tallyCells ctx v y o body s) t := by
  refine ⟨LocalAt.step tally_covers fun u _ _ => ⟨rfl, fun c => ?_⟩, fun _ _ _ _ failed => by cases failed⟩
  by_cases own : OfLoop body c
  · exact .inl ⟨.inr (.inr (.inr (.inr own))), fun _ => by show c.Agree (put body r (some ()) t) (put body r (some ()) u); exact put_loop own t u⟩
  · exact .inr ⟨by show c.Agree t (put body r (some ()) t); exact put_agrees own t, by show c.Agree u (put body r (some ()) u); exact put_agrees own u⟩

theorem closing_runs {cause : Cause} {element : Option ElementId} {owner : ScopeOccurrenceId} (left : Filled [] [] t) (issuing : t.issuing = v) :
    Runs (fun u => Filled [] [] u ∧ u.issuing = v) (fun u => .ok (closing v cause element owner u, ())) (tallyCells ctx v y o body s) t := by
  refine Runs.widen (F := ⟨Rim v, Rim v⟩) ⟨fun t' held' agree u a ran => ?_, fun _ _ _ _ failed => by cases failed⟩ (fun _ => .inl) (fun _ => .inl) tally_covers
  cases ran
  obtain ⟨left', issuing'⟩ := held'
  have run := agree _ .running
  simp only [Cell.Agree, runningOf, Prod.mk.injEq] at run
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := run
  have report := agree _ .idled
  refine ⟨_, rfl, fun c => ?_⟩
  simp only [closing, queueBatch_grouped_eq, Laws.Step.journalDraft_eq, left.signals, left'.signals, left.tokens, left'.tokens, left.intents, left'.intents, List.isEmpty_nil, ite_true]
  cases c
  case running => exact ⟨fun _ _ => rfl, fun h => absurd .running h⟩
  case transition key =>
    by_cases same : v = key
    · subst same; exact ⟨fun _ _ => by simp [Cell.Agree, r7], fun h => absurd .transition h⟩
    · exact ⟨fun h => (by cases h; exact absurd rfl same), fun _ => by simp [Cell.Agree, Std.ExtTreeMap.getElem?_insert, same]⟩
  case idled key =>
    by_cases same : v = key
    · subst same; exact ⟨fun _ _ => by simp only [Cell.Agree, issuing, issuing']; exact idleReport_congr _ report, fun h => absurd .idled h⟩
    · exact ⟨fun h => (by cases h; exact absurd rfl same), fun _ => by simp only [Cell.Agree, issuing, issuing']; exact ⟨idleReport_other _ _ same, idleReport_other _ _ same⟩⟩
  all_goals exact ⟨fun h _ => agree _ h, fun _ => ⟨rfl, rfl⟩⟩

/-- What is queued as the unit ends: nothing. -/
theorem Tallying.filled {r : MultiInstanceRecord} {key : OccurrenceKey} (at_ : Tallying ctx v y entry o body loop index record s u) :
    Filled [] [] ((put body r (some ()) ((leftFor ctx v y o u).leaveScope ctx.positionLe o.scope)).recordEnd key .completed) ∧ ((put body r (some ()) ((leftFor ctx v y o u).leaveScope ctx.positionLe o.scope)).recordEnd key .completed).issuing = v := by
  obtain ⟨base, restB, _, _, runB⟩ := at_.idles.rest
  have run := runB.symm.trans restB.running
  simp only [runningOf, Prod.mk.injEq] at run
  have leaves : ∀ (w : State) (z : ScopeOccurrenceId), Filled [] [] w ∧ w.issuing = v → Filled [] [] (w.leaveScope ctx.positionLe z) ∧ (w.leaveScope ctx.positionLe z).issuing = v := fun w z ⟨left, issuing⟩ => by
    rw [leave_erased]
    obtain ⟨signals, tokens, intents, writes, issues⟩ := K5bCancels.clear_batches (x := z) ctx.positionLe w
    exact ⟨⟨signals.trans left.signals, tokens left.tokens, intents.trans left.intents, writes.trans left.unwritten⟩, issues.trans issuing⟩
  have start : Filled [] [] (first o v u) ∧ (first o v u).issuing = v := ⟨⟨run.2.2.2.1, run.2.2.1, run.2.2.2.2.1, run.2.2.2.2.2.1⟩, rfl⟩
  obtain ⟨left, issues⟩ := leaves _ y start
  obtain ⟨left, issues⟩ := leaves (leftFor ctx v y o u) o.scope ⟨⟨left.signals, left.tokens, left.intents, left.unwritten⟩, issues⟩
  rw [recordEnd_eq]
  exact ⟨⟨left.signals, left.tokens, left.intents, left.unwritten⟩, issues⟩

/-- **The whole unit runs in its cells.** -/
theorem tally_held (wired : Wired ctx) (counted : Counted ctx o loop body header payload type_) (around : Above y o.scope) (at_ : Tallying ctx v y entry o body loop index record s s) :
    Runs (Tallying ctx v y entry o body loop index record s) (lift (tally ctx v y entry)) (tallyCells ctx v y o body s) s := by
  let after := (Ending.completed none).on index record
  let G := tallyCells ctx v y o body s
  let Mid : (State → State) → State → Prop := fun f w => ∃ u, Tallying ctx v y entry o body loop index record s u ∧ w = f u
  have mids : ∀ (f g : State → State) (w t : State) (a : Unit), Mid f w → (∀ c, G.reads c → c.Agree (f s) w) → (.ok (g w, ()) : Except Failure (State × Unit)) = .ok (t, a) → Mid (fun u => g (f u)) t := fun f g w t a held _ ran => by
    obtain ⟨u, tallying, rfl⟩ := held; cases ran; exact ⟨u, tallying, rfl⟩
  have none_ : ∀ {γ : Type} (f : State → State) (e : Failure), (.ok (f s, ()) : Except Failure (State × Unit)) ≠ .error e := fun _ _ no => by cases no
  have keyed := runs_answer (Holds := Tallying ctx v y entry o body loop index record s) (t := s) (tally_covers (ctx := ctx) (v := v) (y := y) (o := o) (body := body) (s := s)) (q := fun u => (begins v u).keyOf o) fun u _ agree => by
    have := K5bCancels.named_same (id := o.id) (x := y) (o := o) (s := begins v s) (t := begins v s) (u := begins v u) around fun c read => by
      by_cases run : c = .running
      · subst run
        have := agree _ (.inl .running)
        simp only [Cell.Agree, runningOf, Prod.mk.injEq] at this ⊢
        exact ⟨trivial, trivial, this.2.2⟩
      · have := agree c (.inr (.inl read)); cases c <;> first | exact this | exact absurd rfl run
    simpa [keyOf_eq] using this
  refine (Runs.next (Then := Tallying ctx v y entry o body loop index record s) (g := fun key => andThen (fun u => .ok (begins v u, ())) fun _ => andThen (fun u => .ok (u.withoutRecord o.id, ())) fun _ =>
    andThen (fun u => .ok (u.leaveScope ctx.positionLe y, ())) fun _ => andThen (fun u => .ok ({ u with draft := { u.draft with offered := 0 } }, ())) fun _ =>
    andThen (fun u => .ok (u.leaveScope ctx.positionLe o.scope, ())) fun _ => andThen (fun u => .ok (put body after (some ()) u, ())) fun _ =>
    andThen (fun u => .ok (u.recordEnd key .completed, ())) fun _ u => .ok (closing v (.idle y) entry.element y u, ()))
    tally_covers keyed at_ (fun t key ran => ?_) fun u t _ held _ ran => by cases ran; exact held).on at_ (fun _ held => held) fun u held => ?_
  · cases ran
    have self : ∀ f : State → State, Mid f (f s) := fun f => ⟨s, at_, rfl⟩
    refine Runs.next (Then := Mid (begins v)) tally_covers (running_runs (fun u u' agree => ?_) (fun u c other => by cases c <;> first | rfl | exact absurd rfl other) s) at_ (fun t _ ran => ?_) fun u t _ held _ ran => by cases ran; exact ⟨u, held, rfl⟩
    · simp only [Cell.Agree, runningOf, Prod.mk.injEq] at agree ⊢; exact ⟨trivial, trivial, agree.2.2⟩
    cases ran
    refine Runs.next (Then := Mid (first o v)) tally_covers (((without_runs (s := begins v s) (t := begins v s) around at_.idles.record rfl rfl).widen (G := G) (fun _ read => .inr (.inl read)) (fun _ written => .inr (.inl written)) tally_covers).on ((self (begins v))) (fun _ ⟨_, held, same⟩ => same ▸ held.idles.record) fun _ _ => rfl)
      (self (begins v)) (fun t _ ran => ?_) fun u t a held agree ran => mids (begins v) (·.withoutRecord o.id) u t a held agree ran
    cases ran
    refine Runs.next (Then := Mid fun u => (first o v u).leaveScope ctx.positionLe y) tally_covers ((Runs.mk (leaveScope_local at_.one tally_covers (fun _ read => .inr (.inr (.inl read))) fun _ written => .inr (.inr (.inl written))) (fun _ _ _ _ failed => by cases failed)).on (self (first o v)) (fun _ ⟨_, held, same⟩ => same ▸ held.one) fun _ _ => rfl)
      (self (first o v)) (fun t _ ran => ?_) fun u t a held agree ran => mids (first o v) (·.leaveScope ctx.positionLe y) u t a held agree ran
    cases ran
    refine Runs.next (Then := Mid (leftFor ctx v y o)) tally_covers (running_runs (fun u u' agree => ?_) (fun u c other => by cases c <;> first | rfl | exact absurd rfl other) _) (self fun u => (first o v u).leaveScope ctx.positionLe y) (fun t _ ran => ?_) fun u t a held agree ran =>
      mids (fun u => (first o v u).leaveScope ctx.positionLe y) (fun u => { u with draft := { u.draft with offered := 0 } }) u t a held agree ran
    · simp only [Cell.Agree, runningOf, Prod.mk.injEq] at agree ⊢; simp only [agree, and_self]
    cases ran
    refine Runs.next (Then := Mid fun u => (leftFor ctx v y o u).leaveScope ctx.positionLe o.scope) tally_covers ((Runs.mk (leaveScope_local at_.two tally_covers (fun _ read => .inr (.inr (.inr (.inl read)))) fun _ written => .inr (.inr (.inr (.inl written)))) (fun _ _ _ _ failed => by cases failed)).on (self (leftFor ctx v y o)) (fun _ ⟨_, held, same⟩ => same ▸ held.two) fun _ _ => rfl)
      (self (leftFor ctx v y o)) (fun t _ ran => ?_) fun u t a held agree ran => mids (leftFor ctx v y o) (·.leaveScope ctx.positionLe o.scope) u t a held agree ran
    cases ran
    refine Runs.next (Then := Mid fun u => put body after (some ()) ((leftFor ctx v y o u).leaveScope ctx.positionLe o.scope)) tally_covers (putting_runs after _) (self fun u => (leftFor ctx v y o u).leaveScope ctx.positionLe o.scope) (fun t _ ran => ?_) fun u t a held agree ran =>
      mids (fun u => (leftFor ctx v y o u).leaveScope ctx.positionLe o.scope) (put body after (some ())) u t a held agree ran
    cases ran
    refine Runs.next (Then := fun w => Filled [] [] w ∧ w.issuing = v) tally_covers (running_runs (fun u u' agree => ?_) (fun u c other => by rw [recordEnd_eq]; cases c <;> first | rfl | exact absurd rfl other) _) (self fun u => put body after (some ()) ((leftFor ctx v y o u).leaveScope ctx.positionLe o.scope)) (fun t _ ran => ?_) fun u t a held _ ran => ?_
    · simp only [Cell.Agree, runningOf, recordEnd_eq, Prod.mk.injEq] at agree ⊢; simp only [agree, and_self]
    · cases ran; exact closing_runs at_.filled.1 at_.filled.2
    · obtain ⟨u, held, rfl⟩ := held; cases ran; exact held.filled
  · unfold lift
    rw [tally_eq wired counted held.idles held.fits.counting held.stands held.fits.outside]
    rfl

/-! ## Two of them -/

variable {w : UnitKey} {y' : ScopeOccurrenceId} {entry' : ScopeOccurrence} {o' : Occurrence} {index' : Nat} {header' : Header} {payload' : ScopePayload} {type' : String}

/-- The loop's record once the other instance is counted still lets this one count. -/
theorem Fits.after (fits : Fits ctx body o y loop index record) (apart : index' ≠ index) (scopes : o'.scope ≠ o.scope) (two : record.iterations[index']? = some (.active o'.scope))
    (third : record.completed + record.terminated + 2 < record.iterations.size) : Fits ctx body o y loop index ((Ending.completed none).on index' record) :=
  ⟨fits.counting.after (.completed none) apart scopes two third, fits.outside⟩

/-- **Two idle checks that count in one loop run in either order**, if each still starts as it did once the other ran (`atT`, `atU`, read with the
record that stood) and they share no cell but the loop's (`apart`, `apart'`). -/
theorem tallies_meet (wired : Wired ctx) (counted : Counted ctx o loop body header payload type_) (counted' : Counted ctx o' loop body header' payload' type')
    (around : Above y o.scope) (around' : Above y' o'.scope) (other : o.id ≠ body) (other' : o'.id ≠ body)
    (at_ : Tallying ctx v y entry o body loop index record s s) (at' : Tallying ctx w y' entry' o' body loop index' record s s)
    (instances : index' ≠ index) (scopes : o'.scope ≠ o.scope) (third : record.completed + record.terminated + 2 < record.iterations.size)
    {t z : State} (ranF : tally ctx v y entry s = .ok t) (ranG : tally ctx w y' entry' t = .ok z)
    (atT : Tallying ctx w y' entry' o' body loop index' record s (put body record (s.slots.touchedBodies[body]?) t))
    (atU : ∀ u, tally ctx w y' entry' s = .ok u → Tallying ctx v y entry o body loop index record s (put body record (s.slots.touchedBodies[body]?) u))
    (rest : Rested ctx.program s) (restT : Rested ctx.program t) (restU : ∀ u, tally ctx w y' entry' s = .ok u → Rested ctx.program u) (restZ : Rested ctx.program z)
    (restY : ∀ u x, tally ctx w y' entry' s = .ok u → tally ctx v y entry u = .ok x → Rested ctx.program x)
    (apart : ∀ c, ¬ OfLoop body c → (tallyCells ctx v y o body s).writes c → c ≠ .running → ¬ (tallyCells ctx w y' o' body s).reads c ∧ (¬ c.Scan → ¬ (tallyCells ctx w y' o' body s).writes c))
    (apart' : ∀ c, ¬ OfLoop body c → (tallyCells ctx w y' o' body s).writes c → c ≠ .running → ¬ (tallyCells ctx v y o body s).reads c) :
    ∃ u, tally ctx w y' entry' s = .ok u ∧ tally ctx v y entry u = .ok z := by
  have back : ∀ {f : State → Outcome} {u u' : State} {b : Unit}, lift f u = .ok (u', b) → f u = .ok u' := fun {f u u' b} ran => by
    unfold lift at ran; cases made : f u with
    | error _ => rw [made] at ran; cases ran
    | ok _ => rw [made] at ran; cases ran; rfl
  have forth : ∀ {f : State → Outcome} {u u' : State}, f u = .ok u' → lift f u = .ok (u', ()) := fun ran => by unfold lift; rw [ran]; rfl
  obtain ⟨u, one, two⟩ := countings_meet (program := ctx.program) (body := body) (s := s) at_.stands (forth ranF) (forth ranG) (tally_held wired counted around at_) (tally_held wired counted' around' at') at_ at' atT
    (fun u _ ran => atU u (back ran)) (tally_even wired counted at_.idles other at_.fits at_.stands) (fun u _ ran => tally_even wired counted (atU u (back ran)).idles other (atU u (back ran)).fits (atU u (back ran)).stands)
    (tally_even wired counted' at'.idles other' at'.fits at'.stands) (tally_even wired counted' atT.idles other' atT.fits atT.stands) at_.fits at'.fits
    (at_.fits.after instances scopes at'.fits.counting.inside third) (at'.fits.after (Ne.symm instances) (Ne.symm scopes) at_.fits.counting.inside third)
    (endings_meet _ _ (Ne.symm instances) (Ne.symm scopes) at_.fits.counting.inside at'.fits.counting.inside) rest restT (fun u _ ran => restU u (back ran)) restZ (fun u _ x _ ran ran' => restY u x (back ran) (back ran')) apart apart'
  exact ⟨u, back one, back two⟩

end K5bTallied
