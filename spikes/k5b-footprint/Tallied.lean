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
open K5bCancels (cancelArea cancelCells cancel_covers without_runs)
open K5bBegins (runs_answer)
open K5bWipes (WipeWrites WipeReads)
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

/-- What the instance brings is checked against nothing: its loop names no output. -/
theorem checks_nothing (wired : Wired ctx) (counted : Counted ctx o loop body header payload type_) (u : State) :
    Feature.MultiInstance.checkInstance ctx loop (record.asRun body) index o.scope [] (Feature.MultiInstance.resultNames ctx loop (record.asRun body) []) u = .ok none := by
  simp [Feature.MultiInstance.checkInstance, Feature.MultiInstance.submitted, Feature.MultiInstance.resultNames, Feature.MultiInstance.holdsCounts, uncounted wired, counted.outputless, bind, Except.bind]

/-- The Sub-Process completes, and its loop does `counts` with it. -/
theorem completes_by {counts : State → State} (wired : Wired ctx) (counted : Counted ctx o loop body header payload type_) (idles : Idles ctx v y entry o s)
    (does : ∀ u : State, u.slots.multiInstanceMap[body]? = some record → Registry.hooks.instanceCompleted ctx body o [] .counted u = .ok (counts u))
    (stands : s.slots.multiInstanceMap[body]? = some record) (outside : ¬ atOrBelow y record.scope = true) :
    complete Registry.hooks ctx o.id .outgoing (.scope y) .outward [] (begins v s) = .ok ((counts (leftFor ctx v y o s)).recordEnd ((begins v s).keyOf o) .completed) := by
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
  rw [does _ (by exact still)]
  subst made
  rfl

/-- The Sub-Process completes, and its loop counts it. -/
theorem completes (wired : Wired ctx) (counted : Counted ctx o loop body header payload type_) (idles : Idles ctx v y entry o s) (counting : Counting ctx body o.scope loop index record)
    (stands : s.slots.multiInstanceMap[body]? = some record) (outside : ¬ atOrBelow y record.scope = true) :
    complete Registry.hooks ctx o.id .outgoing (.scope y) .outward [] (begins v s) =
      .ok ((put body ((Ending.completed none).on index record) (some ()) ((leftFor ctx v y o s).leaveScope ctx.positionLe o.scope)).recordEnd ((begins v s).keyOf o) .completed) := by
  refine completes_by (counts := fun u => put body ((Ending.completed none).on index record) (some ()) (u.leaveScope ctx.positionLe o.scope)) wired counted idles (fun u stands => ?_) stands outside
  rw [completed_counts wired (kept := []) counting counted.unconditional (.inr ⟨by rw [counted.role]; rfl, counted.jobless, rfl⟩) stands, checks_nothing wired counted]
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

/-- **The unit is its one completion and its end**, whatever the loop did with it. -/
theorem tally_by (wired : Wired ctx) (counted : Counted ctx o loop body header payload type_) (idles : Idles ctx v y entry o s)
    {w : State} (done : complete Registry.hooks ctx o.id .outgoing (.scope y) .outward [] (begins v s) = .ok w) :
    ∃ place : Failure → Failure, tally ctx v y entry s = ((conclude Registry.hooks ctx v (.idle y) entry.element y w).mapError place).map fun t => { t with reporting := [] } := by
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
  unfold tally microStep
  have seeds : (v == UnitKey.ofRoot .seed) = false := by simpa using idles.unseeded
  have none_ : (begins v s).batchSignals.length = 0 := by rw [before]; rfl
  simp only [idles.unrun, seeds, Bool.or_self, Bool.false_eq_true, ite_false, deferred_, bind, Except.bind, queued, none_, absorbed]
  exact ⟨_, rfl⟩

/-- **The unit in one piece.** -/
theorem tally_eq (wired : Wired ctx) (counted : Counted ctx o loop body header payload type_) (idles : Idles ctx v y entry o s) (counting : Counting ctx body o.scope loop index record)
    (stands : s.slots.multiInstanceMap[body]? = some record) (outside : ¬ atOrBelow y record.scope = true) : tally ctx v y entry s = .ok (tallied ctx v y entry o body index record s) := by
  obtain ⟨base, restB, itemsB, attachedB, runB⟩ := idles.rest
  have run := runB.symm.trans restB.running
  simp only [runningOf, Prod.mk.injEq] at run
  have unlistened := K5bSilent.silent wired.stage.admitted
  have done := completes wired counted idles counting stands outside
  generalize left : (put body ((Ending.completed none).on index record) (some ()) ((leftFor ctx v y o s).leaveScope ctx.positionLe o.scope)).recordEnd ((begins v s).keyOf o) .completed = w at done
  have quiet : w.batchSignals = [] ∧ w.writes = [] := by
    rw [← left]
    have one := leave_kept ((begins v s).withoutRecord o.id) ctx.positionLe y
    have two := leave_kept (leftFor ctx v y o s) ctx.positionLe o.scope
    have start : (leftFor ctx v y o s).batchSignals = [] ∧ (leftFor ctx v y o s).writes = [] := ⟨one.1.trans run.2.2.2.1, one.2.trans run.2.2.2.2.2.1⟩
    exact ⟨((ended_kept _ _ _).1.trans (put_kept _ _ _ _).1).trans (two.1.trans start.1), ((ended_kept _ _ _).2.trans (put_kept _ _ _ _).2).trans (two.2.trans start.2)⟩
  have after := closes (v := v) unlistened (cause := .idle y) (element := entry.element) (owner := y) quiet.1 quiet.2
  obtain ⟨place, one⟩ := tally_by wired counted idles done
  rw [one]
  unfold tallied
  rw [left]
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
  outside : ¬ atOrBelow y record.scope = true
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

/-- A state the unit passes through: a function of one it starts from. -/
def Midst (Holds : State → Prop) (f : State → State) (w : State) : Prop := ∃ u, Holds u ∧ w = f u

theorem Midst.self {Holds : State → Prop} (at_ : Holds s) (f : State → State) : Midst Holds f (f s) := ⟨s, at_, rfl⟩

theorem Midst.step {Holds : State → Prop} {f : State → State} (g : State → State) {w t : State} {a : Unit} (held : Midst Holds f w) (ran : (.ok (g w, ()) : Except Failure (State × Unit)) = .ok (t, a)) : Midst Holds (fun u => g (f u)) t := by
  obtain ⟨u, holds, rfl⟩ := held; cases ran; exact ⟨u, holds, rfl⟩

/-- The unit's end: the instance's key is recorded and the draft closed. -/
abbrev tallyEnd (v : UnitKey) (y : ScopeOccurrenceId) (entry : ScopeOccurrence) (key : OccurrenceKey) : State → Except Failure (State × Unit) :=
  andThen (fun u => .ok (u.recordEnd key .completed, ())) fun _ u => .ok (closing v (.idle y) entry.element y u, ())

/-- Before it, the loop's record is written. -/
abbrev tallyPut (v : UnitKey) (y : ScopeOccurrenceId) (entry : ScopeOccurrence) (body : OccurrenceId) (after : MultiInstanceRecord) (key : OccurrenceKey) : State → Except Failure (State × Unit) :=
  andThen (fun u => .ok (put body after (some ()) u, ())) fun _ => tallyEnd v y entry key

/-- Before that, the instance's own scope occurrence is left. -/
abbrev tallyLeave (ctx : Ctx) (v : UnitKey) (y : ScopeOccurrenceId) (entry : ScopeOccurrence) (o : Occurrence) (body : OccurrenceId) (after : MultiInstanceRecord) (key : OccurrenceKey) : State → Except Failure (State × Unit) :=
  andThen (fun u => .ok (u.leaveScope ctx.positionLe o.scope, ())) fun _ => tallyPut v y entry body after key

theorem tallyEnd_runs (at_ : Tallying ctx v y entry o body loop index record s s) (key : OccurrenceKey) : Runs (Midst (Tallying ctx v y entry o body loop index record s) (fun u => put body ((Ending.completed none).on index record) (some ()) ((leftFor ctx v y o u).leaveScope ctx.positionLe o.scope))) (tallyEnd v y entry key) (tallyCells ctx v y o body s) ((fun u => put body ((Ending.completed none).on index record) (some ()) ((leftFor ctx v y o u).leaveScope ctx.positionLe o.scope)) s) := by
  refine Runs.next (Then := fun w => Filled [] [] w ∧ w.issuing = v) tally_covers (running_runs (fun u u' agree => ?_) (fun u c other => by rw [recordEnd_eq]; cases c <;> first | rfl | exact absurd rfl other) _) (.self at_ (fun u => put body ((Ending.completed none).on index record) (some ()) ((leftFor ctx v y o u).leaveScope ctx.positionLe o.scope))) (fun t _ ran => ?_) fun u t a held _ ran => ?_
  · simp only [Cell.Agree, runningOf, recordEnd_eq, Prod.mk.injEq] at agree ⊢; simp only [agree, and_self]
  · cases ran; exact closing_runs at_.filled.1 at_.filled.2
  · obtain ⟨u, held, rfl⟩ := held; cases ran; exact held.filled

theorem tallyPut_runs (at_ : Tallying ctx v y entry o body loop index record s s) (key : OccurrenceKey) : Runs (Midst (Tallying ctx v y entry o body loop index record s) (fun u => (leftFor ctx v y o u).leaveScope ctx.positionLe o.scope)) (tallyPut v y entry body ((Ending.completed none).on index record) key) (tallyCells ctx v y o body s) ((fun u => (leftFor ctx v y o u).leaveScope ctx.positionLe o.scope) s) := by
  refine Runs.next (Then := Midst (Tallying ctx v y entry o body loop index record s) (fun u => put body ((Ending.completed none).on index record) (some ()) ((leftFor ctx v y o u).leaveScope ctx.positionLe o.scope))) tally_covers (putting_runs _ _) (.self at_ (fun u => (leftFor ctx v y o u).leaveScope ctx.positionLe o.scope)) (fun t _ ran => ?_) fun u t a held _ ran => held.step (put body ((Ending.completed none).on index record) (some ())) ran
  cases ran; exact tallyEnd_runs at_ key

theorem tallyLeave_runs (at_ : Tallying ctx v y entry o body loop index record s s) (key : OccurrenceKey) : Runs (Midst (Tallying ctx v y entry o body loop index record s) (leftFor ctx v y o)) (tallyLeave ctx v y entry o body ((Ending.completed none).on index record) key) (tallyCells ctx v y o body s) (leftFor ctx v y o s) := by
  have leaves := Runs.mk (leaveScope_local (le := ctx.positionLe) at_.two (F := tallyCells ctx v y o body s) tally_covers (fun _ read => .inr (.inr (.inr (.inl read)))) fun _ written => .inr (.inr (.inr (.inl written)))) (fun _ _ _ _ failed => by cases failed)
  refine Runs.next (Then := Midst (Tallying ctx v y entry o body loop index record s) (fun u => (leftFor ctx v y o u).leaveScope ctx.positionLe o.scope)) tally_covers (leaves.on (.self at_ (leftFor ctx v y o)) (fun _ ⟨_, held, same⟩ => same ▸ held.two) fun _ _ => rfl) (.self at_ (leftFor ctx v y o)) (fun t _ ran => ?_) fun u t a held _ ran => held.step (·.leaveScope ctx.positionLe o.scope) ran
  cases ran; exact tallyPut_runs at_ key

theorem tallyOffer_runs (at_ : Tallying ctx v y entry o body loop index record s s) (key : OccurrenceKey) : Runs (Midst (Tallying ctx v y entry o body loop index record s) (fun u => (first o v u).leaveScope ctx.positionLe y)) (andThen (fun u => .ok ({ u with draft := { u.draft with offered := 0 } }, ())) fun _ => tallyLeave ctx v y entry o body ((Ending.completed none).on index record) key)
    (tallyCells ctx v y o body s) ((fun u => (first o v u).leaveScope ctx.positionLe y) s) := by
  refine Runs.next (Then := Midst (Tallying ctx v y entry o body loop index record s) (leftFor ctx v y o)) tally_covers (running_runs (fun u u' agree => ?_) (fun u c other => by cases c <;> first | rfl | exact absurd rfl other) _) (.self at_ (fun u => (first o v u).leaveScope ctx.positionLe y)) (fun t _ ran => ?_) fun u t a held _ ran =>
    held.step (fun u => { u with draft := { u.draft with offered := 0 } }) ran
  · simp only [Cell.Agree, runningOf, Prod.mk.injEq] at agree ⊢; simp only [agree, and_self]
  · cases ran; exact tallyLeave_runs at_ key

theorem tallyInner_runs (at_ : Tallying ctx v y entry o body loop index record s s) (key : OccurrenceKey) : Runs (Midst (Tallying ctx v y entry o body loop index record s) (first o v)) (andThen (fun u => .ok (u.leaveScope ctx.positionLe y, ())) fun _ => andThen (fun u => .ok ({ u with draft := { u.draft with offered := 0 } }, ())) fun _ =>
    tallyLeave ctx v y entry o body ((Ending.completed none).on index record) key) (tallyCells ctx v y o body s) (first o v s) := by
  have leaves := Runs.mk (leaveScope_local (le := ctx.positionLe) at_.one (F := tallyCells ctx v y o body s) tally_covers (fun _ read => .inr (.inr (.inl read))) fun _ written => .inr (.inr (.inl written))) (fun _ _ _ _ failed => by cases failed)
  refine Runs.next (Then := Midst (Tallying ctx v y entry o body loop index record s) (fun u => (first o v u).leaveScope ctx.positionLe y)) tally_covers (leaves.on (.self at_ (first o v)) (fun _ ⟨_, held, same⟩ => same ▸ held.one) fun _ _ => rfl) (.self at_ (first o v)) (fun t _ ran => ?_) fun u t a held _ ran => held.step (·.leaveScope ctx.positionLe y) ran
  cases ran; exact tallyOffer_runs at_ key

theorem tallyRecord_runs (around : Above y o.scope) (at_ : Tallying ctx v y entry o body loop index record s s) (key : OccurrenceKey) : Runs (Midst (Tallying ctx v y entry o body loop index record s) (begins v)) (andThen (fun u => .ok (u.withoutRecord o.id, ())) fun _ => andThen (fun u => .ok (u.leaveScope ctx.positionLe y, ())) fun _ =>
    andThen (fun u => .ok ({ u with draft := { u.draft with offered := 0 } }, ())) fun _ => tallyLeave ctx v y entry o body ((Ending.completed none).on index record) key) (tallyCells ctx v y o body s) (begins v s) := by
  have forgets := (without_runs (s := begins v s) (t := begins v s) around at_.idles.record rfl rfl).widen (G := tallyCells ctx v y o body s) (fun _ read => .inr (.inl read)) (fun _ written => .inr (.inl written)) tally_covers
  refine Runs.next (Then := Midst (Tallying ctx v y entry o body loop index record s) (first o v)) tally_covers (forgets.on (.self at_ (begins v)) (fun _ ⟨_, held, same⟩ => same ▸ held.idles.record) fun _ _ => rfl) (.self at_ (begins v)) (fun t _ ran => ?_) fun u t a held _ ran => held.step (·.withoutRecord o.id) ran
  cases ran; exact tallyInner_runs at_ key

/-- The key the unit records is told by its cells. -/
theorem tallyKey_runs (around : Above y o.scope) : Runs (Tallying ctx v y entry o body loop index record s) (fun u => .ok (u, (begins v u).keyOf o)) (tallyCells ctx v y o body s) s :=
  runs_answer (tally_covers (ctx := ctx) (v := v) (y := y) (o := o) (body := body) (s := s)) (q := fun u => (begins v u).keyOf o) fun u _ agree => by
    have := K5bCancels.named_same (id := o.id) (x := y) (o := o) (s := begins v s) (t := begins v s) (u := begins v u) around fun c read => by
      by_cases run : c = .running
      · subst run
        have := agree _ (.inl .running)
        simp only [Cell.Agree, runningOf, Prod.mk.injEq] at this ⊢
        exact ⟨trivial, trivial, this.2.2⟩
      · have := agree c (.inr (.inl read)); cases c <;> first | exact this | exact absurd rfl run
    simpa [keyOf_eq] using this

/-- **The whole unit runs in its cells.** -/
theorem tallied_held (around : Above y o.scope) (at_ : Tallying ctx v y entry o body loop index record s s) :
    Runs (Tallying ctx v y entry o body loop index record s) (fun u => .ok (tallied ctx v y entry o body index record u, ())) (tallyCells ctx v y o body s) s := by
  refine (Runs.next (Then := (Tallying ctx v y entry o body loop index record s)) (g := fun key => andThen (fun u => .ok (begins v u, ())) fun _ => andThen (fun u => .ok (u.withoutRecord o.id, ())) fun _ =>
    andThen (fun u => .ok (u.leaveScope ctx.positionLe y, ())) fun _ => andThen (fun u => .ok ({ u with draft := { u.draft with offered := 0 } }, ())) fun _ => tallyLeave ctx v y entry o body ((Ending.completed none).on index record) key)
    tally_covers (tallyKey_runs around) at_ (fun t key ran => ?_) fun u t _ held _ ran => by cases ran; exact held).on at_ (fun _ held => held) fun u held => ?_
  · cases ran
    refine Runs.next (Then := Midst (Tallying ctx v y entry o body loop index record s) (begins v)) tally_covers (running_runs (fun u u' agree => ?_) (fun u c other => by cases c <;> first | rfl | exact absurd rfl other) s) at_ (fun t _ ran => ?_) fun u t _ held _ ran => by cases ran; exact ⟨u, held, rfl⟩
    · simp only [Cell.Agree, runningOf, Prod.mk.injEq] at agree ⊢; exact ⟨trivial, trivial, agree.2.2⟩
    · cases ran; exact tallyRecord_runs around at_ _
  · rfl

theorem tally_held (wired : Wired ctx) (counted : Counted ctx o loop body header payload type_) (around : Above y o.scope) (fits : Fits ctx body o y loop index record) (at_ : Tallying ctx v y entry o body loop index record s s) :
    Runs (Tallying ctx v y entry o body loop index record s) (lift (tally ctx v y entry)) (tallyCells ctx v y o body s) s :=
  (tallied_held around at_).on at_ (fun _ held => held) fun u held => by
    unfold lift
    rw [tally_eq wired counted held.idles fits.counting held.stands held.outside]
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
    (fits : Fits ctx body o y loop index record) (fits' : Fits ctx body o' y' loop index' record) (instances : index' ≠ index) (scopes : o'.scope ≠ o.scope) (third : record.completed + record.terminated + 2 < record.iterations.size)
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
  obtain ⟨u, one, two⟩ := countings_meet (program := ctx.program) (body := body) (s := s) at_.stands (forth ranF) (forth ranG) (tally_held wired counted around fits at_) (tally_held wired counted' around' fits' at') at_ at' atT
    (fun u _ ran => atU u (back ran)) (tally_even wired counted at_.idles other fits at_.stands) (fun u _ ran => tally_even wired counted (atU u (back ran)).idles other fits (atU u (back ran)).stands)
    (tally_even wired counted' at'.idles other' fits' at'.stands) (tally_even wired counted' atT.idles other' fits' atT.stands) fits fits'
    (fits.after instances scopes fits'.counting.inside third) (fits'.after (Ne.symm instances) (Ne.symm scopes) fits.counting.inside third)
    (endings_meet _ _ (Ne.symm instances) (Ne.symm scopes) fits.counting.inside fits'.counting.inside) rest restT (fun u _ ran => restU u (back ran)) restZ (fun u _ x _ ran ran' => restY u x (back ran) (back ran')) apart apart'
  exact ⟨u, back one, back two⟩

/-! ## Their cells -/

/-- Nothing stands in the scope occurrence `z`, or below it, but itself. -/
structure Bare (z : ScopeOccurrenceId) (owner : Option OccurrenceId) (t : State) : Prop where
  entry : ∃ entry, t.scopeMap[z]? = some entry ∧ entry.occurrence = owner ∧ entry.calledInstance = none
  nested : ∀ (x : ScopeOccurrenceId) entry, t.scopeMap[x]? = some entry → ¬ below z.segments x.segments = true
  records : ∀ (id : OccurrenceId) occurrence, t.occurrenceMap[id]? = some occurrence → ¬ atOrBelow z id.scope = true
  items : ∀ (key : ItemKey) item, t.openItems[key]? = some item → ¬ atOrBelow z key.occurrence.scope = true
  tokens : ∀ (unit : UnitKey) (token : Token), t.queuedTokens[unit]? = some token → ¬ atOrBelow z token.busyScope = true
  parked : ∀ (id : OccurrenceId) flow, t.slots.parkedMap[id]? = some flow → ¬ atOrBelow z id.scope = true
  held : ∀ (id : OccurrenceId) entry, t.slots.heldMap[id]? = some entry → ¬ atOrBelow z id.scope = true
  bodies : ∀ (id : OccurrenceId) (run : MultiInstanceRecord), t.slots.multiInstanceMap[id]? = some run → ¬ atOrBelow z run.scope = true
  retained : ∀ (issue : Issue) (record : Compensable), t.slots.compensation.retained[issue]? = some record → record.scope ≠ z ∧ ¬ below z.segments record.scope.segments = true
  runs : ∀ (key : RunKey) record, t.slots.compensation.runMap[key]? = some record → ¬ atOrBelow z key.scope = true
  holders : ∀ (context : ScopeOccurrenceId) (key : RunKey), key ∈ t.slots.compensation.holders.getD context ∅ → ¬ atOrBelow z key.scope = true

/-- What stands of a scope occurrence that holds nothing. -/
inductive Kept (z : ScopeOccurrenceId) : Cell → Prop where
  | scope : Kept z (.scope z)
  | binding (name) : Kept z (.binding z name)
  | bound : Kept z (.bound z)
  | interrupted : Kept z (.interrupted z)
  | calls : Kept z (.calls z)
  | scopeOrdinal {slot : ScopeSlot} : slot.parent = z → Kept z (.scopeOrdinal slot)
  | occurrenceOrdinal {slot : ScopeSlot} : slot.parent = z → Kept z (.occurrenceOrdinal slot)

/-- The cells of one unit, by what it is about: its key, its Sub-Process's occurrence and that one's two scope occurrences. -/
inductive Mine (v : UnitKey) (id : OccurrenceId) (ref : OccurrenceKey) (y x : ScopeOccurrenceId) (body : OccurrenceId) : Cell → Prop where
  | rim {c} : Rim v c → Mine v id ref y x body c
  | reported : Mine v id ref y x body (.parkedBy v)
  | record : Mine v id ref y x body (.record id)
  | itemOrdinal : Mine v id ref y x body (.itemOrdinal id)
  | endRaised : Mine v id ref y x body (.endRaised id)
  | ref : Mine v id ref y x body (.ref ref)
  | attached : Mine v id ref y x body (.attached id)
  | owners : Mine v id ref y x body (.owners id)
  | inner {c} : Kept y c → Mine v id ref y x body c
  | outer {c} : Kept x c → Mine v id ref y x body c
  | loop {c} : OfLoop body c → Mine v id ref y x body c

theorem Bare.leaves {z : ScopeOccurrenceId} {owner : Option OccurrenceId} {t : State} (bare : Bare z owner t) {c : Cell} (leaves : Leaves z t c) :
    c = .running ∨ c = .idled t.issuing ∨ c = .parkedBy t.issuing ∨ (∃ id, owner = some id ∧ c = .owners id) ∨ Kept z c := by
  obtain ⟨entry, stood, owns, called⟩ := bare.entry
  cases leaves with
  | scope => exact .inr (.inr (.inr (.inr .scope)))
  | binding name => exact .inr (.inr (.inr (.inr (.binding name))))
  | bound => exact .inr (.inr (.inr (.inr .bound)))
  | interrupted => exact .inr (.inr (.inr (.inr .interrupted)))
  | calls => exact .inr (.inr (.inr (.inr .calls)))
  | scopeOrdinal lies => exact .inr (.inr (.inr (.inr (.scopeOrdinal lies))))
  | occurrenceOrdinal lies => exact .inr (.inr (.inr (.inr (.occurrenceOrdinal lies))))
  | retained found lies => exact absurd lies (bare.retained _ _ found).1
  | owners found owned => cases found.symm.trans stood; exact .inr (.inr (.inr (.inl ⟨_, owns.symm.trans owned, rfl⟩)))
  | left found named => cases found.symm.trans stood; cases called.symm.trans named
  | cleared clears =>
    cases clears with
    | running => exact .inl rfl
    | idled => exact .inr (.inl rfl)
    | reported => exact .inr (.inr (.inl rfl))
    | run inside found => exact absurd inside (bare.runs _ _ found)
    | retained inside found => exact absurd inside (bare.retained _ _ found).2
    | scope inside found | scopeOrdinal inside found | occurrenceOrdinal inside found | binding _ inside found | bound inside found | calls inside found | owners inside found _
      | left inside found _ | interrupted inside found => exact absurd inside (bare.nested _ _ found)
    | body inside found | seat inside found _ => exact absurd inside (bare.bodies _ _ found)
    | record inside found | itemOrdinal inside found | ref inside found | endRaised inside found => exact absurd inside (bare.records _ _ found)
    | item inside found | itemsWhere inside found _ | attached inside found _ => exact absurd inside (bare.items _ _ found)
    | token inside found => exact absurd inside (bare.tokens _ _ found)
    | parked inside found => exact absurd inside (bare.parked _ _ found)
    | held inside found | heldWhere inside found _ => exact absurd inside (bare.held _ _ found)
    | holder member inside => exact absurd inside (bare.holders _ _ member)

/-- What the unit starts from, for its cells: its Sub-Process holds nothing but the one scope occurrence, and each scope occurrence is empty when it is left. -/
structure Lone (ctx : Ctx) (v : UnitKey) (y : ScopeOccurrenceId) (o : Occurrence) (s : State) : Prop where
  region : ∀ x ∈ s.owners.getD o.id ∅, x = y
  waits : ∀ (key : ItemKey) item, s.openItems[key]? = some item → key.occurrence ≠ o.id ∧ item.attachedTo ≠ some o.id
  start : Bare y (some o.id) (begins v s)
  one : Bare y (some o.id) (first o v s)
  two : Bare o.scope none (leftFor ctx v y o s)
  issues : (leftFor ctx v y o s).issuing = v

theorem begins_key : key (begins v s) o = key s o :=
  key_congr (instanceOf_seen (base := o.scope) (s := s) (s' := begins v s) (fun c chain => by cases chain; rfl) rfl)

/-- **The unit writes its own cells.** -/
theorem Lone.writes (lone : Lone ctx v y o s) {c : Cell} (written : (tallyCells ctx v y o body s).writes c) : Mine v o.id (key s o) y o.scope body c := by
  have owned : ∀ {id}, some o.id = some id → Cell.owners id = Cell.owners o.id := fun same => by cases same; rfl
  have wipe : ∀ {c}, WipeWrites (cancelArea o.id (begins v s)) (begins v s) c → Mine v o.id (key s o) y o.scope body c := fun written => by
    cases written with
    | running => exact .rim .running
    | idled => exact .rim .idled
    | item found closes | itemsWhere found closes _ | attached found closes _ =>
      rcases closes with own | ⟨x, inside, within⟩
      · exact absurd own (lone.waits _ _ found).1
      · cases lone.region _ inside; exact absurd within (lone.start.items _ _ found)
    | hosted host disarms =>
      cases host
      cases disarms with
      | idled => exact .rim .idled
      | attached => exact .attached
      | item hung | itemsWhere hung _ | record hung | itemOrdinal hung | ref hung _ => exact absurd hung.2 (lone.waits _ _ hung.1).2
    | held inside gone =>
      cases lone.region _ inside
      cases gone with
      | held within found | scanned within found _ => exact absurd within (lone.start.held _ _ found)
      | idled => exact .rim .idled
  rcases written with rim | gone | one | two | loop
  · exact .rim rim
  · cases gone with
    | withdrawn written => exact wipe written
    | gone gone =>
      cases gone with
      | record => exact .record
      | itemOrdinal => exact .itemOrdinal
      | endRaised => exact .endRaised
      | ref => rw [begins_key]; exact .ref
    | leaves leaves =>
      rcases lone.start.leaves leaves with rfl | rfl | rfl | ⟨id, same, rfl⟩ | kept
      · exact .rim .running
      · exact .rim .idled
      · exact .reported
      · rw [owned same]; exact .owners
      · exact .inner kept
  · rcases lone.one.leaves one with rfl | rfl | rfl | ⟨id, same, rfl⟩ | kept
    · exact .rim .running
    · exact .rim .idled
    · exact .reported
    · rw [owned same]; exact .owners
    · exact .inner kept
  · rcases lone.two.leaves two with rfl | rfl | rfl | ⟨id, same, _⟩ | kept
    · exact .rim .running
    · rw [lone.issues]; exact .rim .idled
    · rw [lone.issues]; exact .reported
    · cases same
    · exact .outer kept
  · exact .loop loop

/-- And reads those, with the scope occurrences around them. -/
theorem Lone.reads (lone : Lone ctx v y o s) (around : Above y o.scope) {c : Cell} (read : (tallyCells ctx v y o body s).reads c) :
    Mine v o.id (key s o) y o.scope body c ∨ c = .instanceId ∨ ∃ x, Above y x ∧ c = .scope x := by
  have mine : ∀ {c}, (tallyCells ctx v y o body s).writes c → Mine v o.id (key s o) y o.scope body c ∨ c = .instanceId ∨ ∃ x, Above y x ∧ c = .scope x := fun written => .inl (lone.writes written)
  rcases read with rim | gone | one | two | loop
  · exact .inl (.rim rim)
  · cases gone with
    | withdrawn read =>
      cases read with
      | own written _ => exact mine (.inr (.inl (.withdrawn written)))
      | hosted host disarms =>
        cases host
        cases disarms with
        | own written _ => exact mine (.inr (.inl (.withdrawn (.hosted rfl written))))
        | running => exact .inl (.rim .running)
        | chain hung _ _ => exact absurd hung.2 (lone.waits _ _ hung.1).2
        | instanceId => exact .inr (.inl rfl)
      | asks asked => cases asked; exact .inl .owners
    | gone gone => exact mine (.inr (.inl (.gone gone)))
    | leaves read =>
      cases read with
      | left leaves _ => exact mine (.inr (.inl (.leaves leaves)))
      | above above => exact .inr (.inr ⟨_, above, rfl⟩)
      | instanceId => exact .inr (.inl rfl)
  · cases one with
    | left leaves _ => exact mine (.inr (.inr (.inl leaves)))
    | above above => exact .inr (.inr ⟨_, above, rfl⟩)
    | instanceId => exact .inr (.inl rfl)
  · cases two with
    | left leaves _ => exact mine (.inr (.inr (.inr (.inl leaves))))
    | above above => exact .inr (.inr ⟨_, List.IsSuffix.trans above around, rfl⟩)
    | instanceId => exact .inr (.inl rfl)
  · exact .inl (.loop loop)

theorem kept_apart {z z' : ScopeOccurrenceId} (apart : z ≠ z') {c : Cell} (one : Kept z c) (two : Kept z' c) : False := by
  cases one <;> cases two <;> first | exact apart rfl | (rename_i lies lies'; exact apart (lies.symm.trans lies'))

/-- **Two of them share the loop's cells alone.** -/
theorem mine_apart (unrelated : Unrelated v w) {id id' : OccurrenceId} {ref ref' : OccurrenceKey} {y x y' x' : ScopeOccurrenceId} (ids : id ≠ id') (refs : ref ≠ ref')
    (inner : y ≠ y') (outer : x ≠ x') (cross : y ≠ x') (cross' : x ≠ y') {c : Cell} (other : ¬ OfLoop body c) (one : Mine v id ref y x body c) (two : Mine w id' ref' y' x' body c) : c = .running := by
  cases one with
  | loop loop => exact absurd loop other
  | rim rim =>
    cases two with
    | rim rim' => exact owns_apart unrelated rim.owns rim'.owns
    | loop loop => exact absurd loop other
    | inner kept | outer kept => cases kept <;> cases rim
    | _ => cases rim
  | inner kept =>
    cases two with
    | inner kept' => exact (kept_apart inner kept kept').elim
    | outer kept' => exact (kept_apart cross kept kept').elim
    | loop loop => exact absurd loop other
    | rim rim => cases kept <;> cases rim
    | _ => cases kept
  | outer kept =>
    cases two with
    | inner kept' => exact (kept_apart cross' kept kept').elim
    | outer kept' => exact (kept_apart outer kept kept').elim
    | loop loop => exact absurd loop other
    | rim rim => cases kept <;> cases rim
    | _ => cases kept
  | _ =>
    cases two with
    | inner kept | outer kept => cases kept
    | rim rim => cases rim
    | loop loop => exact absurd loop other
    | _ => first | exact absurd rfl ids | exact absurd rfl refs | exact absurd rfl unrelated.1

/-- **What `tallies_meet` asks of the cells.** -/
theorem tallies_apart (unrelated : Unrelated v w) (lone : Lone ctx v y o s) (lone' : Lone ctx w y' o' s) (around' : Above y' o'.scope) (ids : o.id ≠ o'.id) (refs : key s o ≠ key s o')
    (outsideY : ¬ Above y' y) (outsideX : ¬ Above y' o.scope) (outer : o.scope ≠ o'.scope) (cross : y ≠ o'.scope) (cross' : o.scope ≠ y')
    (c : Cell) (other : ¬ OfLoop body c) (written : (tallyCells ctx v y o body s).writes c) (shared : c ≠ .running) :
    ¬ (tallyCells ctx w y' o' body s).reads c ∧ (¬ c.Scan → ¬ (tallyCells ctx w y' o' body s).writes c) := by
  have mine := lone.writes written
  have inner : y ≠ y' := fun same => outsideY (same ▸ List.suffix_refl _)
  refine ⟨fun read => ?_, fun _ written' => shared (mine_apart unrelated ids refs inner outer cross cross' other mine (lone'.writes written'))⟩
  rcases lone'.reads around' read with mine' | rfl | ⟨x, above, rfl⟩
  · exact shared (mine_apart unrelated ids refs inner outer cross cross' other mine mine')
  · cases mine with
    | rim rim => cases rim
    | inner kept | outer kept => cases kept
    | loop loop => cases loop
  · cases mine with
    | rim rim => cases rim
    | inner kept => cases kept; exact outsideY above
    | outer kept => cases kept; exact outsideX above
    | loop loop => cases loop

/-! ## The other unit is still there -/

/-- `t` holds only what `s` holds, a loop's record at least in the same scope occurrence. -/
structure Less (s t : State) : Prop where
  scopes : ∀ (z : ScopeOccurrenceId) entry, t.scopeMap[z]? = some entry → s.scopeMap[z]? = some entry
  records : ∀ (id : OccurrenceId) occurrence, t.occurrenceMap[id]? = some occurrence → s.occurrenceMap[id]? = some occurrence
  items : ∀ (key : ItemKey) item, t.openItems[key]? = some item → s.openItems[key]? = some item
  tokens : ∀ (unit : UnitKey) (token : Token), t.queuedTokens[unit]? = some token → s.queuedTokens[unit]? = some token
  parked : ∀ (id : OccurrenceId) flow, t.slots.parkedMap[id]? = some flow → s.slots.parkedMap[id]? = some flow
  held : ∀ (id : OccurrenceId) entry, t.slots.heldMap[id]? = some entry → s.slots.heldMap[id]? = some entry
  retained : ∀ (issue : Issue) (record : Compensable), t.slots.compensation.retained[issue]? = some record → s.slots.compensation.retained[issue]? = some record
  runs : ∀ (key : RunKey) record, t.slots.compensation.runMap[key]? = some record → s.slots.compensation.runMap[key]? = some record
  bodies : ∀ (id : OccurrenceId) (run : MultiInstanceRecord), t.slots.multiInstanceMap[id]? = some run → ∃ run', s.slots.multiInstanceMap[id]? = some run' ∧ run'.scope = run.scope

theorem Less.trans {s t u : State} (one : Less s t) (two : Less t u) : Less s u where
  scopes z e h := one.scopes z e (two.scopes z e h)
  records z e h := one.records z e (two.records z e h)
  items z e h := one.items z e (two.items z e h)
  tokens z e h := one.tokens z e (two.tokens z e h)
  parked z e h := one.parked z e (two.parked z e h)
  held z e h := one.held z e (two.held z e h)
  retained z e h := one.retained z e (two.retained z e h)
  runs z e h := one.runs z e (two.runs z e h)
  bodies z e h := let ⟨_, h1, e1⟩ := two.bodies z e h; let ⟨r, h2, e2⟩ := one.bodies z _ h1; ⟨r, h2, e2.trans e1⟩

theorem filter_less {κ ν : Type} [Ord κ] [Std.TransOrd κ] [Std.LawfulEqOrd κ] {m : TreeMap κ ν compare} {p : κ → ν → Bool} {k : κ} {w : ν} (found : (m.filter p)[k]? = some w) : m[k]? = some w := by
  rw [Std.ExtTreeMap.getElem?_filter'] at found; exact (Option.filter_eq_some_iff.mp found).1

theorem erase_less {κ ν : Type} [Ord κ] [Std.TransOrd κ] [Std.LawfulEqOrd κ] {m : TreeMap κ ν compare} {g k : κ} {w : ν} (found : (m.erase g)[k]? = some w) : m[k]? = some w := by
  rw [Std.ExtTreeMap.getElem?_erase] at found; split at found
  · cases found
  · exact found

theorem erased_less {κ ν : Type} [Ord κ] [Std.TransOrd κ] [Std.LawfulEqOrd κ] {k : κ} {a : ν} : ∀ (gone : List κ) {m : TreeMap κ ν compare}, (gone.foldl (·.erase ·) m)[k]? = some a → m[k]? = some a
  | [], _, found => found
  | _ :: rest, _, found => erase_less (erased_less rest found)

theorem leave_less {le : Issue → Issue → Bool} (u : State) (z : ScopeOccurrenceId) : Less u (u.leaveScope le z) := by
  rw [leave_erased]
  obtain ⟨_, made⟩ := Laws.State.clearInside_eq (le := le) u z []
  rw [made]
  exact ⟨fun _ _ found => filter_less (erase_less found), fun _ _ found => filter_less found, fun _ _ found => filter_less found, fun _ _ found => erased_less _ found, fun _ _ found => filter_less found, fun _ _ found => filter_less found,
    fun _ _ found => Laws.State.dropRetainedIn_sub _ _ _ _ (Laws.State.dropRetainedIn_sub _ _ _ _ found), fun key _ found => by
      simp only [erased, Laws.State.dropRetainedIn_runMap, Laws.State.dropScopes_runMap] at found; exact filter_less found,
    fun _ run found => ⟨run, Laws.State.clearRuns_sub _ found, rfl⟩⟩

theorem without_less (u : State) (id : OccurrenceId) : Less u (u.withoutRecord id) := by
  rw [Laws.State.withoutRecord_eq]
  exact ⟨fun _ _ h => h, fun _ _ found => erase_less found, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ run h => ⟨run, h, rfl⟩⟩

theorem put_less {u : State} {r r' : MultiInstanceRecord} (stands : u.slots.multiInstanceMap[body]? = some r) (scope : r.scope = r'.scope) (touched : Option Unit) : Less u (put body r' touched u) :=
  ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun id run found => by
    simp only [put, Std.ExtTreeMap.getElem?_insert] at found
    split at found
    · rename_i same; cases Std.LawfulEqCmp.eq_of_compare same; cases found; exact ⟨r, stands, scope⟩
    · exact ⟨run, found, rfl⟩⟩

theorem closing_less (u : State) (key : OccurrenceKey) (cause : Cause) (element : Option ElementId) (z : ScopeOccurrenceId) (tokens : u.batchTokens = []) : Less u (closing v cause element z (u.recordEnd key .completed)) := by
  have none_ : (u.recordEnd key .completed).batchTokens = [] := by rw [recordEnd_eq]; exact tokens
  simp only [closing, queueBatch_grouped_eq, Laws.Step.journalDraft_eq, none_, recordEnd_eq]
  exact ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => (by rw [tokens] at h; simpa using h), fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ run h => ⟨run, h, rfl⟩⟩

/-- The indices a scope occurrence is cleared by. -/
structure Indexed (t : State) : Prop where
  ready : Laws.State.RangeKeyed t
  tokens : Laws.State.TokensIndexed t
  records : Laws.State.RetainedIndexed t.slots.compensation
  holders : Laws.State.HoldersIndexed t.slots.compensation

theorem Indexed.of {program : Program} (formed : WellFormed program s) : Indexed s := ⟨formed.rangeKeyed, formed.tokensIn, formed.retainedIn, formed.holders⟩

theorem Indexed.forgets (at_ : Indexed s) (id : OccurrenceId) : Indexed (s.withoutRecord id) :=
  ⟨Laws.State.withoutRecord_rangeKeyed at_.ready id, by rw [Laws.State.withoutRecord_eq]; exact at_.tokens, by rw [Laws.State.withoutRecord_eq]; exact at_.records, by rw [Laws.State.withoutRecord_eq]; exact at_.holders⟩

theorem Indexed.leaves {le : Issue → Issue → Bool} (at_ : Indexed s) (z : ScopeOccurrenceId) : Indexed (s.leaveScope le z) :=
  ⟨Laws.State.leaveScope_rangeKeyed at_.ready z, Laws.State.leaveScope_tokensIn at_.tokens z, Laws.State.leaveScope_retainedIn at_.records z, Laws.State.leaveScope_indexed at_.holders z⟩

/-- **What the unit is alone with**: within the instance's scope occurrence stands its Sub-Process with its one scope occurrence, and nothing else. -/
structure Sole (y : ScopeOccurrenceId) (o : Occurrence) (s : State) : Prop where
  scopes : ∀ (z : ScopeOccurrenceId) entry, s.scopeMap[z]? = some entry → atOrBelow o.scope z = true → z = o.scope ∨ z = y
  records : ∀ (id : OccurrenceId) occurrence, s.occurrenceMap[id]? = some occurrence → atOrBelow o.scope id.scope = true → id = o.id
  items : ∀ (key : ItemKey) item, s.openItems[key]? = some item → ¬ atOrBelow o.scope key.occurrence.scope = true ∧ item.attachedTo ≠ some o.id
  tokens : ∀ (unit : UnitKey) (token : Token), s.queuedTokens[unit]? = some token → ¬ atOrBelow o.scope token.busyScope = true
  parked : ∀ (id : OccurrenceId) flow, s.slots.parkedMap[id]? = some flow → ¬ atOrBelow o.scope id.scope = true
  held : ∀ (id : OccurrenceId) entry, s.slots.heldMap[id]? = some entry → ¬ atOrBelow o.scope id.scope = true
  retained : ∀ (issue : Issue) (record : Compensable), s.slots.compensation.retained[issue]? = some record → ¬ atOrBelow o.scope record.scope = true
  runs : ∀ (key : RunKey) record, s.slots.compensation.runMap[key]? = some record → ¬ atOrBelow o.scope key.scope = true
  bodies : ∀ (id : OccurrenceId) (run : MultiInstanceRecord), s.slots.multiInstanceMap[id]? = some run → ¬ atOrBelow o.scope run.scope = true

theorem Sole.less {t : State} (sole : Sole y o s) (less : Less s t) : Sole y o t where
  scopes z e h := sole.scopes z e (less.scopes z e h)
  records z e h := sole.records z e (less.records z e h)
  items z e h := sole.items z e (less.items z e h)
  tokens z e h := sole.tokens z e (less.tokens z e h)
  parked z e h := sole.parked z e (less.parked z e h)
  held z e h := sole.held z e (less.held z e h)
  retained z e h := sole.retained z e (less.retained z e h)
  runs z e h := sole.runs z e (less.runs z e h)
  bodies z e h := let ⟨r, found, same⟩ := less.bodies z e h; same ▸ sole.bodies z r found

/-- What stands at the unit's own places. -/
structure Stands (y : ScopeOccurrenceId) (o : Occurrence) (s : State) : Prop where
  inner : ∃ entry, s.scopeMap[y]? = some entry ∧ entry.occurrence = some o.id ∧ entry.calledInstance = none
  outer : ∃ entry, s.scopeMap[o.scope]? = some entry ∧ entry.occurrence = none ∧ entry.calledInstance = none
  /-- The Sub-Process lies in the instance's scope occurrence, and its own scope occurrence strictly below. -/
  scope : o.id.scope = o.scope
  strict : below o.scope.segments y.segments = true

theorem below_of {a b : ScopeOccurrenceId} (within : below a.segments b.segments = true) : atOrBelow a b = true := by simp [State.atOrBelow, within]

theorem below_self (a : ScopeOccurrenceId) : ¬ below a.segments a.segments = true := fun inside => Nat.lt_irrefl _ (Laws.State.below_length inside)

theorem Sole.inner (sole : Sole y o s) (stands : Stands y o s) (indexed : Indexed s) : Bare y (some o.id) s := by
  have up : ∀ {z}, atOrBelow y z = true → atOrBelow o.scope z = true := fun inside => atOrBelow_suffix.mpr (List.IsSuffix.trans (atOrBelow_suffix.mp (below_of stands.strict)) (atOrBelow_suffix.mp inside))
  have outside : ¬ atOrBelow y o.scope = true := fun inside => by
    have one := (atOrBelow_suffix.mp inside).length_le
    have two := Laws.State.below_length stands.strict
    omega
  exact ⟨stands.inner, fun z e found inside => by
      rcases sole.scopes z e found (up (below_of inside)) with rfl | rfl
      · exact outside (below_of inside)
      · exact below_self _ inside,
    fun id e found inside => by cases sole.records id e found (up inside); exact outside (stands.scope ▸ inside),
    fun k e found inside => (sole.items k e found).1 (up inside), fun k e found inside => sole.tokens k e found (up inside), fun k e found inside => sole.parked k e found (up inside),
    fun k e found inside => sole.held k e found (up inside), fun k e found inside => sole.bodies k e found (up inside),
    fun k e found => ⟨fun same => sole.retained k e found (up (same ▸ self_within)), fun inside => sole.retained k e found (up (below_of inside))⟩, fun k e found inside => sole.runs k e found (up inside),
    fun context k member inside => by obtain ⟨r, found, _⟩ := (indexed.holders context k).mp member; exact sole.runs k r found (up inside)⟩

/-- Once the Sub-Process and its scope occurrence are gone, the instance's is empty too. -/
theorem Sole.outer (sole : Sole y o s) (stands : ∃ entry, s.scopeMap[o.scope]? = some entry ∧ entry.occurrence = none ∧ entry.calledInstance = none) (indexed : Indexed s) (left : s.scopeMap[y]? = none) (forgot : s.occurrenceMap[o.id]? = none) :
    Bare o.scope none s :=
  ⟨stands, fun z e found inside => by
      rcases sole.scopes z e found (below_of inside) with rfl | rfl
      · exact below_self _ inside
      · exact absurd (left.symm.trans found) (by simp),
    fun id e found inside => by have same := sole.records id e found inside; subst same; exact absurd (forgot.symm.trans found) (by simp),
    fun k e found => (sole.items k e found).1, fun k e found => sole.tokens k e found, fun k e found => sole.parked k e found, fun k e found => sole.held k e found, fun k e found => sole.bodies k e found,
    fun k e found => ⟨fun same => sole.retained k e found (same ▸ self_within), fun inside => sole.retained k e found (below_of inside)⟩, fun k e found => sole.runs k e found,
    fun context k member inside => by obtain ⟨r, found, _⟩ := (indexed.holders context k).mp member; exact sole.runs k r found inside⟩

/-- Two states that hold nothing in a scope occurrence hold the same in it. -/
theorem Bare.same {z : ScopeOccurrenceId} {owner : Option OccurrenceId} {t t' : State} (one : Bare z owner t) (two : Bare z owner t') (scope : t'.scopeMap[z]? = t.scopeMap[z]?) : SameInside z t t' := by
  have none_ : ∀ {α : Type} {a b : Option α}, (∀ x, a = some x → False) → (∀ x, b = some x → False) → b = a := fun {_ a b} no no' => by
    cases a with
    | some x => exact (no x rfl).elim
    | none => cases b with
      | some x => exact (no' x rfl).elim
      | none => rfl
  refine ⟨fun x inside => ?_, fun id inside => none_ (fun x h => one.records _ _ h inside) (fun x h => two.records _ _ h inside), fun id inside => none_ (fun x h => one.items _ _ h inside) (fun x h => two.items _ _ h inside),
    fun u k inside => ⟨fun h => absurd inside (two.tokens _ _ h), fun h => absurd inside (one.tokens _ _ h)⟩, fun id inside => none_ (fun x h => one.parked _ _ h inside) (fun x h => two.parked _ _ h inside),
    fun id inside => none_ (fun x h => one.held _ _ h inside) (fun x h => two.held _ _ h inside), fun id inside => none_ (fun x h => one.runs _ _ h inside) (fun x h => two.runs _ _ h inside),
    fun u k inside => ?_, fun u k inside => ⟨fun h => absurd inside (two.bodies _ _ h), fun h => absurd inside (one.bodies _ _ h)⟩⟩
  · by_cases same : x = z
    · subst same; exact scope
    · have strict : below z.segments x.segments = true := by
        simp only [State.atOrBelow, Bool.or_eq_true, beq_iff_eq] at inside
        rcases inside with eq | inside
        · exact absurd (by first | exact eq | exact eq.symm) same
        · exact inside
      exact none_ (fun e h => one.nested _ _ h strict) (fun e h => two.nested _ _ h strict)
  · have no : ∀ {t}, Bare z owner t → ∀ {i : Issue} {r : Compensable}, atOrBelow z r.scope = true → t.slots.compensation.retained[i]? = some r → False := @fun _ bare i r inside found => by
      obtain ⟨other, nested⟩ := bare.retained _ _ found
      simp only [State.atOrBelow, Bool.or_eq_true, beq_iff_eq] at inside
      rcases inside with eq | inside
      · exact other (by first | exact eq | exact eq.symm)
      · exact nested inside
    exact ⟨fun h => (no two inside h).elim, fun h => (no one inside h).elim⟩

/-- **What the unit needs of a state**, in facts another unit can only make truer, or does not touch. -/
structure Alone (y : ScopeOccurrenceId) (o : Occurrence) (s : State) : Prop where
  sole : Sole y o s
  stands : Stands y o s
  indexed : Indexed s

theorem begins_less : Less s (begins v s) := ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ run h => ⟨run, h, rfl⟩⟩

theorem Alone.opened (alone : Alone y o s) : Alone y o (begins v s) :=
  ⟨alone.sole.less begins_less, ⟨alone.stands.inner, alone.stands.outer, alone.stands.scope, alone.stands.strict⟩,
    ⟨⟨alone.indexed.ready.1, alone.indexed.ready.2, alone.indexed.ready.3, alone.indexed.ready.4, alone.indexed.ready.5, alone.indexed.ready.6⟩, alone.indexed.tokens, alone.indexed.records, alone.indexed.holders⟩⟩

theorem Alone.forgets (alone : Alone y o s) : Alone y o (first o v s) := by
  have at_ := alone.opened (v := v)
  refine ⟨at_.sole.less (without_less _ _), ?_, at_.indexed.forgets _⟩
  unfold K5bTallied.first; rw [Laws.State.withoutRecord_eq]; exact ⟨at_.stands.inner, at_.stands.outer, at_.stands.scope, at_.stands.strict⟩

theorem leave_scopes {le : Issue → Issue → Bool} (u : State) (z x : ScopeOccurrenceId) : (u.leaveScope le z).scopeMap[x]? = if z = x ∨ below z.segments x.segments = true then none else u.scopeMap[x]? := by
  rw [leave_erased]
  show ((u.clearInside le z).scopeMap.erase z)[x]? = _
  rw [Laws.State.clearInside_scopeMap_keys, Std.ExtTreeMap.getElem?_erase, Std.ExtTreeMap.getElem?_filter']
  by_cases same : z = x
  · simp [same]
  · cases inside : below z.segments x.segments <;> cases found : u.scopeMap[x]? <;> simp [same, inside, Option.filter]

theorem Less.drafted {t : State} (less : Less s t) (d : Draft) : Less s { t with draft := d } := ⟨less.1, less.2, less.3, less.4, less.5, less.6, less.7, less.8, less.9⟩

theorem Indexed.drafted (at_ : Indexed s) (d : Draft) : Indexed { s with draft := d } :=
  ⟨⟨at_.ready.1, at_.ready.2, at_.ready.3, at_.ready.4, at_.ready.5, at_.ready.6⟩, at_.tokens, at_.records, at_.holders⟩

theorem left_less : Less (first o v s) (leftFor ctx v y o s) := (leave_less (le := ctx.positionLe) (first o v s) y).drafted _

theorem Alone.two (alone : Alone y o s) : Bare o.scope none (leftFor ctx v y o s) ∧ Indexed (leftFor ctx v y o s) := by
  have at_ := alone.forgets (v := v)
  have less : Less (first o v s) (leftFor ctx v y o s) := left_less
  have indexed : Indexed (leftFor ctx v y o s) := (at_.indexed.leaves (le := ctx.positionLe) y).drafted _
  have scopes := leave_scopes (le := ctx.positionLe) (first o v s) y
  refine ⟨(at_.sole.less less).outer ?_ indexed ((scopes y).trans (by simp)) ?_, indexed⟩
  · obtain ⟨entry, found, bare⟩ := at_.stands.outer
    refine ⟨entry, (scopes o.scope).trans ?_, bare⟩
    have two := Laws.State.below_length at_.stands.strict
    have apart : ¬ (y = o.scope ∨ below y.segments o.scope.segments = true) := fun no => by
      rcases no with same | inside
      · rw [same] at two; omega
      · have := Laws.State.below_length inside; omega
    rw [ite_eq_right apart]; exact found
  · cases stood : (leftFor ctx v y o s).occurrenceMap[o.id]? with
    | none => rfl
    | some r =>
      have := less.records _ _ stood
      unfold K5bTallied.first at this; rw [Laws.State.withoutRecord_eq] at this; simp at this

/-- **Two states it is alone in, holding the same at its two scope occurrences, let it leave them alike.** -/
theorem Alone.clears (one : Alone y o s) {u : State} (two : Alone y o u) (inner : u.scopeMap[y]? = s.scopeMap[y]?) (outer : u.scopeMap[o.scope]? = s.scopeMap[o.scope]?) :
    Clearable y (first o v s) (first o v u) ∧ Clearable o.scope (leftFor ctx v y o s) (leftFor ctx v y o u) := by
  have a := one.forgets (v := v)
  have b := two.forgets (v := v)
  have kept : ∀ (w : State) (z : ScopeOccurrenceId), (first o v w).scopeMap[z]? = w.scopeMap[z]? := fun w z => by unfold K5bTallied.first; rw [Laws.State.withoutRecord_eq]
  obtain ⟨bareA, indexedA⟩ := one.two (ctx := ctx) (v := v)
  obtain ⟨bareB, indexedB⟩ := two.two (ctx := ctx) (v := v)
  have standing : ∀ {z owner t}, Bare z owner t → t.scopeMap[z]?.isSome = true := fun bare => by obtain ⟨e, found, _⟩ := bare.entry; rw [found]; rfl
  refine ⟨⟨b.indexed.ready, b.indexed.tokens, b.indexed.records, standing (b.sole.inner b.stands b.indexed), (a.sole.inner a.stands a.indexed).same (b.sole.inner b.stands b.indexed) ?_, b.indexed.holders⟩,
    ⟨indexedB.ready, indexedB.tokens, indexedB.records, standing bareB, bareA.same bareB ?_, indexedB.holders⟩⟩
  · rw [kept, kept, inner]
  · refine (leave_scopes (first o v u) y o.scope).trans (.trans ?_ (leave_scopes (first o v s) y o.scope).symm)
    rw [kept, kept, outer]

/-- The cells it starts from, off the same facts. -/
theorem Alone.lone (alone : Alone y o s) (idles : Idles ctx v y entry o s) (formed : WellFormed ctx.program s) : Lone ctx v y o s where
  region x inside := by
    have owned := idles.owned
    rw [K5bWipes.owned_ids formed] at owned
    have := Std.ExtTreeMap.mem_keys.mpr inside
    rw [owned] at this; simpa using this
  waits key item found := ⟨fun same => (alone.sole.items key item found).1 (by rw [same, alone.stands.scope]; exact self_within), (alone.sole.items key item found).2⟩
  start := let at_ := alone.opened (v := v); at_.sole.inner at_.stands at_.indexed
  one := let at_ := alone.forgets (v := v); at_.sole.inner at_.stands at_.indexed
  two := alone.two.1
  issues := rfl

theorem Less.puts {t : State} {r r' : MultiInstanceRecord} (less : Less s t) (stands : s.slots.multiInstanceMap[body]? = some r) (scope : r.scope = r'.scope) (touched : Option Unit) : Less s (put body r' touched t) :=
  ⟨less.1, less.2, less.3, less.4, less.5, less.6, less.7, less.8, fun id run found => by
    simp only [put, Std.ExtTreeMap.getElem?_insert] at found
    split at found
    · rename_i same; cases Std.LawfulEqCmp.eq_of_compare same; cases found; exact ⟨r, stands, scope⟩
    · exact less.9 id run found⟩

/-- **The unit leaves nothing that did not stand.** -/
theorem Tallying.less (at_ : Tallying ctx v y entry o body loop index record s s) : Less s (tallied ctx v y entry o body index record s) := by
  have less : Less s (leftFor ctx v y o s) := (begins_less (v := v)).trans ((without_less (begins v s) o.id).trans left_less)
  have filled := (at_.filled (r := (Ending.completed none).on index record) (key := (begins v s).keyOf o)).1.tokens
  have last : Less s ((leftFor ctx v y o s).leaveScope ctx.positionLe o.scope) := less.trans (leave_less _ _)
  unfold tallied
  generalize (leftFor ctx v y o s).leaveScope ctx.positionLe o.scope = u at filled last ⊢
  have counts := last.puts at_.stands (show record.scope = ((Ending.completed none).on index record).scope from rfl) (some ())
  generalize put body ((Ending.completed none).on index record) (some ()) u = u' at filled counts ⊢
  rw [recordEnd_eq] at filled
  exact counts.trans (closing_less u' _ _ _ _ filled)

/-- **The other unit still starts as it did**, once this one ran and whatever the loop's record says. -/
theorem Tallying.shrinks (wired : Wired ctx) (counted : Counted ctx o loop body header payload type_) (fits : Fits ctx body o y loop index record) (at_ : Tallying ctx v y entry o body loop index record s s) {t : State} (ran : tally ctx v y entry s = .ok t) : Less s t := by
  rw [tally_eq wired counted at_.idles fits.counting at_.stands at_.outside] at ran
  cases ran; exact at_.less

theorem Tallying.survives (wired : Wired ctx) (counted : Counted ctx o loop body header payload type_) (around : Above y o.scope) (fits : Fits ctx body o y loop index record) (at_ : Tallying ctx v y entry o body loop index record s s)
    (at' : Tallying ctx w y' entry' o' body loop index' record s s) (rest : Rested ctx.program s) (alone : Alone y o s) (alone' : Alone y' o' s) (unrelated : Unrelated v w) (ids : o.id ≠ o'.id) (refs : key s o ≠ key s o') (other' : o'.id ≠ body)
    (inner : y ≠ y') (outer : o.scope ≠ o'.scope) (cross : y ≠ o'.scope) (cross' : o.scope ≠ y') {t : State} (ran : tally ctx v y entry s = .ok t) (restT : Rested ctx.program t) (touched : Option Unit) :
    Tallying ctx w y' entry' o' body loop index' record s (put body record touched t) := by
  have less := (at_.shrinks wired counted fits ran).puts at_.stands rfl touched (r' := record)
  have lone := alone.lone at_.idles rest.formed
  obtain ⟨t', ran', cells⟩ := (tally_held wired counted around fits at_).located s at_ (fun c _ => .refl c s) t () (by unfold lift; rw [ran]; rfl)
  have kept : ∀ c, Mine w o'.id (key s o') y' o'.scope body c → c ≠ .running → ¬ OfLoop body c → c.Agree s t := fun c mine shared loop =>
    ((cells c).2 fun written => shared (mine_apart unrelated ids refs inner outer cross cross' loop (lone.writes written) mine)).1
  have scopeY := kept (.scope y') (.inner .scope) (by simp) (fun no => nomatch no)
  have scopeX := kept (.scope o'.scope) (.outer .scope) (by simp) (fun no => nomatch no)
  have record' := kept (.record o'.id) .record (by simp) (fun no => nomatch no)
  have owners := kept (.owners o'.id) .owners (by simp) (fun no => nomatch no)
  have mark := kept (.interrupted y') (.inner .interrupted) (by simp) (fun no => nomatch no)
  have ran_ := kept (.transition w) (.rim .transition) (by simp) (fun no => nomatch no)
  simp only [Cell.Agree] at scopeY scopeX record' owners mark ran_
  have indexed := Indexed.of restT.formed
  have alone'' : Alone y' o' (put body record touched t) := by
    refine ⟨alone'.sole.less less, ⟨?_, ?_, alone'.stands.scope, alone'.stands.strict⟩, ⟨⟨indexed.ready.1, indexed.ready.2, indexed.ready.3, indexed.ready.4, indexed.ready.5, indexed.ready.6⟩, indexed.tokens, indexed.records, indexed.holders⟩⟩
    · obtain ⟨e, found, rest⟩ := alone'.stands.inner; exact ⟨e, scopeY.trans found, rest⟩
    · obtain ⟨e, found, rest⟩ := alone'.stands.outer; exact ⟨e, scopeX.trans found, rest⟩
  obtain ⟨one, two⟩ := alone'.clears (ctx := ctx) (v := w) alone'' scopeY scopeX
  refine ⟨?_, at'.outside, by simp [put], one, two⟩
  have idles := at'.idles
  refine ⟨⟨t, restT, rfl, rfl, rfl⟩, ?_, idles.unseeded, idles.unoffered, idles.named, idles.owner, idles.element, record'.trans idles.record, fun item inside => ?_, ?_, ?_, ?_, ?_⟩
  · have := idles.unrun
    rw [Std.ExtTreeMap.contains_eq_isSome_getElem?] at this ⊢
    rw [← this]; exact congrArg Option.isSome ran_
  · obtain ⟨key, found⟩ := mem_itemList.mp inside
    exact idles.bare item (mem_itemList.mpr ⟨key, less.items key item found⟩)
  · have owned := idles.owned
    rw [K5bWipes.owned_ids rest.formed] at owned
    refine (K5bWipes.owned_ids restT.formed o'.id).trans (.trans ?_ owned)
    rw [Std.ExtTreeMap.getD_eq_getD_getElem?, Std.ExtTreeMap.getD_eq_getD_getElem?, owners]
  · have := idles.uninterrupted
    rw [Std.ExtTreeMap.contains_eq_isSome_getElem?] at this ⊢
    rw [← this]; exact congrArg Option.isSome mark
  · show t.slots.compensation.retainedWithin [y'] = []
    rw [Laws.State.retainedWithin_eq indexed.records]
    refine List.filter_eq_nil_iff.mpr fun r inside hit => ?_
    rw [Laws.State.Keyed.values_eq, Laws.State.Keyed.values] at inside
    obtain ⟨⟨issue, _⟩, listed, rfl⟩ := List.mem_map.mp inside
    have found := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp listed
    have same := by simpa using hit
    exact alone''.sole.retained issue _ found (by rw [same]; exact below_of alone'.stands.strict)
  · cases stood : (put body record touched t).slots.multiInstanceMap[o'.id]? with
    | none => rfl
    | some run => obtain ⟨_, found, _⟩ := less.bodies _ _ stood; exact nomatch idles.unlooped.symm.trans found

/-- **Two instances of one loop that both go idle are counted in either order.** What it asks beyond the starting state: that each state between
is a rest state, and that a third instance still runs, so neither count finishes the loop. -/
theorem idles_meet (wired : Wired ctx) (counted : Counted ctx o loop body header payload type_) (counted' : Counted ctx o' loop body header' payload' type')
    (around : Above y o.scope) (around' : Above y' o'.scope) (other : o.id ≠ body) (other' : o'.id ≠ body)
    (idles : Idles ctx v y entry o s) (idles' : Idles ctx w y' entry' o' s) (fits : Fits ctx body o y loop index record) (fits' : Fits ctx body o' y' loop index' record)
    (stands : s.slots.multiInstanceMap[body]? = some record) (alone : Alone y o s) (alone' : Alone y' o' s)
    (unrelated : Unrelated v w) (ids : o.id ≠ o'.id) (refs : key s o ≠ key s o')
    (outside : ¬ Above y' y) (outside' : ¬ Above y y') (beyond : ¬ Above y' o.scope) (beyond' : ¬ Above y o'.scope) (outer : o.scope ≠ o'.scope)
    (instances : index' ≠ index) (third : record.completed + record.terminated + 2 < record.iterations.size)
    {t z : State} (ranF : tally ctx v y entry s = .ok t) (ranG : tally ctx w y' entry' t = .ok z)
    (rest : Rested ctx.program s) (restT : Rested ctx.program t) (restU : ∀ u, tally ctx w y' entry' s = .ok u → Rested ctx.program u) (restZ : Rested ctx.program z)
    (restY : ∀ u x, tally ctx w y' entry' s = .ok u → tally ctx v y entry u = .ok x → Rested ctx.program x) :
    ∃ u, tally ctx w y' entry' s = .ok u ∧ tally ctx v y entry u = .ok z := by
  have inner : y ≠ y' := fun same => outside (same ▸ List.suffix_refl _)
  have cross : y ≠ o'.scope := fun same => beyond' (same ▸ List.suffix_refl _)
  have cross' : o.scope ≠ y' := fun same => beyond (same ▸ List.suffix_refl _)
  have clears := alone.clears (ctx := ctx) (v := v) alone rfl rfl
  have clears' := alone'.clears (ctx := ctx) (v := w) alone' rfl rfl
  have at_ : Tallying ctx v y entry o body loop index record s s := ⟨idles, fits.outside, stands, clears.1, clears.2⟩
  have at' : Tallying ctx w y' entry' o' body loop index' record s s := ⟨idles', fits'.outside, stands, clears'.1, clears'.2⟩
  have back : Unrelated w v := ⟨unrelated.1.symm, fun index => ⟨(unrelated.2 index).2.2.1, (unrelated.2 index).2.2.2, (unrelated.2 index).1, (unrelated.2 index).2.1⟩⟩
  have lone := alone.lone idles rest.formed
  have lone' := alone'.lone idles' rest.formed
  exact tallies_meet wired counted counted' around around' other other' at_ at' fits fits' instances outer.symm third ranF ranG
    (at_.survives wired counted around fits at' rest alone alone' unrelated ids refs other' inner outer cross cross' ranF restT _)
    (fun u ran => at'.survives wired counted' around' fits' at_ rest alone' alone back ids.symm refs.symm other inner.symm outer.symm cross'.symm cross.symm ran (restU u ran) _)
    rest restT restU restZ restY (tallies_apart unrelated lone lone' around' ids refs outside beyond outer cross cross')
    fun c loop written shared => (tallies_apart back lone' lone around ids.symm refs.symm outside' beyond' outer.symm cross'.symm cross.symm c loop written shared).1

end K5bTallied
