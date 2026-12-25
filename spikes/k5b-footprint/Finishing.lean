module

public import Tallied
import all Tallied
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

import all Kernel.Laws.Step.Finish
import all Kernel.Laws.State.Issue

/-! # Spike (K5b, sixth pilot): the two instances that end a loop

`idles_meet` exchanges two instances of one loop while a third runs. Without a third, whichever is counted second ends the loop: it queues the
body's finish, and the other does not, so neither unit does the same in both places and no footprint tells them apart. What replaces it: a unit
is its count and then `finishes`, a function of the state the count leaves. The counts commute with no third instance (`countings_agree`), and
one function of one state is one result. -/

@[expose] public section

namespace K5bFinishing

open Kernel Kernel.Step
open Kernel.Proofs.Concurrency.Equal hiding closing
open K5bOffered K5bSiblings K5bInstances K5bPasses K5bTallied
open Kernel.Laws.State hiding ordered HangsOn Fired
open Kernel.State (atOrBelow below)
open Kernel.Feature.MultiInstance (finish loopOf? runOf? slotFilled output?)
open K5bCounts
open K5bBegins (runs_answer)
open K5bSignalled (Rim Filled)
open K5bAccuracy (Wired)

local instance : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t u z : State} {v w : UnitKey} {body : OccurrenceId} {y y' : ScopeOccurrenceId} {entry entry' : ScopeOccurrence} {o o' : Occurrence} {loop : MultiInstance} {index index' : Nat} {record : MultiInstanceRecord} {header header' : Header} {payload payload' : ScopePayload} {type_ type' : String}

/-! ## The last count -/

/-- What the loop's record says of the instance in `x`, which ends last, all being begun. -/
structure Last (ctx : Ctx) (body : OccurrenceId) (x : ScopeOccurrenceId) (loop : MultiInstance) (index : Nat) (record : MultiInstanceRecord) : Prop where
  looped : loopOf? ctx (record.asRun body) = some loop
  parallel : loop.mode = .parallel
  seated : (record.asRun body).activeIndex x = some index
  inside : record.iterations[index]? = some (.active x)
  last : record.completed + record.terminated + 1 = record.iterations.size

/-- **The instance counted before leaves the other last**, where no third runs. -/
theorem lasts {x x' : ScopeOccurrenceId} (counting : Counting ctx body x loop index record) (e : Ending) {j : Nat} (apart : j ≠ index) (scopes : x' ≠ x) (two : record.iterations[j]? = some (.active x'))
    (none_ : record.completed + record.terminated + 2 = record.iterations.size) : Last ctx body x loop index (e.on j record) := by
  have sized : ∀ slot, (record.iterations.insert j slot).size = record.iterations.size := fun slot => by simp [Std.ExtTreeMap.size_insert, Std.ExtTreeMap.mem_iff_isSome_getElem?, two]
  have seats : ∀ {active}, (activeDrop active x' j)[x]? = active[x]? := fun {active} => by rw [activeDrop_def]; dsimp only; split <;> simp [Std.ExtTreeMap.getElem?_erase, Std.ExtTreeMap.getElem?_insert, scopes]
  have seated := counting.seated
  simp only [MultiInstanceRun.activeIndex, MultiInstanceRecord.asRun, Std.ExtTreeMap.getD_eq_getD_getElem?] at seated
  cases e <;> refine ⟨counting.looped, counting.parallel, ?_, ?_, ?_⟩ <;>
    simp only [Ending.on, endSlot, two, MultiInstanceRun.activeIndex, MultiInstanceRecord.asRun, Std.ExtTreeMap.getD_eq_getD_getElem?, seats, seated, sized, Std.ExtTreeMap.getElem?_insert] <;>
    first | (simp [apart, counting.inside]; done) | omega

/-- The body's completion, with what the loop's record brings together. -/
def ending (ctx : Ctx) (body : OccurrenceId) (loop : MultiInstance) (record : MultiInstanceRecord) : Signal :=
  let run := record.asRun body
  .complete body .outgoing (.values (if run.instances.all slotFilled then Kernel.Feature.MultiInstance.written ctx loop run.strings (run.instances.filterMap output?) else [])) .outward

/-- **The last count ends the loop**: it counts as any other and queues the body's completion. -/
theorem last_counts (wired : Wired ctx) (counted_ : Counted ctx o loop body header payload type_) (last : Last ctx body o.scope loop index record) {u : State} (stands : u.slots.multiInstanceMap[body]? = some record) :
    Registry.hooks.instanceCompleted ctx body o [] .counted u =
      .ok ((put body ((Ending.completed none).on index record) (some ()) (u.leaveScope ctx.positionLe o.scope)).signal (ending ctx body loop ((Ending.completed none).on index record))) := by
  rw [Laws.Registry.hooks_instanceCompleted, instanceCompleted_eq wired]
  have job : o.role.isJob = false := by rw [counted_.role]; rfl
  have all : ((record.asRun body).fill index none).allEnded = true := by
    have := last.last
    simp [MultiInstanceRun.allEnded, MultiInstanceRun.fill, MultiInstanceRun.endSlot, MultiInstanceRecord.asRun, Std.ExtTreeMap.size_insert, Std.ExtTreeMap.mem_iff_isSome_getElem?, last.inside]
    omega
  have sequential : (loop.mode == MultiInstanceMode.sequential) = false := by rw [last.parallel]; rfl
  have found : located ctx body o.scope u = .ok (record.asRun body, loop, index) := by simp only [located, runOf?, stands, Option.map_some, last.looped, last.seated]
  have stops_ : (if true && !Kernel.Feature.MultiInstance.evaluatesFinalCondition ctx loop then .ok false
      else Kernel.Feature.MultiInstance.stops ctx loop ((record.asRun body).fill index none) index o.scope (Kernel.Feature.MultiInstance.resultNames ctx loop (record.asRun body) []) u : Except Failure Bool) = .ok false := by
    split
    · rfl
    · simp only [Kernel.Feature.MultiInstance.stops, counted_.unconditional]
  unfold completing
  simp only [found, Except.bind, job, counted_.jobless, Bool.false_eq_true, ite_false, countedOr, counted, checks_nothing wired counted_]
  simp only [all, stops_, Bool.false_or, ite_true, sequential, Bool.false_eq_true, ite_false]
  rfl

/-! ## The finish, one function of the state the count leaves -/

/-- Queue the body's completion under the body's finish root. -/
def finishes (ctx : Ctx) (signal : Signal) (z : State) : Outcome :=
  (finishKey? ctx z (signalWork Registry.hooks ctx signal)).bind fun key => .ok { z with queuedSignals := z.queuedSignals.insert (key.getD (.ofRoot .seed)) signal }

/-- A unit that queues the finish alone ends as one that queues nothing, and then finishes. -/
theorem closes_finishing (unlistened : Unlistened ctx) (invariant : ctx.program.options.branchSchedule = .orderInvariant) {cause : Cause} {element : Option ElementId} {owner : ScopeOccurrenceId} {t : State}
    (signals : t.batchSignals = []) (unwritten : t.writes = []) {writes : List (String × Value)} {r : MultiInstanceRecord} (stands : t.slots.multiInstanceMap[body]? = some r) :
    (conclude Registry.hooks ctx v cause element owner (t.signal (.complete body .outgoing (.values writes) .outward))).map (fun u => { u with reporting := [] }) =
      finishes ctx (.complete body .outgoing (.values writes) .outward) (closing v cause element owner t) := by
  generalize made : Signal.complete body .outgoing (.values writes) .outward = signal
  have quiet : ∀ j, Registry.hooks.written ctx [] j = .ok j := fun j => by
    rw [Laws.Registry.hooks_written]
    unfold Feature.Subscriptions.offerWrites Feature.Subscriptions.offerBeside
    rfl
  have none_ : ∀ u, queueReleases ctx ([] : List WriteEvent) u = u := fun u => by simp [queueReleases, releases]
  have silent : ∀ (gone : List Occurrence) (u : State), ∃ frames, gone.foldlM (fun state occurrence => Registry.hooks.cancelled ctx occurrence state) u = .ok { u with draft := { u.draft with frames } } := fun gone => by
    clear quiet none_ signals unwritten stands
    induction gone with
    | nil => exact fun u => ⟨u.draft.frames, rfl⟩
    | cons o rest ih =>
      intro u
      obtain ⟨frames, one⟩ := unlistened.cancelled o u
      obtain ⟨frames', two⟩ := ih { u with draft := { u.draft with frames } }
      exact ⟨frames', by rw [List.foldlM_cons, one]; exact two⟩
  obtain ⟨u, silent, journals, bare⟩ : ∃ u, (t.signal signal).draft.cancelled.foldlM (fun state occurrence => Registry.hooks.cancelled ctx occurrence state) (t.signal signal) = .ok u ∧
      journalDraft v cause element owner u = (journalDraft v cause element owner t).signal signal ∧ u.writes = [] := by
    obtain ⟨frames, silent⟩ := silent (t.signal signal).draft.cancelled (t.signal signal)
    exact ⟨_, silent, by simp only [Laws.Step.journalDraft_eq, Draft.transition, State.offerCounted, State.signal], unwritten⟩
  have ends : finishOf? ctx (K5bTallied.closing v cause element owner t) (signalWork Registry.hooks ctx signal) = some (r.asRun body) := by
    subst made
    unfold finishOf?
    simp only [invariant, signalWork, K5bTallied.closing, queueBatch_grouped_eq, Laws.Step.journalDraft_eq, stands, Option.map_some]
  have batch : ((journalDraft v cause element owner t).signal signal).batchSignals = [signal] := by
    rw [Laws.Step.journalDraft_eq]; show t.batchSignals ++ [signal] = [signal]; rw [signals]; rfl
  have closed : ∀ key, ({ ((journalDraft v cause element owner t).signal signal).queueBatch v (fun index => [some key][index]?.join) with issuing := .ofRoot .seed, issueNext := 0, reporting := [] } : State) =
      { K5bTallied.closing v cause element owner t with queuedSignals := (K5bTallied.closing v cause element owner t).queuedSignals.insert key signal } := fun key => by
    simp only [K5bTallied.closing, queueBatch_grouped_eq, batch]
    simp [Laws.Step.journalDraft_eq, State.signal, signals, batchKey]
  have keyed : finishKey? ctx ((journalDraft v cause element owner t).signal signal) (signalWork Registry.hooks ctx signal) = finishKey? ctx (K5bTallied.closing v cause element owner t) (signalWork Registry.hooks ctx signal) := by
    unfold finishKey? finishOrdinal finishOf? freeOrdinal
    simp only [K5bTallied.closing, queueBatch_grouped_eq, Laws.Step.journalDraft_eq, signals, List.zipIdx_nil, List.foldl_nil, State.signal]
  unfold conclude finishes
  simp only [silent, bind, Except.bind, unlistened.processEnd, bare, List.drop_nil, journals, quiet, none_, batch, List.mapM_cons, List.mapM_nil, pure, Except.pure, groupKey?, keyed]
  cases rooted : finishKey? ctx (K5bTallied.closing v cause element owner t) (signalWork Registry.hooks ctx signal) with
  | error _ => rfl
  | ok key =>
    cases key with
    | none => unfold finishKey? at rooted; rw [ends] at rooted; dsimp only at rooted; split at rooted <;> cases rooted
    | some key =>
      have free := Laws.Step.finishKey_free (fun one two => Laws.State.finishUnit_ordinal one two) (keyed.trans rooted)
      have fresh : groupsFresh ((journalDraft v cause element owner t).signal signal) [some key] = true := by simp [groupsFresh, free]
      have ordered : writeAheadOfEnd ((journalDraft v cause element owner t).signal signal) [signalWork Registry.hooks ctx signal] = false := by simp [writeAheadOfEnd]
      simp only [fresh, List.map_cons, List.map_nil, ordered, Bool.not_true, Bool.false_eq_true, ite_false, Except.map, Option.getD_some]
      exact congrArg _ (closed key)

/-! ## The unit that ends the loop -/

theorem tallied_stands (r : MultiInstanceRecord) (s : State) : (tallied ctx v y entry o body index r s).slots.multiInstanceMap[body]? = some ((Ending.completed none).on index r) := by
  simp [tallied, K5bTallied.closing, queueBatch_grouped_eq, Laws.Step.journalDraft_eq, recordEnd_eq, put]

theorem tallied_running (r : MultiInstanceRecord) (s : State) : runningOf (tallied ctx v y entry o body index r s) = (.ofRoot .seed, 0, [], [], [], [], {}) := by
  simp [runningOf, tallied, K5bTallied.closing, queueBatch_grouped_eq, Laws.Step.journalDraft_eq]

/-- **The unit that ends the loop counts and finishes.** -/
theorem tally_finishes (wired : Wired ctx) (counted : K5bTallied.Counted ctx o loop body header payload type_) (idles : Idles ctx v y entry o s) (last : Last ctx body o.scope loop index record)
    (stands : s.slots.multiInstanceMap[body]? = some record) (outside : ¬ atOrBelow y record.scope = true) :
    ∃ place : Failure → Failure, tally ctx v y entry s = (finishes ctx (ending ctx body loop ((Ending.completed none).on index record)) (tallied ctx v y entry o body index record s)).mapError place := by
  obtain ⟨base, restB, _, _, runB⟩ := idles.rest
  have run := runB.symm.trans restB.running
  simp only [runningOf, Prod.mk.injEq] at run
  have done := completes_by (counts := fun u => (put body ((Ending.completed none).on index record) (some ()) (u.leaveScope ctx.positionLe o.scope)).signal (ending ctx body loop ((Ending.completed none).on index record)))
    wired counted idles (fun u stands => last_counts wired counted last stands) stands outside
  obtain ⟨place, one⟩ := tally_by wired counted idles done
  refine ⟨place, one.trans ?_⟩
  have quiet : ((put body ((Ending.completed none).on index record) (some ()) ((leftFor ctx v y o s).leaveScope ctx.positionLe o.scope)).recordEnd ((begins v s).keyOf o) .completed).batchSignals = [] ∧
      ((put body ((Ending.completed none).on index record) (some ()) ((leftFor ctx v y o s).leaveScope ctx.positionLe o.scope)).recordEnd ((begins v s).keyOf o) .completed).writes = [] := by
    have one := leave_kept ((begins v s).withoutRecord o.id) ctx.positionLe y
    have two := leave_kept (leftFor ctx v y o s) ctx.positionLe o.scope
    have start : (leftFor ctx v y o s).batchSignals = [] ∧ (leftFor ctx v y o s).writes = [] := ⟨one.1.trans run.2.2.2.1, one.2.trans run.2.2.2.2.2.1⟩
    exact ⟨((ended_kept _ _ _).1.trans (put_kept _ _ _ _).1).trans (two.1.trans start.1), ((ended_kept _ _ _).2.trans (put_kept _ _ _ _).2).trans (two.2.trans start.2)⟩
  have still : ((put body ((Ending.completed none).on index record) (some ()) ((leftFor ctx v y o s).leaveScope ctx.positionLe o.scope)).recordEnd ((begins v s).keyOf o) .completed).slots.multiInstanceMap[body]? = some ((Ending.completed none).on index record) := by
    simp [recordEnd_eq, put]
  have after := closes_finishing (v := v) (K5bSilent.silent wired.stage.admitted) wired.stage.invariant (cause := .idle y) (element := entry.element) (owner := y) quiet.1 quiet.2 still
    (writes := if (((Ending.completed none).on index record).asRun body).instances.all slotFilled then Kernel.Feature.MultiInstance.written ctx loop (((Ending.completed none).on index record).asRun body).strings ((((Ending.completed none).on index record).asRun body).instances.filterMap output?) else [])
  have swaps : ∀ (w : State) (signal : Signal) key, (w.signal signal).recordEnd key .completed = (w.recordEnd key .completed).signal signal := fun w signal key => by simp only [recordEnd_eq]; rfl
  rw [swaps]
  unfold ending tallied
  rw [← after]
  cases conclude Registry.hooks ctx v (.idle y) entry.element y _ <;> rfl

/-! ## Two of them -/

/-- The count, whichever record stands. -/
def plain (ctx : Ctx) (v : UnitKey) (y : ScopeOccurrenceId) (entry : ScopeOccurrence) (o : Occurrence) (body : OccurrenceId) (index : Nat) (s : State) : State :=
  match s.slots.multiInstanceMap[body]? with
  | some r => tallied ctx v y entry o body index r s
  | none => s

theorem plain_eq (stands : s.slots.multiInstanceMap[body]? = some record) : plain ctx v y entry o body index s = tallied ctx v y entry o body index record s := by unfold plain; rw [stands]

/-- **A count is even for every record**, the last included. -/
theorem plain_even (stands : s.slots.multiInstanceMap[body]? = some record) :
    Even body (fun _ => True) ((Ending.completed none).on index) (fun s => .ok (plain ctx v y entry o body index s, ())) s := by
  intro r touched _
  have keys : (begins v (put body r touched s)).keyOf o = (begins v s).keyOf o := by
    obtain ⟨runs, marks, same, -, -⟩ := put_same (body := body) r touched s
    rw [show begins v (put body r touched s) = swap runs marks (begins v s) by rw [show begins v (put body r touched s) = { put body r touched s with issuing := v, issueNext := 0 } from rfl, same]]
    exact swap_key ..
  dsimp only
  rw [plain_eq (record := r) (by simp [put]), plain_eq stands]
  simp only [Except.map, tallied, keys, ((leftFor_same (ctx := ctx) (v := v) (y := y) (o := o) (body := body) (s := s) r touched).leave ctx.positionLe o.scope).puts]
  rw [closing_put _ ((Ending.completed none).on index record)]

theorem plain_held (wired : Wired ctx) (counted : K5bTallied.Counted ctx o loop body header payload type_) (around : Above y o.scope) (at_ : Tallying ctx v y entry o body loop index record s s) :
    Runs (Tallying ctx v y entry o body loop index record s) (fun s => .ok (plain ctx v y entry o body index s, ())) (tallyCells ctx v y o body s) s :=
  (tally_held wired counted around at_).on at_ (fun _ held => held) fun u held => by
    unfold lift
    rw [tally_eq wired counted held.idles held.fits.counting held.stands held.fits.outside, plain_eq held.stands]; rfl

/-- Two states that agree on every cell finish under one key. -/
theorem finishKey_seen {signal : Signal} {writes : List (String × Value)} (is : signal = .complete body .outgoing (.values writes) .outward) (agree : ∀ c : Cell, c.Agree s t) :
    finishKey? ctx t (signalWork Registry.hooks ctx signal) = finishKey? ctx s (signalWork Registry.hooks ctx signal) := by
  have queued : t.queuedSignals = s.queuedSignals := Std.ExtTreeMap.ext_getElem? fun k => agree (.signal k)
  have ran : t.transitions = s.transitions := Std.ExtTreeMap.ext_getElem? fun k => agree (.transition k)
  have runs : t.slots.multiInstanceMap[body]? = s.slots.multiInstanceMap[body]? := agree (.body body)
  subst is
  unfold finishKey? finishOrdinal finishOf? freeOrdinal
  simp only [queued, ran, runs, signalWork]

/-- Two states that agree on every cell agree once the same signal is queued in both. -/
theorem queued_agree {key : UnitKey} {signal : Signal} (agree : ∀ c : Cell, c.Agree s t) (c : Cell) :
    c.Agree { s with queuedSignals := s.queuedSignals.insert key signal } { t with queuedSignals := t.queuedSignals.insert key signal } := by
  have queued : t.queuedSignals = s.queuedSignals := Std.ExtTreeMap.ext_getElem? fun k => agree (.signal k)
  have same := agree c
  cases c with
  | signal k => show (t.queuedSignals.insert key signal)[k]? = (s.queuedSignals.insert key signal)[k]?; rw [queued]
  | _ => exact same

/-- **The two instances that end a loop run in either order**: the second counted finishes it, whichever that is. -/
theorem lasts_meet (wired : Wired ctx) (counted : K5bTallied.Counted ctx o loop body header payload type_) (counted' : K5bTallied.Counted ctx o' loop body header' payload' type')
    (around : Above y o.scope) (around' : Above y' o'.scope) (other : o.id ≠ body) (other' : o'.id ≠ body)
    (idles : Idles ctx v y entry o s) (idles' : Idles ctx w y' entry' o' s) (fits : Fits ctx body o y loop index record) (fits' : Fits ctx body o' y' loop index' record)
    (stands : s.slots.multiInstanceMap[body]? = some record) (alone : Alone y o s) (alone' : Alone y' o' s)
    (unrelated : Unrelated v w) (ids : o.id ≠ o'.id) (refs : key s o ≠ key s o')
    (outside : ¬ Above y' y) (outside' : ¬ Above y y') (beyond : ¬ Above y' o.scope) (beyond' : ¬ Above y o'.scope) (outer : o.scope ≠ o'.scope)
    (instances : index' ≠ index) (none_ : record.completed + record.terminated + 2 = record.iterations.size)
    {t z : State} (ranF : tally ctx v y entry s = .ok t) (ranG : tally ctx w y' entry' t = .ok z)
    (rest : Rested ctx.program s) (restT : Rested ctx.program t) (restU : ∀ u, tally ctx w y' entry' s = .ok u → Rested ctx.program u) (restZ : Rested ctx.program z)
    (restY : ∀ u x, tally ctx w y' entry' s = .ok u → tally ctx v y entry u = .ok x → Rested ctx.program x) :
    ∃ u, tally ctx w y' entry' s = .ok u ∧ tally ctx v y entry u = .ok z := by
  have inner : y ≠ y' := fun same => outside (same ▸ List.suffix_refl _)
  have cross : y ≠ o'.scope := fun same => beyond' (same ▸ List.suffix_refl _)
  have cross' : o.scope ≠ y' := fun same => beyond (same ▸ List.suffix_refl _)
  have clears := alone.clears (ctx := ctx) (v := v) alone rfl rfl
  have clears' := alone'.clears (ctx := ctx) (v := w) alone' rfl rfl
  have at_ : Tallying ctx v y entry o body loop index record s s := ⟨idles, fits, stands, clears.1, clears.2⟩
  have at' : Tallying ctx w y' entry' o' body loop index' record s s := ⟨idles', fits', stands, clears'.1, clears'.2⟩
  have back : Unrelated w v := ⟨unrelated.1.symm, fun index => ⟨(unrelated.2 index).2.2.1, (unrelated.2 index).2.2.2, (unrelated.2 index).1, (unrelated.2 index).2.1⟩⟩
  have lone := alone.lone idles rest.formed
  have lone' := alone'.lone idles' rest.formed
  have still : ∀ {s t : State}, Rested ctx.program s → Rested ctx.program t → Cell.running.Agree s t := fun a b => b.running.trans a.running.symm
  -- each counts first
  have firstF := tally_eq wired counted idles fits.counting stands fits.outside
  have firstG := tally_eq wired counted' idles' fits'.counting stands fits'.outside
  have isT : t = plain ctx v y entry o body index s := by rw [plain_eq stands]; exact Except.ok.inj (ranF.symm.trans firstF)
  have ranU : tally ctx w y' entry' s = .ok (plain ctx w y' entry' o' body index' s) := by rw [plain_eq stands]; exact firstG
  generalize made : plain ctx w y' entry' o' body index' s = u at ranU
  have restU' := restU u ranU
  have standsT : t.slots.multiInstanceMap[body]? = some ((Ending.completed none).on index record) := by rw [isT, plain_eq stands]; exact tallied_stands ..
  have standsU : u.slots.multiInstanceMap[body]? = some ((Ending.completed none).on index' record) := by rw [← made, plain_eq stands]; exact tallied_stands ..
  have atT := at_.survives wired counted around at' rest alone alone' unrelated ids refs other' inner outer cross cross' ranF restT (s.slots.touchedBodies[body]?)
  have atU := at'.survives wired counted' around' at_ rest alone' alone back ids.symm refs.symm other inner.symm outer.symm cross'.symm cross.symm ranU restU' (s.slots.touchedBodies[body]?)
  -- the counts agree
  have apart := tallies_apart (body := body) unrelated lone lone' around' ids refs outside beyond outer cross cross'
  have apart' := fun c loop written shared => (tallies_apart (body := body) back lone' lone around ids.symm refs.symm outside' beyond' outer.symm cross'.symm cross.symm c loop written shared).1
  have running : ∀ {v y entry o index r s x}, plain ctx v y entry o body index s = x → s.slots.multiInstanceMap[body]? = some r → runningOf x = (.ofRoot .seed, 0, [], [], [], [], {}) := fun is stands => by rw [← is, plain_eq stands]; exact tallied_running ..
  have meets := endings_meet (.completed none) (.completed none) (Ne.symm instances) (fun same => outer same) fits.counting.inside fits'.counting.inside
  obtain ⟨u', one, x, two, agree⟩ := countings_agree (z := plain ctx w y' entry' o' body index' t) stands (show (.ok (plain ctx v y entry o body index s, ()) : Except Failure (State × Unit)) = .ok (t, ()) by rw [isT]) rfl
    (plain_held wired counted around at_) (plain_held wired counted' around' at') at_ at' atT (fun u'' _ ran => by cases ran; rw [made]; exact atU)
    (plain_even stands) (fun u'' _ ran => plain_even (record := record) (by simp [put])) (plain_even stands) (plain_even (record := record) (by simp [put])) trivial trivial trivial trivial meets
    (still rest restT) (fun u'' _ ran => by cases ran; rw [made]; exact still rest restU')
    (fun u'' _ x _ ran ran' => by
      cases ran; cases ran'; rw [made]
      exact (running rfl standsU).trans (running rfl standsT).symm) apart apart'
  cases one; cases two
  rw [made] at agree
  -- and each finishes second
  have idlesT : Idles ctx w y' entry' o' t := by
    have := atT.idles.puts (body := body) other' ((Ending.completed none).on index record) (t.slots.touchedBodies[body]?)
    rwa [put_put, put_self standsT] at this
  have idlesU : Idles ctx v y entry o u := by
    have := atU.idles.puts (body := body) other ((Ending.completed none).on index' record) (u.slots.touchedBodies[body]?)
    rwa [put_put, put_self standsU] at this
  obtain ⟨place, endsG⟩ := tally_finishes wired counted' idlesT (lasts fits'.counting (.completed none) (Ne.symm instances) outer fits.counting.inside none_) standsT fits'.outside
  obtain ⟨place', endsF⟩ := tally_finishes wired counted idlesU (lasts fits.counting (.completed none) instances outer.symm fits'.counting.inside none_) standsU fits.outside
  rw [← plain_eq standsT, ranG] at endsG
  rw [← plain_eq standsU, ← meets] at endsF
  refine ⟨u, ranU, ?_⟩
  have restY' := restY u
  rw [endsF] at restY' ⊢
  have keys := finishKey_seen (ctx := ctx) (signal := ending ctx body loop ((Ending.completed none).on index' ((Ending.completed none).on index record))) rfl agree
  unfold finishes at endsG restY' ⊢
  rw [keys] at restY' ⊢
  cases rooted : finishKey? ctx (plain ctx w y' entry' o' body index' t) (signalWork Registry.hooks ctx (ending ctx body loop ((Ending.completed none).on index' ((Ending.completed none).on index record)))) with
  | error _ => rw [rooted] at endsG; cases endsG
  | ok root =>
    rw [rooted] at endsG restY'
    cases endsG
    have restY' := restY' _ ranU rfl
    exact congrArg Except.ok (Cell.ext (queued_agree agree) (gathered_of restZ.formed restY'.formed restZ.compact restY'.compact (queued_agree agree) restZ.quiet restY'.quiet))

end K5bFinishing

#print axioms K5bFinishing.last_counts
#print axioms K5bFinishing.closes_finishing
#print axioms K5bFinishing.lasts_meet
