module

public import Kernel.Hooks
public import Kernel.Feature.Compensation
public import Kernel.Laws.Compensation.Rules
public import Kernel.Laws.Compensation.Runs
public import Kernel.Laws.Compensation.Kept
import all Kernel.Feature.Compensation
public import Kernel.Laws.State.Summarized
public import Kernel.Laws.State.Parts
import Kernel.Laws.State.Writes
import Kernel.Laws.Hooks

/-! # Laws of compensation and Transaction cancellation

What `Kernel.Feature.Compensation`'s hooks do (`*_spec`), in the vocabulary of `Kernel.Laws.Compensation.Rules`, read
from the feature's bodies, and what they keep: an invariant of the proof wave through the operations records
`CompensationOps` and `RunsOps` (`Kernel.Laws.Compensation.Runs`), with the fuel induction over beginning, advancing
and releasing runs. This is the one module of the family that sees the feature's bodies besides the namesake
`Kernel.Laws.Compensation.Kept`; what follows from the spec lemmas without them is the proof wave's. Nothing executable
imports this module.
-/

-- guard-exception(10): the hook specs read `Feature.Compensation`'s bodies, which only this module and namesake
-- submodules may open; a split-off spec module lies outside the feature's rebuild cone (guard 15, 2026-12-09:
-- `Laws.Compensation.Effects` drew five cone findings).

@[expose] public section

namespace Kernel.Laws.Compensation

variable {le : Issue → Issue → Bool}

open Kernel

/-- What holds of each resume a run's end can hold holds of every one: the case split over `Resume` a proof outside its
dispatch owner reaches through this law, so a new resume fails here and at each caller's missing case. -/
theorem resumeCases {motive : Resume → Prop} (complete : ∀ occurrence leave, motive (.complete occurrence leave))
    (occur : ∀ element scope leave, motive (.occur element scope leave))
    (raise : ∀ code message decided, motive (.raise code message decided)) (resume : Resume) : motive resume := by
  cases resume with
  | complete occurrence leave => exact complete occurrence leave
  | occur element scope leave => exact occur element scope leave
  | raise code message decided => exact raise code message decided

/-- A trigger that takes the retained records `test` selects, in any order, into a run's pending records takes them out
of retention and keeps every other (`TakesOut`), when the retained records sit under their own keys. -/
theorem startRun_takesOut {state : State} {covered : ScopeOccurrenceId → Prop} {activity : Option ElementId}
    {test : Compensable → Bool} {taken : List Compensable} {run : CompensationRun}
    (keyed : RetainedKeyed state.slots.compensation)
    (selects : ∀ record, test record = true ↔ covered record.scope ∧ ∀ named, activity = some named → record.subject = named)
    (perm : taken.Perm (state.slots.compensation.retained.values.filter test))
    (pending : run.pending = Feature.Compensation.recordsOf taken) :
    TakesOut covered activity state.slots.compensation (state.startRun run).slots.compensation run := by
  have chosen : ∀ record, record ∈ taken ↔ record ∈ state.slots.compensation.retained.values ∧ test record = true :=
    fun record => by rw [perm.mem_iff, List.mem_filter]
  have apart : (taken.map (·.completion)).Nodup := by
    refine (perm.map _).nodup_iff.mpr ?_
    rw [Laws.State.Keyed.values_eq]
    exact (Laws.State.Keyed.values_nodup keyed).sublist (List.filter_sublist.map _)
  refine ⟨fun record => ?_, fun record => ?_⟩
  · rw [pending, mem_recordsOf apart, chosen, selects]
  · rw [Laws.State.startRun_eq]
    dsimp only
    rw [mem_without_keyed keyed (fun record member => ((chosen record).mp member).1)
      (fun k => by rw [pending]; exact mem_recordsOf_keys) record, chosen, selects]
    exact ⟨fun ⟨member, out⟩ => ⟨member, fun sel => out ⟨member, sel⟩⟩, fun ⟨member, out⟩ => ⟨member, fun ⟨_, sel⟩ => out sel⟩⟩

/-! ## What the hooks do

Each compensation operation's effect on the compensation slot, the queued signals and the other state fields, in the
vocabulary of `Kernel.Laws.Compensation.Rules`, so that what follows from it is proved without the feature's bodies.
`beginHandler`, `advance` and `release` each take one unit of fuel and hand the rest to the operation they call. -/

/-- Which of two records completed first in the order §13.5.5 reads (I1 (d), DC15 (c)): the one of an earlier
closure, of one closure the one of the earlier place in its run order (`Compensable.rank`, DC13), and of one place the
one whose subject the other's structurally follows (`structurallyBefore`). It reads no schedule: the schedule chose
the places when the records completed (`Ctx.issueRank`). -/
def CompletedBefore (program : Program) (record other : Compensable) : Prop :=
  record.closure < other.closure ∨ (record.closure = other.closure ∧
    (Feature.Compensation.rankBefore record.rank other.rank = true ∨
      (record.rank = other.rank ∧ structurallyBefore program record.subject other.subject = true)))

/-- The kernel's order of completion is `CompletedBefore`. -/
theorem completedBefore_iff (ctx : Ctx) (record other : Compensable) :
    Feature.Compensation.completedBefore ctx record other = true ↔ CompletedBefore ctx.program record other := by
  unfold Feature.Compensation.completedBefore CompletedBefore
  simp

/-- The kernel's dependency between two records is `Precedes` over the program's Sequence Flow paths (`flowReaches`)
and the boundary Events attached to `record`'s subject, with the data clause read over the footprints' name sets,
which may hold every name (`NameSet.meets`). -/
theorem precedes_spec (ctx : Ctx) (record other : Compensable) :
    Feature.Compensation.precedes ctx record other = true ↔
      (record.subject ≠ other.subject ∧ flowReaches ctx.program
          ((((ctx.program.element? record.subject).bind (·.envelope?)).map fun envelope =>
            envelope.boundaries.map (·.id)).getD []) other.subject = true) ∨
        (CompletedBefore ctx.program record other ∧
          (record.subject = other.subject ∨ flowReaches ctx.program [record.subject] other.subject = true ∨
            (¬ (other.subject ≠ record.subject ∧ flowReaches ctx.program
                ((((ctx.program.element? other.subject).bind (·.envelope?)).map fun envelope =>
                  envelope.boundaries.map (·.id)).getD []) record.subject = true) ∧
              (subjectData ctx.program other.subject).reads.meets (subjectData ctx.program record.subject).writes = true))) := by
  unfold Feature.Compensation.precedes
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, or_assoc,
    completedBefore_iff]

/-- The kernel's dependency reads only the program and the records, never the closure's order of positions, so every
context of one program orders records alike. -/
theorem precedes_congr {ctx other : Ctx} (same : ctx.program = other.program) :
    Feature.Compensation.precedes ctx = Feature.Compensation.precedes other := by
  funext record later
  simp only [Feature.Compensation.precedes, Feature.Compensation.completedBefore, same]

/-- `isRun` picks the run `Keyed` by the scope occurrence and the trigger. -/
theorem isRun_iff (scope : ScopeOccurrenceId) (trigger : OccurrenceName) (run : CompensationRun) :
    Feature.Compensation.isRun scope trigger run = true ↔ Keyed scope trigger run := by
  simp only [Feature.Compensation.isRun, Bool.and_eq_true, beq_iff_eq, Keyed]

/-- A run is `isRun` of a key exactly when it is the key's: the search `advance` runs over the list view. -/
theorem isRun_key (scope : ScopeOccurrenceId) (trigger : OccurrenceName) (run : CompensationRun) :
    Feature.Compensation.isRun scope trigger run = (run.key == { scope, trigger }) := by
  rw [Bool.eq_iff_iff, isRun_iff, beq_iff_eq, Laws.State.key_mk]
  simp only [Keyed, RunKey.mk.injEq]

/-- A run's lookup under its key is the list view's search for it (DC21): the map holds one run per key by type. -/
theorem find?_isRun (m : RunMap) (key : RunKey) :
    (runList m).find? (Feature.Compensation.isRun key.scope key.trigger) = (m[key]?).map (RunRecord.toRun · key) := by
  have own : ∀ run : CompensationRun, Feature.Compensation.isRun key.scope key.trigger run = (run.key == key) := fun run => by
    cases key; exact isRun_key _ _ run
  cases present : m[key]? with
  | none =>
    refine List.find?_eq_none.mpr fun run member hit => ?_
    rw [own, beq_iff_eq] at hit
    have found := Laws.State.mem_runList.mp member
    rw [hit, present] at found; cases found
  | some record =>
    have member : record.toRun key ∈ runList m := Laws.State.mem_runList.mpr (by simpa only [State.key_toRun,
        State.toRecord_toRun] using present)
    have hit : ((runList m).find? (Feature.Compensation.isRun key.scope key.trigger)).isSome :=
      List.find?_isSome.mpr ⟨_, member, by rw [own, Laws.State.key_toRun]; exact beq_self_eq_true key⟩
    obtain ⟨run, found⟩ := Option.isSome_iff_exists.mp hit
    have keyed : run.key = key := beq_iff_eq.mp ((own run).symm.trans (List.find?_some found))
    have stored := Laws.State.mem_runList.mp (List.mem_of_find?_eq_some found)
    rw [keyed, present] at stored
    rw [found, Option.map_some, Option.some.inj stored, ← keyed, Laws.State.toRun_toRecord]

/-- `find?_isRun` at the key of a scope occurrence and a trigger, as `advance` and `ready` look the run up. -/
theorem find?_isRun_mk (m : RunMap) (scope : ScopeOccurrenceId) (trigger : OccurrenceName) :
    (runList m).find? (Feature.Compensation.isRun scope trigger) =
      (m[({ scope, trigger } : RunKey)]?).map (RunRecord.toRun · { scope, trigger }) :=
  find?_isRun m { scope, trigger }

/-- Erasing a key's run leaves the list view's other runs, in order. -/
theorem runList_erase_isRun (m : RunMap) (scope : ScopeOccurrenceId) (trigger : OccurrenceName) :
    runList (m.erase { scope, trigger }) = (runList m).filter (!Feature.Compensation.isRun scope trigger ·) := by
  rw [Laws.State.runList_erase]
  exact List.filter_congr fun run _ => by rw [isRun_key]; rfl

/-- Putting a run of a key leaves the key's other runs and adds it, up to order. -/
theorem runList_put_isRun (m : RunMap) {scope : ScopeOccurrenceId} {trigger : OccurrenceName} {next : CompensationRun}
    (keyed : Keyed scope trigger next) :
    (runList (m.put next)).Perm ((runList m).filter (!Feature.Compensation.isRun scope trigger ·) ++ [next]) := by
  refine (Laws.State.runList_put_perm m next).trans (.of_eq ?_)
  have key : next.key = { scope, trigger } := by rw [Laws.State.key_mk, keyed.1, keyed.2]
  congr 1
  exact List.filter_congr fun run _ => by rw [isRun_key, key]; rfl

/-- So the runs are, up to order, the others and a run of the key they hold. -/
theorem runList_mem_isRun (m : RunMap) {scope : ScopeOccurrenceId} {trigger : OccurrenceName} {run : CompensationRun}
    (member : run ∈ runList m) (keyed : Keyed scope trigger run) :
    (runList m).Perm ((runList m).filter (!Feature.Compensation.isRun scope trigger ·) ++ [run]) := by
  have perm := runList_put_isRun m keyed
  rwa [Laws.State.put_mem member] at perm

/-- A committed `Hooks.compensate` took the records it selects, in some order, into a new run in `scope` with no
handler running, under their completion positions, put the run under its key with their keys out of retention
(`State.startRun`; `startRun_takesOut` reads it as `TakesOut`) and advanced it. -/
theorem compensate_spec {ctx : Ctx} {scope : ScopeOccurrenceId} {activity : Option ElementId}
    {trigger : OccurrenceName} {leave : Option OccurrenceId} {resume : Option Resume} {state after : State}
    (indexed : Laws.State.RetainedIndexed state.slots.compensation)
    (ran : Feature.Compensation.compensate ctx scope activity trigger leave resume state = .ok after) :
    ∃ taken : List Compensable,
      taken.Perm (state.slots.compensation.retained.values.filter fun record =>
        (Feature.Compensation.coveredScopes ctx.program state scope trigger).contains record.scope && activity.all (· == record.subject)) ∧
      Feature.Compensation.advance ctx scope trigger (state.startRun
        { trigger, scope, pending := Feature.Compensation.recordsOf taken, leave, onEnd := .resume resume,
          joins := Feature.Compensation.joinsOf ctx taken }) (Feature.Compensation.runBound ctx scope) = .ok after := by
  unfold Feature.Compensation.compensate at ran
  refine ⟨_, (List.mergeSort_perm _ _).trans (.of_eq ?_), ran⟩
  rw [Laws.State.retainedWithin_eq indexed, List.filter_filter]
  congr 1; funext record; exact Bool.and_comm _ _

/-- The records `Hooks.compensate` selects are those in a scope occurrence it sees, the named Activity's only when it
names one. -/
theorem compensate_selects (ctx : Ctx) (state : State) (scope : ScopeOccurrenceId) (trigger : OccurrenceName)
    (activity : Option ElementId) (record : Compensable) :
    ((Feature.Compensation.coveredScopes ctx.program state scope trigger).contains record.scope &&
        activity.all (· == record.subject)) = true ↔
      record.scope ∈ Feature.Compensation.coveredScopes ctx.program state scope trigger ∧
        ∀ named, activity = some named → record.subject = named := by
  rcases activity with _ | named
  · simp
  · simp only [Option.all_some, Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq, Option.some.injEq, forall_eq']
    exact ⟨fun ⟨a, b⟩ => ⟨a, b.symm⟩, fun ⟨a, b⟩ => ⟨a, b.symm⟩⟩

/-- Whether `record` may start in `run` as `Compensation.advance` reads it: not a readied join, and no record the run
holds pending or running must complete before it. -/
def startable (ctx : Ctx) (run : CompensationRun) (record : Compensable) : Bool :=
  !run.readied.contains record.completion &&
    !(run.pending.values ++ run.running.values).any (Feature.Compensation.precedes ctx record ·)

/-- A committed `advance` of the run `Keyed` by `scope` and `trigger`, the first one, either ended it, having no
handler pending or running: it dropped the run, queued the cancellation of the occurrence it leaves, if any, and then
resumed as the run asks, a group's by releasing its context from the run holding it (`release`); or marked the joins
that may now start readied (`marked`), began the handlers that may start (`startable`) one after another
(`BeginsEach`), each in its context, which is one advance of it (`Advances` under the kernel's dependency) when those
contexts are new (`StartsApart`), put it under its key and queued the marked joins' readiness. It made progress, the
negation of the dependency-cycle refusal: it began a handler, or one is running or a join is readied; that a readied
join's readiness is then queued, so such a run is never left stuck, is issue #196's L3. -/
theorem advance_spec {ctx : Ctx} {scope : ScopeOccurrenceId} {trigger : OccurrenceName} {state : State} {fuel : Nat}
    {after : State} (ran : Feature.Compensation.advance ctx scope trigger state fuel = .ok after) :
    ∃ less run, fuel = less + 1 ∧ FirstOf (Keyed scope trigger) state.slots.compensation.runs run ∧
      ((run.pending = ∅ ∧ run.running = ∅ ∧ ∃ dropped ended,
          dropped = state.eraseRun { scope, trigger } ∧
          ended = run.leave.elim dropped (fun occurrence => dropped.signal (.cancel occurrence)) ∧
          (run.onEnd = .resume none → after = ended) ∧
          (∀ occurrence leave, run.onEnd = .resume (some (.complete occurrence leave)) →
            after = ended.signal (.complete occurrence leave (.values []) .outward)) ∧
          (∀ element at_ leave, run.onEnd = .resume (some (.occur element at_ leave)) →
            after = ended.signal (.occur element at_ leave [] .outward [])) ∧
          (run.onEnd = .group →
            ∃ owner, ended.slots.compensation.holder? scope = some owner ∧
              Feature.Compensation.release ctx scope owner ended less = .ok after) ∧
          (∀ code message decided, run.onEnd = .resume (some (.raise code message decided)) →
            ∃ owner, ended.exitOwner? scope = some owner ∧
              after = ended.signal (.raise (.error code message) (State.exitOrigin owner decided)))) ∨
        ∃ started begun,
          (StartsApart (Feature.Compensation.marked ctx run).running started →
            Advances (fun record other => Feature.Compensation.precedes ctx record other = true)
              (Feature.Compensation.marked ctx run)
              { Feature.Compensation.marked ctx run with
                pending := (Feature.Compensation.marked ctx run).pending.filter fun _ record =>
                  !startable ctx (Feature.Compensation.marked ctx run) record
                running := withStarted (Feature.Compensation.marked ctx run).running started }
              (started.map (·.2))) ∧
          (started.map (·.2)).Perm ((Feature.Compensation.marked ctx run).pending.values.filter
            (startable ctx (Feature.Compensation.marked ctx run))) ∧
          (run.pending ≠ ∅ ∨ run.running ≠ ∅) ∧
          (started ≠ [] ∨ run.running ≠ ∅ ∨ (Feature.Compensation.marked ctx run).readied ≠ ∅) ∧
          BeginsEach (fun current record => Feature.Compensation.beginHandler ctx trigger scope current record less)
            state started begun ∧
          after = (Feature.Compensation.newlyReady ctx run).foldl
            (fun current completion => current.signal (Feature.Compensation.joinReady (Feature.Compensation.marked ctx run)
              completion))
            (begun.storeRun { Feature.Compensation.marked ctx run with
              pending := (Feature.Compensation.marked ctx run).pending.filter fun _ record =>
                !startable ctx (Feature.Compensation.marked ctx run) record
              running := withStarted (Feature.Compensation.marked ctx run).running started })) := by
  cases fuel with
  | zero => simp only [ExceptT.stM_eq, Feature.Compensation.advance, reduceCtorEq] at ran
  | succ less =>
  simp only [Feature.Compensation.advance, bind, Except.bind] at ran
  split at ran
  · rename_i run found
    rw [← find?_isRun_mk] at found
    have own := (isRun_iff scope trigger run).1 (List.find?_some found)
    refine ⟨less, run, rfl, FirstOf.of_find (isRun_iff scope trigger) found, ?_⟩
    split at ran
    · rename_i empty
      simp only [Feature.Compensation.marked, Bool.and_eq_true, Std.ExtTreeMap.isEmpty_iff] at empty
      refine .inl ⟨empty.1, empty.2, ?_⟩
      refine ⟨_, _, rfl, rfl, ?_⟩
      simp only [Feature.Compensation.marked] at ran
      rcases left : run.leave with _ | cancelled <;> simp only [left, Option.elim] at ran ⊢ <;>
        refine ⟨fun same => ?_, fun _ _ same => ?_, fun _ _ _ same => ?_, fun same => ?_, fun _ _ _ same => ?_⟩ <;>
        simp only [same] at ran
      all_goals first
        | exact ran
        | (cases ran; rfl)
        | (split at ran <;> try (cases ran; done)
           split at ran
           · cases ran
           · next owner found => exact ⟨owner, found, ran⟩)
        | (split at ran
           · next owner found => cases ran; exact ⟨owner, found, rfl⟩
           · cases ran)
    · rename_i nonempty
      split at ran
      · cases ran
      · rename_i progress
        split at ran
        · cases ran
        · rename_i result folded
          cases ran
          obtain ⟨started, carried, mapped, begins⟩ := BeginsEach.of_fold
            (begin := fun current record => Feature.Compensation.beginHandler ctx run.trigger scope current record less)
            (add := fun carried context record => carried.insert context record)
            (fun now record result stepped => by
              split at stepped
              · cases stepped
              · rename_i entered began
                cases stepped
                exact ⟨entered, began, rfl⟩) _ _ _ _ folded
          have perm : (started.map (·.2)).Perm ((Feature.Compensation.marked ctx run).pending.values.filter
              (startable ctx (Feature.Compensation.marked ctx run))) := by
            rw [mapped]
            exact List.mergeSort_perm _ _
          refine .inr ⟨started, result.1, fun apart => ⟨fun record => ?_, fun record => ?_, fun record => ?_, rfl⟩, perm,
            ?_, ?_, own.2 ▸ begins, ?_⟩
          · rw [perm.mem_iff, List.mem_filter, Ready.any_iff]
            rfl
          · rw [Laws.State.Keyed.values_eq, Laws.State.Keyed.values_filter_val, ← Laws.State.Keyed.values_eq,
              List.mem_filter, Ready.any_iff]
            unfold startable
            cases (!(Feature.Compensation.marked ctx run).readied.contains record.completion &&
              !((Feature.Compensation.marked ctx run).pending.values ++
                (Feature.Compensation.marked ctx run).running.values).any (Feature.Compensation.precedes ctx record ·)) <;>
              simp
          · exact mem_withStarted apart record
          · by_cases idle : run.pending = ∅
            · refine .inr fun running => nonempty ?_
              simp only [Feature.Compensation.marked, idle, running, Std.ExtTreeMap.isEmpty_empty, Bool.and_self]
            · exact .inl idle
          · refine Classical.or_iff_not_imp_left.mpr fun none => ?_
            rw [Classical.not_not.mp none, List.map_nil] at perm
            have empty := List.perm_nil.mp perm.symm
            by_cases idle : run.running = ∅
            · refine .inr fun readied => progress ?_
              have cleared : (Feature.Compensation.marked ctx run).running = ∅ := idle
              simp only [Bool.and_eq_true]
              refine ⟨⟨List.isEmpty_iff.mpr empty, ?_⟩, ?_⟩
              · rw [cleared, Std.ExtTreeMap.isEmpty_empty]
              · rw [readied, Std.ExtTreeMap.isEmpty_empty]
            · exact .inl idle
          · rw [carried]
            rfl
  · cases ran

/-- A committed `beginHandler` entered a fresh context scope occurrence below `scope` holding the record's snapshot:
for a group, of its subject, holding a nested run of its children moved into the context, which resumes the run in
`scope` once done, and advanced it; for a handler, an Activity or Scope element, of the handler, retained the children
moved into the context and queued the handler's begin there. Either then recorded the snapshot's journal facts. -/
theorem beginHandler_spec {ctx : Ctx} {trigger : OccurrenceName} {scope : ScopeOccurrenceId} {state : State}
    {record : Compensable} {fuel : Nat} {after : State} {context : ScopeOccurrenceId}
    (ran : Feature.Compensation.beginHandler ctx trigger scope state record fuel = .ok (after, context)) :
    ∃ less entered began facts, fuel = less + 1 ∧ after = began.recordWrites facts ∧
      ((record.handler = none ∧ state.enterScope record.subject scope record.snapshot.toList none = (entered, context) ∧
        Feature.Compensation.advance ctx context trigger (entered.storeRun {
            trigger, scope := context,
            pending := Feature.Compensation.recordsOf ((Feature.Compensation.begunChildren record context).mergeSort
              (Feature.Compensation.retainedBefore ctx)),
            leave := none, onEnd := .group,
            joins := Feature.Compensation.joinsOf ctx ((Feature.Compensation.begunChildren record context).mergeSort
              (Feature.Compensation.retainedBefore ctx)) }) less = .ok began) ∨
       ∃ handler element priority, record.handler = some handler ∧ ctx.program.element? handler = some element ∧
        (element.activity?.isSome ∨ element.scope?.isSome) ∧
        state.enterScope handler scope record.snapshot.toList none = (entered, context) ∧
        began = if ctx.program.standsHandler handler then
            ((entered.retain [] (Feature.Compensation.begunChildren record context)).openHandlerJob
              (entered.retain [] (Feature.Compensation.begunChildren record context)).logicalTimeMs priority handler context).1
          else (entered.retain [] (Feature.Compensation.begunChildren record context)).signal
            (.begin { element := handler, scope := context,
                      continuation := .compensation ((entered.retain [] (Feature.Compensation.begunChildren record context)).publishedIn
                        ctx.program scope) })) := by
  cases fuel with
  | zero => simp only [Feature.Compensation.beginHandler, reduceCtorEq] at ran
  | succ less =>
  simp only [Feature.Compensation.beginHandler] at ran
  rcases handlerOf : record.handler with _ | handler <;> simp only [handlerOf] at ran
  · simp only [bind, Except.bind] at ran
    split at ran
    · cases ran
    · rename_i nestedAfter nested
      cases ran
      exact ⟨less, _, _, _, rfl, rfl, .inl ⟨rfl, rfl, nested⟩⟩
  · split at ran
    · cases ran
    · rename_i element found
      split at ran
      · cases ran
      · rename_i kind
        cases evaluated : Feature.Compensation.handlerPriority ctx handler (state.enterScope handler scope record.snapshot.toList none).2
            ((state.enterScope handler scope record.snapshot.toList none).1.retain []
              (Feature.Compensation.begunChildren record (state.enterScope handler scope record.snapshot.toList none).2)) with
        | error => simp only [evaluated] at ran; cases ran
        | ok priority =>
          simp only [evaluated] at ran
          cases ran
          refine ⟨less, _, _, _, rfl, rfl, .inr ⟨handler, element, priority, rfl, found, ?_, rfl, rfl⟩⟩
          revert kind
          cases element.activity? <;> cases element.scope? <;> simp

/-! ## Where an advance finds no run

`Compensation.advance` fails with `compensation-run-missing` where the run it is given the key of is gone, or where no
run holds the context a group's nested run ends in. The three below say where such a failure comes from; what the state
must hold for none to arise is `Kernel.Proofs.Compensation.runs_held`'s. -/

/-- The outcome is the invariant failure `compensation-run-missing`. -/
def Missing {α : Type} (outcome : Except Failure α) : Prop :=
  outcome = .error (.semanticFailure .invariant "compensation-run-missing")

/-- An `advance` that found a run missing looked up a run that is gone, or ended a group's nested run whose context no
run holds or whose release found one missing, or began handlers until one's begin did. -/
theorem advance_missing {ctx : Ctx} {scope : ScopeOccurrenceId} {trigger : OccurrenceName} {state : State} {fuel : Nat}
    (ran : Missing (Feature.Compensation.advance ctx scope trigger state fuel)) :
    ∃ less, fuel = less + 1 ∧ (state.slots.compensation.runMap[({ scope, trigger } : RunKey)]? = none ∨
      ∃ run, FirstOf (Keyed scope trigger) state.slots.compensation.runs run ∧
        ((run.pending = ∅ ∧ run.running = ∅ ∧ run.onEnd = .group ∧ ∃ dropped ended,
            dropped = state.eraseRun { scope, trigger } ∧
            ended = run.leave.elim dropped (fun occurrence => dropped.signal (.cancel occurrence)) ∧
            (ended.slots.compensation.holder? scope = none ∨
              ∃ owner, ended.slots.compensation.holder? scope = some owner ∧
                Missing (Feature.Compensation.release ctx scope owner ended less))) ∨
          ∃ started record later begun,
            (started.map (·.2) ++ record :: later).Perm ((Feature.Compensation.marked ctx run).pending.values.filter
              (startable ctx (Feature.Compensation.marked ctx run))) ∧
            BeginsEach (fun current record => Feature.Compensation.beginHandler ctx trigger scope current record less)
              state started begun ∧
            Missing (Feature.Compensation.beginHandler ctx trigger scope begun record less))) := by
  unfold Missing at ran ⊢
  cases fuel with
  | zero => simp [Feature.Compensation.advance] at ran
  | succ less =>
  simp only [Feature.Compensation.advance, bind, Except.bind] at ran
  split at ran
  · rename_i run found
    rw [← find?_isRun_mk] at found
    have own := (isRun_iff scope trigger run).1 (List.find?_some found)
    refine ⟨less, rfl, .inr ⟨run, FirstOf.of_find (isRun_iff scope trigger) found, ?_⟩⟩
    split at ran
    · rename_i empty
      simp only [Feature.Compensation.marked, Bool.and_eq_true, Std.ExtTreeMap.isEmpty_iff] at empty
      simp only [Feature.Compensation.marked] at ran
      split at ran
      · cases ran
      · cases ran
      · split at ran <;> simp at ran
      · cases ran
      · rename_i grouped
        refine .inl ⟨empty.1, empty.2, grouped, _, _, rfl, rfl, ?_⟩
        rcases left : run.leave with _ | cancelled <;> simp only [left, Option.elim] at ran ⊢
        all_goals
          split at ran
          · simp at ran
          · split at ran
            · next none => exact .inl none
            · next owner found => exact .inr ⟨owner, found, ran⟩
    · split at ran
      · cases ran
      · split at ran
        · rename_i failure folded
          cases ran
          obtain ⟨started, record, later, ⟨begun, shape, begins, failed⟩⟩ := BeginsEach.of_failure
            (begin := fun current record => Feature.Compensation.beginHandler ctx run.trigger scope current record less)
            (add := fun carried context record => carried.insert context record)
            (fun now record result stepped => by
              split at stepped
              · cases stepped
              · rename_i entered began
                cases stepped
                exact ⟨entered, began, rfl⟩)
            (fun now record stepped => by
              split at stepped
              · rename_i failed
                cases stepped
                exact failed
              · cases stepped) _ _ _ folded
          exact .inr ⟨started, record, later, begun, by rw [shape]; exact List.mergeSort_perm _ _, own.2 ▸ begins,
            own.2 ▸ failed⟩
        · cases ran
  · rename_i absent
    refine ⟨less, rfl, .inl ?_⟩
    simpa using absent

/-- A `beginHandler` that found a run missing found it advancing a group's nested run. -/
theorem beginHandler_missing {ctx : Ctx} {trigger : OccurrenceName} {scope : ScopeOccurrenceId} {state : State}
    {record : Compensable} {fuel : Nat}
    (ran : Missing (Feature.Compensation.beginHandler ctx trigger scope state record fuel)) :
    ∃ less entered context, fuel = less + 1 ∧ record.handler = none ∧
      state.enterScope record.subject scope record.snapshot.toList none = (entered, context) ∧
      Missing (Feature.Compensation.advance ctx context trigger (entered.storeRun {
        trigger, scope := context,
        pending := Feature.Compensation.recordsOf ((Feature.Compensation.begunChildren record context).mergeSort
          (Feature.Compensation.retainedBefore ctx)),
        leave := none, onEnd := .group,
        joins := Feature.Compensation.joinsOf ctx ((Feature.Compensation.begunChildren record context).mergeSort
          (Feature.Compensation.retainedBefore ctx)) }) less) := by
  unfold Missing at ran ⊢
  cases fuel with
  | zero => simp [Feature.Compensation.beginHandler] at ran
  | succ less =>
  simp only [Feature.Compensation.beginHandler] at ran
  rcases handlerOf : record.handler with _ | handler <;> simp only [handlerOf] at ran
  · simp only [bind, Except.bind] at ran
    split at ran
    · rename_i nested
      cases ran
      exact ⟨less, _, _, rfl, rfl, rfl, nested⟩
    · cases ran
  · split at ran
    · simp at ran
    · split at ran
      · simp at ran
      · cases evaluated : Feature.Compensation.handlerPriority ctx handler (state.enterScope handler scope record.snapshot.toList none).2
              ((state.enterScope handler scope record.snapshot.toList none).1.retain []
                (Feature.Compensation.begunChildren record (state.enterScope handler scope record.snapshot.toList none).2)) with
        | error =>
          simp only [evaluated] at ran
          cases ran
          unfold Feature.Compensation.handlerPriority at evaluated
          split at evaluated
          · exact absurd rfl (Laws.Hooks.jobPriority_unfailing evaluated)
          · cases evaluated
        | ok => simp only [evaluated] at ran; cases ran

/-- A `release` that found a run missing found it advancing the run whose handler ended. -/
theorem release_missing {ctx : Ctx} {context : ScopeOccurrenceId} {owner : CompensationRun} {state : State} {fuel : Nat}
    (ran : Missing (Feature.Compensation.release ctx context owner state fuel)) :
    ∃ less, fuel = less + 1 ∧ Missing (Feature.Compensation.advance ctx owner.scope owner.trigger
      ((state.leaveScope ctx.positionLe context).unholdRun owner.key context) less) := by
  unfold Missing at ran ⊢
  cases fuel with
  | zero => simp [Feature.Compensation.release] at ran
  | succ less =>
  simp only [Feature.Compensation.release, Feature.Compensation.leaveContext, Feature.Compensation.unhold] at ran
  split at ran
  · cases ran
  · exact ⟨less, rfl, ran⟩

/-- A committed `release` of `context` from `owner` left it and queued the run's end, where leaving it ends the run
(`Compensation.endsRun`, DC30), or advanced the run with its handler in `context` no longer running. -/
theorem release_spec {ctx : Ctx} {context : ScopeOccurrenceId} {owner : CompensationRun} {state : State} {fuel : Nat}
    {after : State} (ran : Feature.Compensation.release ctx context owner state fuel = .ok after) :
    ∃ less, fuel = less + 1 ∧
      (Feature.Compensation.endsRun ctx context owner = true ∧ after = Feature.Compensation.holdEnd ctx context owner state ∨
        Feature.Compensation.advance ctx owner.scope owner.trigger
          ((state.leaveScope ctx.positionLe context).unholdRun owner.key context) less = .ok after) := by
  cases fuel with
  | zero => simp only [ExceptT.stM_eq, Feature.Compensation.release, reduceCtorEq] at ran
  | succ less =>
  simp only [Feature.Compensation.release, Feature.Compensation.leaveContext, Feature.Compensation.unhold] at ran
  split at ran
  · rename_i ends
    exact ⟨less, rfl, .inl ⟨ends, (Except.ok.inj ran).symm⟩⟩
  · exact ⟨less, rfl, .inr ran⟩

theorem holdEnd_eq {ctx : Ctx} {context : ScopeOccurrenceId} {owner : CompensationRun} {state : State} :
    Feature.Compensation.holdEnd ctx context owner state = (state.leaveScope ctx.positionLe context).signal
      (.compensationReady owner.scope owner.trigger owner.joins.size) := by
  unfold Feature.Compensation.holdEnd
  rfl

/-- A context's release ends its run (`Compensation.endsRun`) only with nothing of the run pending and nothing but that
context running. -/
theorem endsRun_spec {ctx : Ctx} {context : ScopeOccurrenceId} {owner : CompensationRun}
    (ends : Feature.Compensation.endsRun ctx context owner = true) :
    owner.pending = ∅ ∧ owner.running.erase context = ∅ := by
  unfold Feature.Compensation.endsRun at ends
  split at ends
  · cases ends
  · simp only [Bool.and_eq_true, Std.ExtTreeMap.isEmpty_iff] at ends
    exact ends

theorem marked_eq (ctx : Ctx) (run : CompensationRun) :
    Feature.Compensation.marked ctx run = { run with
      readied := (Feature.Compensation.newlyReady ctx run).foldl (fun readied completion => readied.insert completion ())
        run.readied } := by
  unfold Feature.Compensation.marked
  rfl

/-- Two members of a list whose images are pairwise distinct are equal when their images are. -/
theorem same_of_nodup_map {α β : Type} {f : α → β} : ∀ {l : List α}, (l.map f).Nodup →
    ∀ {x y : α}, x ∈ l → y ∈ l → f x = f y → x = y
  | a :: l, apart, x, y, xIn, yIn, same => by
    rw [List.map_cons, List.nodup_cons] at apart
    rcases List.mem_cons.mp xIn with hx | hx <;> rcases List.mem_cons.mp yIn with hy | hy
    · exact hx.trans hy.symm
    · have inside : f y ∈ l.map f := List.mem_map_of_mem hy
      rw [← same, hx] at inside
      exact absurd inside apart.1
    · have inside : f x ∈ l.map f := List.mem_map_of_mem hx
      rw [same, hy] at inside
      exact absurd inside apart.1
    · exact same_of_nodup_map apart.2 hx hy same

/-- A run's joins are the records of its taken list that wait for two or more of the others, under their completion
positions. -/
theorem contains_joinsOf {ctx : Ctx} {records : List Compensable} {completion : Issue}
    (joined : (Feature.Compensation.joinsOf ctx records).contains completion = true) :
    ∃ record ∈ records, 2 ≤ (records.filter (Feature.Compensation.precedes ctx record ·)).length ∧
      record.completion = completion := by
  unfold Feature.Compensation.joinsOf at joined
  have step : ∀ (pairs : List (Compensable × Nat)) (m : Records Nat), (pairs.foldl
      (fun joins (entry : Compensable × Nat) => joins.insert entry.1.completion entry.2) m).contains completion = true →
      m.contains completion = true ∨ ∃ entry ∈ pairs, entry.1.completion = completion := by
    intro pairs
    induction pairs with
    | nil => exact fun _ held => .inl held
    | cons head rest ih =>
      intro m held
      rcases ih _ held with inserted | later
      · rw [Std.ExtTreeMap.contains_insert, Bool.or_eq_true, beq_iff_eq] at inserted
        rcases inserted with same | old
        · exact .inr ⟨head, List.mem_cons_self, Std.LawfulEqOrd.eq_of_compare same⟩
        · exact .inl old
      · obtain ⟨entry, inside, named⟩ := later
        exact .inr ⟨entry, List.mem_cons_of_mem _ inside, named⟩
  rcases step _ ∅ joined with absent | ⟨entry, inside, named⟩
  · simp at absent
  · have listed : entry.1 ∈ (records.filter fun record =>
        2 ≤ (records.filter (Feature.Compensation.precedes ctx record ·)).length) := by
      rw [← List.zipIdx_map_fst 0 (records.filter _)]
      exact List.mem_map_of_mem inside
    obtain ⟨member, two⟩ := List.mem_filter.mp listed
    exact ⟨entry.1, member, of_decide_eq_true two, named⟩

/-- Each join's readiness ordinal (`CompensationRun.joins`) lies below the joins' size and names that join alone, so
the ordinal of a run's end, the joins' size, names none (`Compensation.holdEnd`, `Compensation.ready`). -/
def JoinsIndexed (joins : Records Nat) : Prop :=
  (∀ (completion : Issue) (ordinal : Nat), joins[completion]? = some ordinal → ordinal < joins.size) ∧
    ∀ (completion other : Issue) (ordinal : Nat), joins[completion]? = some ordinal → joins[other]? = some ordinal →
      completion = other

/-- Inserting records of distinct completion positions, none in `m`, under their indices from `start`, adds one entry
per record, each at its index. -/
theorem foldl_insert_indexed : ∀ (records : List Compensable) (start : Nat) (m : Records Nat),
    (records.map (·.completion)).Nodup → (∀ record ∈ records, record.completion ∉ m) →
    ((records.zipIdx start).foldl (fun joins (entry : Compensable × Nat) => joins.insert entry.1.completion entry.2) m).size =
        m.size + records.length ∧
      ∀ completion ordinal,
        ((records.zipIdx start).foldl (fun joins (entry : Compensable × Nat) => joins.insert entry.1.completion entry.2)
          m)[completion]? = some ordinal →
        m[completion]? = some ordinal ∨
          start ≤ ordinal ∧ ∃ record, records[ordinal - start]? = some record ∧ record.completion = completion
  | [], _, m, _, _ => ⟨by simp, fun _ _ found => .inl (by simpa using found)⟩
  | record :: rest, start, m, distinct, fresh => by
    rw [List.map_cons, List.nodup_cons] at distinct
    have absent : record.completion ∉ m := fresh record List.mem_cons_self
    have later : ∀ other ∈ rest, other.completion ∉ m.insert record.completion start := fun other inside held => by
      rcases Std.ExtTreeMap.mem_insert.mp held with same | old
      · exact distinct.1 ((Std.LawfulEqOrd.eq_of_compare same) ▸ List.mem_map_of_mem inside)
      · exact fresh other (List.mem_cons_of_mem _ inside) old
    obtain ⟨size, found⟩ := foldl_insert_indexed rest (start + 1) _ distinct.2 later
    rw [List.zipIdx_cons, List.foldl_cons]
    refine ⟨?_, fun completion ordinal held => ?_⟩
    · rw [size, Std.ExtTreeMap.size_insert]
      split
      · rename_i held
        exact absurd (Std.ExtTreeMap.mem_iff_contains.mpr held) absent
      · simp only [List.length_cons]
        omega
    · rcases found completion ordinal held with inserted | ⟨above, other, at_, named⟩
      · rw [Std.ExtTreeMap.getElem?_insert] at inserted
        split at inserted
        · rename_i same
          cases inserted
          exact .inr ⟨Nat.le_refl _, record, by simp, Std.LawfulEqOrd.eq_of_compare same⟩
        · exact .inl inserted
      · refine .inr ⟨by omega, other, ?_, named⟩
        rw [show ordinal - start = ordinal - (start + 1) + 1 by omega, List.getElem?_cons_succ]
        exact at_

/-- Records of distinct completion positions inserted under their indices are indexed (`JoinsIndexed`). -/
theorem foldl_indexed (taken : List Compensable) (distinct : (taken.map (·.completion)).Nodup) :
    JoinsIndexed ((taken.zipIdx).foldl (fun joins (entry : Compensable × Nat) => joins.insert entry.1.completion entry.2)
      ∅) := by
  obtain ⟨size, found⟩ := foldl_insert_indexed taken 0 ∅ distinct (fun _ _ held => by simp at held)
  refine ⟨fun completion ordinal held => ?_, fun completion other ordinal held again => ?_⟩
  · rcases found completion ordinal held with empty | ⟨-, record, at_, -⟩
    · simp at empty
    · rw [size, Std.ExtTreeMap.size_empty, Nat.zero_add]
      rw [Nat.sub_zero] at at_
      exact (List.getElem?_eq_some_iff.mp at_).1
  · rcases found completion ordinal held with empty | ⟨-, record, at_, named⟩
    · simp at empty
    rcases found other ordinal again with empty | ⟨-, record', at_', named'⟩
    · simp at empty
    rw [at_] at at_'
    cases at_'
    exact named.symm.trans named'

/-- The joins of records with distinct completion positions are indexed (`JoinsIndexed`). -/
theorem joinsOf_indexed {ctx : Ctx} {records : List Compensable} (distinct : (records.map (·.completion)).Nodup) :
    JoinsIndexed (Feature.Compensation.joinsOf ctx records) := by
  unfold Feature.Compensation.joinsOf
  exact foldl_indexed _ (distinct.sublist (List.filter_sublist.map _))

/-- A run a trigger just took, of records with distinct completion positions, has no join to ready: none is readied under
`declarationDepthFirst`, and under `orderInvariant` each join waits for two or more of the run's records, all still
pending. -/
theorem newlyReady_fresh {ctx : Ctx} {trigger : OccurrenceName} {scope : ScopeOccurrenceId} {taken : List Compensable}
    {leave : Option OccurrenceId} {resume : Option Resume} (distinct : (taken.map (·.completion)).Nodup) :
    Feature.Compensation.newlyReady ctx
      { trigger, scope, pending := Feature.Compensation.recordsOf taken, leave, onEnd := .resume resume,
        joins := Feature.Compensation.joinsOf ctx taken } = [] := by
  unfold Feature.Compensation.newlyReady
  split
  · rfl
  · rw [List.eq_nil_iff_forall_not_mem]
    intro completion listed
    obtain ⟨record, chosen, rfl⟩ := List.mem_map.mp (List.mem_mergeSort.mp listed)
    obtain ⟨inside, joined⟩ := List.mem_filter.mp chosen
    rw [mem_recordsOf distinct] at inside
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at joined
    obtain ⟨⟨isJoin, -⟩, free⟩ := joined
    obtain ⟨other, otherIn, two, same⟩ := contains_joinsOf isJoin
    obtain rfl := same_of_nodup_map distinct otherIn inside same
    obtain ⟨waited, waitedIn⟩ := List.exists_mem_of_length_pos (by omega : 0 < (taken.filter
      (Feature.Compensation.precedes ctx other ·)).length)
    rw [List.mem_filter] at waitedIn
    exact free waited (List.mem_append_left _ ((mem_recordsOf distinct).mpr waitedIn.1)) waitedIn.2

/-- `newlyReady` marks only the joins of pending records that no record the run holds blocks (#196 L1). -/
theorem newlyReady_unblocked {ctx : Ctx} {run : CompensationRun} {completion : Issue}
    (inside : completion ∈ Feature.Compensation.newlyReady ctx run) :
    ∃ record ∈ run.pending.values, record.completion = completion ∧
      (run.pending.values ++ run.running.values).any (Feature.Compensation.precedes ctx record ·) = false := by
  unfold Feature.Compensation.newlyReady at inside
  split at inside
  · cases inside
  · obtain ⟨record, member, rfl⟩ := List.mem_map.mp (List.mem_mergeSort.mp inside)
    obtain ⟨pending, free⟩ := List.mem_filter.mp member
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at free
    exact ⟨record, pending, rfl, free.2⟩

/-- A join `newlyReady` marks is one of the run's joins not yet readied. -/
theorem newlyReady_spec {ctx : Ctx} {run : CompensationRun} {completion : Issue}
    (inside : completion ∈ Feature.Compensation.newlyReady ctx run) :
    run.joins.contains completion = true ∧ run.readied.contains completion = false := by
  unfold Feature.Compensation.newlyReady at inside
  split at inside
  · cases inside
  · obtain ⟨record, member, rfl⟩ := List.mem_map.mp (List.mem_mergeSort.mp inside)
    obtain ⟨-, free⟩ := List.mem_filter.mp member
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at free
    exact free.1

/-- The joins `newlyReady` marks are apart where the run's pending records sit under their completion positions. -/
theorem newlyReady_nodup {ctx : Ctx} {run : CompensationRun}
    (keyed : Laws.State.Keyed.KeyedOn (·.completion) run.pending) : (Feature.Compensation.newlyReady ctx run).Nodup := by
  unfold Feature.Compensation.newlyReady
  split
  · exact List.nodup_nil
  · refine (List.mergeSort_perm _ _).nodup_iff.mpr ((List.filter_sublist.map _).nodup ?_)
    rw [Laws.State.Keyed.values_eq]
    exact Laws.State.Keyed.values_nodup keyed

/-- Marking keeps a run's readied joins and adds those `newlyReady` marks. -/
theorem mem_marked_of {ctx : Ctx} {run : CompensationRun} {k : Issue}
    (held : k ∈ run.readied ∨ k ∈ Feature.Compensation.newlyReady ctx run) :
    k ∈ (Feature.Compensation.marked ctx run).readied := by
  rw [marked_eq]
  have step : ∀ (list : List Issue) (m : Records Unit), (k ∈ m ∨ k ∈ list) →
      k ∈ list.foldl (fun readied completion => readied.insert completion ()) m := by
    intro list
    induction list with
    | nil =>
      intro m held
      rcases held with old | new
      · exact old
      · cases new
    | cons head rest ih =>
      intro m held
      refine ih _ ?_
      rcases held with old | new
      · exact .inl (Std.ExtTreeMap.mem_insert.mpr (.inr old))
      · rcases List.mem_cons.mp new with rfl | later
        · exact .inl (Std.ExtTreeMap.mem_insert.mpr (.inl Std.ReflCmp.compare_self))
        · exact .inr later
  exact step _ _ held

/-- A run marked readied holds the joins it held readied and the completion positions of pending records it marked. -/
theorem mem_marked_readied {ctx : Ctx} {run : CompensationRun} {k : Issue}
    (member : k ∈ (Feature.Compensation.marked ctx run).readied) :
    k ∈ run.readied ∨ ∃ record ∈ run.pending.values, record.completion = k := by
  rw [marked_eq] at member
  have step : ∀ (list : List Issue) (m : Records Unit),
      k ∈ list.foldl (fun readied completion => readied.insert completion ()) m → k ∈ m ∨ k ∈ list := by
    intro list
    induction list with
    | nil => exact fun _ held => .inl held
    | cons head rest ih =>
      intro m held
      rcases ih _ held with inserted | later
      · rcases Std.ExtTreeMap.mem_insert.mp inserted with same | old
        · exact .inr (List.mem_cons.mpr (.inl (Std.LawfulEqOrd.eq_of_compare same).symm))
        · exact .inl old
      · exact .inr (List.mem_cons_of_mem _ later)
  rcases step _ _ member with old | fresh
  · exact .inl old
  · obtain ⟨record, pending, named, -⟩ := newlyReady_unblocked fresh
    exact .inr ⟨record, pending, named⟩

theorem unhold_eq (context : ScopeOccurrenceId) (owner : CompensationRun) (state : State) :
    Feature.Compensation.unhold context owner state = state.unholdRun owner.key context := by
  unfold Feature.Compensation.unhold
  rfl

theorem joinReady_eq (run : CompensationRun) (completion : Issue) :
    Feature.Compensation.joinReady run completion =
      .compensationReady run.scope run.trigger (run.joins.getD completion 0) := by
  unfold Feature.Compensation.joinReady
  rfl

/-- `Hooks.handlerCompleted` releases the handler's context from the run holding it. -/
theorem handlerCompleted_spec {ctx : Ctx} {occurrence : Occurrence} {state after : State}
    (ran : Feature.Compensation.handlerCompleted ctx occurrence state = .ok after) :
    ∃ owner, state.slots.compensation.holder? occurrence.scope = some owner ∧
      Feature.Compensation.release ctx occurrence.scope owner state (Feature.Compensation.runBound ctx occurrence.scope) =
        .ok after := by
  unfold Feature.Compensation.handlerCompleted at ran
  split at ran <;> try (cases ran; done)
  split at ran <;> try (cases ran; done)
  next owner found => exact ⟨owner, found, ran⟩

/-- The join `record` of `owner`, the run `trigger` started in `scope`, that `Signal.compensationReady` begins: pending
under its completion position `completion`, readied, and blocked by no pending or running handler of the run. -/
structure JoinReady (ctx : Ctx) (scope : ScopeOccurrenceId) (trigger : OccurrenceName) (ordinal : Nat) (state : State)
    (owner : CompensationRun) (completion : Issue) (record : Compensable) : Prop where
  found : state.slots.compensation.runs.find? (Feature.Compensation.isRun scope trigger) = some owner
  pending : owner.pending[completion]? = some record
  readied : owner.readied.contains completion = true
  unblocked : (owner.pending.values ++ owner.running.values).any (Feature.Compensation.precedes ctx record ·) = false
  /-- The join sits at the readiness ordinal the work names. -/
  joined : owner.joins.foldl (fun found completion at_ => if at_ == ordinal then some completion else found) none =
    some completion

/-- `Signal.compensationReady` at the readiness ordinal of one of the joins of the run `trigger` started in `scope`
begins that join, readied (`JoinReady`), and moves it from pending and readied to running;
at an ordinal no join has it releases the one context the run holds and advances it, which ends it. -/
theorem ready_spec {ctx : Ctx} {scope : ScopeOccurrenceId} {trigger : OccurrenceName} {ordinal : Nat}
    {state after : State} (ran : Feature.Compensation.ready ctx scope trigger ordinal state = .ok after) :
    (∃ owner, state.slots.compensation.runs.find? (Feature.Compensation.isRun scope trigger) = some owner ∧
        owner.joins.foldl (fun found completion at_ => if at_ == ordinal then some completion else found) none = none ∧
        ∃ context record, owner.running.toList = [(context, record)] ∧
          Feature.Compensation.advance ctx scope trigger (Feature.Compensation.unhold context owner state)
            (Feature.Compensation.runBound ctx scope) = .ok after) ∨
      ∃ owner completion record, JoinReady ctx scope trigger ordinal state owner completion record ∧ ∃ began context,
        Feature.Compensation.beginHandler ctx owner.trigger scope state record (Feature.Compensation.runBound ctx scope) =
          .ok (began, context) ∧
        after = began.storeRun { owner with
            pending := owner.pending.erase completion
            running := owner.running.insert context record
            readied := owner.readied.erase completion } := by
  unfold Feature.Compensation.ready at ran
  split at ran
  · cases ran
  · rename_i owner found
    rw [← find?_isRun_mk] at found
    split at ran
    · rename_i completion joined
      split at ran
      · cases ran
      · rename_i record pending
        split at ran
        · cases ran
        · rename_i readied
          split at ran
          · cases ran
          · rename_i unblocked
            simp only [bind, Except.bind] at ran
            split at ran
            · cases ran
            · rename_i result began
              cases ran
              exact .inr ⟨owner, completion, record, ⟨found, pending, by simpa using readied,
                  by simpa only [Bool.not_eq_true] using unblocked, joined⟩,
                result.1, result.2, began, rfl⟩
    · rename_i length
      split at ran
      · rename_i context record held
        exact .inl ⟨owner, found, length, context, record, held, ran⟩
      · cases ran

/-- A `Hooks.handlerCompleted` that found a run missing found it releasing the handler's context from the run holding
it. -/
theorem handlerCompleted_missing {ctx : Ctx} {occurrence : Occurrence} {state : State}
    (ran : Missing (Feature.Compensation.handlerCompleted ctx occurrence state)) :
    ∃ owner, state.slots.compensation.holder? occurrence.scope = some owner ∧
      Missing (Feature.Compensation.release ctx occurrence.scope owner state
        (Feature.Compensation.runBound ctx occurrence.scope)) := by
  unfold Missing Feature.Compensation.handlerCompleted at ran
  split at ran
  · simp at ran
  · split at ran
    · simp at ran
    · next owner found => exact ⟨owner, found, ran⟩

/-- A `Hooks.compensate` that found a run missing found it advancing the run it started. -/
theorem compensate_missing {ctx : Ctx} {scope : ScopeOccurrenceId} {activity : Option ElementId}
    {trigger : OccurrenceName} {leave : Option OccurrenceId} {resume : Option Resume} {state : State}
    (indexed : Laws.State.RetainedIndexed state.slots.compensation)
    (ran : Missing (Feature.Compensation.compensate ctx scope activity trigger leave resume state)) :
    ∃ taken : List Compensable,
      taken.Perm (state.slots.compensation.retained.values.filter fun record =>
        (Feature.Compensation.coveredScopes ctx.program state scope trigger).contains record.scope && activity.all (· == record.subject)) ∧
      Missing (Feature.Compensation.advance ctx scope trigger (state.startRun
        { trigger, scope, pending := Feature.Compensation.recordsOf taken, leave, onEnd := .resume resume,
          joins := Feature.Compensation.joinsOf ctx taken }) (Feature.Compensation.runBound ctx scope)) := by
  unfold Feature.Compensation.compensate at ran
  refine ⟨_, (List.mergeSort_perm _ _).trans (.of_eq ?_), ran⟩
  rw [Laws.State.retainedWithin_eq indexed, List.filter_filter]
  congr 1; funext record; exact Bool.and_comm _ _

/-- A `Hooks.ready` that found a run missing found it as `ready_spec` goes on: advancing the run it ends, or beginning
the readied join. -/
theorem ready_missing {ctx : Ctx} {scope : ScopeOccurrenceId} {trigger : OccurrenceName} {ordinal : Nat} {state : State}
    (ran : Missing (Feature.Compensation.ready ctx scope trigger ordinal state)) :
    (∃ owner, state.slots.compensation.runs.find? (Feature.Compensation.isRun scope trigger) = some owner ∧
        owner.joins.foldl (fun found completion at_ => if at_ == ordinal then some completion else found) none = none ∧
        ∃ context record, owner.running.toList = [(context, record)] ∧
          Missing (Feature.Compensation.advance ctx scope trigger (Feature.Compensation.unhold context owner state)
            (Feature.Compensation.runBound ctx scope))) ∨
      ∃ owner completion record, JoinReady ctx scope trigger ordinal state owner completion record ∧
        Missing (Feature.Compensation.beginHandler ctx owner.trigger scope state record
          (Feature.Compensation.runBound ctx scope)) := by
  unfold Missing Feature.Compensation.ready at ran
  split at ran
  · simp at ran
  · rename_i owner found
    rw [← find?_isRun_mk] at found
    split at ran
    · rename_i completion joined
      split at ran
      · simp at ran
      · rename_i record pending
        split at ran
        · simp at ran
        · rename_i readied
          split at ran
          · simp at ran
          · rename_i unblocked
            simp only [bind, Except.bind] at ran
            split at ran
            · rename_i failed
              cases ran
              exact .inr ⟨owner, completion, record, ⟨found, pending, by simpa using readied,
                by simpa only [Bool.not_eq_true] using unblocked, joined⟩, failed⟩
            · cases ran
    · rename_i length
      split at ran
      · rename_i context record held
        exact .inl ⟨owner, found, length, context, record, held, ran⟩
      · simp at ran

/-- A readied join that a pending or running handler of its run still blocks fails its readiness work as an invariant
failure, never begun out of the order `HandlersInOrder` states. The law that no reachable state holds one is issue
#196's L1. -/
theorem ready_blocked {ctx : Ctx} {scope : ScopeOccurrenceId} {trigger : OccurrenceName} {ordinal : Nat} {state : State}
    {owner : CompensationRun} {completion : Issue} {record : Compensable}
    (found : state.slots.compensation.runs.find? (Feature.Compensation.isRun scope trigger) = some owner)
    (joined : owner.joins.foldl (fun found completion at_ => if at_ == ordinal then some completion else found) none =
      some completion)
    (pending : owner.pending[completion]? = some record) (readied : owner.readied.contains completion = true)
    (blocked : (owner.pending.values ++ owner.running.values).any (Feature.Compensation.precedes ctx record ·) = true) :
    Feature.Compensation.ready ctx scope trigger ordinal state =
      .error (.semanticFailure .invariant "compensation-join-blocked") := by
  rw [find?_isRun_mk] at found
  simp only [Feature.Compensation.ready, found, joined, pending, readied, blocked,
    Bool.not_true, Bool.false_eq_true, ite_false, ite_true]

/-- A committed `Hooks.handlerEnded` released the handler's context when the running-context index finds a run holding it
(`Compensations.held`, read as the runs by `held_any`), and changed nothing otherwise. -/
theorem handlerEnded_spec {ctx : Ctx} {occurrence : Occurrence} {state after : State}
    (ran : Feature.Compensation.handlerEnded ctx occurrence state = .ok after) :
    (state.slots.compensation.held occurrence.scope = true ∧
        Feature.Compensation.handlerCompleted ctx occurrence state = .ok after) ∨
      (state.slots.compensation.held occurrence.scope ≠ true ∧ after = state) := by
  unfold Feature.Compensation.handlerEnded at ran
  split at ran
  · exact .inl ⟨‹_›, ran⟩
  · cases ran
    exact .inr ⟨‹_›, rfl⟩

/-- `Hooks.dropRuns` drops the runs whose scope occurrence lies in `scope`'s subtree and changes nothing else. -/
theorem dropWithin_spec (ctx : Ctx) (scope : ScopeOccurrenceId) (state : State) :
    Feature.Compensation.dropWithin ctx scope state = state.dropRuns (state.inside scope) := by
  unfold Feature.Compensation.dropWithin; rfl

/-- The level `Feature.Compensation.exitRetained` names is one an occurrence owns, no called root, retaining records of
its own, and the catcher only for a boundary's catch. -/
theorem exitRetained_spec {ctx : Ctx} {origin : Origin} {catcher level : ScopeOccurrenceId} {inclusive : Bool}
    {state : State} (named : Feature.Compensation.exitRetained ctx origin catcher inclusive state = some level) :
    (state.exitOwner? level).isSome = true ∧ state.calledRoot level = false ∧
      (state.slots.compensation.retainedWithin [level]).isEmpty = false ∧ (level = catcher → inclusive = true) := by
  unfold Feature.Compensation.exitRetained at named
  generalize state.scopeMap.size + 1 = fuel at named
  generalize origin.scope = id at named
  induction fuel generalizing id with
  | zero => simp [Feature.Compensation.exitRetained.go] at named
  | succ fuel more =>
    simp only [Feature.Compensation.exitRetained.go] at named
    by_cases excluded : (id == catcher && !inclusive) = true
    · simp [excluded] at named
    · by_cases retains : ((state.exitOwner? id).isSome && !state.calledRoot id &&
          !(state.slots.compensation.retainedWithin [id]).isEmpty) = true
      · simp only [excluded, retains, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at named
        subst named
        simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at retains
        refine ⟨retains.1.1, retains.1.2, retains.2, fun same => ?_⟩
        subst same
        cases inclusive <;> simp_all
      · simp only [excluded, retains, Bool.false_eq_true, ↓reduceIte] at named
        split at named
        · cases named
        · obtain ⟨parent, -, next⟩ := Option.bind_eq_some_iff.mp named
          exact more parent next

/-- A run's trigger covers its own scope occurrence first, and never one its throw would not see. -/
theorem coveredScopes_visible {program : Program} {state : State} {scope x : ScopeOccurrenceId} {trigger : OccurrenceName}
    (covered : x ∈ Feature.Compensation.coveredScopes program state scope trigger) :
    x ∈ Feature.Compensation.visibleScopes program state scope := by
  unfold Feature.Compensation.coveredScopes at covered
  split at covered
  · rw [List.mem_singleton.mp covered]
    unfold Feature.Compensation.visibleScopes
    simp only [Feature.Compensation.visibleScopes.go]
    split <;> (try split) <;> simp
  · exact covered

/-- A throw in `scope` sees only `scope` itself unless `scope` stands: the walk outward starts from its entry. -/
theorem visibleScopes_mem {program : Program} {state : State} {scope x : ScopeOccurrenceId}
    (seen : x ∈ Feature.Compensation.visibleScopes program state scope) :
    x = scope ∨ ∃ entry ∈ state.scopes, entry.id = scope := by
  rcases found : state.scopeOf? scope with _ | entry
  · simp only [Feature.Compensation.visibleScopes, Feature.Compensation.visibleScopes.go, found,
      State.ScopeOccurrence.parent_eq, Option.bind_none, List.mem_cons, List.not_mem_nil, or_false] at seen
    exact .inl seen
  · exact .inr ⟨entry, (Laws.State.scopeOf?_some found).1, (Laws.State.scopeOf?_some found).2⟩

/-- Every scope occurrence a throw in `scope` sees lies in its process instance: it climbs only out of Event
Sub-Processes and the throw's frame, whose scope occurrences call no instance. -/
theorem visibleScopes_linked {program : Program} {state : State} {scope at_ : ScopeOccurrenceId}
    (seen : at_ ∈ Feature.Compensation.visibleScopes program state scope) : InstanceLinked program state at_ scope := by
  unfold Feature.Compensation.visibleScopes at seen
  suffices climbs : ∀ fuel id, at_ ∈ Feature.Compensation.visibleScopes.go program state fuel id →
      InstanceLinked program state at_ id from climbs _ _ seen
  intro fuel
  induction fuel with
  | zero => intro _ seen; simp only [Feature.Compensation.visibleScopes.go, List.not_mem_nil] at seen
  | succ fuel climbs =>
    intro id seen
    simp only [Feature.Compensation.visibleScopes.go] at seen
    generalize found : state.scopeOf? id = entry at seen
    rcases entry with _ | entry
    · simp only [Option.bind_none, List.mem_singleton] at seen
      rw [seen]
      exact .refl _
    rcases parentOf : entry.parent with _ | parent
    · simp only [Option.bind_some, parentOf, List.mem_singleton] at seen
      rw [seen]
      exact .refl _
    simp only [Option.bind_some, parentOf] at seen
    split at seen
    · rename_i climbing
      rcases List.mem_cons.mp seen with same | deeper
      · rw [same]
        exact .refl _
      have member := (Laws.State.scopeOf?_some found).1
      have named : entry.id = id := (Laws.State.scopeOf?_some found).2
      simp only [Bool.and_eq_true, Bool.or_eq_true, Option.any_eq_true, Option.any_some] at climbing
      have uncalled : Uncalled program state entry := by
        rcases climbing.2 with ⟨payload, scopeOf, -⟩ | frame
        · rcases elementOf : entry.element with _ | element
          · simp only [elementOf, Option.bind_none, reduceCtorEq] at scopeOf
          exact .inr (.inl ⟨element, elementOf, by simp only [elementOf, Option.bind_some] at scopeOf; simp only [scopeOf,
            Option.isSome_some]⟩)
        · exact .inl (Laws.State.eventFrame_uncalled frame)
      exact (climbs parent deeper).trans (named ▸ (InstanceLinked.parent entry parent member parentOf uncalled).symm)
    · simp only [List.mem_singleton] at seen
      rw [seen]
      exact .refl _

/-- Where `placement` retains a completion's record, and with which handler: in the occurrence's own scope occurrence,
or the parent of that one, the first of its identifier, of a Multi-Instance Sub-Process instance; with a compensation
handler of the occurrence's element, if any. -/
theorem placement_from {ctx : Ctx} {occurrence : Occurrence} {state : State} {handler : Option ElementId}
    {target : ScopeOccurrenceId} (placed : Feature.Compensation.placement ctx occurrence state = some (handler, target)) :
    (target = occurrence.scope ∨ ∃ entry, state.scopeOf? occurrence.scope = some entry ∧
      entry.parent = some target ∧ entry.element = some occurrence.element ∧
        ((ctx.program.element? occurrence.element).bind (·.scope?)).isSome) ∧
    ∀ chosen, handler = some chosen → ∃ element envelope, ctx.program.element? occurrence.element = some element ∧
      element.envelope? = some envelope ∧ chosen ∈ envelope.compensationHandlers := by
  unfold Feature.Compensation.placement at placed
  dsimp only at placed
  have handled : ∀ chosen, ((ctx.program.element? occurrence.element).bind (·.envelope?)).bind
      (·.compensationHandlers.head?) = some chosen → ∃ element envelope, ctx.program.element? occurrence.element =
        some element ∧ element.envelope? = some envelope ∧ chosen ∈ envelope.compensationHandlers := fun chosen found => by
    rcases elementOf : ctx.program.element? occurrence.element with _ | element
    · simp only [elementOf, Option.bind_none, reduceCtorEq] at found
    rcases envelopeOf : element.envelope? with _ | envelope
    · simp only [elementOf, Option.bind_some, envelopeOf, Option.bind_none, reduceCtorEq] at found
    simp only [elementOf, envelopeOf, Option.bind_some] at found
    exact ⟨element, envelope, rfl, envelopeOf, List.mem_of_head? found⟩
  split at placed
  · cases placed
  split at placed
  · rename_i asInstance
    split at placed
    · rename_i isScope
      cases placed
      unfold Feature.Compensation.isInstance at asInstance
      obtain ⟨entry, found, element⟩ := Laws.Hooks.runsAsInstance_entry asInstance
      refine ⟨?_, handled⟩
      rcases parent : entry.parent with _ | above
      · exact .inl (by simp only [found, State.ScopeOccurrence.parent_eq, Option.bind_some, parent, Option.getD_none])
      exact .inr ⟨entry, found, by simp only [parent, found, State.ScopeOccurrence.parent_eq, Option.bind_some,
          Option.getD_some], element, isScope⟩
    · cases placed
  split at placed
  · cases placed
  · split at placed <;> cases placed
    · exact ⟨.inl rfl, fun _ none => by cases none⟩
    · exact ⟨.inl rfl, handled⟩

/-- The scope occurrence `placement` retains a completion's record in is the occurrence's own or its parent. -/
theorem placement_target {ctx : Ctx} {occurrence : Occurrence} {state : State} {handler : Option ElementId}
    {target : ScopeOccurrenceId} (placed : Feature.Compensation.placement ctx occurrence state = some (handler, target)) :
    target = occurrence.scope ∨ ∃ entry ∈ state.scopes, entry.id = occurrence.scope ∧ entry.parent = some target :=
  (placement_from placed).1.imp_right fun ⟨entry, found, link, _⟩ =>
    ⟨entry, (Laws.State.scopeOf?_some found).1, (Laws.State.scopeOf?_some found).2, link⟩

/-- The owned scope occurrence `completed` reads is a present one the occurrence, of a Scope element, owns. -/
theorem ownedScope_spec {ctx : Ctx} {occurrence : Occurrence} {state : State} :
    ∀ owned, Feature.Compensation.ownedScope? ctx occurrence state = some owned →
      owned ∈ state.scopes ∧ owned.occurrence = some occurrence.id ∧
        ((ctx.program.element? occurrence.element).bind (·.scope?)).isSome := fun owned found => by
  unfold Feature.Compensation.ownedScope? at found
  split at found
  · exact ⟨(Laws.State.mem_ownedBy (List.mem_of_mem_head? found)).1, (Laws.State.mem_ownedBy (List.mem_of_mem_head? found)).2,
      by assumption⟩
  · cases found

/-- `Feature.Compensation.ownedScope?` is the first scope occurrence the occurrence owns, in scope key order, wherever
the owner index indexes the scope occurrences (`Laws.State.ownedBy_head?`). -/
theorem ownedScope?_eq {ctx : Ctx} {occurrence : Occurrence} {state : State} (indexed : Laws.State.OwnersIndexed state) :
    Feature.Compensation.ownedScope? ctx occurrence state = if ((ctx.program.element? occurrence.element).bind (·.scope?)).isSome
      then state.scopes.find? (·.occurrence == some occurrence.id) else none := by
  rw [Feature.Compensation.ownedScope?, Laws.State.ownedBy_head? indexed]

/-- A committed `Hooks.completed` retained what `Retains` says, with `grouped` for its implicit group: for a
Multi-Instance Task or Call instance (`placement` none), or with no handler and no record to move, nothing; otherwise,
with the records retained in the occurrence's owned scope occurrence (`ownedScope_spec`) as `inner`, either moved them
to the target scope occurrence `placement` gives (`placement_target`), or retained there one record of the subject,
numbered by a fresh issue, holding them as its children. -/
theorem completed_spec {ctx : Ctx} {occurrence : Occurrence} {state after : State}
    (indexed : Laws.State.RetainedIndexed state.slots.compensation)
    (ran : Feature.Compensation.completed ctx occurrence state = .ok after) :
    ((Feature.Compensation.placement ctx occurrence state).all (·.1.isNone) ∧ after = state) ∨
      ∃ (handler : Option ElementId) (target : ScopeOccurrenceId) (inner : List Compensable), Feature.Compensation.placement ctx occurrence state = some (handler, target) ∧
        inner.Perm (state.slots.compensation.retained.values.filter fun record =>
          (Feature.Compensation.ownedScope? ctx occurrence state).any (·.id == record.scope)) ∧
        (∀ record, record ∈ inner ↔ record ∈ state.slots.compensation.retained.values ∧
          ∃ owned, Feature.Compensation.ownedScope? ctx occurrence state = some owned ∧ owned.id = record.scope) ∧
        let grouped := (ctx.program.options.implicitCompensation == .everySubProcess ||
          ((ctx.program.element? occurrence.element).bind (·.envelope?)).any (·.multiInstance.isSome)) && !inner.isEmpty
        ((Retains true handler grouped none ∧
            after = state.retain (inner.map (·.completion)) (inner.map fun record => { record with scope := target })) ∨
          ∃ record, Retains true handler grouped (some record) ∧ record.subject = occurrence.element ∧
            record.scope = target ∧ record.completion = state.issuePosition.2 ∧
            record.occurrence = state.issuePosition.1.keyOf occurrence ∧
            record.children = Feature.Compensation.childRecords (inner.flatMap Feature.Compensation.keptRecords) ∧
            after = state.issuePosition.1.retain (inner.map (·.completion)) [record]) := by
  unfold Feature.Compensation.completed at ran
  split at ran
  · rename_i none
    cases ran
    exact .inl ⟨by simp [none], rfl⟩
  · rename_i handler target placed
    dsimp only at ran
    rw [Laws.State.retainedWithin_owned indexed] at ran
    split at ran
    · cases ran
      exact .inl ⟨by simp_all, rfl⟩
    refine .inr ⟨handler, target,
      (state.slots.compensation.retained.values.filter fun record =>
        (Feature.Compensation.ownedScope? ctx occurrence state).any (·.id == record.scope)).mergeSort
        (Feature.Compensation.retainedBefore ctx),
      placed, List.mergeSort_perm _ _, fun record => ?_, ?_⟩
    · rw [List.mem_mergeSort, List.mem_filter]
      cases found : Feature.Compensation.ownedScope? ctx occurrence state with
      | none => simp
      | some owned => simp only [Option.any_some, beq_iff_eq, Option.some.injEq, exists_eq_left']
    · dsimp only at ran ⊢
      split at ran
      · rename_i plain
        cases ran
        exact .inl ⟨Retains.moved plain, rfl⟩
      · rename_i kept
        rcases issued : state.issuePosition with ⟨issuedState, completion⟩
        simp only [issued] at ran
        cases ran
        refine .inr ⟨?record, ?retains, ?subject, ?scope, ?completion, ?occurrence, ?children, ?stored⟩
        case stored => rfl
        case retains => exact Retains.record kept rfl
        all_goals rfl

/-- A loop's body whose end cancels instances (`Laws.State.Coherent.cancelsInstances_iff`) changes nothing under
`CancelledInstanceCompensation.notCompensable` (BPMN 2.0.2 §13.3.7): no record of its own, and its instances' records
stay in the scope occurrence it owns, which goes with it. -/
theorem completed_cancelled {ctx : Ctx} {occurrence : Occurrence} {state : State} {record : MultiInstanceRecord}
    (standards : ctx.program.options.cancelledInstanceCompensation = .notCompensable)
    (body : Feature.Compensation.isInstance occurrence state = false)
    (run : state.slots.multiInstanceMap[occurrence.id]? = some record) (cancels : record.cancelsInstances = true) :
    Feature.Compensation.completed ctx occurrence state = .ok state := by
  have cancelled : Feature.Compensation.cancelledInstances ctx occurrence state = true := by
    simp [Feature.Compensation.cancelledInstances, standards, run, cancels]
  have none : Feature.Compensation.placement ctx occurrence state = none := by
    simp [Feature.Compensation.placement, body, cancelled]
  simp [Feature.Compensation.completed, none]

/-- What `Hooks.completed` writes (KD2′): an issued position and the retained records. -/
def completedWrites : List Laws.State.Part := Laws.State.Writes.issue ++ Laws.State.Writes.retain

theorem completed_keptOutside {ctx : Ctx} {occurrence : Occurrence} {state after : State}
    (indexed : Laws.State.RetainedIndexed state.slots.compensation)
    (ran : Feature.Compensation.completed ctx occurrence state = .ok after) :
    Laws.State.KeptOutside completedWrites state after := by
  rcases completed_spec indexed ran with ⟨-, rfl⟩ | ⟨_, _, _, spec⟩
  · exact .refl _ _
  obtain ⟨-, -, -, retained⟩ := spec
  rcases retained with ⟨-, rfl⟩ | ⟨_, -, -, rest⟩
  · exact (Laws.State.retain_keptOutside _ _ _).mono fun _ inside => List.mem_append_right _ inside
  obtain ⟨-, -, -, rest⟩ := rest
  obtain ⟨-, -, rfl⟩ := rest
  exact (Laws.State.issuePosition_keptOutside state).trans (Laws.State.retain_keptOutside _ _ _)

/-- What a failed handler names (`Compensation.handlerFailed`): the trigger of the run the running-context index finds
holding its context (`Holds.of_holder?`), and the handler's occurrence in that context. -/
theorem handlerFailed_spec {ctx : Ctx} {context : ScopeOccurrenceId} {origin : Origin} {state : State}
    {related : List (String × OccurrenceName)}
    (ran : Feature.Compensation.handlerFailed ctx context origin state = .ok related) :
    ∃ owner record activation role, state.slots.compensation.holder? context = some owner ∧
      owner.running[context]? = some record ∧
      related = [("trigger", owner.trigger), ("handler", { processInstanceId := state.instanceOf context
                                                           element := record.handler.getD record.subject, activation, role })] := by
  unfold Feature.Compensation.handlerFailed at ran
  split at ran
  · rename_i owner record found restored
    rw [Laws.State.restoredIn?_holder, found, Option.bind_some] at restored
    simp only [bind, Except.bind] at ran
    repeat' split at ran
    all_goals cases ran
    all_goals exact ⟨owner, record, _, _, found, restored, rfl⟩
  · cases ran

/-- A context `Step` calls a compensation handler's (`Laws.Step.scopeRole_handler`) has its run, so a search that stopped
there never finds the failed handler without one (hub class H8). -/
theorem handlerFailed_run {ctx : Ctx} {context : ScopeOccurrenceId} {origin : Origin} {state : State}
    (held : state.slots.compensation.held context = true) :
    Feature.Compensation.handlerFailed ctx context origin state ≠
      .error (.semanticFailure .invariant "compensation-handler-without-run") := by
  obtain ⟨owner, found⟩ := Laws.State.held_holder held
  obtain ⟨record, running⟩ : ∃ record, owner.running[context]? = some record :=
    Option.isSome_iff_exists.mp
      (Std.ExtTreeMap.contains_eq_isSome_getElem? (t := owner.running) ▸ (Laws.State.holder?_holds found).2)
  intro ran
  unfold Feature.Compensation.handlerFailed at ran
  split at ran
  · simp only [bind, Except.bind] at ran
    repeat' split at ran
    all_goals first | cases ran | simp at ran
  · rename_i absent
    exact absent owner record found (by rw [Laws.State.restoredIn?_holder, found, Option.bind_some, running])

end Kernel.Laws.Compensation

namespace Kernel.Laws.Compensation

variable {le : Issue → Issue → Bool}

open Kernel

/-! ## Preservation

What the compensation hooks keep of an invariant: a completion retains its record, issuing a completion position, and a
handler's uncaught failure ends the instance failed, under the operations record `CompensationOps`
(`Kernel.Laws.Compensation.Rules`). -/

/-! ## Runs

The fuel induction over `Compensation.beginHandler`, `advance` and `release`, from the statements and the operations
record of `Kernel.Laws.Compensation.Runs`. A run's handlers begin in contexts entered afresh, so the contexts it holds
running are each a running context of the state it is stored in or held by no slot (`Laws.State.SlotScope`), whose
scope occurrences were all issued before (`RunsOps.slotScopesIssued`); a nested group's run never drops a run whose
scope occurrence stood, so the advancing run holds its earlier contexts still when it is stored. -/

/-- What `Compensation.advance` keeps at `fuel` (`Advanced`). -/
def AdvanceKeeps (inv : State → Prop) (settled : State → OccurrenceId → Prop) (ctx : Ctx) (fuel : Nat) : Prop :=
  ∀ scope trigger state after, inv state → scope ∈ state.scopes.map (·.id) →
    Feature.Compensation.advance ctx scope trigger state fuel = .ok after → Advanced inv settled scope state after

/-- What `Compensation.release` keeps at `fuel` of a context that stands, from the run found holding it. -/
def ReleaseKeeps (inv : State → Prop) (settled : State → OccurrenceId → Prop) (ctx : Ctx) (fuel : Nat) : Prop :=
  ∀ context owner state after, inv state → context ∈ state.scopes.map (·.id) →
    state.slots.compensation.holder? context = some owner →
      Feature.Compensation.release ctx context owner state fuel = .ok after → inv after ∧ Follows settled state after

/-- What `Compensation.beginHandler` keeps at `fuel` in a scope occurrence that stands (`Begun`), of a record a run
there holds pending. -/
def BeginKeeps (inv : State → Prop) (settled : State → OccurrenceId → Prop) (ctx : Ctx) (fuel : Nat) : Prop :=
  ∀ trigger scope state record after context, inv state → scope ∈ state.scopes.map (·.id) →
    (∃ run ∈ state.slots.compensation.runs, run.scope = scope ∧ run.trigger = trigger ∧ record ∈ run.pending.values) →
    Feature.Compensation.beginHandler ctx trigger scope state record fuel = .ok (after, context) →
      Begun inv settled scope state after context

/-- A group's nested run that ends releases its own context, which no run holds while the outer run's handlers begin. -/
theorem Ended.group {inv : State → Prop} {settled : State → OccurrenceId → Prop} {ctx : Ctx} {fuel : Nat}
    (releases : ReleaseKeeps inv settled ctx fuel) {state ended after : State} {scope : ScopeOccurrenceId}
    (done : Ended inv settled scope state ended) (stands : scope ∈ state.scopes.map (·.id)) {owner : CompensationRun}
    (found : ended.slots.compensation.holder? scope = some owner)
    (ran : Feature.Compensation.release ctx scope owner ended fuel = .ok after) : Advanced inv settled scope state after := by
  have released := releases scope owner ended after done.1 (done.2.2.1 ▸ stands) found ran
  refine ⟨released.1, done.2.1.trans released.2, fun unheld => ?_⟩
  obtain ⟨member, held⟩ := Holds.of_holder? found
  exact absurd (holds_iff_keys.mp held) (unheld owner (done.2.2.2.1 owner member))

/-- Leaving the handler context `context`, which the run `owner` the closure finds first holds, keeps `inv`, keeps the
run's scope occurrence standing, and follows: what `release` does first, and all a deferred readiness does before it
queues `Signal.compensationReady` (DC30). -/
theorem leftContext_keeps {inv : State → Prop} {settled : State → OccurrenceId → Prop} {program : Program}
    (ops : RunsOps program inv settled) (ctx : Ctx) {context : ScopeOccurrenceId} {state : State} {owner : CompensationRun}
    (holds : inv state) (stands : context ∈ state.scopes.map (·.id))
    (found : state.slots.compensation.holder? context = some owner) :
    inv (state.leaveScope ctx.positionLe context) ∧
      owner.scope ∈ (state.leaveScope ctx.positionLe context).scopes.map (·.id) ∧
      Follows settled state (state.leaveScope ctx.positionLe context) := by
  obtain ⟨member, held⟩ := Holds.of_holder? found
  obtain ⟨entry, inside, rfl⟩ := List.mem_map.mp stands
  have link := ((ops.fits state owner holds member).2 entry.id (holds_iff_keys.mp held)).2 entry inside rfl
  obtain ⟨left, parentStands, issued, rest⟩ := ops.leave ctx.positionLe state entry owner.scope holds inside link
    ⟨owner, member, holds_iff_keys.mp held⟩
  obtain ⟨leftGrows, kept, leftBodies, leftSettled⟩ := rest
  exact ⟨left, parentStands, issued, fun entry member => .inl (kept entry member), leftSettled, leftBodies, leftGrows⟩

/-- Taking the handler context `context` off what the run `owner` runs keeps `inv` and follows
(`Compensation.unhold`): what `release` does once the context is left, and what `Signal.compensationReady` does first. -/
theorem unhold_keeps {inv : State → Prop} {settled : State → OccurrenceId → Prop} {program : Program}
    (ops : RunsOps program inv settled) (context : ScopeOccurrenceId) (owner : CompensationRun) {state : State}
    (holds : inv state) :
    inv (Feature.Compensation.unhold context owner state) ∧
      Follows settled state (Feature.Compensation.unhold context owner state) := by
  have unfolded : ∀ run ∈ runList (state.slots.compensation.runMap.map fun key record =>
      if key == owner.key then { record with running := record.running.erase context } else record),
      ∃ candidate ∈ state.slots.compensation.runs, run =
        if candidate.key == owner.key then { candidate with running := candidate.running.erase context }
        else candidate := fun run held => by
    rw [Laws.State.runList_unhold] at held
    obtain ⟨candidate, inState, rfl⟩ := List.mem_map.mp held
    exact ⟨candidate, inState, rfl⟩
  have mapped : ∀ run ∈ runList (state.slots.compensation.runMap.map fun key record =>
      if key == owner.key then { record with running := record.running.erase context } else record),
      ∃ candidate ∈ state.slots.compensation.runs,
        (∀ context ∈ run.running.keys, context ∈ candidate.running.keys) ∧
          (run ∈ state.slots.compensation.runs ∨ Fits settled state run ∧ Stands state run) :=
    fun run held => by
      obtain ⟨candidate, inState, rfl⟩ := unfolded run held
      refine ⟨candidate, inState, ?_⟩
      split
      · have fits := ops.fits _ candidate holds inState
        have kept : ∀ held ∈ (candidate.running.erase context).keys, held ∈ candidate.running.keys := fun _ running =>
          Std.ExtTreeMap.mem_keys.mpr (Std.ExtTreeMap.mem_of_mem_erase (Std.ExtTreeMap.mem_keys.mp running))
        exact ⟨kept, .inr ⟨⟨fits.1, fun context running => fits.2 context (kept context running)⟩,
          ops.stands _ candidate holds inState⟩⟩
      · exact ⟨fun _ running => running, .inl inState⟩
  have shape : (state.slots.compensation.unholdContext owner.key context).runs = runList (state.slots.compensation.runMap.map
      fun key record => if key == owner.key then { record with running := record.running.erase context } else record) := by
    rw [Laws.State.runs_eq, Laws.State.unholdContext_runMap]
  have stored := ops.store state (state.slots.compensation.unholdContext owner.key context) state.reporting
    holds (fun run held => by rw [shape] at held; obtain ⟨_, _, _, fits⟩ := mapped run held; exact fits)
    (fun run held context running => by
      rw [shape] at held
      obtain ⟨candidate, inState, inside, _⟩ := mapped run held
      exact .inl ⟨candidate, inState, inside context running⟩)
    (fun run held element at_ leave resumed => by
      rw [shape] at held
      obtain ⟨candidate, inState, same⟩ := unfolded run held
      refine held_pending (at_ := at_) (leave := leave) holds inState ?_
      rw [same] at resumed
      split at resumed <;> exact resumed)
    (.held (fun _ member => by rw [Laws.State.unholdContext_retained] at member; exact member) fun run held => by
      rw [shape] at held
      obtain ⟨candidate, inState, rfl⟩ := unfolded run held
      refine ⟨candidate, inState, ?_⟩
      split <;> exact ⟨rfl, rfl, fun _ => id⟩)
    (fun indexed => Laws.State.unholdContext_indexed indexed owner.key context) (fun formed => Laws.State.unholdContext_retainedIndexed formed owner.key context)
    (fun counted => Laws.State.unholdContext_resumes counted owner.key context)
    (fun counted => Laws.State.unholdContext_triggers counted owner.key context)
    ((ops.tabled state holds).unhold owner.key context) (fun committed => committed.unhold owner.key context) (.same state (Laws.State.resumes_unholdContext ..))
  simp only [Feature.Compensation.unhold, Laws.State.unholdRun_eq]
  exact ⟨stored.1, .same stored.2 rfl (.refl _) (.ofCompensation rfl) (.refl _)⟩

/-- Leaving the handler context `context`, which the run `owner` the closure finds first holds, and taking it off what
`owner` runs keeps `inv`, keeps the run's scope occurrence standing, and follows (`Compensation.leaveContext`): what
`release` does before it advances the run. -/
theorem leaveContext_keeps {inv : State → Prop} {settled : State → OccurrenceId → Prop} {program : Program}
    (ops : RunsOps program inv settled) (ctx : Ctx) {context : ScopeOccurrenceId} {state : State} {owner : CompensationRun}
    (holds : inv state) (stands : context ∈ state.scopes.map (·.id))
    (found : state.slots.compensation.holder? context = some owner) :
    inv (Feature.Compensation.leaveContext ctx context owner state) ∧
      owner.scope ∈ (Feature.Compensation.leaveContext ctx context owner state).scopes.map (·.id) ∧
      Follows settled state (Feature.Compensation.leaveContext ctx context owner state) := by
  obtain ⟨left, parentStands, follows⟩ := leftContext_keeps ops ctx holds stands found
  have trimmed := unhold_keeps ops context owner left
  refine ⟨trimmed.1, ?_, follows.trans trimmed.2⟩
  simp only [Feature.Compensation.leaveContext, Feature.Compensation.unhold, Laws.State.unholdRun_eq]
  exact parentStands

/-- Queuing readiness signals keeps `inv`, follows, and changes neither the scope occurrences nor the slots (DC30). -/
theorem readies_keep {inv : State → Prop} {settled : State → OccurrenceId → Prop} {program : Program}
    (ops : RunsOps program inv settled) (signal : Issue → Signal)
    (shaped : ∀ completion, ∃ scope trigger ordinal, signal completion = .compensationReady scope trigger ordinal) :
    ∀ (completions : List Issue) {state : State}, inv state →
      inv (completions.foldl (fun current completion => current.signal (signal completion)) state) ∧
      Follows settled state (completions.foldl (fun current completion => current.signal (signal completion)) state) ∧
      (completions.foldl (fun current completion => current.signal (signal completion)) state).scopes = state.scopes ∧
      (completions.foldl (fun current completion => current.signal (signal completion)) state).slots = state.slots
  | [], _, holds => ⟨holds, .refl _, rfl, rfl⟩
  | completion :: rest, state, holds => by
    obtain ⟨scope, trigger, ordinal, same⟩ := shaped completion
    have queued := ops.ready state scope trigger ordinal holds
    have shape := ops.signalled state (signal completion)
    rw [← same] at queued
    obtain ⟨kept, follows, scopes, slots⟩ := readies_keep ops signal shaped rest queued.1
    simp only [List.foldl_cons]
    exact ⟨kept, (Follows.same queued.2 shape.1 shape.2.1 (.ofSlots shape.2.2)
      (ops.signalGrows _ _)).trans follows, scopes.trans shape.1, slots.trans shape.2.2⟩

/-- Queuing readiness signals after a state an advance reached keeps what the advance kept. -/
theorem Advanced.readies {inv : State → Prop} {settled : State → OccurrenceId → Prop} {program : Program}
    (ops : RunsOps program inv settled) (signal : Issue → Signal)
    (shaped : ∀ completion, ∃ scope trigger ordinal, signal completion = .compensationReady scope trigger ordinal)
    (completions : List Issue) {scope : ScopeOccurrenceId} {state stored : State}
    (advanced : Advanced inv settled scope state stored) :
    Advanced inv settled scope state
      (completions.foldl (fun current completion => current.signal (signal completion)) stored) := by
  obtain ⟨kept, follows, scopes, slots⟩ := readies_keep ops signal shaped completions advanced.1
  refine ⟨kept, advanced.2.1.trans follows, fun unheld => ⟨fun entry member => ?_, fun run member stood differs => ?_⟩⟩
  · rw [scopes]
    exact (advanced.2.2 unheld).1 entry member
  · rw [slots]
    exact (advanced.2.2 unheld).2 run member stood differs

/-- Leaving the context `context` of the run `owner` holding it and queuing that run's end keeps `inv` and follows
(`Compensation.holdEnd`, DC30). -/
theorem holdEnd_keeps {inv : State → Prop} {settled : State → OccurrenceId → Prop} {program : Program}
    (ops : RunsOps program inv settled) (ctx : Ctx) {context : ScopeOccurrenceId} {state : State} {owner : CompensationRun}
    (holds : inv state) (stands : context ∈ state.scopes.map (·.id))
    (found : state.slots.compensation.holder? context = some owner) :
    inv (Feature.Compensation.holdEnd ctx context owner state) ∧
      Follows settled state (Feature.Compensation.holdEnd ctx context owner state) := by
  obtain ⟨kept, -, follows⟩ := leftContext_keeps ops ctx holds stands found
  have queued := ops.ready _ owner.scope owner.trigger owner.joins.size kept
  have shape := ops.signalled (state.leaveScope ctx.positionLe context)
    (.compensationReady owner.scope owner.trigger owner.joins.size)
  exact ⟨queued.1, follows.trans (.same queued.2 shape.1 shape.2.1 (.ofSlots shape.2.2)
    (ops.signalGrows _ _))⟩

theorem runs_keep {inv : State → Prop} {settled : State → OccurrenceId → Prop} {ctx : Ctx} (ops : RunsOps ctx.program inv settled) :
    ∀ fuel, AdvanceKeeps inv settled ctx fuel ∧ ReleaseKeeps inv settled ctx fuel ∧ BeginKeeps inv settled ctx fuel
  | 0 => ⟨fun _ _ _ _ _ _ ran => by simp only [ExceptT.stM_eq, Feature.Compensation.advance, reduceCtorEq] at ran,
    fun _ _ _ _ _ _ _ ran => by simp only [ExceptT.stM_eq, Feature.Compensation.release, reduceCtorEq] at ran,
    fun _ _ _ _ _ _ _ _ _ ran => by simp only [Feature.Compensation.beginHandler, reduceCtorEq] at ran⟩
  | fuel + 1 => by
    obtain ⟨advances, releases, begins⟩ := runs_keep ops fuel
    refine ⟨?_, ?_, ?_⟩
    · intro scope trigger state after holds stands ran
      simp only [Feature.Compensation.advance, bind, Except.bind, Laws.State.eraseRun_eq, Laws.State.storeRun_eq] at ran
      split at ran
      · rename_i run found
        rw [← find?_isRun_mk] at found
        have member := List.mem_of_find?_eq_some found
        have own : run.scope = scope := by
          have := List.find?_some found
          simp only [Feature.Compensation.isRun, Bool.and_eq_true, beq_iff_eq] at this
          exact this.1
        have fits := ops.fits state run holds member
        have held : ∀ other ∈ runList (state.slots.compensation.runMap.erase { scope, trigger }),
            other ∈ state.slots.compensation.runs := fun _ kept => (Laws.State.mem_runList_erase.mp kept).1
        have kept : ∀ other ∈ state.slots.compensation.runs, other.scope ≠ scope →
            other ∈ runList (state.slots.compensation.runMap.erase { scope, trigger }) :=
          fun _ member other => Laws.State.mem_runList_erase.mpr ⟨member, fun same => other ((Laws.State.key_scope _).symm.trans (congrArg RunKey.scope same))⟩
        have erasedRuns : (state.slots.compensation.removeRun { scope, trigger }).runs =
            runList (state.slots.compensation.runMap.erase { scope, trigger }) := by
          rw [Laws.State.runs_eq, Laws.State.removeRun_runMap]
        have erasedHeld : ∀ other ∈ (state.slots.compensation.removeRun { scope, trigger }).runs,
            other ∈ state.slots.compensation.runs := fun other inside => held other (erasedRuns ▸ inside)
        have erasedKept : ∀ other ∈ state.slots.compensation.runs, other.scope ≠ scope →
            other ∈ (state.slots.compensation.removeRun { scope, trigger }).runs :=
          fun other member apart => erasedRuns ▸ kept other member apart
        have erasedIndexed : Laws.State.HoldersIndexed state.slots.compensation →
            Laws.State.HoldersIndexed (state.slots.compensation.removeRun { scope, trigger }) :=
          fun indexed => Laws.State.removeRun_indexed indexed { scope, trigger }
        have erasedCounted : Laws.State.ResumesCounted state.slots.compensation →
            Laws.State.ResumesCounted (state.slots.compensation.removeRun { scope, trigger }) :=
          fun counted => Laws.State.removeRun_resumes counted { scope, trigger }
        have erasedTriggered : Laws.State.TriggersCounted state.slots.compensation →
            Laws.State.TriggersCounted (state.slots.compensation.removeRun { scope, trigger }) :=
          fun counted => Laws.State.removeRun_triggers counted { scope, trigger }
        have endedStore := ended_store ops holds scope (state.slots.compensation.removeRun { scope, trigger })
          erasedHeld erasedKept (Laws.State.removeRun_retained _ _) (Laws.State.removeRun_retainedIn _ _) erasedIndexed erasedCounted erasedTriggered (·.remove _) _ (.removeRun _ _)
        have endedCancel := ended_cancel ops holds scope (state.slots.compensation.removeRun { scope, trigger })
          erasedHeld erasedKept (Laws.State.removeRun_retained _ _) (Laws.State.removeRun_retainedIn _ _) erasedIndexed erasedCounted erasedTriggered (·.remove _) _ (.removeRun _ _)
        split at ran
        · simp only [Feature.Compensation.marked] at ran
          rcases resumed : run.onEnd with (_ | (⟨occurrence, leave⟩ | ⟨element, at_, leave⟩ | ⟨code, message, decided⟩)) | _ <;>
            simp only [resumed] at ran <;> rcases left : run.leave with _ | cancelled <;> simp only [left] at ran
          · cases ran
            exact endedStore.done
          · cases ran
            exact (endedCancel _).done
          · cases ran
            exact endedStore.complete ops (fits.1 _ _ (Laws.State.resume_of_onEnd resumed)) _ _ _
              ⟨state, holds, run, member, Laws.State.resume_of_onEnd resumed⟩
          · cases ran
            exact (endedCancel _).complete ops (fits.1 _ _ (Laws.State.resume_of_onEnd resumed)) _ _ _
              ⟨state, holds, run, member, Laws.State.resume_of_onEnd resumed⟩
          · cases ran
            exact endedStore.queue ops
              (ops.occur _ _ _ _ _ _ endedStore.1 (held_pending holds member (Laws.State.resume_of_onEnd resumed))
                ⟨state, holds, .of_same rfl rfl (.of_eq rfl), fun _ inside => inside, fun _ _ inside => inside, run, member,
                  Laws.State.resume_of_onEnd resumed⟩)
          · cases ran
            exact (endedCancel _).queue ops
              (ops.occur _ _ _ _ _ _ (endedCancel _).1 (held_pending holds member (Laws.State.resume_of_onEnd resumed))
                ⟨state, holds, by refine .trans ?_ (ops.signalGrows _ (.cancel cancelled)); exact .of_same rfl rfl (.of_eq rfl),
                  fun _ inside => by rw [(ops.signalled _ _).1] at inside; exact inside,
                  fun _ _ inside => by rw [(ops.signalled _ _).2.2] at inside; exact inside, run, member,
                  Laws.State.resume_of_onEnd resumed⟩)
          · split at ran
            · next owner found => cases ran; exact endedStore.queue ops (ops.raise _ _ _ _ _ _ endedStore.1 found)
            · cases ran
          · split at ran
            · next owner found => cases ran; exact (endedCancel _).queue ops (ops.raise _ _ _ _ _ _ (endedCancel _).1 found)
            · cases ran
          · split at ran <;> try (cases ran; done)
            split at ran
            · cases ran
            · next owner found => exact endedStore.group releases stands found ran
          · split at ran <;> try (cases ran; done)
            split at ran
            · cases ran
            · next owner found => exact (endedCancel _).group releases stands found ran
        · split at ran
          · cases ran
          · split at ran
            · cases ran
            · rename_i started folded
              cases ran
              have kept := foldlM_keeps (fun (now : State × TreeMap ScopeOccurrenceId Compensable compare) =>
                  inv now.1 ∧ Follows settled state now.1 ∧ (∀ entry ∈ state.scopes, entry ∈ now.1.scopes) ∧
                    (∀ context held, now.2[context]? = some held → run.running[context]? = some held ∨
                      ((¬ Laws.State.ScopeIssued state context ∧ Laws.State.ScopeIssued now.1 context) ∧
                        ∀ entry ∈ now.1.scopes, entry.id = context → entry.parent = some scope) ∧
                        held ∈ run.pending.values) ∧
                    ∀ other ∈ state.slots.compensation.runs, other.scope ∈ state.scopes.map (·.id) →
                      other ∈ now.1.slots.compensation.runs) _ _ _ _
                (fun now record next inOrdered holdsNow began => by
                  split at began
                  · cases began
                  · rename_i begun beganNow
                    cases began
                    obtain ⟨nowHolds, nowFollows, nowKept, more⟩ := holdsNow
                    obtain ⟨nowPlaced, nowRuns⟩ := more
                    have pendingOf : record ∈ run.pending.values := by
                      simp only [List.mem_mergeSort, List.mem_filter] at inOrdered
                      exact inOrdered.1
                    obtain ⟨keptBegun, followsBegun, keptAll, rest⟩ := begins _ _ _ _ begun.1 begun.2 nowHolds
                      (List.mem_map.mpr ((List.mem_map.mp (stands)).imp fun _ found =>
                        ⟨nowKept _ found.1, found.2⟩)) ⟨run, nowRuns run member (own ▸ stands), own, rfl, pendingOf⟩ beganNow
                    obtain ⟨bounds, placed, runsBegun⟩ := rest
                    refine ⟨keptBegun, nowFollows.trans followsBegun, fun entry member => keptAll entry (nowKept entry member),
                      fun context held found => ?_, fun other member stood => runsBegun other (nowRuns other member stood)
                        (List.mem_map.mpr ((List.mem_map.mp stood).imp fun _ found => ⟨nowKept _ found.1, found.2⟩))⟩
                    rw [Std.ExtTreeMap.getElem?_insert] at found
                    split at found
                    · rename_i same
                      cases Std.LawfulEqOrd.eq_of_compare same
                      cases found
                      exact .inr ⟨⟨⟨fun issued => bounds.1 (nowFollows.grows.issued issued), bounds.2⟩, placed⟩, pendingOf⟩
                    · rcases nowPlaced context held found with old | ⟨⟨oldBounds, oldPlaced⟩, oldPending⟩
                      · exact .inl old
                      · refine .inr ⟨⟨⟨oldBounds.1, followsBegun.grows.issued oldBounds.2⟩, fun entry member named => ?_⟩,
                          oldPending⟩
                        rcases followsBegun.2.1 entry member with inside | fresh
                        · exact oldPlaced entry inside named
                        · exact absurd oldBounds.2 (named ▸ fresh))
                ⟨holds, .refl _, fun _ member => member, fun _ _ found => .inl found, fun _ member _ => member⟩ folded
              obtain ⟨keptHolds, keptFollows, keptScopes, more⟩ := kept
              obtain ⟨keptPlaced, keptRuns⟩ := more
              have keyHeld : ∀ context, context ∈ started.2.keys → ∃ held, started.2[context]? = some held :=
                fun context listed => Option.isSome_iff_exists.mp (by
                  rw [← Std.ExtTreeMap.contains_eq_isSome_getElem?, ← Std.ExtTreeMap.mem_iff_contains]
                  exact Std.ExtTreeMap.mem_keys.mp listed)
              have keyOf : ∀ {m : TreeMap ScopeOccurrenceId Compensable compare} {context : ScopeOccurrenceId}
                  {held : Compensable}, m[context]? = some held → context ∈ m.keys := fun found =>
                Std.ExtTreeMap.mem_keys.mpr (Std.ExtTreeMap.mem_iff_contains.mpr
                  (by rw [Std.ExtTreeMap.contains_eq_isSome_getElem?, found]; rfl))
              have stood := keptRuns run member (own ▸ stands)
              refine (Advanced.readies ops _ (fun _ => ⟨_, _, _, rfl⟩) _ ?_)
              refine ⟨(ops.store started.1 _ _ keptHolds ?fit ?contexts ?resumes ?stored
                  (fun indexed => Laws.State.putRun_indexed indexed _) (fun formed => Laws.State.putRun_retainedIndexed formed _) (fun counted => Laws.State.putRun_resumes counted _)
                  (fun counted => Laws.State.putRun_triggers counted _) ?tabled (·.put _) (.putRun _ _)).1, keptFollows.trans
                (.same (ops.store started.1 _ _ keptHolds ?fit ?contexts ?resumes ?stored
                  (fun indexed => Laws.State.putRun_indexed indexed _) (fun formed => Laws.State.putRun_retainedIndexed formed _) (fun counted => Laws.State.putRun_resumes counted _)
                  (fun counted => Laws.State.putRun_triggers counted _) ?tabled (·.put _) (.putRun _ _)).2 rfl (.refl _)
                  (.ofCompensation rfl) (.refl _)), fun _ =>
                ⟨fun entry member =>
                keptScopes entry member, fun other member stood differs =>
                  Laws.State.mem_putRun_old (keptRuns other member stood) (Laws.State.key_ne_of_scope (own ▸ differs))⟩⟩
              case fit =>
                intro other inside
                rcases Laws.State.mem_putRun_or inside with old | new
                · exact .inl old
                · rw [new]
                  have scopeStands : scope ∈ started.1.scopes.map (·.id) :=
                    List.mem_map.mpr ((List.mem_map.mp stands).imp fun _ found => ⟨keptScopes _ found.1, found.2⟩)
                  refine .inr ⟨⟨fun occurrence leave resumes => keptFollows.2.2.1 _ (fits.1 occurrence leave resumes),
                    fun context running => ?_⟩,
                    ⟨by show run.scope ∈ _; rw [own]; exact scopeStands, (ops.stands started.1 run keptHolds stood).2⟩⟩
                  obtain ⟨held, found⟩ := keyHeld context running
                  rcases keptPlaced context held found with old | ⟨placed, -⟩
                  · obtain ⟨oldBelow, oldPlaced⟩ := fits.2 context (keyOf old)
                    refine ⟨keptFollows.grows.issued oldBelow, fun entry member named => ?_⟩
                    rcases keptFollows.2.1 entry member with inside | fresh
                    · exact oldPlaced entry inside named
                    · exact absurd oldBelow (named ▸ fresh)
                  · exact ⟨placed.1.2, own ▸ placed.2⟩
              case tabled =>
                have tabled := ops.tabled started.1 keptHolds
                refine tabled.put (fun k record waiting => tabled.pending run stood k record
                  (Laws.State.getElem?_of_filter waiting)) (fun context held running => ?_) (tabled.joins run stood)
                  (fun k marked => ?_) (tabled.leaves run stood)
                · rcases keptPlaced context held running with old | ⟨-, pending⟩
                  · exact tabled.running run stood context held old
                  · obtain ⟨k, found⟩ := Laws.State.Keyed.mem_values_iff.mp pending
                    exact (tabled.pending run stood k held found).2
                · rcases mem_marked_readied marked with old | ⟨record, pending, named⟩
                  · exact tabled.readied run stood k old
                  · obtain ⟨at_, found⟩ := Laws.State.Keyed.mem_values_iff.mp pending
                    exact named ▸ (tabled.pending run stood at_ record found).2.2.2.1
              case contexts =>
                intro other inside context running
                rcases Laws.State.mem_putRun_or inside with old | new
                · exact .inl ⟨other, old, running⟩
                · rw [new] at running
                  obtain ⟨held, found⟩ := keyHeld context running
                  rcases keptPlaced context held found with old | ⟨placed, -⟩
                  · exact .inl ⟨run, stood, keyOf old⟩
                  · refine (Classical.em (∃ other ∈ started.1.slots.compensation.runs, context ∈ other.running.keys)).elim
                      .inl fun unheld => .inr fun held => ?_
                    rcases held.within keptFollows.2.2.2.1 with running | before
                    · exact unheld running
                    · exact placed.1.1 (ops.slotScopesIssued state holds context before)
              case resumes =>
                exact putRun_pending keptHolds (fun _ old => old)
                  fun _ _ _ resumed => held_pending holds member resumed
              case stored =>
                refine .held (fun _ member => by simpa only [Laws.State.putRun_retained] using member) fun other inside => ?_
                rcases Laws.State.mem_putRun_or inside with old | new
                · exact ⟨other, old, rfl, rfl, fun _ => id⟩
                · rw [new]
                  refine ⟨run, stood, rfl, rfl, fun record waiting => ?_⟩
                  rw [Laws.State.Keyed.mem_values_iff] at waiting ⊢
                  obtain ⟨k, found⟩ := waiting
                  exact ⟨k, Laws.State.getElem?_of_filter found⟩
      · cases ran
    · intro context owner state after holds stands found ran
      simp only [Feature.Compensation.release] at ran
      split at ran
      · cases ran
        exact holdEnd_keeps ops ctx holds stands found
      · obtain ⟨stored, parentStands, leftFollows⟩ := leaveContext_keeps ops ctx holds stands found
        obtain ⟨kept', follows, -⟩ := advances owner.scope owner.trigger _ after stored parentStands ran
        exact ⟨kept', Follows.trans leftFollows follows⟩
    · intro trigger scope state record after context holds stands provenance ran
      obtain ⟨owner, owned, own, rest⟩ := provenance
      obtain ⟨triggered, pending⟩ := rest
      simp only [Feature.Compensation.beginHandler] at ran
      have follows : ∀ element, Laws.Flow.RecordAnchor state element scope →
          Follows settled state (state.enterScope element scope record.snapshot.toList none).1 :=
        fun element anchor => by
          obtain ⟨_, issuedNext, scopesEq, slotsEq⟩ := ops.entered state element scope record.snapshot.toList
          obtain ⟨⟨unissued, -, grows⟩, -⟩ := ops.fresh state element scope record.snapshot.toList holds stands
          refine ⟨ops.enteredGrows holds stands record.snapshot.toList, fun entry member => ?_,
            (ops.enter state element scope record.snapshot.toList holds stands anchor).2,
            fun body member => by rw [slotsEq] at member; exact member, grows⟩
          rw [Laws.State.scopes_eq, scopesEq] at member
          rcases Laws.State.mem_scopeList_insert_cases member with old | rfl
          · exact .inl old
          · exact .inr unissued
      rcases handlerOf : record.handler with _ | handler <;> simp only [handlerOf] at ran
      · simp only [bind, Except.bind] at ran
        split at ran
        · cases ran
        · rename_i nestedAfter nested
          cases ran
          refine Begun.recorded ops ?_ _
          obtain ⟨link, issuedNext, scopesEq, slotsEq⟩ := ops.entered state record.subject scope record.snapshot.toList
          obtain ⟨⟨unissued, issuedAfter, -⟩, table⟩ := ops.fresh state record.subject scope record.snapshot.toList holds stands
          obtain ⟨at_, found⟩ := Laws.State.Keyed.mem_values_iff.mp pending
          have tabled := ((ops.tabled state holds).pending owner owned at_ record found).2
          have order := Nat.le_of_eq (Laws.State.enterScope_nextOrder state record.subject scope record.snapshot.toList none).symm
          have kept : ∀ child ∈ record.children.values,
              Laws.State.ChildTabled (state.enterScope record.subject scope record.snapshot.toList none).1 child :=
            fun child inside => by
              obtain ⟨k, held⟩ := Laws.State.Keyed.mem_values_iff.mp inside
              exact (tabled.2.2.2 k child held).2.grow table order
          have keys := begunChildren_keys (Laws.State.KeyTabled (state.enterScope record.subject scope record.snapshot.toList none).1)
            record (state.enterScope record.subject scope record.snapshot.toList none).2 fun child inside => (kept child inside).1
          have positions := begunChildren_positions
            (Laws.State.PositionTabled (state.enterScope record.subject scope record.snapshot.toList none).1)
            record (state.enterScope record.subject scope record.snapshot.toList none).2
            fun child inside => ⟨(kept child inside).2.1, (kept child inside).2.2⟩
          have childrenTabled : ∀ child ∈ (Feature.Compensation.begunChildren record
                (state.enterScope record.subject scope record.snapshot.toList none).2).mergeSort
                (Feature.Compensation.retainedBefore ctx),
              Laws.State.RecordTabled (state.enterScope record.subject scope record.snapshot.toList none).1 child :=
            fun child sorted => by
              have inside := List.mem_mergeSort.mp sorted
              exact ⟨begunChildren_scope record _ child inside ▸ issuedAfter, (keys child inside).1, (positions child inside).1,
                fun k grand held => ⟨((positions child inside).2 k grand held).1,
                  (keys child inside).2 grand (Laws.State.Keyed.mem_values_iff.mpr ⟨k, held⟩),
                  ((positions child inside).2 k grand held).2⟩⟩
          have subject : Laws.Flow.RecordAnchor state record.subject scope :=
            ⟨owner, owned, own, at_, record, found, .inl rfl⟩
          have entering := follows record.subject subject
          have enter := ops.enter state record.subject scope record.snapshot.toList holds stands subject
          have children := entered_children ops owned own pending record.subject record.snapshot.toList
            (records := (Feature.Compensation.begunChildren record
              (state.enterScope record.subject scope record.snapshot.toList none).2).mergeSort
              (Feature.Compensation.retainedBefore ctx))
            fun child sorted => begunChildren_elements record _ child (List.mem_mergeSort.mp sorted)
          generalize (state.enterScope record.subject scope record.snapshot.toList none).2 = key
            at nested children childrenTabled link scopesEq unissued issuedAfter ⊢
          generalize (state.enterScope record.subject scope record.snapshot.toList none).1 = entered
            at nested issuedNext scopesEq slotsEq enter entering children childrenTabled issuedAfter
          have fresh : ∀ entry ∈ state.scopes, entry.id ≠ key := fun entry member same =>
            unissued (same ▸ ops.issued state holds entry member)
          have scopes : ∀ found, found ∈ entered.scopes ↔ found ∈ state.scopes ∨
              found = { id := key, element := some record.subject, position := .fresh state.issuing (state.issueNext + 1),
                        occurrence := none } := fun found => by
            rw [Laws.State.scopes_eq, scopesEq]
            exact Laws.State.mem_scopeList_insert_fresh (ops.keyed state holds)
              (new := { id := key, element := some record.subject,
                        position := .fresh state.issuing (state.issueNext + 1), occurrence := none }) fresh
          let withRun := fun (pending : List Compensable) => { entered with
            slots := { entered.slots with compensation := (entered.slots.compensation.putRun
              (.mk trigger key (Feature.Compensation.recordsOf pending) ∅ none .group
                (Feature.Compensation.joinsOf ctx pending) ∅)) }
            reporting := entered.reachReported (entered.slots.compensation.putReach
              (.mk trigger key (Feature.Compensation.recordsOf pending) ∅ none .group
                (Feature.Compensation.joinsOf ctx pending) ∅)) }
          have stored : ∀ pending : List Compensable, (∀ record ∈ pending, RecordFrom ctx.program entered record key) →
              (∀ record ∈ pending, Laws.State.RecordTabled entered record) →
              inv (withRun pending) ∧ ∀ id, settled entered id → settled (withRun pending) id :=
            fun pending from_ tabledPending => by
              have listed : ∀ k held, (Feature.Compensation.recordsOf pending)[k]? = some held →
                  held ∈ pending ∧ held.completion = k := fun k held found => by
                rw [recordsOf_eq] at found
                exact ⟨Laws.State.Keyed.mem_ofList_sub (Laws.State.Keyed.mem_values.mpr ⟨k, found⟩),
                  Laws.State.Keyed.keyedOn_ofList _ k held found⟩
              refine ops.store entered _ _ enter.1 (fun run member => ?_) (fun run member context running => ?_)
                (putRun_pending enter.1 (fun _ old => old) fun _ _ _ same => by cases same)
                (StoredFrom.put (.held (fun _ member => member) fun run member => ⟨run, member, rfl, rfl, fun _ => id⟩)
                  (fun record member => by
                    obtain ⟨k, found⟩ := Laws.State.Keyed.mem_values_iff.mp member
                    exact from_ record (listed k record found).1) fun _ same => by cases same)
                (fun indexed => Laws.State.putRun_indexed indexed _) (fun formed => Laws.State.putRun_retainedIndexed formed _) (fun counted => Laws.State.putRun_resumes counted _)
                  (fun counted => Laws.State.putRun_triggers counted _)
                ((ops.tabled entered enter.1).put (fun k held found => by
                    obtain ⟨member, rfl⟩ := listed k held found
                    exact ⟨(tabledPending held member).2.2.1, tabledPending held member⟩)
                  (fun _ _ none => by simp at none)
                  (fun k joined => by
                    obtain ⟨held, member, -, rfl⟩ := contains_joinsOf (Std.ExtTreeMap.mem_iff_contains.mp joined)
                    exact (tabledPending held member).2.2.1)
                  (fun _ none => by simp at none) fun _ none => by cases none)
                (·.put _) (.putRun _ _)
              · rcases Laws.State.mem_putRun_or member with old | new
                · exact .inl old
                · rw [new]
                  refine .inr ⟨⟨fun _ _ same => ?_, fun _ running => ?_⟩,
                    ⟨List.mem_map.mpr ⟨_, (scopes _).mpr (.inr rfl), rfl⟩, ⟨fun _ held => by
                      simp [CompensationRun.resume, RunEnd.resume?] at held, fun _ _ _ held => by
                      simp [CompensationRun.resume, RunEnd.resume?] at held⟩,
                      triggered ▸ (ops.stands entered owner enter.1 (slotsEq ▸ owned)).2.2.1, fun _ _ _ held => by
                      simp [CompensationRun.resume, RunEnd.resume?] at held⟩⟩
                  · cases same
                  · simp at running
              · rcases Laws.State.mem_putRun_or member with old | new
                · exact .inl ⟨run, old, running⟩
                · rw [new] at running
                  simp at running
          have standsNested : key ∈ entered.scopes.map (·.id) := List.mem_map.mpr ⟨_, (scopes _).mpr (.inr rfl), rfl⟩
          rw [Laws.State.storeRun_eq] at nested
          obtain ⟨nestedHolds, nestedFollows, keeps⟩ := advances _ _ _ _ (stored _ children childrenTabled).1 standsNested nested
          have unheld : ∀ pending, Unheld (withRun pending) key := fun _ run member running => by
            rcases Laws.State.mem_putRun_or member with old | new
            · exact unissued ((ops.fits state run holds (slotsEq ▸ old)).2 _ running).1
            · rw [new] at running
              simp at running
          obtain ⟨keepsScopes, keepsRuns⟩ := keeps (unheld _)
          refine ⟨nestedHolds, entering.trans ((Follows.same (stored _ children childrenTabled).2 rfl (.refl _) (.ofCompensation rfl) (.refl _)).trans nestedFollows),
            fun entry member => keepsScopes entry
              ((scopes entry).mpr (.inl member)),
            ⟨unissued, nestedFollows.grows.issued issuedAfter⟩,
            fun entry member named => ?_, fun run member stood => keepsRuns run ?_ ?_ ?_⟩
          · rcases nestedFollows.2.1 entry member with inside | later
            · change entry ∈ entered.scopes at inside
              rcases (scopes entry).mp inside with old | rfl
              · exact absurd named (fresh entry old)
              · exact link
            · change ¬ Laws.State.ScopeIssued entered entry.id at later
              rw [named] at later
              exact absurd issuedAfter later
          · refine Laws.State.mem_putRun_old (slotsEq ▸ member) (Laws.State.key_ne_of_scope fun same => ?_)
            obtain ⟨found, inside, named⟩ := List.mem_map.mp stood
            exact fresh found inside (named.trans same)
          · obtain ⟨found, inside, same⟩ := List.mem_map.mp stood
            exact List.mem_map.mpr ⟨found, (scopes found).mpr (.inl inside), same⟩
          · intro same
            obtain ⟨found, inside, named⟩ := List.mem_map.mp stood
            have below := ops.issued state holds found inside
            rw [named, same] at below
            exact unissued below
      · split at ran
        · cases ran
        · split at ran
          · cases ran
          · cases evaluated : Feature.Compensation.handlerPriority ctx handler (state.enterScope handler scope record.snapshot.toList none).2
                ((state.enterScope handler scope record.snapshot.toList none).1.retain []
                  (Feature.Compensation.begunChildren record (state.enterScope handler scope record.snapshot.toList none).2)) with
            | error => simp only [evaluated] at ran; cases ran
            | ok =>
            simp only [evaluated] at ran
            cases ran
            refine Begun.recorded ops ?_ _
            rw [Laws.State.retain_eq]
            obtain ⟨at_, found⟩ := Laws.State.Keyed.mem_values_iff.mp pending
            have anchor : Laws.Flow.RecordAnchor state handler scope := ⟨owner, owned, own, at_, record, found, .inr handlerOf⟩
            obtain ⟨⟨-, issuedAfter, -⟩, table⟩ := ops.fresh state handler scope record.snapshot.toList holds stands
            have tabled := ((ops.tabled state holds).pending owner owned at_ record found).2
            have order := Nat.le_of_eq (Laws.State.enterScope_nextOrder state handler scope record.snapshot.toList none).symm
            have kept : ∀ child ∈ record.children.values,
                Laws.State.ChildTabled (state.enterScope handler scope record.snapshot.toList none).1 child :=
              fun child inside => by
                obtain ⟨k, held⟩ := Laws.State.Keyed.mem_values_iff.mp inside
                exact (tabled.2.2.2 k child held).2.grow table order
            have keys := begunChildren_keys (Laws.State.KeyTabled (state.enterScope handler scope record.snapshot.toList none).1)
              record (state.enterScope handler scope record.snapshot.toList none).2 fun child inside => (kept child inside).1
            have positions := begunChildren_positions
              (Laws.State.PositionTabled (state.enterScope handler scope record.snapshot.toList none).1)
              record (state.enterScope handler scope record.snapshot.toList none).2
              fun child inside => ⟨(kept child inside).2.1, (kept child inside).2.2⟩
            have enteredTabled := ops.tabled _ (ops.enter state handler scope record.snapshot.toList holds stands anchor).1
            refine handler_keeps ops holds stands handler anchor (let entered := state.enterScope handler scope record.snapshot.toList none
              let children := Feature.Compensation.begunChildren record entered.2; let before := entered.1.slots.compensation
              { before with retained := (before.retained.without []).adding (·.completion) id children,
                            retainedIn := retainedReindex before.retainedIn before.retained
                              ((before.retained.without []).adding (·.completion) id children) ([] ++ children.map (·.completion)),
                            touchedRetained := (before.touchedRetained.without []).adding (·.completion) (fun _ => ()) children })
              rfl ⟨fun child member => ?_, fun run member =>
                ⟨fun record pending => .inl (.pending member pending), fun _ same => .inl ⟨run, member, same⟩⟩⟩ id
              (fun formed => Laws.State.retain_retainedIn formed _ _) id id
              (enteredTabled.retain (fun k child member => ?_) _) (·.retain [] _) (.same _ rfl)
            · rcases mem_adding member with old | new
              · exact .inl (.retained (by rwa [Laws.State.without_nil] at old))
              · rw [begunChildren_scope record _ child new]
                exact entered_children ops owned own pending handler record.snapshot.toList
                  (begunChildren_elements record _) _ new
            · rcases Laws.State.adding_getElem?_cases member with old | ⟨entry, new, rfl, rfl⟩
              · exact enteredTabled.retained k child (by rwa [Laws.State.without_nil] at old)
              · exact ⟨(positions entry new).1, begunChildren_scope record _ entry new ▸ issuedAfter, (keys entry new).1,
                  (positions entry new).1, fun k grand held => ⟨((positions entry new).2 k grand held).1,
                    (keys entry new).2 grand (Laws.State.Keyed.mem_values_iff.mpr ⟨k, held⟩),
                    ((positions entry new).2 k grand held).2⟩⟩

end Kernel.Laws.Compensation
