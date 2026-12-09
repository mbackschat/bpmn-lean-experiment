module

public import Kernel.Hooks
public import Kernel.Feature.Compensation
public import Kernel.Laws.Compensation.Rules
public import Kernel.Laws.Compensation.Runs
public import Kernel.Laws.Compensation.Kept
import all Kernel.Feature.Compensation
public import Kernel.Laws.State.Summarized
import Kernel.Laws.Hooks

/-! # Laws of compensation and Transaction cancellation: the hooks

What `Kernel.Feature.Compensation`'s hooks do (`*_spec`), in the vocabulary of `Kernel.Laws.Compensation.Rules`, and
what they keep: an invariant of the proof wave through the operations records `CompensationOps` and `RunsOps`
(`Kernel.Laws.Compensation.Runs`), with the fuel induction over beginning, advancing and releasing runs. This is the one
module that sees the feature's bodies; what follows from the spec lemmas without them is the proof wave's. Nothing
executable imports this module.
-/

@[expose] public section

namespace Kernel.Laws.Compensation

variable {le : Issue → Issue → Bool}

open Kernel

/-! ## What the hooks do

Each compensation operation's effect on the compensation slot, the queued signals and the other state fields, in the
vocabulary of `Kernel.Laws.Compensation.Rules`, so that what follows from it is proved without the feature's bodies.
`beginHandler`, `advance` and `release` each take one unit of fuel and hand the rest to the operation they call. -/

/-- Which of two records completed first in the order §13.5.5 reads (I1 (d), DC15 (c)): under
`BranchSchedule.orderInvariant` the one of an earlier closure, and of one closure the one whose subject the other's
structurally follows (`structurallyBefore`), which no schedule changes; under `declarationDepthFirst` the one that
completed first. -/
def CompletedBefore (program : Program) (record other : Compensable) : Prop :=
  match program.options.branchSchedule with
  | .orderInvariant =>
    record.closure < other.closure ∨
      (record.closure = other.closure ∧ structurallyBefore program record.subject other.subject = true)
  | .declarationDepthFirst => record.completion < other.completion

/-- The kernel's order of completion is `CompletedBefore`. -/
theorem completedBefore_iff (program : Program) (record other : Compensable) :
    Feature.Compensation.completedBefore program record other = true ↔ CompletedBefore program record other := by
  unfold Feature.Compensation.completedBefore CompletedBefore
  cases program.options.branchSchedule <;> simp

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
            (subjectData ctx.program other.subject).reads.meets (subjectData ctx.program record.subject).writes = true)) := by
  unfold Feature.Compensation.precedes
  simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, or_assoc, completedBefore_iff]

/-- The kernel's dependency reads only the program, so every context of one program orders records alike. -/
theorem precedes_congr {ctx other : Ctx} (same : ctx.program = other.program) :
    Feature.Compensation.precedes ctx = Feature.Compensation.precedes other := by
  funext record later
  simp only [Feature.Compensation.precedes, same]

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

/-- A committed `Hooks.compensate` took the records it selects out of retention into a new run in `scope` with no
handler running (`TakesOut`, over the scope occurrences `visibleScopes` sees), kept every other record, put the run
under its key and advanced it. -/
theorem compensate_spec {ctx : Ctx} {scope : ScopeOccurrenceId} {activity : Option ElementId}
    {trigger : OccurrenceName} {leave : Option OccurrenceId} {resume : Option Resume} {state after : State}
    (ran : Feature.Compensation.compensate ctx scope activity trigger leave resume state = .ok after) :
    ∃ taken others,
      TakesOut (· ∈ Feature.Compensation.visibleScopes ctx state scope) activity state.slots.compensation
        { state.slots.compensation.putRun { trigger, scope, pending := taken, leave, resume, joins := Feature.Compensation.joinsOf ctx taken } with retained := others }
        { trigger, scope, pending := taken, leave, resume, joins := Feature.Compensation.joinsOf ctx taken } ∧
      (taken ++ others).Perm state.slots.compensation.retained ∧ others.Sublist state.slots.compensation.retained ∧
      Feature.Compensation.advance ctx scope trigger (state.startRun others
        { trigger, scope, pending := taken, leave, resume, joins := Feature.Compensation.joinsOf ctx taken })
        (Feature.Compensation.runBound ctx scope) = .ok after := by
  unfold Feature.Compensation.compensate at ran
  simp only [List.partition_eq_filter_filter] at ran
  refine ⟨_, _, ⟨fun record => ?_, fun record => ?_⟩,
    ((List.mergeSort_perm _ _).append_right _).trans (List.filter_append_perm _ _), List.filter_sublist, ran⟩ <;>
    rcases activity with _ | named <;> simp [List.mem_filter, (List.mergeSort_perm _ _).mem_iff]
  · exact fun _ _ => eq_comm
  · intro _
    by_cases inside : record.scope ∈ Feature.Compensation.visibleScopes ctx state scope
    · simp only [inside, not_true_eq_false, false_or, eq_comm, forall_const]
    · simp only [inside, not_false_eq_true, true_or, false_implies]

/-- The records of `pending` a test keeps back are those it does not keep, when the ones it keeps are exactly those
`ready` holds of, each of them in `pending`. -/
private theorem filter_not_iff {test : Compensable → Bool} {pending : List Compensable} {ready : Compensable → Prop}
    (kept : ∀ record, record ∈ pending.filter test ↔ ready record) (record : Compensable) :
    record ∈ pending.filter (not ∘ test) ↔ record ∈ pending ∧ ¬ ready record := by
  rw [List.mem_filter, ← kept, List.mem_filter, Function.comp_apply]
  cases test record <;> simp

/-- A committed `advance` of the run `Keyed` by `scope` and `trigger`, the first one, either ended it, having no
handler pending or running: it dropped the run, queued the cancellation of the occurrence it leaves, if any, and then
resumed as the run asks, a group's by queuing its own run's end (`ending?`) or releasing its context; or marked the joins
that may now start readied (`marked`), advanced it once (`Advances` under the kernel's dependency), beginning the
handlers it starts one after another (`BeginsEach`), put it under its key and queued the marked joins' readiness. It
made progress, the negation of the dependency-cycle refusal: it began a handler, or one is running or a join is readied;
that a readied join's readiness is then queued, so such a run is never left stuck, is issue #196's L3. -/
theorem advance_spec {ctx : Ctx} {scope : ScopeOccurrenceId} {trigger : OccurrenceName} {state : State} {fuel : Nat}
    {after : State} (ran : Feature.Compensation.advance ctx scope trigger state fuel = .ok after) :
    ∃ less run, fuel = less + 1 ∧ FirstOf (Keyed scope trigger) state.slots.compensation.runs run ∧
      ((run.pending = [] ∧ run.running = [] ∧ ∃ dropped ended,
          dropped = state.eraseRun { scope, trigger } ∧
          ended = run.leave.elim dropped (fun occurrence => dropped.signal (.cancel occurrence)) ∧
          (run.resume = none → after = ended) ∧
          (∀ occurrence leave, run.resume = some (.complete occurrence leave) →
            after = ended.signal (.complete occurrence leave [] .outward)) ∧
          (∀ element at_ leave, run.resume = some (.occur element at_ leave) →
            after = ended.signal (.occur element at_ leave [] .outward)) ∧
          ∀ context, run.resume = some (.group context) →
            (∃ owner, Feature.Compensation.ending? ctx context ended = some owner ∧
              after = Feature.Compensation.holdEnd ctx context owner ended) ∨
            (Feature.Compensation.ending? ctx context ended = none ∧
              Feature.Compensation.release ctx context ended less = .ok after)) ∨
        ∃ later started begun,
          Advances (fun record other => Feature.Compensation.precedes ctx record other = true)
            (Feature.Compensation.marked ctx run)
            { Feature.Compensation.marked ctx run with pending := later, running := run.running ++ started }
            (started.map (·.2)) ∧
          (later ++ started.map (·.2)).Perm run.pending ∧ (run.pending ≠ [] ∨ run.running ≠ []) ∧
          (started ≠ [] ∨ run.running ≠ [] ∨ (Feature.Compensation.marked ctx run).readied ≠ []) ∧
          BeginsEach (fun current record => Feature.Compensation.beginHandler ctx trigger scope current record less)
            state started begun ∧
          after = (Feature.Compensation.newlyReady ctx run).foldl
            (fun current completion => current.signal (Feature.Compensation.joinReady (Feature.Compensation.marked ctx run)
              completion))
            (begun.storeRun { Feature.Compensation.marked ctx run with pending := later, running := run.running ++ started })) := by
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
      simp only [Feature.Compensation.marked, Bool.and_eq_true, List.isEmpty_iff] at empty
      refine .inl ⟨empty.1, empty.2, ?_⟩
      refine ⟨_, _, rfl, rfl, ?_⟩
      simp only [Feature.Compensation.marked] at ran
      rcases left : run.leave with _ | cancelled <;> simp only [left, Option.elim] at ran ⊢ <;>
        refine ⟨fun same => ?_, fun _ _ same => ?_, fun _ _ _ same => ?_, fun context same => ?_⟩ <;>
        simp only [same] at ran
      all_goals first
        | exact ran
        | (cases ran; rfl)
        | (split at ran <;> try (cases ran; done)
           split at ran
           · next owner ends => exact .inl ⟨owner, ends, (Except.ok.inj ran).symm⟩
           · next ends => exact .inr ⟨ends, ran⟩)
    · rename_i nonempty
      split at ran
      · cases ran
      · rename_i progress
        split at ran
        · cases ran
        · rename_i result folded
          cases ran
          obtain ⟨started, appended, mapped, begins⟩ := BeginsEach.of_fold
            (begin := fun current record => Feature.Compensation.beginHandler ctx run.trigger scope current record less)
            (fun now record result stepped => by
              split at stepped
              · cases stepped
              · rename_i entered began
                cases stepped
                exact ⟨entered, began, rfl⟩) _ _ _ _ folded
          simp only [List.nil_append] at appended
          simp only [List.partition_eq_filter_filter] at progress mapped ⊢
          rw [appended]
          refine .inr ⟨?later, started, result.1, ⟨fun record => ?_, fun record => ?_, by simp only [List.map_append,
              Feature.Compensation.marked],
            rfl⟩, ?_, ?_, ?_, own.2 ▸ begins, ?same⟩
          case same => rfl
          · rw [mapped, List.mem_mergeSort, List.mem_filter, Ready.any_iff]
          · exact filter_not_iff (fun record => by rw [List.mem_filter, Ready.any_iff]) record
          · rw [mapped]
            exact (List.perm_append_comm.trans ((List.mergeSort_perm _ _).append_right _)).trans
              (List.filter_append_perm _ _)
          · by_cases idle : run.pending = []
            · exact .inr fun running => nonempty (by simp only [Feature.Compensation.marked, idle, running,
                List.isEmpty_nil, Bool.and_self])
            · exact .inl idle
          · refine Classical.or_iff_not_imp_left.mpr fun none => ?_
            rw [Classical.not_not.mp none, List.map_nil] at mapped
            have empty := List.perm_nil.mp ((List.mergeSort_perm _ _).symm.trans (.of_eq mapped.symm))
            rw [empty] at progress
            by_cases idle : run.running = []
            · exact .inr (by simpa only [Feature.Compensation.marked, idle, ne_eq, List.append_eq_nil_iff, not_and,
                List.isEmpty_nil, Bool.and_self, Bool.true_and, List.isEmpty_iff] using progress)
            · exact .inl idle
  · cases ran

/-- A committed `beginHandler` entered a fresh context scope occurrence below `scope` holding the record's snapshot:
for a group, of its subject, holding a nested run of its children moved into the context, which resumes the run in
`scope` once done, and advanced it; for a handler, an Activity or Scope element, of the handler, retained the children
moved into the context and queued the handler's begin there. -/
theorem beginHandler_spec {ctx : Ctx} {trigger : OccurrenceName} {scope : ScopeOccurrenceId} {state : State}
    {record : Compensable} {fuel : Nat} {after : State} {context : ScopeOccurrenceId}
    (ran : Feature.Compensation.beginHandler ctx trigger scope state record fuel = .ok (after, context)) :
    ∃ less entered, fuel = less + 1 ∧
      ((record.handler = none ∧ state.enterScope record.subject scope record.snapshot.toList none = (entered, context) ∧
        Feature.Compensation.advance ctx context trigger (entered.storeRun {
            trigger, scope := context, pending := Feature.Compensation.begunChildren record context,
            leave := none, resume := some (.group context),
            joins := Feature.Compensation.joinsOf ctx (Feature.Compensation.begunChildren record context) }) less = .ok after) ∨
       ∃ handler element, record.handler = some handler ∧ ctx.program.element? handler = some element ∧
        (element.activity?.isSome ∨ element.scope?.isSome) ∧
        state.enterScope handler scope record.snapshot.toList none = (entered, context) ∧
        after = (entered.retain entered.slots.compensation.retained (Feature.Compensation.begunChildren record context)).signal
          (.begin { element := handler, scope := context, continuation := .compensation scope })) := by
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
      exact ⟨less, _, rfl, .inl ⟨rfl, rfl, nested⟩⟩
  · split at ran
    · cases ran
    · rename_i element found
      split at ran
      · cases ran
      · rename_i kind
        cases ran
        refine ⟨less, _, rfl, .inr ⟨handler, element, rfl, found, ?_, rfl, rfl⟩⟩
        revert kind
        cases element.activity? <;> cases element.scope? <;> simp

/-- A committed `release` of `context` left it and advanced the run the running-context index finds holding it
(`Compensations.holder?`; `FirstOf.of_holder?` reads it as the first run that `Holds` it), with that run's handler in
`context` no longer running; it found that run by the context, never by its scope. -/
theorem release_spec {ctx : Ctx} {context : ScopeOccurrenceId} {state : State} {fuel : Nat} {after : State}
    (ran : Feature.Compensation.release ctx context state fuel = .ok after) :
    ∃ less owner, fuel = less + 1 ∧ state.slots.compensation.holder? context = some owner ∧
      Feature.Compensation.advance ctx owner.scope owner.trigger
        ((state.leaveScope ctx.positionLe context).unholdRun owner.key context) less = .ok after := by
  cases fuel with
  | zero => simp only [ExceptT.stM_eq, Feature.Compensation.release, reduceCtorEq] at ran
  | succ less =>
  simp only [Feature.Compensation.release, Feature.Compensation.leaveContext, Feature.Compensation.unhold] at ran
  split at ran
  · cases ran
  · rename_i owner found
    exact ⟨less, owner, rfl, found, ran⟩

/-- A run that leaving `context` ends (`Compensation.ending?`) is the run the running-context index finds holding
`context`, and holds nothing else pending or running. -/
theorem ending_found {ctx : Ctx} {context : ScopeOccurrenceId} {state : State} {owner : CompensationRun}
    (found : Feature.Compensation.ending? ctx context state = some owner) :
    state.slots.compensation.holder? context = some owner ∧ owner.pending = [] ∧
      ∀ entry ∈ owner.running, entry.1 = context := by
  unfold Feature.Compensation.ending? at found
  split at found
  · cases found
  · obtain ⟨first, ends⟩ := Option.filter_eq_some_iff.mp found
    simp only [Bool.and_eq_true, List.isEmpty_iff, List.filter_eq_nil_iff, bne_iff_ne, ne_eq, Decidable.not_not] at ends
    exact ⟨first, ends.1, ends.2⟩

theorem holdEnd_eq {ctx : Ctx} {context : ScopeOccurrenceId} {owner : CompensationRun} {state : State} :
    Feature.Compensation.holdEnd ctx context owner state = (state.leaveScope ctx.positionLe context).signal
      (.compensationReady owner.scope owner.trigger owner.joins.length) := by
  unfold Feature.Compensation.holdEnd
  rfl

theorem marked_eq (ctx : Ctx) (run : CompensationRun) :
    Feature.Compensation.marked ctx run = { run with readied := run.readied ++ Feature.Compensation.newlyReady ctx run } := by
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

/-- A run a trigger just took, of records with distinct completion numbers, has no join to ready: each of its joins
still waits for two or more of its records. -/
theorem newlyReady_fresh {ctx : Ctx} {trigger : OccurrenceName} {scope : ScopeOccurrenceId} {taken : List Compensable}
    {leave : Option OccurrenceId} {resume : Option Resume} (distinct : (taken.map (·.completion)).Nodup) :
    Feature.Compensation.newlyReady ctx
      { trigger, scope, pending := taken, leave, resume, joins := Feature.Compensation.joinsOf ctx taken } = [] := by
  unfold Feature.Compensation.newlyReady
  split
  · rfl
  · rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
    intro record inside joined
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at joined
    obtain ⟨⟨isJoin, -⟩, free⟩ := joined
    unfold Feature.Compensation.joinsOf at isJoin
    simp only [List.contains_iff_mem, List.mem_map, List.mem_filter, decide_eq_true_eq] at isJoin
    obtain ⟨other, ⟨otherIn, two⟩, same⟩ := isJoin
    obtain rfl := same_of_nodup_map distinct otherIn inside same
    obtain ⟨waited, waitedIn⟩ := List.exists_mem_of_length_pos (by omega : 0 < (taken.filter
      (Feature.Compensation.precedes ctx other ·)).length)
    rw [List.mem_filter] at waitedIn
    exact free waited (List.mem_append_left _ waitedIn.1) waitedIn.2

/-- `newlyReady` marks only the joins of pending records that no record the run holds blocks (#196 L1). -/
theorem newlyReady_unblocked {ctx : Ctx} {run : CompensationRun} {completion : Nat}
    (inside : completion ∈ Feature.Compensation.newlyReady ctx run) :
    ∃ record ∈ run.pending, record.completion = completion ∧
      (run.pending ++ run.running.map (·.2)).any (Feature.Compensation.precedes ctx record ·) = false := by
  unfold Feature.Compensation.newlyReady at inside
  split at inside
  · cases inside
  · obtain ⟨record, member, rfl⟩ := List.mem_map.mp inside
    obtain ⟨pending, free⟩ := List.mem_filter.mp member
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at free
    exact ⟨record, pending, rfl, free.2⟩

theorem unhold_eq (context : ScopeOccurrenceId) (owner : CompensationRun) (state : State) :
    Feature.Compensation.unhold context owner state = state.unholdRun owner.key context := by
  unfold Feature.Compensation.unhold
  rfl

theorem joinReady_eq (run : CompensationRun) (completion : Nat) :
    Feature.Compensation.joinReady run completion =
      .compensationReady run.scope run.trigger (run.joins.idxOf completion) := by
  unfold Feature.Compensation.joinReady
  rfl

/-- `Hooks.handlerCompleted` releases the handler's context, or, when that ends the run (`ending?`, DC30), leaves the
context, which the run keeps as running, and queues the run's end (`holdEnd`). -/
theorem handlerCompleted_spec {ctx : Ctx} {occurrence : Occurrence} {state after : State}
    (ran : Feature.Compensation.handlerCompleted ctx occurrence state = .ok after) :
    (∃ owner, Feature.Compensation.ending? ctx occurrence.scope state = some owner ∧
        after = Feature.Compensation.holdEnd ctx occurrence.scope owner state) ∨
      Feature.Compensation.release ctx occurrence.scope state (Feature.Compensation.runBound ctx occurrence.scope) = .ok after := by
  unfold Feature.Compensation.handlerCompleted at ran
  split at ran <;> try (cases ran; done)
  split at ran
  · next owner found => exact .inl ⟨owner, found, (Except.ok.inj ran).symm⟩
  · exact .inr ran

/-- The join `record` of `owner`, the run `trigger` started in `scope`, that `Signal.compensationReady` begins: pending
under its completion number, readied, and blocked by no pending or running handler of the run. -/
structure JoinReady (ctx : Ctx) (scope : ScopeOccurrenceId) (trigger : OccurrenceName) (state : State)
    (owner : CompensationRun) (record : Compensable) : Prop where
  found : state.slots.compensation.runs.find? (Feature.Compensation.isRun scope trigger) = some owner
  pending : owner.pending.find? (·.completion == record.completion) = some record
  readied : record.completion ∈ owner.readied
  unblocked : (owner.pending ++ owner.running.map (·.2)).any (Feature.Compensation.precedes ctx record ·) = false

/-- `Signal.compensationReady` changes nothing once the run `trigger` started in `scope` went; below the run's joins'
length it begins the readied join at `ordinal` (`JoinReady`) and moves it from pending and readied to running; at that
length it releases the one context the run holds and advances it, which ends it. -/
theorem ready_spec {ctx : Ctx} {scope : ScopeOccurrenceId} {trigger : OccurrenceName} {ordinal : Nat}
    {state after : State} (ran : Feature.Compensation.ready ctx scope trigger ordinal state = .ok after) :
    after = state ∨
      (∃ owner, state.slots.compensation.runs.find? (Feature.Compensation.isRun scope trigger) = some owner ∧
        ∃ context record, owner.running = [(context, record)] ∧
          Feature.Compensation.advance ctx scope trigger (Feature.Compensation.unhold context owner state)
            (Feature.Compensation.runBound ctx scope) = .ok after) ∨
      ∃ owner record, JoinReady ctx scope trigger state owner record ∧ ∃ began context,
        Feature.Compensation.beginHandler ctx owner.trigger scope state record (Feature.Compensation.runBound ctx scope) =
          .ok (began, context) ∧
        after = began.storeRun { owner with
            pending := owner.pending.filter (·.completion != record.completion)
            running := owner.running ++ [(context, record)]
            readied := owner.readied.filter (· != record.completion) } := by
  unfold Feature.Compensation.ready at ran
  split at ran
  · exact .inl (Except.ok.inj ran).symm
  · rename_i owner found
    rw [← find?_isRun_mk] at found
    split at ran
    · rename_i completion _
      split at ran
      · cases ran
      · rename_i record pending
        have same : record.completion = completion := by simpa only [beq_iff_eq] using List.find?_some pending
        subst same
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
              exact .inr (.inr ⟨owner, record, ⟨found, pending, by simpa only [List.contains_eq_mem,
                  Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not, Decidable.not_not] using readied, by simpa only [List.any_append,
                      List.any_map, Bool.or_eq_false_iff, List.any_eq_false, Bool.not_eq_true, Function.comp_apply,
                      Prod.forall, Bool.or_eq_true, List.any_eq_true, Prod.exists, not_or, not_exists, not_and] using unblocked⟩,
                result.1, result.2, began, rfl⟩)
    · split at ran
      · rename_i context record held
        exact .inr (.inl ⟨owner, found, context, record, held, ran⟩)
      · cases ran

/-- A readied join that a pending or running handler of its run still blocks fails its readiness work as an invariant
failure, never begun out of the order `HandlersInOrder` states. The law that no reachable state holds one is issue
#196's L1. -/
theorem ready_blocked {ctx : Ctx} {scope : ScopeOccurrenceId} {trigger : OccurrenceName} {ordinal : Nat} {state : State}
    {owner : CompensationRun} {completion : Nat} {record : Compensable}
    (found : state.slots.compensation.runs.find? (Feature.Compensation.isRun scope trigger) = some owner)
    (joined : owner.joins[ordinal]? = some completion)
    (pending : owner.pending.find? (·.completion == completion) = some record) (readied : completion ∈ owner.readied)
    (blocked : (owner.pending ++ owner.running.map (·.2)).any (Feature.Compensation.precedes ctx record ·) = true) :
    Feature.Compensation.ready ctx scope trigger ordinal state =
      .error (.semanticFailure .invariant "compensation-join-blocked") := by
  rw [find?_isRun_mk] at found
  simp only [Feature.Compensation.ready, found, joined, pending, List.elem_eq_mem, decide_eq_true readied, blocked,
    Bool.not_true, Bool.false_eq_true, ite_false, ite_true]

/-- A committed `Hooks.handlerEnded` released the handler's context when the handler failure policy is
`propagatesFromHandler` and the running-context index finds a run holding it (`Compensations.held`, read as the runs by
`held_any`), and changed nothing otherwise. -/
theorem handlerEnded_spec {ctx : Ctx} {occurrence : Occurrence} {state after : State}
    (ran : Feature.Compensation.handlerEnded ctx occurrence state = .ok after) :
    (ctx.program.options.compensationHandlerFailure = .propagatesFromHandler ∧
        state.slots.compensation.held occurrence.scope = true ∧
        Feature.Compensation.handlerCompleted ctx occurrence state = .ok after) ∨
      (¬ (ctx.program.options.compensationHandlerFailure = .propagatesFromHandler ∧
          state.slots.compensation.held occurrence.scope = true) ∧ after = state) := by
  unfold Feature.Compensation.handlerEnded at ran
  split at ran
  · rename_i policy
    split at ran
    · exact .inl ⟨policy, ‹_›, ran⟩
    · cases ran
      exact .inr ⟨fun ⟨_, held⟩ => ‹¬ _› held, rfl⟩
  all_goals cases ran
  all_goals exact .inr ⟨fun ⟨chosen, _⟩ => (by simp_all only [reduceCtorEq]), rfl⟩

/-- `Hooks.dropRuns` drops the runs whose scope occurrence lies in `scope`'s subtree and changes nothing else. -/
theorem dropWithin_spec (ctx : Ctx) (scope : ScopeOccurrenceId) (state : State) :
    Feature.Compensation.dropWithin ctx scope state = state.dropRuns (state.inside scope) := by
  unfold Feature.Compensation.dropWithin; rfl

/-- A throw in `scope` sees only `scope` itself unless `scope` stands: the walk outward starts from its entry. -/
theorem visibleScopes_mem {ctx : Ctx} {state : State} {scope x : ScopeOccurrenceId}
    (seen : x ∈ Feature.Compensation.visibleScopes ctx state scope) :
    x = scope ∨ ∃ entry ∈ state.scopes, entry.id = scope := by
  rcases found : state.scopeOf? scope with _ | entry
  · simp only [Feature.Compensation.visibleScopes, Feature.Compensation.visibleScopes.go, found,
      State.ScopeOccurrence.parent_eq, Option.bind_none, List.mem_cons, List.not_mem_nil, or_false] at seen
    exact .inl seen
  · exact .inr ⟨entry, (Laws.State.scopeOf?_some found).1, (Laws.State.scopeOf?_some found).2⟩

/-- Every scope occurrence a throw in `scope` sees lies in its process instance: it climbs only out of Event
Sub-Processes, whose scope occurrences call no instance. -/
theorem visibleScopes_linked {ctx : Ctx} {state : State} {scope at_ : ScopeOccurrenceId}
    (seen : at_ ∈ Feature.Compensation.visibleScopes ctx state scope) : InstanceLinked ctx.program state at_ scope := by
  unfold Feature.Compensation.visibleScopes at seen
  suffices climbs : ∀ fuel id, at_ ∈ Feature.Compensation.visibleScopes.go ctx state fuel id →
      InstanceLinked ctx.program state at_ id from climbs _ _ seen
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
      simp only [Bool.and_eq_true, Option.any_eq_true] at climbing
      obtain ⟨-, payload, scopeOf, -⟩ := climbing
      rcases elementOf : entry.element with _ | element
      · simp only [elementOf, Option.bind_none, reduceCtorEq] at scopeOf
      have uncalled : Uncalled ctx.program state entry :=
        .inr (.inl ⟨element, elementOf, by simp only [elementOf, Option.bind_some] at scopeOf; simp only [scopeOf,
            Option.isSome_some]⟩)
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
    (ran : Feature.Compensation.completed ctx occurrence state = .ok after) :
    ((Feature.Compensation.placement ctx occurrence state).all (·.1.isNone) ∧ after = state) ∨
      ∃ handler target inner outer, Feature.Compensation.placement ctx occurrence state = some (handler, target) ∧
        (inner ++ outer).Perm state.slots.compensation.retained ∧ outer.Sublist state.slots.compensation.retained ∧
        (∀ record ∈ inner, ∃ owned, Feature.Compensation.ownedScope? ctx occurrence state = some owned ∧ owned.id = record.scope) ∧
        (∀ record ∈ outer, ∀ owned, Feature.Compensation.ownedScope? ctx occurrence state = some owned → owned.id ≠ record.scope) ∧
        let grouped := (ctx.program.options.implicitCompensation == .everySubProcess ||
          ((ctx.program.element? occurrence.element).bind (·.envelope?)).any (·.multiInstance.isSome)) && !inner.isEmpty
        ((Retains true handler grouped none ∧ after = state.retain outer (inner.map fun record => { record with scope := target })) ∨
          ∃ record, Retains true handler grouped (some record) ∧ record.subject = occurrence.element ∧
            record.scope = target ∧ record.completion = state.takeCompletion.2 ∧
            record.occurrence = state.takeCompletion.1.keyOf occurrence ∧ record.children = inner.flatMap Feature.Compensation.keptRecords ∧
            after = state.takeCompletion.1.retain outer [record]) := by
  unfold Feature.Compensation.completed at ran
  split at ran
  · rename_i none
    cases ran
    exact .inl ⟨by simp [none], rfl⟩
  · rename_i handler target placed
    simp only [List.partition_eq_filter_filter] at ran
    split at ran
    · cases ran
      exact .inl ⟨by simp_all, rfl⟩
    refine .inr ⟨handler, target,
      (state.slots.compensation.retained.filter fun record =>
        (Feature.Compensation.ownedScope? ctx occurrence state).any (·.id == record.scope)).mergeSort
        (Feature.Compensation.retainedBefore ctx),
      state.slots.compensation.retained.filter fun record =>
        !(Feature.Compensation.ownedScope? ctx occurrence state).any (·.id == record.scope),
      placed, ((List.mergeSort_perm _ _).append_right _).trans (List.filter_append_perm _ _), List.filter_sublist,
      fun record inside => ?_, fun record outside owned found same => ?_, ?_⟩
    · have chosen := (List.mem_filter.mp ((List.mergeSort_perm _ _).mem_iff.mp inside)).2
      cases found : Feature.Compensation.ownedScope? ctx occurrence state with
      | none => simp only [found, Option.any_none, Bool.false_eq_true] at chosen
      | some owned => exact ⟨owned, rfl, by simpa only [found, Option.any_some, beq_iff_eq] using chosen⟩
    · have unchosen := (List.mem_filter.mp outside).2
      simp only [found, Option.any_some, same, BEq.rfl, Bool.not_true, Bool.false_eq_true] at unchosen
    · dsimp only at ran ⊢
      split at ran
      · rename_i plain
        cases ran
        exact .inl ⟨Retains.moved plain, rfl⟩
      · rename_i kept
        rcases issued : state.takeCompletion with ⟨issuedState, completion⟩
        simp only [issued] at ran
        cases ran
        refine .inr ⟨?record, ?retains, ?subject, ?scope, ?completion, ?occurrence, ?children, ?stored⟩
        case stored => rfl
        case retains => exact Retains.record kept rfl
        all_goals rfl

/-- A committed `Hooks.failCompensation` queued the instance's failure with the Error raised at `origin`, naming the
trigger of the run the running-context index finds holding the handler context (`Holds.of_holder?`) and the handler's
occurrence in that context, and changed nothing else. -/
theorem failCompensation_spec {ctx : Ctx} {handler : ScopeOccurrenceId} {code : String} {message : Option String}
    {origin : Origin} {state after : State}
    (ran : Feature.Compensation.failCompensation ctx handler code message origin state = .ok after) :
    ∃ owner context element activation role, state.slots.compensation.holder? handler = some owner ∧
      context ∈ state.scopes ∧ context.id = handler ∧ context.element = some element ∧
      after = state.signal (.endInstance .failed (some {
        code, message,
        occurrence := {
          processInstanceId := state.instanceOf origin.scope, element := origin.element, activation := origin.activation, role := .element },
        related := [("trigger", owner.trigger),
          ("handler", { processInstanceId := state.instanceOf handler, element, activation, role })] })) := by
  unfold Feature.Compensation.failCompensation at ran
  simp only [bind, Except.bind] at ran
  split at ran
  · rename_i context foundContext
    split at ran
    · rename_i owner foundRun
      split at ran
      · rename_i element elementOf
        repeat' split at ran
        all_goals cases ran
        all_goals exact ⟨owner, context, element, _, _, foundRun,
          (Laws.State.scopeOf?_some foundContext).1, (Laws.State.scopeOf?_some foundContext).2, elementOf, rfl⟩
      · cases ran
    · cases ran
  · cases ran

/-! ## Preservation

What the compensation hooks keep of an invariant: a completion retains its record, issuing a completion number, and a
handler's uncaught failure ends the instance failed, under the operations record `CompensationOps`
(`Kernel.Laws.Compensation.Rules`). -/

/-! ## Runs

The fuel induction over `Compensation.beginHandler`, `advance` and `release`, from the statements and the operations
record of `Kernel.Laws.Compensation.Runs`. A run's handlers begin in contexts entered afresh, so the contexts it holds
running are each a running context of the state it is stored in or no active Multi-Instance instance's scope occurrence,
which were all issued before (`RunsOps.slotsIssued`); a nested group's run never drops a run whose scope occurrence
stood, so the advancing run holds its earlier contexts still when it is stored. -/

/-- What `Compensation.advance` keeps at `fuel` (`Advanced`). -/
def AdvanceKeeps (inv : State → Prop) (settled : State → OccurrenceId → Prop) (ctx : Ctx) (fuel : Nat) : Prop :=
  ∀ scope trigger state after, inv state → scope ∈ state.scopes.map (·.id) →
    Feature.Compensation.advance ctx scope trigger state fuel = .ok after → Advanced inv settled scope state after

/-- What `Compensation.release` keeps at `fuel` of a context that stands. -/
def ReleaseKeeps (inv : State → Prop) (settled : State → OccurrenceId → Prop) (ctx : Ctx) (fuel : Nat) : Prop :=
  ∀ context state after, inv state → context ∈ state.scopes.map (·.id) →
    Feature.Compensation.release ctx context state fuel = .ok after → inv after ∧ Follows settled state after

/-- What `Compensation.beginHandler` keeps at `fuel` in a scope occurrence that stands (`Begun`), of a record a run
there holds pending. -/
def BeginKeeps (inv : State → Prop) (settled : State → OccurrenceId → Prop) (ctx : Ctx) (fuel : Nat) : Prop :=
  ∀ trigger scope state record after context, inv state → scope ∈ state.scopes.map (·.id) →
    (∃ run ∈ state.slots.compensation.runs, run.scope = scope ∧ run.trigger = trigger ∧ record ∈ run.pending) →
    Feature.Compensation.beginHandler ctx trigger scope state record fuel = .ok (after, context) →
      Begun inv settled scope state after context

/-- A group's nested run that ends releases its own context, which no run holds while the outer run's handlers begin. -/
theorem Ended.group {inv : State → Prop} {settled : State → OccurrenceId → Prop} {ctx : Ctx} {fuel : Nat}
    (releases : ReleaseKeeps inv settled ctx fuel) {state ended after : State} {scope : ScopeOccurrenceId}
    (done : Ended inv settled scope state ended) (stands : scope ∈ state.scopes.map (·.id))
    (ran : Feature.Compensation.release ctx scope ended fuel = .ok after) : Advanced inv settled scope state after := by
  have released := releases scope ended after done.1 (done.2.2.1 ▸ stands) ran
  refine ⟨released.1, done.2.1.trans released.2, fun unheld => ?_⟩
  cases fuel with
  | zero => simp only [ExceptT.stM_eq, Feature.Compensation.release, reduceCtorEq] at ran
  | succ fuel =>
    simp only [Feature.Compensation.release] at ran
    split at ran
    · cases ran
    · rename_i owner found
      obtain ⟨member, held⟩ := Holds.of_holder? found
      exact absurd held (unheld owner (done.2.2.2.1 owner member))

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
  have link := ((ops.fits state owner holds member).2.2 entry.id held).2 entry inside rfl
  obtain ⟨left, parentStands, issued, rest⟩ := ops.leave ctx.positionLe state entry owner.scope holds inside link
    ⟨owner, member, held⟩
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
      if key == owner.key then { record with running := record.running.filter (·.1 != context) } else record),
      ∃ candidate ∈ state.slots.compensation.runs, run =
        if candidate.key == owner.key then { candidate with running := candidate.running.filter (·.1 != context) }
        else candidate := fun run held => by
    rw [Laws.State.runList_unhold] at held
    obtain ⟨candidate, inState, rfl⟩ := List.mem_map.mp held
    exact ⟨candidate, inState, rfl⟩
  have mapped : ∀ run ∈ runList (state.slots.compensation.runMap.map fun key record =>
      if key == owner.key then { record with running := record.running.filter (·.1 != context) } else record),
      ∃ candidate ∈ state.slots.compensation.runs,
        (∀ context ∈ run.running.map (·.1), context ∈ candidate.running.map (·.1)) ∧
          (run ∈ state.slots.compensation.runs ∨ Fits settled state run ∧ Stands state run) :=
    fun run held => by
      obtain ⟨candidate, inState, rfl⟩ := unfolded run held
      refine ⟨candidate, inState, ?_⟩
      split
      · have fits := ops.fits _ candidate holds inState
        exact ⟨fun context running => (List.filter_sublist.map _).subset running, .inr ⟨⟨fits.1, fits.2.1,
          fun context running => fits.2.2 context ((List.filter_sublist.map _).subset running)⟩,
          ops.stands _ candidate holds inState⟩⟩
      · exact ⟨fun _ running => running, .inl inState⟩
  have shape : (state.slots.compensation.unholdContext owner.key context).runs = runList (state.slots.compensation.runMap.map
      fun key record => if key == owner.key then { record with running := record.running.filter (·.1 != context) } else record) := by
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
    (fun indexed => Laws.State.unholdContext_indexed indexed owner.key context)
    (fun counted => Laws.State.unholdContext_resumes counted owner.key context)
    (fun counted => Laws.State.unholdContext_triggers counted owner.key context)
    ((ops.tabled state holds).unhold owner.key context) (fun committed => committed.unhold owner.key context) (.same state (Laws.State.resumes_unholdContext ..))
  simp only [Feature.Compensation.unhold, Laws.State.unholdRun_eq]
  exact ⟨stored.1, .same stored.2 rfl (.refl _) rfl (.refl _)⟩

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
    (ops : RunsOps program inv settled) (signal : Nat → Signal)
    (shaped : ∀ completion, ∃ scope trigger ordinal, signal completion = .compensationReady scope trigger ordinal) :
    ∀ (completions : List Nat) {state : State}, inv state →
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
    exact ⟨kept, (Follows.same queued.2 shape.1 shape.2.1 (congrArg (·.multiInstances) shape.2.2)
      (ops.signalGrows _ _)).trans follows, scopes.trans shape.1, slots.trans shape.2.2⟩

/-- Queuing readiness signals after a state an advance reached keeps what the advance kept. -/
theorem Advanced.readies {inv : State → Prop} {settled : State → OccurrenceId → Prop} {program : Program}
    (ops : RunsOps program inv settled) (signal : Nat → Signal)
    (shaped : ∀ completion, ∃ scope trigger ordinal, signal completion = .compensationReady scope trigger ordinal)
    (completions : List Nat) {scope : ScopeOccurrenceId} {state stored : State}
    (advanced : Advanced inv settled scope state stored) :
    Advanced inv settled scope state
      (completions.foldl (fun current completion => current.signal (signal completion)) stored) := by
  obtain ⟨kept, follows, scopes, slots⟩ := readies_keep ops signal shaped completions advanced.1
  refine ⟨kept, advanced.2.1.trans follows, fun unheld => ⟨fun entry member => ?_, fun run member stood differs => ?_⟩⟩
  · rw [scopes]
    exact (advanced.2.2 unheld).1 entry member
  · rw [slots]
    exact (advanced.2.2 unheld).2 run member stood differs

/-- Leaving the context `context` of the run that leaving it ends (`Compensation.ending?`) and queuing that run's end
keeps `inv` and follows (`Compensation.holdEnd`, DC30). -/
theorem holdEnd_keeps {inv : State → Prop} {settled : State → OccurrenceId → Prop} {program : Program}
    (ops : RunsOps program inv settled) (ctx : Ctx) {context : ScopeOccurrenceId} {state : State} {owner : CompensationRun}
    (holds : inv state) (stands : context ∈ state.scopes.map (·.id))
    (found : Feature.Compensation.ending? ctx context state = some owner) :
    inv (Feature.Compensation.holdEnd ctx context owner state) ∧
      Follows settled state (Feature.Compensation.holdEnd ctx context owner state) := by
  obtain ⟨kept, -, follows⟩ := leftContext_keeps ops ctx holds stands (ending_found found).1
  have queued := ops.ready _ owner.scope owner.trigger owner.joins.length kept
  have shape := ops.signalled (state.leaveScope ctx.positionLe context)
    (.compensationReady owner.scope owner.trigger owner.joins.length)
  exact ⟨queued.1, follows.trans (.same queued.2 shape.1 shape.2.1 (congrArg (·.multiInstances) shape.2.2)
    (ops.signalGrows _ _))⟩

/-- A group's nested run that ends and whose end ends the run holding its context queues that run's end, which keeps
what an advance keeps: that run holds the context, so the nested run's scope occurrence is not unheld. -/
theorem Ended.holdEnd {inv : State → Prop} {settled : State → OccurrenceId → Prop} {program : Program}
    (ops : RunsOps program inv settled) {ctx : Ctx} {state ended : State} {scope : ScopeOccurrenceId}
    (done : Ended inv settled scope state ended) (stands : scope ∈ state.scopes.map (·.id)) {owner : CompensationRun}
    (found : Feature.Compensation.ending? ctx scope ended = some owner) :
    Advanced inv settled scope state (Feature.Compensation.holdEnd ctx scope owner ended) := by
  have kept := holdEnd_keeps ops ctx done.1 (done.2.2.1 ▸ stands) found
  refine ⟨kept.1, done.2.1.trans kept.2, fun unheld => ?_⟩
  obtain ⟨member, held⟩ := Holds.of_holder? (ending_found found).1
  exact absurd held (unheld owner (done.2.2.2.1 owner member))

theorem runs_keep {inv : State → Prop} {settled : State → OccurrenceId → Prop} {program : Program} (ops : RunsOps program inv settled) (ctx : Ctx) :
    ∀ fuel, AdvanceKeeps inv settled ctx fuel ∧ ReleaseKeeps inv settled ctx fuel ∧ BeginKeeps inv settled ctx fuel
  | 0 => ⟨fun _ _ _ _ _ _ ran => by simp only [ExceptT.stM_eq, Feature.Compensation.advance, reduceCtorEq] at ran,
    fun _ _ _ _ _ ran => by simp only [ExceptT.stM_eq, Feature.Compensation.release, reduceCtorEq] at ran,
    fun _ _ _ _ _ _ _ _ _ ran => by simp only [Feature.Compensation.beginHandler, reduceCtorEq] at ran⟩
  | fuel + 1 => by
    obtain ⟨advances, releases, begins⟩ := runs_keep ops ctx fuel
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
          erasedHeld erasedKept (Laws.State.removeRun_retained _ _) erasedIndexed erasedCounted erasedTriggered (·.remove _) _ (.removeRun _ _)
        have endedCancel := ended_cancel ops holds scope (state.slots.compensation.removeRun { scope, trigger })
          erasedHeld erasedKept (Laws.State.removeRun_retained _ _) erasedIndexed erasedCounted erasedTriggered (·.remove _) _ (.removeRun _ _)
        split at ran
        · simp only [Feature.Compensation.marked] at ran
          rcases resumed : run.resume with _ | (⟨occurrence, leave⟩ | ⟨element, at_, leave⟩ | context) <;>
            simp only [resumed] at ran <;> rcases left : run.leave with _ | cancelled <;> simp only [left] at ran
          · cases ran
            exact endedStore.done
          · cases ran
            exact (endedCancel _).done
          · cases ran
            exact endedStore.complete ops (fits.1 _ _ resumed) _ _ _ ⟨state, holds, run, member, resumed⟩
          · cases ran
            exact (endedCancel _).complete ops (fits.1 _ _ resumed) _ _ _ ⟨state, holds, run, member, resumed⟩
          · cases ran
            exact endedStore.queue ops
              (ops.occur _ _ _ _ _ _ endedStore.1 (held_pending holds member resumed)
                ⟨state, holds, .of_same rfl rfl (.of_eq rfl), fun _ inside => inside, fun _ inside => inside, run, member,
                  resumed⟩)
          · cases ran
            exact (endedCancel _).queue ops
              (ops.occur _ _ _ _ _ _ (endedCancel _).1 (held_pending holds member resumed)
                ⟨state, holds, by refine .trans ?_ (ops.signalGrows _ (.cancel cancelled)); exact .of_same rfl rfl (.of_eq rfl),
                  fun _ inside => by rw [(ops.signalled _ _).1] at inside; exact inside,
                  fun _ inside => by rw [(ops.signalled _ _).2.2] at inside; exact inside, run, member,
                  resumed⟩)
          · obtain rfl := (fits.2.1 _ resumed).trans own
            split at ran <;> try (cases ran; done)
            split at ran
            · next owner ends => cases ran; exact endedStore.holdEnd ops stands ends
            · exact endedStore.group releases stands ran
          · obtain rfl := (fits.2.1 _ resumed).trans own
            split at ran <;> try (cases ran; done)
            split at ran
            · next owner ends => cases ran; exact (endedCancel _).holdEnd ops stands ends
            · exact (endedCancel _).group releases stands ran
        · split at ran
          · cases ran
          · split at ran
            · cases ran
            · rename_i started folded
              cases ran
              have kept := foldlM_keeps (fun (now : State × List (ScopeOccurrenceId × Compensable)) =>
                  inv now.1 ∧ Follows settled state now.1 ∧ (∀ entry ∈ state.scopes, entry ∈ now.1.scopes) ∧
                    (∀ context ∈ now.2.map (·.1), (¬ Laws.State.ScopeIssued state context ∧ Laws.State.ScopeIssued now.1 context) ∧
                      ∀ entry ∈ now.1.scopes, entry.id = context → entry.parent = some scope) ∧
                    (∀ other ∈ state.slots.compensation.runs, other.scope ∈ state.scopes.map (·.id) →
                      other ∈ now.1.slots.compensation.runs) ∧ ∀ pair ∈ now.2, pair.2 ∈ run.pending) _ _ _ _
                (fun now record next inOrdered holdsNow began => by
                  split at began
                  · cases began
                  · rename_i begun beganNow
                    cases began
                    obtain ⟨nowHolds, nowFollows, nowKept, rest⟩ := holdsNow
                    obtain ⟨nowPlaced, nowRuns, nowPending⟩ := rest
                    have pendingOf : record ∈ run.pending := by
                      simp only [List.mem_mergeSort, List.partition_eq_filter_filter, List.mem_filter] at inOrdered
                      exact inOrdered.1
                    obtain ⟨keptBegun, followsBegun, keptAll, rest⟩ := begins _ _ _ _ begun.1 begun.2 nowHolds
                      (List.mem_map.mpr ((List.mem_map.mp (stands)).imp fun _ found =>
                        ⟨nowKept _ found.1, found.2⟩)) ⟨run, nowRuns run member (own ▸ stands), own, rfl, pendingOf⟩ beganNow
                    obtain ⟨bounds, placed, runsBegun⟩ := rest
                    refine ⟨keptBegun, nowFollows.trans followsBegun, fun entry member => keptAll entry (nowKept entry member),
                      fun context running => ?_, fun other member stood => runsBegun other (nowRuns other member stood)
                        (List.mem_map.mpr ((List.mem_map.mp stood).imp fun _ found => ⟨nowKept _ found.1, found.2⟩)),
                      fun pair inside => by
                        rcases List.mem_append.mp inside with old | here
                        · exact nowPending pair old
                        · rw [List.mem_singleton.mp here]; exact pendingOf⟩
                    simp only [List.map_append, List.mem_append, List.map_cons, List.map_nil, List.mem_singleton] at running
                    rcases running with old | rfl
                    · obtain ⟨oldBounds, oldPlaced⟩ := nowPlaced context old
                      refine ⟨⟨oldBounds.1, followsBegun.grows.issued oldBounds.2⟩, fun entry member named => ?_⟩
                      rcases followsBegun.2.1 entry member with inside | fresh
                      · exact oldPlaced entry inside named
                      · exact absurd oldBounds.2 (named ▸ fresh)
                    · exact ⟨⟨fun issued => bounds.1 (nowFollows.grows.issued issued), bounds.2⟩, placed⟩)
                ⟨holds, .refl _, fun _ member => member, fun _ running => by simp only [List.map_nil, List.not_mem_nil] at running,
                  fun _ member _ => member, fun _ none => by simp only [List.not_mem_nil] at none⟩ folded
              obtain ⟨keptHolds, keptFollows, keptScopes, rest⟩ := kept
              obtain ⟨keptPlaced, keptRuns, keptPending⟩ := rest
              refine (Advanced.readies ops _ (fun _ => ⟨_, _, _, rfl⟩) _ ?_)
              refine ⟨(ops.store started.1 _ _ keptHolds ?fit ?contexts ?resumes ?stored
                  (fun indexed => Laws.State.putRun_indexed indexed _) (fun counted => Laws.State.putRun_resumes counted _)
                  (fun counted => Laws.State.putRun_triggers counted _) ?tabled (·.put _) (.putRun _ _)).1, keptFollows.trans
                (.same (ops.store started.1 _ _ keptHolds ?fit ?contexts ?resumes ?stored
                  (fun indexed => Laws.State.putRun_indexed indexed _) (fun counted => Laws.State.putRun_resumes counted _)
                  (fun counted => Laws.State.putRun_triggers counted _) ?tabled (·.put _) (.putRun _ _)).2 rfl (.refl _) rfl
                  (.refl _)), fun _ =>
                ⟨fun entry member =>
                keptScopes entry member, fun other member stood differs =>
                  Laws.State.mem_putRun_old (keptRuns other member stood) (Laws.State.key_ne_of_scope (own ▸ differs))⟩⟩
              case fit =>
                intro other member
                rcases Laws.State.mem_putRun_or member with old | new
                · exact .inl old
                · rw [new]
                  have scopeStands : scope ∈ started.1.scopes.map (·.id) :=
                    List.mem_map.mpr ((List.mem_map.mp stands).imp fun _ found => ⟨keptScopes _ found.1, found.2⟩)
                  refine .inr ⟨⟨fun occurrence leave resumes => keptFollows.2.2.1 _ (fits.1 occurrence leave resumes),
                    fits.2.1, fun context running => ?_⟩,
                    ⟨by show run.scope ∈ _; rw [own]; exact scopeStands,
                      (ops.stands started.1 run keptHolds (keptRuns run (List.mem_of_find?_eq_some found) (own ▸ stands))).2⟩⟩
                  simp only [List.map_append, List.mem_append] at running
                  rcases running with old | started
                  · obtain ⟨oldBelow, oldPlaced⟩ := fits.2.2 context old
                    refine ⟨keptFollows.grows.issued oldBelow, fun entry member named => ?_⟩
                    rcases keptFollows.2.1 entry member with inside | fresh
                    · exact oldPlaced entry inside named
                    · exact absurd oldBelow (named ▸ fresh)
                  · exact ⟨(keptPlaced context started).1.2, own ▸ (keptPlaced context started).2⟩
              case tabled =>
                have tabled := ops.tabled started.1 keptHolds
                have stood := keptRuns run member (own ▸ stands)
                refine tabled.put (fun record waiting => ?_) (fun held running => ?_) (tabled.leaves run stood)
                · simp only [List.partition_eq_filter_filter, List.mem_filter] at waiting
                  exact tabled.pending run stood record waiting.1
                · rcases List.mem_append.mp running with old | begun
                  · exact tabled.running run stood held old
                  · exact tabled.pending run stood held.2 (keptPending held begun)
              case contexts =>
                intro other inside context running
                rcases Laws.State.mem_putRun_or inside with old | new
                · exact .inl ⟨other, old, running⟩
                · rw [new] at running
                  simp only [List.map_append, List.mem_append] at running
                  rcases running with old | started
                  · exact .inl ⟨run, keptRuns run member (own ▸ stands), old⟩
                  · refine .inr fun body inside active => ?_
                    have below := ops.slotsIssued state holds body (keptFollows.2.2.2.1 body inside) context active
                    exact (keptPlaced context started).1.1 below
              case resumes =>
                exact putRun_pending keptHolds (fun _ old => old)
                  fun _ _ _ resumed => held_pending holds member resumed
              case stored =>
                refine .held (fun _ member => by simpa only [Laws.State.putRun_retained] using member) fun other inside => ?_
                rcases Laws.State.mem_putRun_or inside with old | new
                · exact ⟨other, old, rfl, rfl, fun _ => id⟩
                · rw [new]
                  refine ⟨run, keptRuns run member (own ▸ stands), rfl, rfl, fun record waiting => ?_⟩
                  simp only [List.partition_eq_filter_filter, List.mem_filter] at waiting
                  exact waiting.1
      · cases ran
    · intro context state after holds stands ran
      simp only [Feature.Compensation.release] at ran
      split at ran
      · cases ran
      · rename_i owner found
        obtain ⟨stored, parentStands, leftFollows⟩ := leaveContext_keeps ops ctx holds stands found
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
          obtain ⟨link, issuedNext, scopesEq, slotsEq⟩ := ops.entered state record.subject scope record.snapshot.toList
          obtain ⟨⟨unissued, issuedAfter, -⟩, table⟩ := ops.fresh state record.subject scope record.snapshot.toList holds stands
          have tabled := (ops.tabled state holds).pending owner owned record pending
          have keys := begunChildren_keys (Laws.State.KeyTabled (state.enterScope record.subject scope record.snapshot.toList none).1)
            record (state.enterScope record.subject scope record.snapshot.toList none).2
            fun child inside => Laws.State.KeyTabled.grow table (tabled.2.2 child inside)
          have childrenTabled : ∀ child ∈ Feature.Compensation.begunChildren record (state.enterScope record.subject scope record.snapshot.toList none).2,
              Laws.State.RecordTabled (state.enterScope record.subject scope record.snapshot.toList none).1 child :=
            fun child inside => ⟨begunChildren_scope record _ child inside ▸ issuedAfter, keys child inside⟩
          have subject : Laws.Flow.RecordAnchor state record.subject scope := ⟨owner, owned, own, record, pending, .inl rfl⟩
          have entering := follows record.subject subject
          have enter := ops.enter state record.subject scope record.snapshot.toList holds stands subject
          have children := entered_children ops owned own pending record.subject record.snapshot.toList
            (begunChildren_elements record (state.enterScope record.subject scope record.snapshot.toList none).2)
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
          let withRun := fun pending => { entered with
            slots := { entered.slots with compensation := (entered.slots.compensation.putRun
              (.mk trigger key pending [] none (some (.group key)) (Feature.Compensation.joinsOf ctx pending) [])) }
            reporting := entered.reachReported (entered.slots.compensation.putReach
              (.mk trigger key pending [] none (some (.group key)) (Feature.Compensation.joinsOf ctx pending) [])) }
          have stored : ∀ pending, (∀ record ∈ pending, RecordFrom program entered record key) →
              (∀ record ∈ pending, Laws.State.RecordTabled entered record) →
              inv (withRun pending) ∧ ∀ id, settled entered id → settled (withRun pending) id :=
            fun pending from_ tabledPending => by
              refine ops.store entered _ _ enter.1 (fun run member => ?_) (fun run member context running => ?_)
                (putRun_pending enter.1 (fun _ old => old) fun _ _ _ same => by cases same)
                (StoredFrom.put (.held (fun _ member => member) fun run member => ⟨run, member, rfl, rfl, fun _ => id⟩)
                  from_ fun _ same => .inl ⟨_, (Option.some.inj same).symm⟩)
                (fun indexed => Laws.State.putRun_indexed indexed _) (fun counted => Laws.State.putRun_resumes counted _)
                  (fun counted => Laws.State.putRun_triggers counted _)
                ((ops.tabled entered enter.1).put tabledPending (fun _ none => by cases none) fun _ none => by cases none)
                (·.put _) (.putRun _ _)
              · rcases Laws.State.mem_putRun_or member with old | new
                · exact .inl old
                · rw [new]
                  refine .inr ⟨⟨fun _ _ same => ?_, fun _ same => ?_, fun _ running => ?_⟩,
                    ⟨List.mem_map.mpr ⟨_, (scopes _).mpr (.inr rfl), rfl⟩, fun _ held => by
                      simp [Laws.State.suspended?_group] at held,
                      triggered ▸ (ops.stands entered owner enter.1 (slotsEq ▸ owned)).2.2⟩⟩
                  · cases same
                  · cases same
                    rfl
                  · simp only [List.map_nil, List.not_mem_nil] at running
              · rcases Laws.State.mem_putRun_or member with old | new
                · exact .inl ⟨run, old, running⟩
                · rw [new] at running
                  simp only [List.map_nil, List.not_mem_nil] at running
          have standsNested : key ∈ entered.scopes.map (·.id) := List.mem_map.mpr ⟨_, (scopes _).mpr (.inr rfl), rfl⟩
          rw [Laws.State.storeRun_eq] at nested
          obtain ⟨nestedHolds, nestedFollows, keeps⟩ := advances _ _ _ _ (stored _ children childrenTabled).1 standsNested nested
          have unheld : ∀ pending, Unheld (withRun pending) key := fun _ run member running => by
            rcases Laws.State.mem_putRun_or member with old | new
            · exact unissued ((ops.fits state run holds (slotsEq ▸ old)).2.2 _ running).1
            · rw [new] at running
              simp only [List.map_nil, List.not_mem_nil] at running
          obtain ⟨keepsScopes, keepsRuns⟩ := keeps (unheld _)
          refine ⟨nestedHolds, entering.trans ((Follows.same (stored _ children childrenTabled).2 rfl (.refl _) rfl (.refl _)).trans nestedFollows),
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
          · cases ran
            rw [Laws.State.retain_eq]
            have anchor : Laws.Flow.RecordAnchor state handler scope := ⟨owner, owned, own, record, pending, .inr handlerOf⟩
            obtain ⟨⟨-, issuedAfter, -⟩, table⟩ := ops.fresh state handler scope record.snapshot.toList holds stands
            have tabled := (ops.tabled state holds).pending owner owned record pending
            have keys := begunChildren_keys (Laws.State.KeyTabled (state.enterScope handler scope record.snapshot.toList none).1)
              record (state.enterScope handler scope record.snapshot.toList none).2
              fun child inside => Laws.State.KeyTabled.grow table (tabled.2.2 child inside)
            have enteredTabled := ops.tabled _ (ops.enter state handler scope record.snapshot.toList holds stands anchor).1
            refine handler_keeps ops holds stands handler anchor (let entered := state.enterScope handler scope record.snapshot.toList none
              let children := Feature.Compensation.begunChildren record entered.2; let before := entered.1.slots.compensation
              { before with retained := before.retained ++ children, touchedRetained := min before.retained.length before.touchedRetained + children.length }) rfl
              ⟨fun child member => ?_, fun run member =>
                ⟨fun record pending => .inl (.pending member pending), fun _ same => .inl ⟨run, member, same⟩⟩⟩ id id id
              (enteredTabled.retain (fun child member => ?_) _) (·.retain (.refl _) _) (.same _ rfl)
            · rcases List.mem_append.mp member with old | new
              · exact .inl (.retained old)
              · rw [begunChildren_scope record _ child new]
                exact entered_children ops owned own pending handler record.snapshot.toList
                  (begunChildren_elements record _) _ new
            · rcases List.mem_append.mp member with old | new
              · exact enteredTabled.retained child old
              · exact ⟨begunChildren_scope record _ child new ▸ issuedAfter, keys child new⟩

end Kernel.Laws.Compensation
