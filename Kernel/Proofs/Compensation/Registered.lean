module

public import Kernel.Laws.Registry
public import Kernel.Proofs.Step
public import Kernel.Proofs.Compensation.Hooks
public import Kernel.Proofs.Compensation.Raise
public import Kernel.Proofs.Compensation.Readied

/-! # Proofs: the Compensation and Transaction lane under the registered hooks

The compensation hooks keep `WellFormed` with the lane relation `Formed` beside it (`compensationKeeps_formed`), each
hook's result proved from what `Laws.Compensation` says it does and from the operations' fuel induction
(`completed_formed` to `failCompensation_formed`, `Kernel.Proofs.Compensation.Hooks`), so the registered hooks keep both through every
committed input, at a start and in a population run (`RegisteredFormed`, `registered_commits`). A trigger takes out
once (`registered_takesOutOnce`) and handlers start in order (`registered_handlersInOrder`), and both apply to every
compensation `Step` performs, each a `FreshCall` (`registered_dequeued`). The registered hooks register a raise
(`raiseRegistered`), so Cancel propagation and handler failure hold of them (`registered_cancelCompensatesFirst`,
`registered_handlerFailure`). This is the lane's one module that imports the registry's Laws module, since it composes
the registered hooks, and so stays in every feature's rebuild cone (guard 15). Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Proofs.Compensation

open Kernel
open Kernel.Laws.State (WellFormed scopeIds Counted Untriggered)
open Kernel.Laws.Compensation (Advances BeginsEach ClaimsApart FirstOf Holds Keyed Ready TakesOut claimed)
open Kernel.Proofs.Cancellation (featureOps_frame multiInstanceOps_alongside)
open Kernel.Proofs.Frame (phases_alongside)

/-! ## Each hook's result -/

/-- A release from a well-formed state that keeps the lane relation ends in one that keeps it. -/
theorem released_formed (hooks : Hooks) {ctx : Ctx}
    {context : ScopeOccurrenceId} {s t : State} {fuel : Nat}
    (before : WellFormed ctx.program s) (formed : Formed (DependsIn hooks footprintReads footprintWrites ctx.program) s)
    (stands : context ∈ scopeIds s) (after : WellFormed ctx.program t)
    (ran : Feature.Compensation.release ctx context s fuel = .ok t) :
    Formed (DependsIn hooks footprintReads footprintWrites ctx.program) t := by
  obtain ⟨less, _, rfl, _⟩ := Laws.Compensation.release_spec ran
  have post := (runs_form (precedes_dependsIn hooks ctx) (less + 1)).2.1 _ _ _
    (tame_of before formed.retained formed.keyed formed.recordsKeyed formed.children) formed.readied stands (freeRuns_of_formed formed)
    ran
  exact formed_of formed post.tame.retained post.tame.keyed (apart_of_counts post.counted formed.completions) post.runs
    (triggers_moved before (.refl s) after post.moves formed.triggers formed.ungrouped before.covered.runTriggers) post.tame.recordsKeyed post.tame.children

/-- A handler's completion keeps the lane relation, also when it defers the end of the run it ends (DC30): the context
is left while its run still holds it as running, so the run is not ended until `Signal.compensationReady`. -/
theorem handlerCompleted_formed (hooks : Hooks) {ctx : Ctx}
    {occurrence : Occurrence}
    {s t : State} (before : WellFormed ctx.program s)
    (formed : Formed (DependsIn hooks footprintReads footprintWrites ctx.program) s)
    (stands : Laws.Step.ScopeStands s occurrence.scope) (after : WellFormed ctx.program t)
    (ran : Feature.Compensation.handlerCompleted ctx occurrence s = .ok t) :
    Formed (DependsIn hooks footprintReads footprintWrites ctx.program) t := by
  rcases Laws.Compensation.handlerCompleted_spec ran with ⟨owner, _, rfl⟩ | released
  · have tame := tame_left (le := ctx.positionLe)
      (tame_of before formed.retained formed.keyed formed.recordsKeyed formed.children) occurrence.scope
    have quieted : Quieted (s.leaveScope ctx.positionLe occurrence.scope)
        (Feature.Compensation.holdEnd ctx occurrence.scope owner s) :=
      .inr ⟨_, ⟨fun _ _ _ _ _ same => Signal.noConfusion same, fun _ _ same => Signal.noConfusion same⟩,
        Laws.Compensation.holdEnd_eq⟩
    have moves := (moves_left before.distinct.scopesKeyed occurrence.scope).trans quieted.moves
    have post := quieted.tame tame
    exact formed_of formed post.retained post.keyed
      (apart_of_counts (fun n => by rw [quieted.slots]; exact counted_left s occurrence.scope n) formed.completions)
      (fun run inside => .inl ((left_runs s occurrence.scope).subset (by rw [quieted.slots] at inside; exact inside)))
      (triggers_moved before (.refl s) after moves formed.triggers formed.ungrouped before.covered.runTriggers) post.recordsKeyed post.children
  · exact released_formed hooks before formed (List.mem_map.mpr stands) after released

/-- A readiness unit keeps the lane relation: a join's begins the join alone (`joined_formed`), the run's end is the
advance a release would have run (DC30). -/
theorem ready_formed (hooks : Hooks) {ctx : Ctx}
    {scope : ScopeOccurrenceId} {trigger : OccurrenceName} {ordinal : Nat}
    {s t : State} (before : WellFormed ctx.program s)
    (formed : Formed (DependsIn hooks footprintReads footprintWrites ctx.program) s)
    (stands : Laws.Step.ScopeStands s scope) (after : WellFormed ctx.program t)
    (ran : Feature.Compensation.ready ctx scope trigger ordinal s = .ok t) :
    Formed (DependsIn hooks footprintReads footprintWrites ctx.program) t := by
  have tame := tame_of before formed.retained formed.keyed formed.recordsKeyed formed.children
  rcases Laws.Compensation.ready_spec ran with rfl | ⟨owner, found, ended⟩ | ⟨owner, _, more⟩
  · exact formed
  · obtain ⟨context, _, _, advanced⟩ := ended
    obtain ⟨rfl, rfl⟩ := (Laws.Compensation.isRun_iff scope trigger owner).1 (List.find?_some found)
    rw [Laws.Compensation.unhold_eq, unholdRun_stored, unhold_mapped] at advanced
    have post := mapped_formed (u := s) ((runs_form (precedes_dependsIn hooks ctx) _).1) tame formed.readied
      (.refl s) (fun _ => Nat.le_refl _) (.refl _) (List.mem_map.mpr stands) (freeRuns_of_formed formed) advanced
    exact formed_of formed post.tame.retained post.tame.keyed (apart_of_counts post.counted formed.completions) post.runs
      (triggers_moved before (.refl s) after post.moves formed.triggers formed.ungrouped before.covered.runTriggers) post.tame.recordsKeyed post.tame.children
  · obtain ⟨_, join, begins⟩ := more
    obtain ⟨_, _, begun, rfl⟩ := begins
    have post := (joined_formed (precedes_dependsIn hooks ctx) formed tame (List.mem_map.mpr stands) join
      begun).release
    exact formed_of formed post.tame.retained post.tame.keyed (apart_of_counts post.counted formed.completions) post.runs
      (triggers_moved before (.refl s) after post.moves formed.triggers formed.ungrouped before.covered.runTriggers) post.tame.recordsKeyed post.tame.children

theorem handlerEnded_formed (hooks : Hooks) {ctx : Ctx}
    {occurrence : Occurrence}
    {s t : State} (before : WellFormed ctx.program s)
    (formed : Formed (DependsIn hooks footprintReads footprintWrites ctx.program) s)
    (stands : Laws.Step.ScopeStands s occurrence.scope) (after : WellFormed ctx.program t)
    (ran : Feature.Compensation.handlerEnded ctx occurrence s = .ok t) :
    Formed (DependsIn hooks footprintReads footprintWrites ctx.program) t := by
  rcases Laws.Compensation.handlerEnded_spec ran with ⟨_, _, completed⟩ | ⟨_, rfl⟩
  · exact handlerCompleted_formed hooks before formed stands after completed
  · exact formed

theorem dropWithin_formed (hooks : Hooks) {ctx : Ctx} {scope : ScopeOccurrenceId} {s : State}
    (before : WellFormed ctx.program s) (formed : Formed (DependsIn hooks footprintReads footprintWrites ctx.program) s)
    (after : WellFormed ctx.program (Feature.Compensation.dropWithin ctx scope s)) :
    Formed (DependsIn hooks footprintReads footprintWrites ctx.program) (Feature.Compensation.dropWithin ctx scope s) := by
  have fewer : (runList (s.slots.compensation.runMap.filter fun key _ => !(s.inside scope).contains key.scope)).Sublist
      s.slots.compensation.runs := by
    rw [Laws.State.runList_filter]; simp only [Laws.State.key_scope]; exact List.filter_sublist
  let dropped := s.slots.compensation.dropScopes (s.inside scope)
  let reporting := s.reachReported (s.slots.compensation.dropReach (s.inside scope))
  have tame := tame_fewer (holders := dropped.holders) (resumes := dropped.resumes) (triggers := dropped.triggers)
    (reporting := reporting) (tame_of before formed.retained formed.keyed formed.recordsKeyed formed.children) fewer
  have moves := moves_fewer (holders := dropped.holders) (resumes := dropped.resumes) (triggers := dropped.triggers)
    (reporting := reporting) s fewer
  rw [Laws.Compensation.dropWithin_spec, dropRuns_stored, Laws.State.dropScopes_eq] at after ⊢
  exact formed_of formed tame.retained tame.keyed
    (apart_of_counts (counted_fewer (holders := dropped.holders) (resumes := dropped.resumes) (triggers := dropped.triggers)
      (reporting := reporting) s fewer) formed.completions)
    (fun run inside => .inl (fewer.subset inside)) (triggers_moved before (.refl s) after moves formed.triggers formed.ungrouped before.covered.runTriggers)
    tame.recordsKeyed tame.children

theorem failCompensation_formed (hooks : Hooks) {ctx : Ctx} {handler : ScopeOccurrenceId} {code : String}
    {message : Option String} {origin : Origin} {s t : State}
    (formed : Formed (DependsIn hooks footprintReads footprintWrites ctx.program) s)
    (ran : Feature.Compensation.failCompensation ctx handler code message origin s = .ok t) :
    Formed (DependsIn hooks footprintReads footprintWrites ctx.program) t := by
  obtain ⟨_, _, _, rest⟩ := Laws.Compensation.failCompensation_spec ran
  obtain ⟨_, rest⟩ := rest
  obtain ⟨_, rest⟩ := rest
  obtain rfl := rest.2.2.2.2
  exact formed.signal _

/-- Retaining other records in place of `s`'s, the issue table grown by `table`, moves nothing else. -/
theorem moves_retained (s : State) {next : Nat} {issued : TreeMap Issue ClaimSlot compare}
    (table : Laws.State.TableGrows s { s with issueNext := next, issued }) (retained : Records Compensable)
    (marked : Records Unit) {index : RetainedIndex} :
    Moves s (stored { s with issueNext := next, issued }
      { s.slots.compensation with retained, touchedRetained := marked, retainedIn := index }) :=
  ⟨.of_same rfl rfl table, fun _ inside => .inl inside, rfl, rfl, ⟨[], by simp [stored, Laws.State.allSignals], by simp⟩,
    fun _ => Nat.le_refl _, fun run inside => ⟨run, inside, rfl⟩, fun _ inside => .inl inside, table⟩

/-- Taking `inner` out of keyed records and adding `added` under fresh positions leaves the records `old` held but
`inner`, with `added` beside them. -/
theorem retained_perm {old : Records Compensable} (keyed : Laws.State.Keyed.KeyedOn (·.completion) old)
    {inner added : List Compensable} (inside : ∀ record ∈ inner, record ∈ old.values) (distinct : inner.Nodup)
    (addedApart : (added.map (·.completion)).Nodup)
    (fresh : ∀ other ∈ old.values, other ∉ inner → ∀ new ∈ added, other.completion ≠ new.completion) :
    ∃ rest : List Compensable, old.values.Perm (rest ++ inner) ∧
      ((old.without (inner.map (·.completion))).adding (·.completion) id added).values.Perm (rest ++ added) := by
  classical
  have oldApart : old.values.Nodup := by
    rw [Laws.State.Keyed.values_eq]; exact Laws.State.Keyed.nodup_of_map (Laws.State.Keyed.values_nodup keyed)
  have kept := Laws.Compensation.mem_without_keyed keyed inside (keys := inner.map (·.completion)) fun _ => List.mem_map
  have withoutKeyed := (without_sub old (inner.map (·.completion))).keyed keyed
  have mem : ∀ record, record ∈ ((old.without (inner.map (·.completion))).adding (·.completion) id added).values ↔
      (record ∈ old.values ∧ record ∉ inner) ∨ record ∈ added := fun record => by
    rw [mem_adding_free withoutKeyed addedApart fun other member new added' =>
      fresh other ((kept other).1 member).1 ((kept other).1 member).2 new added', kept]
  refine ⟨old.values.filter fun record => decide (record ∉ inner), ?_, ?_⟩
  · refine (List.filter_append_perm (fun record => decide (record ∉ inner)) old.values).symm.trans
      (List.Perm.append_left _ ((List.perm_ext_iff_of_nodup (oldApart.filter _) distinct).mpr fun record => ?_))
    simp only [List.mem_filter, decide_not, Bool.not_not, decide_eq_true_eq]
    exact ⟨fun member => member.2, fun member => ⟨inside record member, member⟩⟩
  · have newApart : ((old.without (inner.map (·.completion))).adding (·.completion) id added).values.Nodup := by
      rw [Laws.State.Keyed.values_eq]
      exact Laws.State.Keyed.nodup_of_map (Laws.State.Keyed.values_nodup (adding_keyed withoutKeyed added))
    refine (List.perm_ext_iff_of_nodup newApart (List.nodup_append.mpr ⟨oldApart.filter _, Laws.State.Keyed.nodup_of_map addedApart,
      fun a member b added' same => ?_⟩)).mpr fun record => ?_
    · rw [List.mem_filter, decide_eq_true_eq] at member
      exact fresh a member.1 member.2 b added' (congrArg (·.completion) same)
    · rw [mem, List.mem_append, List.mem_filter, decide_eq_true_eq]

theorem completed_formed (hooks : Hooks) {ctx : Ctx} {occurrence : Occurrence} {s t : State}
    (before : WellFormed ctx.program s) (formed : Formed (DependsIn hooks footprintReads footprintWrites ctx.program) s)
    (member : occurrence ∈ s.occurrences) (after : WellFormed ctx.program t)
    (ran : Feature.Compensation.completed ctx occurrence s = .ok t) :
    Formed (DependsIn hooks footprintReads footprintWrites ctx.program) t := by
  rcases Laws.Compensation.completed_spec before.retainedIn ran with ⟨_, rfl⟩ | ⟨handler, target, inner, rest⟩
  · exact formed
  obtain ⟨placed, perm, chosen, retains⟩ := rest
  have standing : target ∈ scopeIds s := by
    rcases Laws.Compensation.placement_target placed with rfl | ⟨entry, inside, _, link⟩
    · exact before.owned.occurrenceScopes occurrence member
    · obtain ⟨_, depth⟩ := (before.rooted.2.2 entry inside).depth
      obtain ⟨_, _, up⟩ := depth.parent before inside link
      exact up.present before
  have keyed : Laws.State.Keyed.KeyedOn (·.completion) s.slots.compensation.retained := formed.recordsKeyed.1
  have inside : ∀ record ∈ inner, record ∈ s.slots.compensation.retained.values := fun record held =>
    ((chosen record).1 held).1
  have innerApart : (inner.map (·.completion)).Nodup := by
    refine (perm.map _).nodup_iff.mpr ?_
    rw [Laws.State.Keyed.values_eq]
    exact (Laws.State.Keyed.values_nodup keyed).sublist (List.filter_sublist.map _)
  have heldCount : ∀ n, (completionsIn s.slots.compensation.retained.values).count n ≤
      (completions s.slots.compensation).count n := fun n => by
    rw [count_completions]; exact Nat.le_add_right _ _
  rcases retains with ⟨_, rfl⟩ | ⟨record, _, more⟩
  · obtain ⟨rest, old, new⟩ := retained_perm keyed inside (Laws.State.Keyed.nodup_of_map innerApart)
      (added := inner.map fun record => { record with scope := target }) (by rw [List.map_map]; exact innerApart) fun other member outside added held same => by
        obtain ⟨original, chosen', rfl⟩ := List.mem_map.mp held
        have equal : original = other := keyed.eq_of_key (a := original) (b := other)
          (by rw [← Laws.State.Keyed.values_eq]; exact inside original chosen')
          (by rw [← Laws.State.Keyed.values_eq]; exact member) same.symm
        exact outside (equal ▸ chosen')
    rw [retain_stored] at after ⊢
    refine formed_of formed (fun record held => ?_) formed.keyed (apart_of_counts (fun n => ?_) formed.completions)
      (fun _ held => .inl held)
      (triggers_moved before (.refl s) after (moves_retained s (next := s.issueNext) (issued := s.issued) (.refl s) _ _)
        formed.triggers formed.ungrouped before.covered.runTriggers)
      ⟨adding_keyed ((without_sub _ _).keyed keyed) _, formed.recordsKeyed.2⟩ formed.children
    · rcases List.mem_append.mp (new.subset held) with kept | mapped
      · exact formed.retained record (old.symm.subset (List.mem_append_left _ kept))
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp mapped
        exact standing
    · have later := count_completionsIn_perm n new
      have earlier := count_completionsIn_perm n old
      simp only [completionsIn_append, List.count_append, completionsIn_rescope] at later earlier
      simp only [stored, count_completions, Compensations.runs]
      omega
  · obtain ⟨_, placedAt, numbered, more⟩ := more
    obtain ⟨_, children, rfl⟩ := more
    have unheld := issuePosition_unheld before
    obtain ⟨rest, old, new⟩ := retained_perm keyed inside (Laws.State.Keyed.nodup_of_map innerApart) (added := [record])
      (List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩) fun other member _ added held same => by
        rw [List.mem_singleton] at held
        rw [held] at same
        refine unheld ?_
        rw [← numbered, ← same]
        exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨other, member, by rw [completionsOf_eq]; exact List.mem_cons_self⟩)
    have table : Laws.State.TableGrows s
        { s with issueNext := s.issueNext + 1, issued := s.issued.insert (.fresh s.issuing s.issueNext) .position } :=
      Laws.State.TableGrows.insert before.issuer.next rfl
    have bound : ∀ n, (record.children.values.map (·.completion)).count n ≤ (completionsIn inner).count n := fun n => by
      have fewer := Laws.State.Keyed.count_ofList_le (key := (·.completion)) (inner.flatMap Feature.Compensation.keptRecords) n
      rw [children, Laws.Compensation.childRecords_eq, Laws.State.Keyed.values_eq]
      refine Nat.le_trans fewer (Nat.le_of_eq ?_)
      rw [List.map_flatMap]
      simp only [Laws.Compensation.keptRecords_completions]
      rfl
    have single : ∀ n, (completionsIn [record]).count n =
        (record.children.values.map (·.completion)).count n + [record.completion].count n := fun n => by
      rw [show completionsIn [record] = [record.completion] ++ record.children.values.map (·.completion) by
        simp [completionsIn, completionsOf_eq], List.count_append, Nat.add_comm]
    rw [retain_stored, Laws.State.issuePosition_eq] at after ⊢
    rw [Laws.State.issuePosition_eq] at numbered
    dsimp only at after numbered ⊢
    refine formed_of formed (fun record' held => ?_) formed.keyed
      (apart_of_fresh (fresh := .fresh s.issuing s.issueNext) (fun n => ?_) formed.completions
        (by rw [Laws.State.issuePosition_eq] at unheld; exact unheld))
      (fun _ held => .inl held)
      (triggers_moved before (.refl s) after (moves_retained s table _ _) formed.triggers formed.ungrouped before.covered.runTriggers)
      ⟨adding_keyed ((without_sub _ _).keyed keyed) _, formed.recordsKeyed.2⟩ formed.children
    · rcases List.mem_append.mp (new.subset held) with kept | same
      · exact formed.retained record' (old.symm.subset (List.mem_append_left _ kept))
      · rw [List.mem_singleton] at same
        rw [same, placedAt]; exact standing
    · have fewer := bound n
      have one := single n
      have later := count_completionsIn_perm n new
      have earlier := count_completionsIn_perm n old
      simp only [completionsIn_append, List.count_append] at later earlier
      rw [numbered] at one
      simp only [stored, count_completions, Compensations.runs]
      omega

/-- Every compensation `Step` performs is a `FreshCall`: its trigger is queued, so no run that is no group's holds it
(`TriggersApart.apart`) and no group's does (`TriggersApart.grouped`), and it resumes no group (`QueuedUngrouped`).
`WellFormed` is not needed. -/
theorem compensationsFresh : CompensationsFresh := by
  intro precedes program queue scope activity trigger leave resume unit _ formed found
  have split : (ungroupedTriggers queue ++ queuedTriggers queue).Nodup := formed.triggers.apart
  have head : trigger ∈ queuedTriggers queue := (queuedTriggers_pop found).mem_iff.mpr (List.mem_cons_self ..)
  refine ⟨fun run inside _ same => ?_,
    formed.ungrouped scope activity trigger leave resume (Laws.State.mem_allSignals_of found)⟩
  cases grouped : resumesGroup run.resume
  · exact (List.nodup_append.mp split).2.2 _
      (List.mem_map.mpr ⟨run, List.mem_filter.mpr ⟨inside, by simp [grouped]⟩, rfl⟩) _ head same
  · exact formed.triggers.grouped run inside grouped (by rw [same]; exact head)

theorem compensate_formed (hooks : Hooks) {ctx : Ctx}
    {scope : ScopeOccurrenceId}
    {activity : Option ElementId} {trigger : OccurrenceName} {leave : Option OccurrenceId} {resume : Option Resume}
    {s t : State}
    (before : WellFormed ctx.program s) (formed : Formed (DependsIn hooks footprintReads footprintWrites ctx.program) s)
    (stands : Laws.Step.ScopeStands s scope)
    (popped : Laws.State.Popped (fun queue => WellFormed ctx.program queue ∧
      Formed (DependsIn hooks footprintReads footprintWrites ctx.program) queue)
      (.compensate scope activity trigger leave resume) s)
    (after : WellFormed ctx.program t)
    (ran : Feature.Compensation.compensate ctx scope activity trigger leave resume s = .ok t) :
    Formed (DependsIn hooks footprintReads footprintWrites ctx.program) t := by
  obtain ⟨queue, unit, ⟨queueFormed, queueRelation⟩, rest₁⟩ := popped
  obtain ⟨found, shape⟩ := rest₁
  have fresh := compensationsFresh _ _ _ _ _ _ _ _ _ queueFormed queueRelation found
  rw [← shape] at fresh
  obtain ⟨taken, perm, advanced⟩ := Laws.Compensation.compensate_spec before.retainedIn ran
  rw [startRun_opened] at advanced
  obtain ⟨less, _, fuel, _⟩ := Laws.Compensation.advance_spec advanced
  rw [fuel] at advanced
  have below : Laws.State.ScopeIssued s scope := by
    obtain ⟨entry, inside, rfl⟩ := stands
    exact before.issued.scopes entry inside
  let run : CompensationRun :=
    { trigger, scope, pending := Feature.Compensation.recordsOf taken, leave, resume,
      joins := Feature.Compensation.joinsOf ctx taken }
  have pending : run.pending = Laws.State.Keyed.ofList (·.completion) taken := Laws.Compensation.recordsOf_eq taken
  have same := count_opened formed.recordsKeyed.1 perm pending rfl fresh.1
  have opening := tame_opened (run := run) (tame_of before formed.retained formed.keyed formed.recordsKeyed formed.children) below rfl
    fresh.2 (by rw [pending]; exact Laws.State.Keyed.keyedOn_ofList taken)
  have post := (runs_form (precedes_dependsIn hooks ctx) (less + 1)).1 _ _ _ _ opening
    (readied_opened formed.readied rfl) (List.mem_map.mpr stands)
    (.of_freeRuns (freeRuns_of_apart (apart_of_counts (fun n => Nat.le_of_eq (same n)) formed.completions))) advanced
  have triggers := triggers_opened (run := run) queueRelation.triggers queueRelation.ungrouped found shape rfl fresh.2
    fresh.1
  refine formed_of formed post.tame.retained post.tame.keyed
    (apart_of_counts (fun n => Nat.le_trans (post.counted n) (Nat.le_of_eq (same n))) formed.completions)
    (fun run inside => ?_)
    (triggers_moved before (⟨rfl, rfl, rfl, rfl, rfl⟩ : Twin s (opened s run)) after post.moves triggers.1 triggers.2
      (fun other inside => ?_))
    post.tame.recordsKeyed post.tame.children
  rcases post.runs run inside with ⟨held, other⟩ | good
  · rw [opened_runs_eq] at held
    rcases Laws.State.mem_put_or held with old | rfl
    · exact .inl old
    · exact absurd ⟨rfl, rfl⟩ other
  · exact .inr good
  have counted : ∀ key, Counted s key → Counted (opened s run) key := fun key old =>
    Laws.State.Counted.congr (by simp only [opened, stored]) (fun _ _ held => by simp only [opened, stored]; exact held) old
  simp only [opened, stored] at inside
  rcases Laws.State.mem_putRun_or inside with old | same
  · exact counted _ (before.covered.runTriggers other old)
  · rw [same]
    have queued : trigger ∈ queuedTriggers queue := (queuedTriggers_pop found).mem_iff.mpr List.mem_cons_self
    exact counted _ (by rw [shape]; exact queueRelation.triggers.counted _ queued)

/-! ## The registered hooks -/

/-- The compensation hooks keep `WellFormed` with the lane relation beside it, read under `hooks`' Step context, given
that they keep `WellFormed`. -/
theorem compensationKeeps_formed (hooks : Hooks) (wf : Proofs.Step.CompensationKeeps WellFormed) :
    Proofs.Step.CompensationKeeps fun program s =>
      WellFormed program s ∧ Formed (DependsIn hooks footprintReads footprintWrites program) s := by
  exact {
      completed := fun ctx occurrence state after holds member ran => by
        obtain ⟨kept, frame⟩ := wf.completed ctx occurrence state after holds.1 member ran
        exact ⟨⟨kept, completed_formed hooks holds.1 holds.2 member kept ran⟩, frame⟩
      dropWithin := fun ctx scope state holds => by
        obtain ⟨kept, steady⟩ := wf.dropWithin ctx scope state holds.1
        exact ⟨⟨kept, dropWithin_formed hooks holds.1 holds.2 kept⟩, steady⟩
      failCompensation := fun ctx handler code message origin state after holds stands ran => by
        have kept := wf.failCompensation ctx handler code message origin state after holds.1 stands ran
        exact ⟨kept, failCompensation_formed hooks holds.2 ran⟩
      compensate := fun ctx scope activity trigger leave resume state after holds stands resumable pending popped ran => by
        have kept := wf.compensate ctx scope activity trigger leave resume state after holds.1 stands resumable
          (fun element at_ resumed named => by
            obtain ⟨held, heldHolds, waiting⟩ := pending element at_ resumed named
            exact ⟨held, heldHolds.1, waiting⟩)
          (by
            obtain ⟨queue, unit, queueHolds, rest⟩ := popped
            exact ⟨queue, unit, queueHolds.1, rest⟩) ran
        exact ⟨kept, compensate_formed hooks holds.1 holds.2 stands popped kept ran⟩
      handlerCompleted := fun ctx occurrence state after holds stands ran => by
        have kept := wf.handlerCompleted ctx occurrence state after holds.1 stands ran
        exact ⟨kept, handlerCompleted_formed hooks holds.1 holds.2 stands kept ran⟩
      ready := fun ctx scope trigger ordinal state after holds stands ran => by
        have kept := wf.ready ctx scope trigger ordinal state after holds.1 stands ran
        exact ⟨kept, ready_formed hooks holds.1 holds.2 stands kept ran⟩
      handlerEnded := fun ctx occurrence state after holds stands ran => by
        have kept := wf.handlerEnded ctx occurrence state after holds.1 stands ran
        exact ⟨kept, handlerEnded_formed hooks holds.1 holds.2 stands kept ran⟩ }

/-- The registered compensation hooks keep `WellFormed` with the lane relation beside it. -/
theorem registered_compensationKeeps :
    Proofs.Step.CompensationKeeps fun program s =>
      WellFormed program s ∧ Formed (DependsIn Registry.hooks footprintReads footprintWrites program) s :=
  compensationKeeps_formed Registry.hooks
    (Proofs.Step.compensationKeeps_of Proofs.Step.registeredOps_wellFormed.compensation
      Proofs.Step.registeredOps_wellFormed.runs)

/-! ## A trigger's run and the runs a handler's end releases -/

/-- An advance whose first run of its key holds nothing pending or running and resumes no group drops the runs of the
key and changes no retained record. -/
theorem advance_ended {ctx : Ctx} {scope : ScopeOccurrenceId} {trigger : OccurrenceName} {s t : State} {fuel : Nat}
    (idle : ∀ run, FirstOf (Keyed scope trigger) s.slots.compensation.runs run →
      run.pending = ∅ ∧ run.running = ∅ ∧ resumesGroup run.resume = false)
    (ran : Feature.Compensation.advance ctx scope trigger s fuel = .ok t) :
    t.slots.compensation.retained = s.slots.compensation.retained ∧
      t.slots.compensation.runs = s.slots.compensation.runs.filter (!Feature.Compensation.isRun scope trigger ·) := by
  obtain ⟨_, run, _, rest⟩ := Laws.Compensation.advance_spec ran
  obtain ⟨first, ended | progressed⟩ := rest
  · obtain ⟨_, _, dropped, rest⟩ := ended
    obtain ⟨ended, droppedEq, endedEq, rest⟩ := rest
    obtain ⟨resumedNone, resumedComplete, resumedOccur, _⟩ := rest
    rw [eraseRun_stored, Laws.State.removeRun_def] at droppedEq
    have quieted : Quieted dropped ended := by
      rw [endedEq]
      cases run.leave with
      | none => exact .inl rfl
      | some occurrence => exact .inr ⟨_, Laws.Step.untriggered_cancel occurrence, rfl⟩
    subst droppedEq
    have ungrouped := (idle run first).2.2
    rcases resumed : run.resume with _ | ⟨occurrence, leave⟩ | ⟨element, at_, leave⟩ | context
    · rw [resumedNone resumed, quieted.slots]
      exact ⟨rfl, Laws.Compensation.runList_erase_isRun _ _ _⟩
    · have last : Quieted ended t := .inr ⟨_, Laws.Step.untriggered_complete _ _ _ _, resumedComplete _ _ resumed⟩
      rw [last.slots, quieted.slots]
      exact ⟨rfl, Laws.Compensation.runList_erase_isRun _ _ _⟩
    · have last : Quieted ended t := .inr ⟨_, Laws.Step.untriggered_occur _ _ _ _ _, resumedOccur _ _ _ resumed⟩
      rw [last.slots, quieted.slots]
      exact ⟨rfl, Laws.Compensation.runList_erase_isRun _ _ _⟩
    · rw [resumed] at ungrouped
      cases ungrouped
  · obtain ⟨_, _, _, more⟩ := progressed
    obtain ⟨_, progress, _⟩ := more
    obtain ⟨pending, running, _⟩ := idle run first
    rcases progress with waiting | held
    · exact absurd pending waiting
    · exact absurd running held

/-- What a compensation that is a `FreshCall` from a well-formed state keeping the lane relation does: it takes the
records it selects into a new run, which either, holding nothing, ends at once, changing no retained record and leaving
no run of its key, or advances once, beginning handlers that keep every record retained in an issued scope occurrence
and leave no run but the state's and freshly scoped ones. -/
theorem compensate_shape {ctx : Ctx} {scope : ScopeOccurrenceId} {activity : Option ElementId}
    {trigger : OccurrenceName} {leave : Option OccurrenceId} {resume : Option Resume} {state after : State}
    (before : WellFormed ctx.program state)
    (formed : Formed (Depends ctx.program (footprintReads ctx) (footprintWrites ctx)) state)
    (fresh : FreshCall state scope trigger resume)
    (ran : Feature.Compensation.compensate ctx scope activity trigger leave resume state = .ok after) :
    ∃ taken : List Compensable, TakesOut (· ∈ Feature.Compensation.visibleScopes ctx state scope) activity
        state.slots.compensation
        { state.slots.compensation.putRun
            { trigger, scope, pending := Feature.Compensation.recordsOf taken, leave, resume,
              joins := Feature.Compensation.joinsOf ctx taken } with
          retained := state.slots.compensation.retained.without (Feature.Compensation.recordsOf taken).keys }
        { trigger, scope, pending := Feature.Compensation.recordsOf taken, leave, resume,
          joins := Feature.Compensation.joinsOf ctx taken } ∧
      ((taken = [] ∧ after.slots.compensation.retained = state.slots.compensation.retained ∧
          after.slots.compensation.runs =
            (runList (state.slots.compensation.runMap.put
              { trigger, scope, pending := Feature.Compensation.recordsOf taken, leave, resume,
                joins := Feature.Compensation.joinsOf ctx taken })).filter
              (!Feature.Compensation.isRun scope trigger ·)) ∨
        ∃ (started : List (ScopeOccurrenceId × Compensable)) (begun : State) (next : CompensationRun),
          Advances (Depends ctx.program (footprintReads ctx) (footprintWrites ctx))
            ({ trigger, scope, pending := Feature.Compensation.recordsOf taken, leave, resume,
               joins := Feature.Compensation.joinsOf ctx taken } : CompensationRun) next (started.map (·.2)) ∧
          next.scope = scope ∧ next.trigger = trigger ∧
          BegunFormed (Depends ctx.program (footprintReads ctx) (footprintWrites ctx)) scope
            (started.map (·.2)) (started.map (·.1))
            (opened state
              { trigger, scope, pending := Feature.Compensation.recordsOf taken, leave, resume,
                joins := Feature.Compensation.joinsOf ctx taken }) begun ∧
          after = stored begun (begun.slots.compensation.putRun next)
            (begun.reachReported (begun.slots.compensation.putReach next))) := by
  obtain ⟨taken, selected, advanced⟩ := Laws.Compensation.compensate_spec before.retainedIn ran
  let run : CompensationRun :=
    { trigger, scope, pending := Feature.Compensation.recordsOf taken, leave, resume,
      joins := Feature.Compensation.joinsOf ctx taken }
  have keyed := formed.recordsKeyed.1
  have distinct : (taken.map (·.completion)).Nodup := by
    refine (selected.map _).nodup_iff.mpr ?_
    rw [Laws.State.Keyed.values_eq]
    exact (Laws.State.Keyed.values_nodup keyed).sublist (List.filter_sublist.map _)
  have pending : run.pending = Laws.State.Keyed.ofList (·.completion) taken := Laws.Compensation.recordsOf_eq taken
  have takes := Laws.Compensation.startRun_takesOut (run := run) keyed
    (Laws.Compensation.compensate_selects ctx state scope activity) selected rfl
  rw [startRun_opened] at advanced takes
  have firstNew : ∀ other, FirstOf (Keyed scope trigger) (opened state run).slots.compensation.runs other →
      other = run := fun other first => by
    rw [opened_runs_eq] at first
    rcases Laws.State.mem_put_or first.mem with old | new
    · exact absurd first.1.2 (fresh.1 other old first.1.1)
    · exact new
  refine ⟨taken, takes, ?_⟩
  by_cases none : taken = []
  · subst none
    have ended := advance_ended (fun other first => by rw [firstNew other first]; exact ⟨Laws.Compensation.recordsOf_nil, rfl, fresh.2⟩)
      advanced
    refine .inl ⟨rfl, ended.1.trans ?_, ended.2.trans (congrArg (List.filter _) (opened_runs_eq ..))⟩
    show state.slots.compensation.retained.without (Feature.Compensation.recordsOf ([] : List Compensable)).keys = _
    rw [Laws.Compensation.recordsOf_nil, Laws.State.Keyed.empty_keys]
    exact Laws.State.without_nil _
  obtain ⟨record, held⟩ := List.exists_mem_of_ne_nil taken none
  have inPending : record ∈ run.pending.values := (Laws.Compensation.mem_recordsOf distinct).mpr held
  have stands : scope ∈ Laws.State.scopeIds state := by
    obtain ⟨retainedIn, covered, _⟩ := (takes.1 record).1 inPending
    rcases Laws.Compensation.visibleScopes_mem covered with same | ⟨entry, inside, named⟩
    · rw [← same]; exact formed.retained record retainedIn
    · exact List.mem_map.mpr ⟨entry, inside, named⟩
  have issued : Laws.State.ScopeIssued state scope := by
    obtain ⟨entry, inside, named⟩ := List.mem_map.mp stands
    exact named ▸ before.issued.scopes entry inside
  have tame := tame_opened (run := run) (tame_of before formed.retained formed.keyed formed.recordsKeyed formed.children) issued rfl
    fresh.2 (by rw [pending]; exact Laws.State.Keyed.keyedOn_ofList taken)
  have same := count_opened keyed selected pending rfl fresh.1
  have free := freeRuns_of_apart (apart_of_counts (fun n => Nat.le_of_eq (same n)) formed.completions) run mem_opened
  obtain ⟨less, other, _, rest⟩ := Laws.Compensation.advance_spec advanced
  obtain ⟨first, ended | progressed⟩ := rest
  · rw [firstNew other first] at ended
    have emptied : run.pending.values = [] := by rw [ended.1]; exact Laws.State.Keyed.empty_values
    rw [emptied] at inPending
    cases inPending
  obtain ⟨started, begun, law, more⟩ := progressed
  obtain ⟨perm, _, _, more⟩ := more
  obtain ⟨chain, afterEq⟩ := more
  obtain rfl := firstNew other first
  rw [Laws.Compensation.marked_eq, Laws.Compensation.newlyReady_fresh distinct] at law perm afterEq
  simp only [List.foldl_nil] at law perm afterEq
  subst afterEq
  have post := chain_formed (runs_form (precedes_depends ctx) less).2.2 chain tame (readied_opened formed.readied rfl)
    stands ⟨_, mem_opened, rfl⟩
    (free.of_fewer ((Laws.State.Fewer.of_perm perm).trans (Laws.State.Fewer.of_sublist List.filter_sublist)))
  have apart : Laws.Compensation.StartsApart run.running started :=
    ⟨post.distinct, fun _ _ => Std.ExtTreeMap.contains_empty⟩
  rw [storeRun_stored]
  exact .inr ⟨started, begun, _, advances_of (precedes_depends ctx) (law apart), rfl, rfl, post, rfl⟩

/-- A settled run is one advance of itself, starting nothing. -/
theorem advances_settled {precedes : Compensable → Compensable → Prop} {run : CompensationRun}
    (settled : ∀ record, ¬ Ready precedes run record) : Advances precedes run run [] := by
  refine ⟨fun record => ⟨fun inside => (nomatch inside), fun ready => absurd ready (settled record)⟩,
    fun record => ⟨fun pending => ⟨pending, settled record⟩, And.left⟩, fun record => ?_, rfl⟩
  simp

theorem compensate_takesOut {ctx : Ctx} {scope : ScopeOccurrenceId} {activity : Option ElementId}
    {trigger : OccurrenceName} {leave : Option OccurrenceId} {resume : Option Resume} {state after : State}
    (before : WellFormed ctx.program state)
    (formed : Formed (Depends ctx.program (footprintReads ctx) (footprintWrites ctx)) state)
    (fresh : FreshCall state scope trigger resume)
    (ran : Feature.Compensation.compensate ctx scope activity trigger leave resume state = .ok after) :
    ∃ covered taken kept, taken.trigger = trigger ∧ taken.scope = scope ∧ taken.running = ∅ ∧
      taken.leave = leave ∧ taken.resume = resume ∧
      TakesOut covered activity state.slots.compensation
        { state.slots.compensation.putRun taken with retained := kept } taken ∧
      (∀ record, Laws.State.ScopeIssued state record.scope →
        (record ∈ after.slots.compensation.retained.values ↔ record ∈ kept.values)) ∧
      ((taken.pending = ∅ ∧ ∀ next ∈ after.slots.compensation.runs, next.scope = scope → next.trigger ≠ trigger) ∨
        ∃ next ∈ after.slots.compensation.runs, next.scope = scope ∧ next.trigger = trigger ∧
          ∃ started, Advances (Depends ctx.program (footprintReads ctx) (footprintWrites ctx)) taken next
            started) := by
  obtain ⟨taken, takes, shape⟩ := compensate_shape before formed fresh ran
  refine ⟨_, _, _, rfl, rfl, rfl, rfl, rfl, takes, ?_⟩
  rcases shape with ⟨rfl, retained, runs⟩ | ⟨started, begun, next, rest⟩
  · refine ⟨fun record _ => ?_, .inl ⟨Laws.Compensation.recordsOf_nil, fun next inside sameScope sameTrigger => ?_⟩⟩
    · rw [retained, Laws.Compensation.recordsOf_nil, Laws.State.Keyed.empty_keys, Laws.State.without_nil]
    rw [runs, List.mem_filter, Bool.not_eq_true', isRun_false] at inside
    exact inside.2 ⟨sameScope, sameTrigger⟩
  obtain ⟨law, scopeNamed, named, rest⟩ := rest
  obtain ⟨post, rfl⟩ := rest
  exact ⟨fun record below => by rw [stored_putRun_retained]; exact post.retained record below,
    .inr ⟨next, by rw [stored_putRun_runs]; exact Laws.State.mem_put_new _ _, scopeNamed, named, _, law⟩⟩

theorem compensate_inOrder {ctx : Ctx} {scope : ScopeOccurrenceId} {activity : Option ElementId}
    {trigger : OccurrenceName} {leave : Option OccurrenceId} {resume : Option Resume} {state after : State}
    (before : WellFormed ctx.program state)
    (formed : Formed (Depends ctx.program (footprintReads ctx) (footprintWrites ctx)) state)
    (fresh : FreshCall state scope trigger resume)
    (ran : Feature.Compensation.compensate ctx scope activity trigger leave resume state = .ok after)
    {run next : CompensationRun} (member : run ∈ state.slots.compensation.runs)
    (inside : next ∈ after.slots.compensation.runs) (sameTrigger : next.trigger = run.trigger)
    (sameScope : next.scope = run.scope) :
    ∃ released started, Advances (Depends ctx.program (footprintReads ctx) (footprintWrites ctx)) released next started ∧
      released.pending = run.pending ∧ released.trigger = run.trigger := by
  have other : ¬ Keyed scope trigger next := fun keyed =>
    fresh.1 run member (sameScope.symm.trans keyed.1) (sameTrigger.symm.trans keyed.2)
  suffices same : next = run by
    subst same
    exact ⟨next, [], advances_settled (formed.settled next member), rfl, rfl⟩
  have unique : next ∈ state.slots.compensation.runs → next = run := fun inside' =>
    Laws.State.nodup_map_eq formed.keyed inside' member (by rw [sameScope, sameTrigger])
  obtain ⟨taken, _, shape⟩ := compensate_shape before formed fresh ran
  rcases shape with ⟨_, _, runs⟩ | ⟨started, begun, advanced, rest⟩
  · rw [runs, List.mem_filter] at inside
    rcases Laws.State.mem_put_or inside.1 with older | new
    · exact unique older
    · refine absurd ?_ other
      rw [new]
      exact ⟨rfl, rfl⟩
  obtain ⟨_, scopeNamed, named, rest⟩ := rest
  obtain ⟨post, rfl⟩ := rest
  rcases Laws.State.mem_putRun_or inside with kept | new
  · rcases post.plain next kept with older | late
    · rcases Laws.State.mem_put_or (by rwa [opened_runs_eq] at older) with oldest | new
      · exact unique oldest
      · refine absurd ?_ other
        rw [new]
        exact ⟨rfl, rfl⟩
    · have below := runsIssued_of before run member
      rw [← sameScope] at below
      exact absurd below late
  · rw [new] at other
    exact absurd ⟨scopeNamed, named⟩ other

/-- A run a release-like step leaves (`ReleaseFormed`) of a run's key is that run or one advance of it. -/
theorem released_inOrder {ctx : Ctx} {state after : State} (before : WellFormed ctx.program state)
    (formed : Formed (Depends ctx.program (footprintReads ctx) (footprintWrites ctx)) state)
    (post : ReleaseFormed (Depends ctx.program (footprintReads ctx) (footprintWrites ctx)) state after)
    {run next : CompensationRun} (member : run ∈ state.slots.compensation.runs)
    (inside : next ∈ after.slots.compensation.runs) (sameTrigger : next.trigger = run.trigger)
    (sameScope : next.scope = run.scope) :
    ∃ released started, Advances (Depends ctx.program (footprintReads ctx) (footprintWrites ctx)) released next started ∧
      released.pending = run.pending ∧ released.trigger = run.trigger := by
  rcases post.steps next inside with late | ⟨source, sourceIn, rest⟩
  · have below := runsIssued_of before run member
    rw [← sameScope] at below
    exact absurd below late
  obtain ⟨sameSource, named, which⟩ := rest
  obtain rfl : source = run :=
    Laws.State.nodup_map_eq formed.keyed sourceIn member (by rw [sameSource, named, sameScope, sameTrigger])
  rcases which with rfl | found
  · exact ⟨next, [], advances_settled (formed.settled next member), rfl, rfl⟩
  · exact found

theorem handlerCompleted_inOrder {ctx : Ctx} {occurrence : Occurrence}
    {state after : State} (before : WellFormed ctx.program state)
    (formed : Formed (Depends ctx.program (footprintReads ctx) (footprintWrites ctx)) state)
    (stands : Laws.Step.ScopeStands state occurrence.scope)
    (ran : Feature.Compensation.handlerCompleted ctx occurrence state = .ok after)
    {run next : CompensationRun} (member : run ∈ state.slots.compensation.runs)
    (inside : next ∈ after.slots.compensation.runs) (sameTrigger : next.trigger = run.trigger)
    (sameScope : next.scope = run.scope) :
    ∃ released started, Advances (Depends ctx.program (footprintReads ctx) (footprintWrites ctx)) released next started ∧
      released.pending = run.pending ∧ released.trigger = run.trigger := by
  rcases Laws.Compensation.handlerCompleted_spec ran with ⟨_, _, rfl⟩ | released
  · have kept : next ∈ state.slots.compensation.runs := by
      rw [Laws.Compensation.holdEnd_eq, Laws.State.signal_eq] at inside
      exact (Proofs.Compensation.left_runs state occurrence.scope).subset inside
    obtain rfl : next = run := Laws.State.nodup_map_eq formed.keyed kept member (by rw [sameScope, sameTrigger])
    exact ⟨next, [], advances_settled (formed.settled next member), rfl, rfl⟩
  obtain ⟨less, _, fuel, _⟩ := Laws.Compensation.release_spec released
  rw [fuel] at released
  have post := (runs_form (precedes_depends ctx) (less + 1)).2.1 _ _ _
    (tame_of before formed.retained formed.keyed formed.recordsKeyed formed.children) formed.readied
    (List.mem_map.mpr stands) (freeRuns_of_formed formed) released
  exact released_inOrder before formed post member inside sameTrigger sameScope

theorem ready_inOrder {ctx : Ctx} {scope : ScopeOccurrenceId} {trigger : OccurrenceName} {ordinal : Nat}
    {state after : State} (before : WellFormed ctx.program state)
    (formed : Formed (Depends ctx.program (footprintReads ctx) (footprintWrites ctx)) state)
    (stands : Laws.Step.ScopeStands state scope)
    (ran : Feature.Compensation.ready ctx scope trigger ordinal state = .ok after)
    {run next : CompensationRun} (member : run ∈ state.slots.compensation.runs)
    (inside : next ∈ after.slots.compensation.runs) (sameTrigger : next.trigger = run.trigger)
    (sameScope : next.scope = run.scope) :
    ∃ released started, Advances (Depends ctx.program (footprintReads ctx) (footprintWrites ctx)) released next started ∧
      released.pending = run.pending ∧ released.trigger = run.trigger := by
  have tame := tame_of before formed.retained formed.keyed formed.recordsKeyed formed.children
  rcases Laws.Compensation.ready_spec ran with rfl | ⟨owner, found, ended⟩ | ⟨owner, _, more⟩
  · obtain rfl : next = run := Laws.State.nodup_map_eq formed.keyed inside member (by rw [sameScope, sameTrigger])
    exact ⟨next, [], advances_settled (formed.settled next member), rfl, rfl⟩
  · obtain ⟨context, _, _, advanced⟩ := ended
    obtain ⟨rfl, rfl⟩ := (Laws.Compensation.isRun_iff scope trigger owner).1 (List.find?_some found)
    rw [Laws.Compensation.unhold_eq, unholdRun_stored, unhold_mapped] at advanced
    have post := mapped_formed (u := state) ((runs_form (precedes_depends ctx) _).1) tame formed.readied (.refl state)
      (fun _ => Nat.le_refl _) (.refl _) (List.mem_map.mpr stands) (freeRuns_of_formed formed) advanced
    exact released_inOrder before formed post member inside sameTrigger sameScope
  · obtain ⟨_, join, begins⟩ := more
    obtain ⟨_, _, begun, rfl⟩ := begins
    exact released_inOrder before formed (joined_formed (precedes_depends ctx) formed tame (List.mem_map.mpr stands)
      join begun).release member inside sameTrigger sameScope

/-- The lane relation read under `hooks`' Step context is the one read under any context of the program that orders
positions as `Step`'s context does. -/
theorem dependsIn_eq (hooks : Hooks) (ctx : Ctx) :
    DependsIn hooks footprintReads footprintWrites ctx.program =
      Depends ctx.program (footprintReads ctx) (footprintWrites ctx) :=
  funext fun record => funext fun other =>
    propext ((precedes_dependsIn hooks ctx record other).symm.trans (precedes_depends ctx record other))

/-- Under the registered hooks a compensation takes out once (`TakesOutOnce`). -/
theorem registered_takesOutOnce : TakesOutOnce Registry.hooks footprintReads footprintWrites := by
  intro ctx scope activity trigger leave resume state after before formed fresh ran
  rw [Laws.Registry.hooks_compensate] at ran
  exact compensate_takesOut before formed fresh ran

/-- Under the registered hooks handlers start in order (`HandlersInOrder`). -/
theorem registered_handlersInOrder : HandlersInOrder Registry.hooks footprintReads footprintWrites := by
  intro ctx state after run next before formed ran member inside sameTrigger sameScope
  rcases ran with ⟨scope, activity, trigger, rest⟩ | ⟨occurrence, ran⟩ | ⟨scope, trigger, ordinal, ran⟩
  · obtain ⟨leave, resume, fresh, ran⟩ := rest
    rw [Laws.Registry.hooks_compensate] at ran
    exact compensate_inOrder before formed fresh ran member inside sameTrigger sameScope
  · obtain ⟨stands, ran⟩ := ran
    rw [Laws.Registry.hooks_handlerCompleted] at ran
    exact handlerCompleted_inOrder before formed stands ran member inside sameTrigger sameScope
  · obtain ⟨stands, ran⟩ := ran
    rw [Laws.Registry.hooks_compensationReady] at ran
    exact ready_inOrder before formed stands ran member inside sameTrigger sameScope

/-- Every compensation `Step` performs takes out once and starts handlers in order: it is taken off a queue that kept
`WellFormed` and the lane relation (`Laws.State.Popped`, as `CompensationKeeps.compensate` reads it), so it is a
`FreshCall` (`compensationsFresh`) and `registered_takesOutOnce` and `registered_handlersInOrder` apply to it. -/
theorem registered_dequeued {ctx : Ctx}
    {scope : ScopeOccurrenceId} {activity : Option ElementId}
    {trigger : OccurrenceName} {leave : Option OccurrenceId} {resume : Option Resume} {state after : State}
    (holds : WellFormed ctx.program state ∧ Formed (DependsIn Registry.hooks footprintReads footprintWrites ctx.program) state)
    (popped : Laws.State.Popped (fun queue => WellFormed ctx.program queue ∧
      Formed (DependsIn Registry.hooks footprintReads footprintWrites ctx.program) queue)
      (.compensate scope activity trigger leave resume) state)
    (ran : Registry.hooks.compensate ctx scope activity trigger leave resume state = .ok after) :
    FreshCall state scope trigger resume ∧
      (∃ covered taken kept, taken.trigger = trigger ∧ taken.scope = scope ∧ taken.running = ∅ ∧
        taken.leave = leave ∧ taken.resume = resume ∧
        TakesOut covered activity state.slots.compensation
          { state.slots.compensation.putRun taken with retained := kept } taken ∧
        (∀ record, Laws.State.ScopeIssued state record.scope →
          (record ∈ after.slots.compensation.retained.values ↔ record ∈ kept.values)) ∧
        ((taken.pending = ∅ ∧ ∀ next ∈ after.slots.compensation.runs, next.scope = scope → next.trigger ≠ trigger) ∨
          ∃ next ∈ after.slots.compensation.runs, next.scope = scope ∧ next.trigger = trigger ∧
            ∃ started, Advances (Depends ctx.program (footprintReads ctx) (footprintWrites ctx)) taken next started)) ∧
      ∀ run ∈ state.slots.compensation.runs, ∀ next ∈ after.slots.compensation.runs, next.trigger = run.trigger →
        next.scope = run.scope → ∃ released started,
          Advances (Depends ctx.program (footprintReads ctx) (footprintWrites ctx)) released next started ∧
          released.pending = run.pending ∧ released.trigger = run.trigger := by
  obtain ⟨queue, unit, ⟨queueFormed, queueRelation⟩, rest₁⟩ := popped
  obtain ⟨found, shape⟩ := rest₁
  have fresh := compensationsFresh _ _ _ _ _ _ _ _ _ queueFormed queueRelation found
  rw [← shape] at fresh
  have formed := dependsIn_eq Registry.hooks ctx ▸ holds.2
  refine ⟨fresh, registered_takesOutOnce ctx scope activity trigger leave resume state after holds.1 formed fresh ran,
    fun run member next inside sameTrigger sameScope => ?_⟩
  exact registered_handlersInOrder ctx state after run next holds.1 formed
    (.inl ⟨scope, activity, trigger, leave, resume, fresh, ran⟩) member inside sameTrigger sameScope

/-! ## The Step context -/

/-- The context `Step.step` hands every hook answers the queries as `Step`'s does (`StepQueries`), so the statements
that read it hold of every hook call `Step` makes. -/
theorem stepQueries_inputCtx (hooks : Hooks) (program : Program) (before : Option State) (input : Input) :
    StepQueries hooks (Laws.Step.inputCtx hooks program before input) :=
  Laws.Step.inputCtx_queries hooks program before input

/-! ## Cancel and failure -/

/-- A hooks record registers a raise (`RaiseRegistered`) when it registers Propagation's arrival and search,
Compensation's failure, Scopes' Event Sub-Process start and Subscriptions' catch, a Cancel caught only by a Cancel trigger
(`Laws.Subscriptions.catches_cancel`), over search hooks of Data's writes, which change only variables, Work's
Error-path leave, which queues only its host's completion, and Compensation's drop, which changes only the slot. -/
theorem raiseRegistered_of {hooks : Hooks} {propagation : Feature.Propagation.PropagationHooks}
    (arriveThrow : hooks.arriveThrow = Feature.Propagation.arriveThrow)
    (raise : hooks.raise = Feature.Propagation.raise propagation)
    (failCompensation : hooks.failCompensation = Feature.Compensation.failCompensation)
    (eventStart : hooks.eventStart = fun payload => (Feature.Scopes.eventStart payload).map
      fun (start, declared) => (start, Feature.Subscriptions.startInterrupts start declared))
    (catches : hooks.catches = Feature.Subscriptions.catches)
    (mapped : propagation.mappedErrorOutputs = Feature.Work.mappedErrorOutputs Feature.Data.writeOutputs)
    (caught : ∀ ctx scope writes,
      propagation.writeCaught ctx scope writes = Feature.Data.writeOutputs ctx scope writes .outward)
    (call : ∀ ctx root state, propagation.callOutputs ctx root state = do
      let (scope, writes) ← Feature.Work.Call.raisedOutputs ctx root state
      Feature.Data.writeOutputs ctx scope writes .outward state)
    (drop : propagation.dropRuns = Feature.Compensation.dropWithin) : RaiseRegistered hooks propagation where
  arriveThrow := arriveThrow
  raise := raise
  failCompensation := failCompensation
  eventStart payload start interrupting started := by
    rw [eventStart] at started
    obtain ⟨⟨_, declared⟩, read, same⟩ := Option.map_eq_some_iff.mp started
    cases same
    exact ⟨declared, Laws.Scopes.eventStart_kind read⟩
  cancelCatches _ caught := Laws.Subscriptions.catches_cancel (catches ▸ caught)
  callOutputs ctx root state _ ran := by
    rw [call] at ran
    obtain ⟨⟨_, _⟩, _, ran⟩ := Laws.Step.bind_ok ran
    refine Laws.Data.writeOutputs_induction (motive := fun t => Laws.State.Steady state t ∧
      Laws.State.allQueuedTokens t = Laws.State.allQueuedTokens state ∧ Laws.State.allSignals t = Laws.State.allSignals state ∧ t.slots = state.slots) (fun s target name value held => ?_)
      ⟨.refl _, rfl, rfl, rfl⟩ ran
    have same := Laws.State.setVariable_same s target name value
    exact ⟨held.1.trans (Proofs.Step.steady_of_same same), same.tokens.trans held.2.1,
      same.signals.trans held.2.2.1, same.slots.trans held.2.2.2⟩
  writeCaught ctx scope writes state _ ran :=
    Laws.Data.writeOutputs_induction (motive := fun t => Laws.State.allSignals t = Laws.State.allSignals state)
      (fun s target name value held => (Laws.State.setVariable_same s target name value).signals.trans held) rfl
      (caught ctx scope writes ▸ ran)
  mappedErrorOutputs _ _ _ state _ ran := by
    rw [mapped] at ran
    exact Laws.Work.mappedErrorOutputs_keeps (motive := Laws.Propagation.Appends _ state)
      (fun _ _ _ _ held wrote => held.trans (.same (Laws.Data.writeOutputs_induction
        (motive := fun t => Laws.State.allSignals t = _) (fun s target name value same =>
          (Laws.State.setVariable_same s target name value).signals.trans same) rfl wrote)))
      (fun _ host _ held => held.signal raiseFacts ⟨host, .raised, [], .outward, rfl⟩) (.refl _) ran
  dropRuns ctx scope state := by
    rw [drop, Laws.Compensation.dropWithin_spec, Laws.State.dropRuns_eq]
    rfl

/-- The registered hooks register a raise. -/
theorem raiseRegistered : ∃ propagation, RaiseRegistered Registry.hooks propagation :=
  ⟨_, raiseRegistered_of Laws.Registry.hooks_arriveThrow Laws.Registry.hooks_raise Laws.Registry.hooks_failCompensation
    Laws.Registry.hooks_eventStart Laws.Registry.hooks_catches (by simp only) (fun _ _ _ => by simp only)
    (fun _ _ _ => by simp only) (by simp only)⟩

/-- Cancel propagation holds of the registered hooks. -/
theorem registered_cancelCompensatesFirst : CancelCompensatesFirst Registry.hooks :=
  raiseRegistered.elim fun _ registered => cancelCompensatesFirst_of registered

/-- Failure holds of the registered hooks. -/
theorem registered_handlerFailure : HandlerFailure Registry.hooks :=
  raiseRegistered.elim fun _ registered => handlerFailure_of registered

/-! ## The lane relation across inputs -/

/-- `WellFormed` with the lane relation read under the registered hooks' Step context beside it. -/
def RegisteredFormed (program : Program) (s : State) : Prop :=
  WellFormed program s ∧ Formed (DependsIn Registry.hooks footprintReads footprintWrites program) s

/-- From a registered state a readiness unit never finds its readied join blocked (#196 L1): the join's record is the
one pending record of its completion position (`CompletionsApart`), which no record the run holds blocks (`RunsReadied`),
so `Compensation.ready`'s `compensation-join-blocked` check, kept as the executable guard, never fires. -/
theorem readied_join_unblocked {program : Program} {s : State} (holds : RegisteredFormed program s) {ctx : Ctx}
    (same : ctx.program = program)
    {owner : CompensationRun} (member : owner ∈ s.slots.compensation.runs)
    {completion : Issue} {record : Compensable} (readied : completion ∈ owner.readied)
    (found : owner.pending[completion]? = some record) :
    (owner.pending.values ++ owner.running.values).any (Feature.Compensation.precedes ctx record ·) = false := by
  subst same
  obtain ⟨witness, pending, free⟩ := holds.2.readied owner member completion readied
  cases Option.some.inj (found.symm.trans pending)
  exact List.any_eq_false.mpr fun other inside first =>
    free other inside ((precedes_dependsIn Registry.hooks ctx record other).mp first)

/-- From a registered state a readiness unit finds the pending record of a readied join (#196 L1), so
`Compensation.ready`'s `compensation-join-missing` check fires only for a join not readied, which its
`compensation-join-unreadied` check would refuse anyway. -/
theorem readied_join_found {program : Program} {s : State} (holds : RegisteredFormed program s)
    {owner : CompensationRun} (member : owner ∈ s.slots.compensation.runs) {completion : Issue}
    (readied : completion ∈ owner.readied) : ∃ record, owner.pending[completion]? = some record := by
  obtain ⟨witness, pending, -⟩ := holds.2.readied owner member completion readied
  exact ⟨witness, pending⟩

/-- The registered hooks keep `RegisteredFormed`: the other features' records from `WellFormed`'s and the lane's frame
instances (`formed_frameAlongside`, `formed_occursAlongside`, `formed_alongside`), the compensation hooks by what
`compensationKeeps_formed` proves of each. -/
theorem registeredFormed_contract : Laws.Step.HookContract Registry.hooks Proofs.Step.registeredWrites RegisteredFormed :=
  Proofs.Step.registered_contract_of
    (featureOps_frame Proofs.Step.registeredOps_wellFormed.toFeatureOps
      (fun program => formed_frameAlongside (DependsIn Registry.hooks footprintReads footprintWrites program) program)
      (fun program => formed_occursAlongside program (DependsIn Registry.hooks footprintReads footprintWrites program)))
    (Proofs.Step.multiInstanceKeeps_of fun program =>
      multiInstanceOps_alongside (formed_alongside (DependsIn Registry.hooks footprintReads footprintWrites program) program)
        ((formed_frameAlongside (DependsIn Registry.hooks footprintReads footprintWrites program) program).stages
          (formed_occursAlongside program (DependsIn Registry.hooks footprintReads footprintWrites program)))
        ((formed_frameAlongside (DependsIn Registry.hooks footprintReads footprintWrites program) program).stands
          (formed_occursAlongside program (DependsIn Registry.hooks footprintReads footprintWrites program)))
        (Proofs.Step.registeredOps_wellFormed.multiInstance program))
    registered_compensationKeeps Proofs.State.stateFacts

/-- `Step`'s phases keep `RegisteredFormed`. -/
theorem registeredFormed_phases : Laws.Step.Phases RegisteredFormed := by
  refine phases_alongside Proofs.Step.phases
    (fun program => formed_stepAlongside (DependsIn Registry.hooks footprintReads footprintWrites program) program
      (fun start s log run member record claimedRecord other claimedOther => ?blind))
    fun _ => Formed.reissue
  case blind =>
    unfold DependsIn Depends Laws.Compensation.Precedes Laws.Compensation.CompletedBefore
    simp only [Laws.State.renameCompensable_eq]

/-- Clearing an input's journal, intents, draft and writes keeps `RegisteredFormed`. -/
theorem registeredFormed_reset {program : Program} {s : State} (holds : RegisteredFormed program s)
    (committed : Laws.State.Committed s) :
    RegisteredFormed program { s with journal := [], intents := [], transitions := ∅, offerRounds := ∅, outboxes := ∅, draft := {}, writes := [], completionBase := s.nextOrder } :=
  ⟨Laws.State.reset_wellFormed holds.1 committed, holds.2.same rfl rfl rfl rfl (.refl _)⟩

/-- A start's fresh instance holds no record, run or trigger. -/
theorem formed_initial (precedes : Compensable → Compensable → Prop) (instanceId : String)
    (variables : List (String × Value)) (businessKey : Option String) :
    Formed precedes (State.initial instanceId variables businessKey) := by
  rw [Laws.State.initial_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    simp [ClaimsApart, RetainedPresent, RunsUnfinished, CompletionsApart, RecordsKeyed, RunningChildren, Laws.State.Keyed.KeyedOn,
      completions, completionsIn, Laws.State.Keyed.empty_values,
      RunsSettled, RunsReadied, RunsKeyed, heldTriggers, queuedTriggers, QueuedUngrouped, Laws.State.allSignals,
      Laws.Step.triggersOf_nil]

/-- A committed input keeps `RegisteredFormed` under the registered hooks. -/
theorem registeredFormed_stepKeeps {program : Program} {input : Input} {before after : State}
    (holds : RegisteredFormed program before) (committed : Laws.State.Committed before) (rested : Laws.Step.Rested Registry.hooks program before)
    (ran : Step.step Registry.hooks program (some before) input = .ok after) :
    RegisteredFormed program after ∧ Laws.State.Committed after ∧ Laws.Step.Rested Registry.hooks program after :=
  Proofs.State.running_keeps registeredFormed_contract registeredFormed_phases
    (Laws.Step.complete_keeps registeredFormed_contract registeredFormed_phases.toBodyPhases
      (formed_pipelinePhases (fun program => DependsIn Registry.hooks footprintReads footprintWrites program)
        Proofs.Step.pipelinePhases) Proofs.State.stateFacts)
    Proofs.Step.registered_framing Proofs.Step.registered_keysAux (fun _ _ holds => holds.1) committed rested
    (registeredFormed_reset holds committed) ran

/-- A committed start makes a `RegisteredFormed` state under the registered hooks. -/
theorem registeredFormed_start {program : Program} {input : Input} {after : State}
    (ran : Step.step Registry.hooks program none input = .ok after) :
    RegisteredFormed program after ∧ Laws.State.Committed after ∧ Laws.Step.Rested Registry.hooks program after :=
  Proofs.State.step_keeps registeredFormed_contract registeredFormed_phases
    (Laws.Step.complete_keeps registeredFormed_contract registeredFormed_phases.toBodyPhases
      (formed_pipelinePhases (fun program => DependsIn Registry.hooks footprintReads footprintWrites program)
        Proofs.Step.pipelinePhases) Proofs.State.stateFacts)
    Proofs.Step.registered_framing Proofs.Step.registered_keysAux (fun _ _ holds => holds.1)
    (fun _ _ => registeredFormed_reset)
    (fun instanceId variables businessKey => ⟨Proofs.Step.initial_wellFormed program instanceId variables businessKey,
      formed_initial _ instanceId variables businessKey⟩)
    (fun _ given => by simp at given) ran

/-- **The lane relation holds at every state the closure relation reaches** under the registered hooks, whichever enabled
unit runs at each step (`Concurrency.reaches_carries`, `Pick.free`), as `registeredFormed_stepKeeps` gives it over
`Step.settle`'s order. -/
theorem reaches_registeredFormed {ctx : Ctx} {d d' : Option UnitKey} {log log' : Step.RunLog} {state after : State}
    (reach : Concurrency.Reaches Registry.hooks ctx d log state d' log' after)
    (holds : RegisteredFormed ctx.program state) (between : Laws.Step.Between state) :
    RegisteredFormed ctx.program after ∧ Laws.Step.Between after :=
  Concurrency.reaches_carries registeredFormed_contract registeredFormed_phases.toClosurePhases Proofs.State.stateFacts
    (Laws.Step.complete_keeps registeredFormed_contract registeredFormed_phases.toBodyPhases
      (formed_pipelinePhases (fun program => DependsIn Registry.hooks footprintReads footprintWrites program)
        Proofs.Step.pipelinePhases) Proofs.State.stateFacts)
    Proofs.Step.registered_framing (fun _ _ held => held.1) reach holds between

/-- **A compensation run is created only for a distinct (scope, trigger)** (K5a), under every schedule: at any state the
closure relation reaches from a registered state, the compensation taken off the queue starts its run under a key no
run has (`compensationsFresh`), so the runs grow by exactly one (`FreshCall.startRun_size`). -/
theorem reaches_startRun_size {ctx : Ctx} {d d' : Option UnitKey} {log log' : Step.RunLog} {state after : State}
    (reach : Concurrency.Reaches Registry.hooks ctx d log state d' log' after)
    (holds : RegisteredFormed ctx.program state) (between : Laws.Step.Between state) {unit : UnitKey}
    {scope : ScopeOccurrenceId} {activity : Option ElementId} {trigger : OccurrenceName} {leave : Option OccurrenceId}
    {resume : Option Resume} (found : after.queuedSignals[unit]? = some (.compensate scope activity trigger leave resume))
    {run : CompensationRun} (inScope : run.scope = scope) (triggered : run.trigger = trigger) :
    ({ after with queuedSignals := after.queuedSignals.erase unit }.startRun run).slots.compensation.runMap.size =
      after.slots.compensation.runMap.size + 1 :=
  have reached := (reaches_registeredFormed reach holds between).1
  (compensationsFresh _ _ _ _ _ _ _ _ _ reached.1 reached.2 found).startRun_size inScope triggered

/-- A committed input keeps the lane relation under the registered hooks. -/
theorem registered_commits {program : Program} {before after : State}
    (commits : Commits Registry.hooks footprintReads footprintWrites program before after) :
    RegisteredFormed program after :=
  have ⟨⟨formed, committed, rested⟩, stepped⟩ := commits
  (registeredFormed_stepKeeps ⟨formed, stepped.1⟩ committed rested stepped.2.choose_spec).1

/-- No record a run claimed is retained again under the registered hooks. -/
theorem registered_claimsStayApart : ClaimsStayApart Registry.hooks footprintReads footprintWrites :=
  fun _ _ _ commits => (registered_commits commits).2.claims

/-- Every retained record lies in a present scope occurrence under the registered hooks. -/
theorem registered_retainedInPresentScopes : RetainedInPresentScopes Registry.hooks footprintReads footprintWrites :=
  fun _ _ _ commits => (registered_commits commits).2.retained

/-- No finished run is left after a committed input under the registered hooks. -/
theorem registered_noFinishedRunLeft : NoFinishedRunLeft Registry.hooks footprintReads footprintWrites :=
  fun _ _ _ commits => (registered_commits commits).2.unfinished

/-- A committed start keeps the lane relation under the registered hooks. -/
theorem registered_compensationsFormedAtStart :
    CompensationsFormedAtStart Registry.hooks footprintReads footprintWrites :=
  fun _ _ _ ran => (registeredFormed_start ran).1.2

/-- Every instance a committed population run holds keeps the lane relation under the registered hooks. -/
theorem registered_compensationsFormedInPopulation :
    CompensationsFormedInPopulation Registry.hooks footprintReads footprintWrites := fun _ _ _ ran member inside =>
  (Laws.Population.runStimuli_held
    (good := fun program s => RegisteredFormed program s ∧ Laws.State.Committed s ∧ Laws.Step.Rested Registry.hooks program s)
    ⟨fun _ _ _ _ holds stepped => registeredFormed_stepKeeps holds.1 holds.2.1 holds.2.2 stepped,
      fun _ _ _ ran => registeredFormed_start ran⟩
    ran member inside).1.2

/-! ## The queued readiness work (#196 L1b) -/

/-- **A closure keeps the pair** (`Step.settle`): from the hooks' obligations and the phases of `WellFormed`, by the
walk of `settle_carries`. -/
theorem settle_readied {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites} (obligations : ReadinessHooks hooks hookWrites) (phases : Laws.Step.Phases WellFormed)
    (pipeline : Laws.Step.PipelinePhases WellFormed) (facts : Laws.Step.StateFacts)
    (framing : Laws.Step.Framing hooks hookWrites WellFormed) {ctx : Ctx} {fuel work : Nat} {log : Step.RunLog} {state : State}
    {after : State × Step.RunLog} (holds : ReadiedInv ctx.program state) (between : Laws.Step.Between state)
    (ran : Step.settle hooks ctx fuel work log state = .ok after) : ReadiedInv ctx.program after.1 ∧ Laws.Step.Between after.1 :=
  Laws.Step.settle_carries obligations.contract (phases_readied phases).toClosurePhases facts
    (Laws.Step.complete_keeps obligations.contract (bodyPhases_readied phases.toBodyPhases)
      (pipelinePhases_readied pipeline) facts)
    framing (fun _ _ held => held.1) fuel work log state after holds between ran

/-- **The queued readiness work fits its run at every state the closure relation reaches** under the registered hooks,
whichever enabled unit runs, from their obligations (`ReadinessHooks`). -/
theorem reaches_readied (obligations : ReadinessHooks Registry.hooks Proofs.Step.registeredWrites) {ctx : Ctx} {d d' : Option UnitKey}
    {log log' : Step.RunLog} {state after : State} (reach : Concurrency.Reaches Registry.hooks ctx d log state d' log' after)
    (holds : ReadiedInv ctx.program state) (between : Laws.Step.Between state) :
    ReadiedInv ctx.program after ∧ Laws.Step.Between after :=
  Concurrency.reaches_carries obligations.contract (phases_readied Proofs.Step.phases).toClosurePhases
    Proofs.State.stateFacts
    (Laws.Step.complete_keeps obligations.contract (bodyPhases_readied Proofs.Step.bodyPhases)
      (pipelinePhases_readied Proofs.Step.pipelinePhases) Proofs.State.stateFacts)
    Proofs.Step.registered_framing (fun _ _ held => held.1) reach holds between

/-- **A readiness unit any schedule runs finds what its work names** (#196 L1b): at every state the closure relation
reaches from a registered state whose queued readiness work fits, the work a readiness unit takes off the queue names,
in the run of its key that `Compensation.ready` finds, a readied join whose record is pending or the run's end while it
holds one running context (`queued_fits`), so none of `compensation-join-unreadied`, `compensation-join-missing` and
`compensation-end-unheld` fires. -/
theorem reaches_ready_fits (obligations : ReadinessHooks Registry.hooks Proofs.Step.registeredWrites) {ctx : Ctx} {d d' : Option UnitKey}
    {log log' : Step.RunLog} {state after : State} (reach : Concurrency.Reaches Registry.hooks ctx d log state d' log' after)
    (formed : RegisteredFormed ctx.program state) (fits : ReadinessFits state) (between : Laws.Step.Between state)
    {unit : UnitKey} {scope : ScopeOccurrenceId} {trigger : OccurrenceName} {ordinal : Nat}
    (found : after.queuedSignals[unit]? = some (.compensationReady scope trigger ordinal)) {owner : CompensationRun}
    (member : owner ∈ after.slots.compensation.runs) (keyed : owner.key = { scope, trigger }) :
    (∃ completion record, joinAt owner ordinal = some completion ∧ owner.readied.contains completion = true ∧
        owner.pending[completion]? = some record) ∨
      (joinAt owner ordinal = none ∧ ∃ context record, owner.running.toList = [(context, record)]) :=
  queued_fits (reaches_registeredFormed reach formed between).1.2 (reaches_readied obligations reach ⟨formed.1, fits⟩ between).1.2
    (Laws.State.mem_allSignals_of found) member keyed

/-! ## The readiness roots (#196 L2, the readiness half) -/

/-- **A closure keeps the readiness roots apart** (`Step.settle`), by the walk of `settle_carries`. -/
theorem settle_rooted {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites} (obligations : RootsHooks hooks hookWrites) (phases : Laws.Step.Phases WellFormed)
    (pipeline : Laws.Step.PipelinePhases WellFormed) (facts : Laws.Step.StateFacts)
    (framing : Laws.Step.Framing hooks hookWrites WellFormed) {ctx : Ctx} {fuel work : Nat} {log : Step.RunLog} {state : State}
    {after : State × Step.RunLog} (holds : RootedInv ctx.program state) (between : Laws.Step.Between state)
    (ran : Step.settle hooks ctx fuel work log state = .ok after) : RootedInv ctx.program after.1 ∧ Laws.Step.Between after.1 :=
  Laws.Step.settle_carries obligations.contract (phases_rooted phases).toClosurePhases facts
    (Laws.Step.complete_keeps obligations.contract (bodyPhases_rooted phases.toBodyPhases)
      (pipelinePhases_rooted pipeline) facts)
    framing (fun _ _ held => held.1) fuel work log state after holds between ran

/-- **The readiness roots stay apart at every state the closure relation reaches** under the registered hooks,
whichever enabled unit runs, from their obligations (`RootsHooks`). -/
theorem reaches_rooted (obligations : RootsHooks Registry.hooks Proofs.Step.registeredWrites) {ctx : Ctx} {d d' : Option UnitKey}
    {log log' : Step.RunLog} {state after : State} (reach : Concurrency.Reaches Registry.hooks ctx d log state d' log' after)
    (holds : RootedInv ctx.program state) (between : Laws.Step.Between state) :
    RootedInv ctx.program after ∧ Laws.Step.Between after :=
  Concurrency.reaches_carries obligations.contract (phases_rooted Proofs.Step.phases).toClosurePhases
    Proofs.State.stateFacts
    (Laws.Step.complete_keeps obligations.contract (bodyPhases_rooted Proofs.Step.bodyPhases)
      (pipelinePhases_rooted Proofs.Step.pipelinePhases) Proofs.State.stateFacts)
    Proofs.Step.registered_framing (fun _ _ held => held.1) reach holds between

/-- **A closure keeps each batch to one body's finish** (`Step.settle`), by the walk of `settle_carries`. -/
theorem settle_finished {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites} (obligations : FinishHooks hooks hookWrites) (phases : Laws.Step.Phases WellFormed)
    (pipeline : Laws.Step.PipelinePhases WellFormed) (facts : Laws.Step.StateFacts)
    (framing : Laws.Step.Framing hooks hookWrites WellFormed) {ctx : Ctx} {fuel work : Nat} {log : Step.RunLog} {state : State}
    {after : State × Step.RunLog} (holds : FinishedInv ctx.program state) (between : Laws.Step.Between state)
    (ran : Step.settle hooks ctx fuel work log state = .ok after) : FinishedInv ctx.program after.1 ∧ Laws.Step.Between after.1 :=
  Laws.Step.settle_carries obligations.contract (phases_finished phases).toClosurePhases facts
    (Laws.Step.complete_keeps obligations.contract (bodyPhases_finished phases.toBodyPhases)
      (pipelinePhases_finished pipeline) facts)
    framing (fun _ _ held => held.1) fuel work log state after holds between ran

/-- **Each batch finishes at most one body at every state the closure relation reaches** under the registered hooks,
from their obligations (`FinishHooks`). -/
theorem reaches_finished (obligations : FinishHooks Registry.hooks Proofs.Step.registeredWrites) {ctx : Ctx} {d d' : Option UnitKey}
    {log log' : Step.RunLog} {state after : State} (reach : Concurrency.Reaches Registry.hooks ctx d log state d' log' after)
    (holds : FinishedInv ctx.program state) (between : Laws.Step.Between state) :
    FinishedInv ctx.program after ∧ Laws.Step.Between after :=
  Concurrency.reaches_carries obligations.contract (phases_finished Proofs.Step.phases).toClosurePhases
    Proofs.State.stateFacts
    (Laws.Step.complete_keeps obligations.contract (bodyPhases_finished Proofs.Step.bodyPhases)
      (pipelinePhases_finished Proofs.Step.pipelinePhases) Proofs.State.stateFacts)
    Proofs.Step.registered_framing (fun _ _ held => held.1) reach holds between

/-! ## The readied joins' readiness work (#196, the closure end) -/

/-- **A closure keeps every readied join's readiness work placed** (`Step.settle`), by the walk of `settle_carries`. -/
theorem settle_queued {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites} (obligations : ReadiedHooks hooks hookWrites) (phases : Laws.Step.ClosurePhases WellFormed)
    (pipeline : Laws.Step.PipelinePhases WellFormed) (facts : Laws.Step.StateFacts)
    (framing : Laws.Step.Framing hooks hookWrites WellFormed) {ctx : Ctx} {fuel work : Nat} {log : Step.RunLog} {state : State}
    {after : State × Step.RunLog} (holds : ReadiedQueuedInv ctx.program state) (between : Laws.Step.Between state)
    (ran : Step.settle hooks ctx fuel work log state = .ok after) :
    ReadiedQueuedInv ctx.program after.1 ∧ Laws.Step.Between after.1 :=
  Laws.Step.settle_carries obligations.contract (closurePhases_queued phases) facts
    (Laws.Step.complete_keeps obligations.contract (bodyPhases_queued phases.toBodyPhases)
      (pipelinePhases_queued pipeline) facts)
    framing (fun _ _ held => held.1) fuel work log state after holds between ran

/-- **A closure that settles drained ran the readiness root of every join still readied** (#196): what `settle_queued`
keeps, read where nothing is queued and the seed issues again (`ReadiedQueued.ran`). -/
theorem settle_readiedRan {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites} (obligations : ReadiedHooks hooks hookWrites) (phases : Laws.Step.ClosurePhases WellFormed)
    (pipeline : Laws.Step.PipelinePhases WellFormed) (facts : Laws.Step.StateFacts)
    (framing : Laws.Step.Framing hooks hookWrites WellFormed) {ctx : Ctx} {fuel work : Nat} {log : Step.RunLog} {state : State}
    {after : State × Step.RunLog} (holds : ReadiedQueuedInv ctx.program state) (between : Laws.Step.Between state)
    (ran : Step.settle hooks ctx fuel work log state = .ok after) (drained : after.1.queuedSignals = ∅)
    (unbatched : after.1.batchSignals = []) :
    ∀ run ∈ after.1.slots.compensation.runs, ∀ completion ∈ run.readied, ∀ key,
      Reaches run (run.joins.getD completion 0) key → after.1.transitions.contains key = true :=
  have kept := settle_queued obligations phases pipeline facts framing holds between ran
  kept.1.2.ran (by simp [Laws.State.allSignals, drained, unbatched]) kept.2.seeded

/-- **Every readied join's readiness work stays placed at every state the closure relation reaches** under the
registered hooks, whichever enabled unit runs, from their obligations (`ReadiedHooks`). -/
theorem reaches_queued (obligations : ReadiedHooks Registry.hooks Proofs.Step.registeredWrites) {ctx : Ctx} {d d' : Option UnitKey}
    {log log' : Step.RunLog} {state after : State} (reach : Concurrency.Reaches Registry.hooks ctx d log state d' log' after)
    (holds : ReadiedQueuedInv ctx.program state) (between : Laws.Step.Between state) :
    ReadiedQueuedInv ctx.program after ∧ Laws.Step.Between after :=
  Concurrency.reaches_carries obligations.contract (closurePhases_queued Proofs.Step.phases.toClosurePhases)
    Proofs.State.stateFacts
    (Laws.Step.complete_keeps obligations.contract (bodyPhases_queued Proofs.Step.bodyPhases)
      (pipelinePhases_queued Proofs.Step.pipelinePhases) Proofs.State.stateFacts)
    Proofs.Step.registered_framing (fun _ _ held => held.1) reach holds between

/-- **A conclusion's readiness roots are fresh** (#196 L2, the readiness half): when the queued readiness work fits and
the readiness roots are apart at the state a conclusion journalled, under hooks that keep both, every root the
conclusion computes for a readiness work of its batch is queued nowhere and taken by no other signal of the batch
(`readyRoot_fresh`), so `Step.conclude` fails with `group-key-collision` only over finish roots
(`Laws.Step.conclude_collision`). -/
theorem conclude_readyRoot_fresh {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites} (readiness : ReadinessHooks hooks hookWrites) (rooted : RootsHooks hooks hookWrites)
    {ctx : Ctx} {unit : UnitKey} {cause : Cause} {element : Option ElementId} {owner : ScopeOccurrenceId}
    {state notified written : State} {groups : List (Option UnitKey)}
    (fits : ReadiedInv ctx.program (Step.journalDraft unit cause element owner state))
    (roots : RootedInv ctx.program (Step.journalDraft unit cause element owner state))
    (folded : state.draft.cancelled.foldlM (fun state occurrence => hooks.cancelled ctx occurrence state)
      (Step.journalDraft unit cause element owner state) = .ok notified)
    (wrote : hooks.written ctx (state.writes.drop state.draft.offered) notified = .ok written)
    (keyed : written.batchSignals.mapM (fun signal => Step.groupKey? ctx written (Step.signalWork hooks ctx signal)) = .ok groups)
    {index : Nat} {key : UnitKey} (found : groups[index]?.join = some key)
    {scope : ScopeOccurrenceId} {trigger : OccurrenceName} {ordinal : Nat}
    (queued : written.batchSignals[index]? = some (.compensationReady scope trigger ordinal)) :
    key ∉ written.queuedSignals ∧ ∀ other, groups[other]?.join = some key → other = index :=
  have keep := fun {inv : Program → State → Prop} (contract : Laws.Step.HookContract hooks hookWrites inv)
      (holds : inv ctx.program (Step.journalDraft unit cause element owner state)) =>
    contract.written _ _ _ _ (Laws.Step.foldlM_keeps (fun _ _ _ kept ran => contract.cancelled _ _ _ _ kept ran) _ _ _
      holds folded) wrote
  readyRoot_fresh (keep readiness.contract fits).2 (keep rooted.contract roots).2 (Laws.Step.groupsRoots_of keyed) found
    queued

/-- **A conclusion's group roots are fresh** (#196 L2): under the pairs beside `WellFormed` for the queued readiness
work, for the readiness roots and for the bodies a batch finishes at the state a conclusion journalled, and hooks that
keep all three, a readiness root is fresh (`readyRoot_fresh`), a finish root is queued nowhere (`finishRoot_free`), no
finish root is a readiness root, and the batch finishes at most one body (`FinishesOnce`), so `Step.groupsFresh` holds
and `group-key-collision` (`Laws.Step.conclude_collision`) does not fire. -/
theorem conclude_groupsFresh {hooks : Hooks} {hookWrites : Laws.Step.PipelineWrites} (readiness : ReadinessHooks hooks hookWrites) (rooted : RootsHooks hooks hookWrites)
    (finishing : FinishHooks hooks hookWrites)
    {ctx : Ctx} {unit : UnitKey} {cause : Cause} {element : Option ElementId} {owner : ScopeOccurrenceId}
    {state notified written : State} {groups : List (Option UnitKey)}
    (fits : ReadiedInv ctx.program (Step.journalDraft unit cause element owner state))
    (roots : RootedInv ctx.program (Step.journalDraft unit cause element owner state))
    (once : FinishedInv ctx.program (Step.journalDraft unit cause element owner state))
    (folded : state.draft.cancelled.foldlM (fun state occurrence => hooks.cancelled ctx occurrence state)
      (Step.journalDraft unit cause element owner state) = .ok notified)
    (wrote : hooks.written ctx (state.writes.drop state.draft.offered) notified = .ok written)
    (keyed : written.batchSignals.mapM (fun signal => Step.groupKey? ctx written (Step.signalWork hooks ctx signal)) = .ok groups) :
    Step.groupsFresh written groups = true := by
  have keep := fun {inv : Program → State → Prop} (contract : Laws.Step.HookContract hooks hookWrites inv)
      (holds : inv ctx.program (Step.journalDraft unit cause element owner state)) =>
    contract.written _ _ _ _ (Laws.Step.foldlM_keeps (fun _ _ _ kept ran => contract.cancelled _ _ _ _ kept ran) _ _ _
      holds folded) wrote
  have fitsW := (keep readiness.contract fits).2
  have rootsW := (keep rooted.contract roots).2
  have groupsW := Laws.Step.groupsRoots_of keyed
  have onceW := (keep finishing.contract once).2
  have finishes : ∀ (i j : Nat) (a b : Signal), written.batchSignals[i]? = some a → written.batchSignals[j]? = some b →
      (Step.finishOf? ctx written (Step.signalWork hooks ctx a)).isSome = true →
      (Step.finishOf? ctx written (Step.signalWork hooks ctx b)).isSome = true → i = j :=
    fun _ _ _ _ first second finishesA finishesB =>
      onceW.index first second (finishing_of finishesA) (finishing_of finishesB)
  have finishedAt : ∀ (index : Nat) (key : UnitKey), groups[index]?.join = some key →
      (∃ scope element ordinal, UnitKey.finishUnit? scope element ordinal = some key) →
      ∃ signal, written.batchSignals[index]? = some signal ∧
        Step.finishKey? ctx written (Step.signalWork hooks ctx signal) = .ok (some key) := by
    intro index key found shaped
    obtain ⟨signal, queued, grouped⟩ := Laws.Step.groupKeys_each
      (holds := fun work key => Step.groupKey? ctx written work = .ok (some key)) (fun _ _ held => held) keyed index key found
    rcases Laws.Step.groupKey_split grouped with finished | ⟨-, readied⟩
    · exact ⟨signal, queued, finished⟩
    · obtain ⟨_, _, _, ready⟩ := Laws.Step.readyKey_rooted readied
      obtain ⟨_, _, _, finish⟩ := shaped
      exact absurd ready (Laws.State.finishUnit_ne_ready finish)
  refine Laws.Step.groupsFresh_of (fun index root found => ?_) (fun i j root first second => ?_)
  · rcases groupsW index root found with ⟨-, shaped⟩ | ⟨_, _, _, readinessAt⟩
    · obtain ⟨_, _, finished⟩ := finishedAt index root found shaped
      exact finishRoot_free finished
    · obtain ⟨queued, -⟩ := readinessAt
      exact Bool.eq_false_iff.mpr fun inside =>
        (readyRoot_fresh fitsW rootsW groupsW found queued).1 (Std.ExtTreeMap.mem_iff_contains.mpr inside)
  · rcases groupsW i root first with ⟨-, shapedI⟩ | ⟨_, _, _, readinessI⟩
    · rcases groupsW j root second with ⟨-, shapedJ⟩ | ⟨_, _, _, readinessJ⟩
      · obtain ⟨a, atI, finishedI⟩ := finishedAt i root first shapedI
        obtain ⟨b, atJ, finishedJ⟩ := finishedAt j root second shapedJ
        exact finishes i j a b atI atJ (Laws.Step.finishKey_finishes finishedI) (Laws.Step.finishKey_finishes finishedJ)
      · obtain ⟨queued, -⟩ := readinessJ
        exact (readyRoot_fresh fitsW rootsW groupsW second queued).2 i first
    · obtain ⟨queued, -⟩ := readinessI
      exact ((readyRoot_fresh fitsW rootsW groupsW first queued).2 j second).symm

end Kernel.Proofs.Compensation
