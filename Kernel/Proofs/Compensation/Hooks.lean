module

public import Kernel.Laws.Compensation
public import Kernel.Proofs.Compensation
public import Kernel.Laws.Propagation
public import Kernel.Laws.IL
public import Kernel.Proofs.Compensation.Triggers

/-! # Proofs: what the compensation operations keep of the lane relation

The operations a compensation runs, beginning, advancing and releasing runs, keep the lane relation `Formed` beside
`Laws.State.WellFormed` by one fuel induction (`runs_form`), which carries what the lane relation needs across the
states inside one hook that keep none of it, a run advanced while its handlers begin
(`Kernel.Proofs.Compensation.Lane`), and a join's readiness begins the join alone (`joined_formed`);
`Kernel.Proofs.Compensation.Registered` proves each hook's result from them.
§13.5.5's dependency is read over the kernel's footprints (`footprintReads`, `footprintWrites`, root decision D3,
2026-11-15). Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Proofs.Compensation

variable {le : Issue → Issue → Bool}

open Kernel
open Kernel.Laws.State (WellFormed scopeIds Counted Untriggered)
open Kernel.Laws.Compensation (ClaimsApart Advances Ready Keyed Holds FirstOf BeginsEach claimed)

/-! ## §13.5.5's data dependency over the footprints -/

/-- Every name the footprints of the program's elements read or write (`subjectData`), after one that no
footprint needs to name: what a footprint of every name (`NameSet.all`) lists. -/
def footprintNames (ctx : Ctx) : List String :=
  "" :: ctx.program.elements.flatMap fun element =>
    (subjectData ctx.program element.header.id).reads.names ++
      (subjectData ctx.program element.header.id).writes.names

/-- The names a run of `subject` reads, every name for a footprint that reads every name (`Laws.IL.listed`). -/
def footprintReads (ctx : Ctx) (subject : ElementId) : List String :=
  Laws.IL.listed (footprintNames ctx) (subjectData ctx.program subject).reads

/-- The names a run of `subject` writes, every name for a footprint that writes every name. -/
def footprintWrites (ctx : Ctx) (subject : ElementId) : List String :=
  Laws.IL.listed (footprintNames ctx) (subjectData ctx.program subject).writes

/-- A subject's footprint names only names `footprintNames` holds. -/
theorem footprint_listed (ctx : Ctx) (subject : ElementId) :
    (∀ name ∈ (subjectData ctx.program subject).reads.names, name ∈ footprintNames ctx) ∧
      ∀ name ∈ (subjectData ctx.program subject).writes.names, name ∈ footprintNames ctx := by
  cases found : ctx.program.element? subject with
  | none => rw [Laws.IL.subjectData_missing found]; exact ⟨nofun, nofun⟩
  | some element =>
    have member := Laws.IL.element?_mem found
    have named := Laws.IL.element?_header found
    refine ⟨fun name inside => ?_, fun name inside => ?_⟩ <;>
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨element, member, by simp [named, inside]⟩)

/-- The kernel's dependency is `Depends` over the footprints' names. -/
theorem precedes_depends (ctx : Ctx) (record other : Compensable) :
    Feature.Compensation.precedes ctx record other = true ↔
      Depends ctx.program (footprintReads ctx) (footprintWrites ctx) record other := by
  rw [Laws.Compensation.precedes_spec, Laws.IL.NameSet.meets_iff_listed (sentinel := "") (by simp [footprintNames])
    (footprint_listed ctx other.subject).1 (footprint_listed ctx record.subject).2]
  rfl

/-- So under every context of a program the kernel's dependency is the one the lane relation of an instance of the
program is settled by (`DependsIn`). -/
theorem precedes_dependsIn (hooks : Hooks) (ctx : Ctx) (record other : Compensable) :
    Feature.Compensation.precedes ctx record other = true ↔
      DependsIn hooks footprintReads footprintWrites ctx.program record other := by
  have same : ctx.program = (Step.context hooks ctx.program).program := (Laws.Step.context_program hooks _).symm
  rw [Laws.Compensation.precedes_congr same, precedes_depends]
  unfold DependsIn
  rw [← same]

/-- The kernel's dependency and the lane relation's agree on which pending handler may start. -/
theorem ready_iff {ctx : Ctx} {precedes : Compensable → Compensable → Prop}
    (orders : ∀ record other, Feature.Compensation.precedes ctx record other = true ↔ precedes record other)
    (run : CompensationRun) (record : Compensable) :
    Ready (Feature.Compensation.precedes ctx · · = true) run record ↔ Ready precedes run record := by
  simp only [Ready, orders]

/-! ## The fuel induction -/

/-- What an advance of the run `trigger` started in `scope` keeps from `s` to `t`: what a hook keeps (`Tame`, `Moves`),
no completion position more often, and every run it leaves either one of `s`'s of another key or one the lane relation
accepts; while no run holds `scope` as a running context, it keeps every run of another key. Each run of its key is
one advance of the first run of `s` of that key, with the joins it readies marked (`Compensation.marked`, DC30), every
other run `Steps` from `s`, and while no run of the key resumes
a group or no run holds `scope`, it releases nothing: every record retained in a scope occurrence `s` had issued stays
as it was, and every run it leaves is of the key, one of `s`'s or freshly scoped. -/
structure AdvanceFormed (precedes : Compensable → Compensable → Prop) (scope : ScopeOccurrenceId) (trigger : OccurrenceName)
    (s t : State) : Prop where
  tame : Tame t
  moves : Moves s t
  counted : ∀ n, (completions t.slots.compensation).count n ≤ (completions s.slots.compensation).count n
  runs : ∀ run ∈ t.slots.compensation.runs,
    (run ∈ s.slots.compensation.runs ∧ ¬ Keyed scope trigger run) ∨ Good precedes run
  kept : Laws.Compensation.Unheld s scope → ∀ run ∈ s.slots.compensation.runs, ¬ Keyed scope trigger run →
    run ∈ t.slots.compensation.runs
  keyedSteps : ∀ next ∈ t.slots.compensation.runs, Keyed scope trigger next →
    ∃ first ∈ s.slots.compensation.runs, Keyed scope trigger first ∧ ∃ released started,
      Advances precedes released next started ∧ released.pending = first.pending ∧ released.trigger = first.trigger
  steps : ∀ next ∈ t.slots.compensation.runs, ¬ Keyed scope trigger next → Steps precedes s next
  direct : ((∀ run ∈ s.slots.compensation.runs, Keyed scope trigger run → endsGroup run.onEnd = false) ∨
      Laws.Compensation.Unheld s scope) →
    (∀ record, Laws.State.ScopeIssued s record.scope →
      (record ∈ t.slots.compensation.retained.values ↔ record ∈ s.slots.compensation.retained.values)) ∧
    (∀ next ∈ t.slots.compensation.runs, Keyed scope trigger next ∨ next ∈ s.slots.compensation.runs ∨
      ¬ Laws.State.ScopeIssued s next.scope) ∧
    ∀ record ∈ t.slots.compensation.retained.values, record ∈ s.slots.compensation.retained.values ∨
      ∃ run ∈ s.slots.compensation.runs, Keyed scope trigger run ∧ record.completion ∈ childrenCompletions run.pending.values
  scopesKept : Laws.Compensation.Unheld s scope → ∀ entry ∈ s.scopes, entry ∈ t.scopes

/-- What an advance of the run keyed by `scope` and `trigger` needs so the children its handlers retain displace no
retained record: that run's pending records are `Free`, and so is every run's unless no run holds `scope`, when the
advance releases no context. -/
def AdvanceFree (s : State) (scope : ScopeOccurrenceId) (trigger : OccurrenceName) : Prop :=
  (∀ run ∈ s.slots.compensation.runs, Keyed scope trigger run → Free s run.pending.values) ∧
    (Laws.Compensation.Unheld s scope ∨ FreeRuns s)

theorem AdvanceFree.of_freeRuns {s : State} {scope : ScopeOccurrenceId} {trigger : OccurrenceName} (free : FreeRuns s) :
    AdvanceFree s scope trigger :=
  ⟨fun run inside _ => free run inside, .inr free⟩

/-- What `Compensation.advance` keeps at `fuel`, of a run whose scope occurrence stands (`Laws.Compensation.AdvanceKeeps`
reads the same premise). -/
def AdvanceKept (precedes : Compensable → Compensable → Prop) (ctx : Ctx) (fuel : Nat) : Prop :=
  ∀ scope trigger s t, Tame s → RunsReadied precedes s → scope ∈ scopeIds s → AdvanceFree s scope trigger →
    Feature.Compensation.advance ctx scope trigger s fuel = .ok t →
    AdvanceFormed precedes scope trigger s t

/-- What `Compensation.release` keeps at `fuel`, of a context that stands, from the run found holding it. -/
def ReleaseKept (precedes : Compensable → Compensable → Prop) (ctx : Ctx) (fuel : Nat) : Prop :=
  ∀ context owner s t, Tame s → RunsReadied precedes s → context ∈ scopeIds s → FreeRuns s →
    s.slots.compensation.holder? context = some owner →
      Feature.Compensation.release ctx context owner s fuel = .ok t → ReleaseFormed precedes s t

/-- What `Compensation.beginHandler` keeps at `fuel`, in a scope occurrence that stands, for a trigger a run of the
state holds. -/
def BeginKept (precedes : Compensable → Compensable → Prop) (ctx : Ctx) (fuel : Nat) : Prop :=
  ∀ trigger scope s record t context, Tame s → RunsReadied precedes s → scope ∈ scopeIds s →
    (∃ run ∈ s.slots.compensation.runs, run.trigger = trigger) → Free s [record] →
    Feature.Compensation.beginHandler ctx trigger scope s record fuel = .ok (t, context) →
      BegunFormed precedes scope [record] [context] s t

/-- A state that is `s` or `s` with an untriggered signal queued holds `s`'s scope occurrences. -/
theorem quieted_scopes {s t : State} (quieted : Quieted s t) : t.scopes = s.scopes := by
  rcases quieted with rfl | ⟨signal, _, rfl⟩
  · rfl
  · rw [Laws.State.signal_eq]

/-! The State layer's compensation primitives, each read as `s` holding the compensation slot it writes. -/

theorem storeRun_stored (s : State) (run : CompensationRun) :
    s.storeRun run = stored s (s.slots.compensation.putRun run) (s.reachReported (s.slots.compensation.putReach run)) :=
  Laws.State.storeRun_eq s run

theorem retain_stored (s : State) (taken : List Issue) (added : List Compensable) :
    s.retain taken added = stored s { s.slots.compensation with
      retained := (s.slots.compensation.retained.without taken).adding (·.completion) id added
      retainedIn := retainedReindex s.slots.compensation.retainedIn s.slots.compensation.retained
        ((s.slots.compensation.retained.without taken).adding (·.completion) id added) (taken ++ added.map (·.completion))
      touchedRetained := (s.slots.compensation.touchedRetained.without taken).adding (·.completion) (fun _ => ()) added } :=
  Laws.State.retain_eq s taken added

theorem eraseRun_stored (s : State) (key : RunKey) :
    s.eraseRun key = stored s (s.slots.compensation.removeRun key) (s.reachReported (s.slots.compensation.removeReach key)) :=
  Laws.State.eraseRun_eq s key

theorem unholdRun_stored (s : State) (key : RunKey) (context : ScopeOccurrenceId) :
    s.unholdRun key context = stored s (s.slots.compensation.unholdContext key context) :=
  Laws.State.unholdRun_eq s key context

theorem dropRuns_stored (s : State) (inside : List ScopeOccurrenceId) :
    s.dropRuns inside = stored s (s.slots.compensation.dropScopes inside)
      (s.reachReported (s.slots.compensation.dropReach inside)) :=
  Laws.State.dropRuns_eq s inside

/-- A begun record's children hold no completion position but its own children's. -/
theorem begunChildren_within (record : Compensable) (context : ScopeOccurrenceId) {n : Issue}
    (held : n ∈ completionsIn (Feature.Compensation.begunChildren record context)) :
    n ∈ childrenCompletions [record] := by
  rw [childrenCompletions_one]
  exact List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr held)
    (Laws.Compensation.begunChildren_count record context n))

/-- A begun record whose children are apart begins children holding their positions apart. -/
theorem begunChildren_nodup {record : Compensable} (context : ScopeOccurrenceId)
    (apart : (childrenCompletions [record]).Nodup) :
    (completionsIn (Feature.Compensation.begunChildren record context)).Nodup := by
  rw [List.nodup_iff_count] at apart ⊢
  intro n
  have one := apart n
  rw [childrenCompletions_one] at one
  exact Nat.le_trans (Laws.Compensation.begunChildren_count record context n) one

/-- Records keyed afresh are some of the records listed. -/
theorem recordsOf_fewer (records : List Compensable) :
    Laws.State.Fewer (Feature.Compensation.recordsOf records).values records := by
  classical
  rw [Laws.Compensation.recordsOf_eq, Laws.State.Keyed.values_eq]
  exact fewer_of_subset (Laws.State.Keyed.nodup_of_map
    (Laws.State.Keyed.values_nodup (Laws.State.Keyed.keyedOn_ofList records)))
    fun _ inside => Laws.State.Keyed.mem_ofList_sub inside

/-- Records apart added under their own positions, none where a retained record sits, displace no retained record. -/
theorem mem_adding_free {retained : Records Compensable} (keyed : Laws.State.Keyed.KeyedOn (·.completion) retained)
    {added : List Compensable} (nodup : (added.map (·.completion)).Nodup)
    (fresh : ∀ old ∈ retained.values, ∀ new ∈ added, old.completion ≠ new.completion) {record : Compensable} :
    record ∈ (retained.adding (·.completion) id added).values ↔ record ∈ retained.values ∨ record ∈ added := by
  constructor
  · exact Laws.Compensation.mem_adding
  · rintro (old | new)
    · obtain ⟨k, found⟩ := Laws.State.Keyed.mem_values_iff.mp old
      have named : record.completion = k := keyed k record found
      refine Laws.State.Keyed.mem_values_iff.mpr ⟨k, ?_⟩
      rw [Laws.State.adding_getElem?_of_absent _ _ _ _ fun entry inside same =>
        fresh record old entry inside (named.trans same.symm)]
      exact found
    · have present := Laws.State.adding_contains_of_mem retained (·.completion) id new
      rw [Std.ExtTreeMap.contains_eq_isSome_getElem?, Option.isSome_iff_exists] at present
      obtain ⟨held, found⟩ := present
      rcases Laws.State.adding_getElem?_cases found with old | ⟨entry, inside, same, rfl⟩
      · exact absurd (keyed _ held old) fun named =>
          fresh held (Laws.State.Keyed.mem_values_iff.mpr ⟨_, old⟩) record new named
      · obtain rfl := Laws.Compensation.same_of_nodup_map nodup inside new same
        exact Laws.State.Keyed.mem_values_iff.mpr ⟨_, found⟩

/-- What the advance of a group's nested run, just stored in a context entered afresh, starts from (`AdvanceKept`'s
premises), and that no run holds the context yet. -/
theorem grouped_advances {precedes : Compensable → Compensable → Prop} {element : ElementId} {scope : ScopeOccurrenceId}
    {s : State} {locals : List (String × Value)} {record : Compensable} {run : CompensationRun} (tame : Tame s)
    (readied : RunsReadied precedes s) (stands : scope ∈ scopeIds s) (free : Free s [record])
    (placed : run.scope = (s.enterScope element scope locals none).2) (idle : run.running = ∅)
    (unreadied : run.readied = ∅) (pendingKeyed : Laws.State.Keyed.KeyedOn (·.completion) run.pending)
    (within : Laws.State.Fewer run.pending.values (Feature.Compensation.begunChildren record run.scope)) :
    Tame (withRun (s.enterScope element scope locals none).1 run) ∧
      RunsReadied precedes (withRun (s.enterScope element scope locals none).1 run) ∧
      run.scope ∈ scopeIds (withRun (s.enterScope element scope locals none).1 run) ∧
      AdvanceFree (withRun (s.enterScope element scope locals none).1 run) run.scope run.trigger ∧
      Laws.Compensation.Unheld (withRun (s.enterScope element scope locals none).1 run) run.scope := by
  obtain ⟨-, slots, -⟩ := entered_eq s element scope locals
  obtain ⟨unissued, -, -⟩ := entered_fresh tame element stands locals
  rw [← placed] at unissued
  have keys : ∀ other ∈ s.slots.compensation.runs, other.scope ≠ run.scope := fun other inside same => by
    have issued := tame.runsIssued other inside
    rw [same] at issued
    exact unissued issued
  have retainedSame : (withRun (s.enterScope element scope locals none).1 run).slots.compensation.retained =
      s.slots.compensation.retained := by
    simp only [withRun, stored, Laws.State.putRun_retained, slots]
  have unheld : Laws.Compensation.Unheld (withRun (s.enterScope element scope locals none).1 run) run.scope :=
    fun other inside running => by
      simp only [withRun, stored, slots, Laws.State.putRun_runs] at inside
      rcases Laws.State.mem_put_or inside with old | same
      · exact unissued (tame.running other old _ running)
      · rw [same, idle] at running
        simp at running
  have pendingWithin : ∀ n ∈ completionsIn run.pending.values, n ∈ childrenCompletions [record] := fun n inside =>
    begunChildren_within record run.scope ((Fewer.flatMap completionsOf within).subset inside)
  refine ⟨tame_withRun tame element stands locals placed idle pendingKeyed, fun other inside => ?_,
    (entered_scopeIds tame element stands locals _).mpr (.inr placed), ?_, unheld⟩
  · simp only [withRun, stored, slots, Laws.State.putRun_runs] at inside
    rcases Laws.State.mem_put_or inside with old | same
    · exact readied other old
    · rw [same]
      exact fun _ none => by rw [unreadied] at none; simp at none
  · refine ⟨fun other inside keyed => ?_, .inl unheld⟩
    simp only [withRun, stored, slots, Laws.State.putRun_runs] at inside
    rcases Laws.State.mem_put_or inside with old | same
    · exact absurd keyed.1 (keys other old)
    · rw [same]
      refine ⟨List.Nodup.sublist (childrenCompletions_sublist _)
        ((Fewer.flatMap completionsOf within).nodup (begunChildren_nodup run.scope free.1)), fun other member held => ?_⟩
      rw [retainedSame] at member
      exact free.2 other member (pendingWithin _ ((childrenCompletions_sublist _).subset held))

/-- A group's nested run, begun in a context entered afresh with some of the record's begun children pending, keeps
what `BeginKept` says, given what its advance keeps. -/
theorem begin_grouped {precedes : Compensable → Compensable → Prop} {ctx : Ctx} {less : Nat}
    (advances : AdvanceKept precedes ctx less) {element : ElementId} {scope : ScopeOccurrenceId} {s t : State}
    {locals : List (String × Value)} {record : Compensable} {run : CompensationRun} (tame : Tame s)
    (readied : RunsReadied precedes s) (stands : scope ∈ scopeIds s)
    (source : ∃ other ∈ s.slots.compensation.runs, other.trigger = run.trigger) (free : Free s [record])
    (placed : run.scope = (s.enterScope element scope locals none).2) {context : ScopeOccurrenceId}
    (at_ : run.scope = context) {trigger : OccurrenceName} (named : run.trigger = trigger) (idle : run.running = ∅)
    (unreadied : run.readied = ∅) (grouped : run.onEnd = .group)
    (pendingKeyed : Laws.State.Keyed.KeyedOn (·.completion) run.pending)
    (within : Laws.State.Fewer run.pending.values (Feature.Compensation.begunChildren record run.scope))
    (nested : Feature.Compensation.advance ctx context trigger
      (withRun (s.enterScope element scope locals none).1 run) less = .ok t) :
    BegunFormed precedes scope [record] [context] s t := by
  subst at_ named
  obtain ⟨contextEq, slots, -⟩ := entered_eq s element scope locals
  have scopes := entered_scopes tame element stands locals
  obtain ⟨unissued, issuedNew, grows⟩ := entered_fresh tame element stands locals
  rw [← placed] at unissued issuedNew
  have keys : ∀ other ∈ s.slots.compensation.runs, other.scope ≠ run.scope := fun other inside same => by
    have issued := tame.runsIssued other inside
    rw [same] at issued
    exact unissued issued
  have freshNew : ∀ other ∈ (s.enterScope element scope locals none).1.slots.compensation.runs,
      other.scope ≠ run.scope := fun other inside => by
    rw [slots] at inside
    exact keys other inside
  have retainedSame : (withRun (s.enterScope element scope locals none).1 run).slots.compensation.retained =
      s.slots.compensation.retained := by
    simp only [withRun, stored, Laws.State.putRun_retained, slots]
  have pendingWithin : ∀ n ∈ completionsIn run.pending.values, n ∈ childrenCompletions [record] := fun n inside =>
    begunChildren_within record run.scope ((Fewer.flatMap completionsOf within).subset inside)
  obtain ⟨tameNested, readiedNested, standsNested, ⟨nestedFree, unheld⟩⟩ :=
    grouped_advances tame readied stands free placed idle unreadied pendingKeyed within
  have post := advances _ _ _ _ tameNested readiedNested standsNested nestedFree nested
  have direct := post.direct (.inr unheld)
  refine ⟨post.tame, (moves_withRun tame element stands locals (by simp [grouped, endsGroup]) source).trans
      post.moves, fun n => ?_, fun other inside => ?_, fun other inside => ?_, fun context' inside => ?_,
    fun record' below => ?_, fun later inside => ?_,
    fun entry inside => post.scopesKept unheld entry ((scopes entry).mpr (.inl inside)),
    fun context' inside => (by
      rw [List.mem_singleton.mp inside, placed, contextEq]; exact Laws.State.ScopeOccurrenceId.parent?_child _ _ _),
    (List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩), fun other inside => ?_⟩
  · have bound := post.counted n
    have perm := ((withRun_runs freshNew).flatMap_right runCompletions).count_eq n
    have pendingBound : (completionsIn run.pending.values).count n ≤ (childrenCompletions [record]).count n := by
      rw [childrenCompletions_one]
      exact Nat.le_trans (Fewer.count_le (Fewer.flatMap completionsOf within) n)
        (Laws.Compensation.begunChildren_count record run.scope n)
    have runCount : (runCompletions run).count n ≤ (childrenCompletions [record]).count n := by
      simp only [runCompletions, idle, Laws.State.Keyed.empty_values, List.map_nil, List.append_nil]
      exact pendingBound
    simp only [count_completions] at bound ⊢
    rw [perm, retainedSame] at bound
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.count_append, slots]
      at bound
    omega
  · rcases post.runs other inside with ⟨old, differ⟩ | good
    · simp only [withRun, stored, slots, Laws.State.putRun_runs] at old
      rcases Laws.State.mem_put_or old with older | same
      · exact .inl older
      · exact absurd ⟨by rw [same], by rw [same]⟩ differ
    · exact .inr good
  · refine post.kept unheld other (by
        simp only [withRun, stored, slots, Laws.State.putRun_runs]
        exact Laws.State.mem_put_old inside (Laws.State.key_ne_of_scope fun same => keys other inside same))
      fun keyed => keys other inside keyed.1
  · rw [List.mem_singleton.mp inside]
    exact ⟨unissued, post.moves.grows.issued issuedNew⟩
  · have kept := direct.1 record' (grows.issued below)
    rw [retainedSame] at kept
    exact kept
  · rcases direct.2.1 later inside with keyed | old | fresh
    · exact .inr (by rw [keyed.1]; exact unissued)
    · simp only [withRun, stored, slots, Laws.State.putRun_runs] at old
      rcases Laws.State.mem_put_or old with older | same
      · exact .inl older
      · exact .inr (by rw [same]; exact unissued)
    · exact .inr fun held => fresh (grows.issued held)
  · rcases direct.2.2 other inside with old | ⟨owner, member, keyed, held⟩
    · rw [retainedSame] at old
      exact .inl old
    · simp only [withRun, stored, slots, Laws.State.putRun_runs] at member
      rcases Laws.State.mem_put_or member with older | same
      · exact absurd keyed.1 (keys owner older)
      · rw [same] at held
        exact .inr (pendingWithin _ ((childrenCompletions_sublist _).subset held))

/-- `Compensation.beginHandler` keeps what `BeginKept` says, given what the advance of a group's nested run keeps. -/
theorem begin_formed {precedes : Compensable → Compensable → Prop} {ctx : Ctx} {less : Nat}
    (advances : AdvanceKept precedes ctx less) {trigger : OccurrenceName} {scope : ScopeOccurrenceId} {s : State}
    {record : Compensable} {t : State} {context : ScopeOccurrenceId} (tame : Tame s) (readied : RunsReadied precedes s)
    (stands : scope ∈ scopeIds s) (source : ∃ run ∈ s.slots.compensation.runs, run.trigger = trigger)
    (free : Free s [record])
    (ran : Feature.Compensation.beginHandler ctx trigger scope s record (less + 1) = .ok (t, context)) :
    BegunFormed precedes scope [record] [context] s t := by
  obtain ⟨less', entered, began, ⟨facts, same, ⟨rfl, begun⟩⟩⟩ := Laws.Compensation.beginHandler_spec ran
  refine BegunFormed.recorded ?_ facts
  obtain rfl : less' = less := (Nat.succ.inj same).symm
  rcases begun with ⟨_, entering, nested⟩ | ⟨handler, element, _, ⟨_, rest⟩⟩
  · obtain ⟨rfl, rfl⟩ : entered = _ ∧ context = _ :=
      ⟨(congrArg Prod.fst entering).symm, (congrArg Prod.snd entering).symm⟩
    rw [storeRun_stored] at nested
    refine begin_grouped advances tame readied stands ?_ free ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ nested
    · exact source
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · dsimp only
      rw [Laws.Compensation.recordsOf_eq]
      exact Laws.State.Keyed.keyedOn_ofList _
    · dsimp only
      exact (recordsOf_fewer _).trans (Laws.State.Fewer.of_perm (List.mergeSort_perm _ _))
  · obtain ⟨_, _, entering, rfl⟩ := rest
    obtain ⟨rfl, rfl⟩ : entered = _ ∧ context = _ :=
      ⟨(congrArg Prod.fst entering).symm, (congrArg Prod.snd entering).symm⟩
    obtain ⟨contextEq, slots, -⟩ := entered_eq s handler scope record.snapshot.toList
    have scopes := entered_scopes tame handler stands record.snapshot.toList
    obtain ⟨unissued, issuedNew, _⟩ := entered_fresh tame handler stands record.snapshot.toList
    have added : ∀ child ∈ Feature.Compensation.begunChildren record
        (s.enterScope handler scope record.snapshot.toList none).2, child.completion ∈ childrenCompletions [record] :=
      fun child inside => begunChildren_within record _ (List.mem_flatMap.mpr ⟨child, inside, by
        rw [completionsOf_eq]; exact List.mem_cons_self⟩)
    have apart : ((Feature.Compensation.begunChildren record
        (s.enterScope handler scope record.snapshot.toList none).2).map (·.completion)).Nodup := by
      have whole := begunChildren_nodup (s.enterScope handler scope record.snapshot.toList none).2 free.1
      rw [List.nodup_iff_count] at whole ⊢
      intro n
      have split := count_completionsIn n (Feature.Compensation.begunChildren record
        (s.enterScope handler scope record.snapshot.toList none).2)
      have one := whole n
      omega
    have memIff := fun (other : Compensable) => mem_adding_free (retained := s.slots.compensation.retained)
      tame.recordsKeyed.1 apart (fun old inside new member same => free.2 old inside (same ▸ added new member))
      (record := other)
    rw [retain_stored]
    have tameHandled := tame_withRetained tame handler stands record.snapshot.toList
      (records := Feature.Compensation.begunChildren record (s.enterScope handler scope record.snapshot.toList none).2)
      (Laws.Compensation.begunChildren_scope record _)
    suffices formed : BegunFormed precedes scope [record] [(s.enterScope handler scope record.snapshot.toList none).2] s
        (withRetained (s.enterScope handler scope record.snapshot.toList none).1
          (Feature.Compensation.begunChildren record (s.enterScope handler scope record.snapshot.toList none).2)) by
      split
      · exact formed.stand _ _ _ _
      · exact formed.signal (Laws.Step.untriggered_begin _)
    refine ⟨tameHandled, moves_withRetained tame handler stands record.snapshot.toList _, fun n => ?_, fun run inside => .inl ?_, fun run inside => ?_,
      fun context' inside => ?_, fun record' below => ?_, fun next inside => .inl ?_, fun entry inside => ?_,
      fun context' inside => (by
        rw [List.mem_singleton.mp inside, contextEq]; exact Laws.State.ScopeOccurrenceId.parent?_child _ _ _),
      (List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩), fun other inside => ?_⟩
    · have fewer := Laws.State.Keyed.values_nodup (Laws.State.Keyed.Sub.keyed (Laws.State.Keyed.Sub.refl _)
        (adding_keyed tame.recordsKeyed.1 (Feature.Compensation.begunChildren record
          (s.enterScope handler scope record.snapshot.toList none).2)))
      rw [← Laws.State.Keyed.values_eq] at fewer
      have values : Laws.State.Fewer (s.slots.compensation.retained.adding (·.completion) id
          (Feature.Compensation.begunChildren record (s.enterScope handler scope record.snapshot.toList none).2)).values
          (s.slots.compensation.retained.values ++ Feature.Compensation.begunChildren record
            (s.enterScope handler scope record.snapshot.toList none).2) := by
        classical
        exact fewer_of_subset (Laws.State.Keyed.nodup_of_map fewer) fun other inside =>
          List.mem_append.mpr ((memIff other).mp inside)
      have bound : (completionsIn (s.slots.compensation.retained.adding (·.completion) id
          (Feature.Compensation.begunChildren record (s.enterScope handler scope record.snapshot.toList none).2)).values).count n ≤
          (completionsIn s.slots.compensation.retained.values).count n + (completionsIn
            (Feature.Compensation.begunChildren record (s.enterScope handler scope record.snapshot.toList none).2)).count n := by
        have counted := Fewer.count_le (Fewer.flatMap completionsOf values) n
        rw [List.flatMap_append, List.count_append] at counted
        exact counted
      have children : (completionsIn (Feature.Compensation.begunChildren record
          (s.enterScope handler scope record.snapshot.toList none).2)).count n ≤ (childrenCompletions [record]).count n := by
        rw [childrenCompletions_one]
        exact Laws.Compensation.begunChildren_count record _ n
      simp only [withRetained, stored, slots, count_completions, Compensations.runs, Laws.State.without_nil]
      omega
    · simpa only [withRetained, stored, slots] using inside
    · simpa only [withRetained, stored, slots] using inside
    · rw [List.mem_singleton.mp inside]
      exact ⟨unissued, issuedNew⟩
    · simp only [withRetained, stored, slots, Laws.State.without_nil]
      rw [memIff]
      constructor
      · rintro (old | new)
        · exact old
        · rw [Laws.Compensation.begunChildren_scope record _ _ new] at below
          exact absurd below unissued
      · exact .inl
    · simpa only [withRetained, stored, slots] using inside
    · exact (scopes entry).mpr (.inl inside)
    · simp only [withRetained, stored, slots, Laws.State.without_nil] at inside
      rcases (memIff other).mp inside with old | new
      · exact .inl old
      · exact .inr (added other new)

/-- Beginning the handlers of `started` one after another keeps what each begin keeps. -/
theorem chain_formed {precedes : Compensable → Compensable → Prop} {ctx : Ctx} {less : Nat}
    (begins : BeginKept precedes ctx less) {trigger : OccurrenceName} {scope : ScopeOccurrenceId} {s t : State}
    {started : List (ScopeOccurrenceId × Compensable)}
    (chain : BeginsEach (fun current record => Feature.Compensation.beginHandler ctx trigger scope current record less)
      s started t) (tame : Tame s) (readied : RunsReadied precedes s) (stands : scope ∈ scopeIds s)
    (source : ∃ run ∈ s.slots.compensation.runs, run.trigger = trigger) (free : Free s (started.map (·.2))) :
    BegunFormed precedes scope (started.map (·.2)) (started.map (·.1)) s t := by
  induction chain with
  | nil s =>
    exact ⟨tame, .refl s, fun n => by simp [childrenCompletions], fun run inside => .inl inside, fun _ inside => inside,
      fun _ inside => (by cases inside), fun _ _ => Iff.rfl, fun _ inside => .inl inside, fun _ inside => inside,
      fun _ inside => (by cases inside), List.nodup_nil, fun _ inside => .inl inside⟩
  | cons began _ ih =>
    obtain ⟨freeHead, freeRest, apartRest⟩ := Free.cons free
    have first := begins _ _ _ _ _ _ tame readied stands source freeHead began
    obtain ⟨run, member, named⟩ := source
    have later := ih first.tame (readied.of_runs first.runs) (by
      obtain ⟨entry, inside, same⟩ := List.mem_map.mp stands
      exact List.mem_map.mpr ⟨entry, first.scopesKept entry inside, same⟩) ⟨run, first.kept run member, named⟩
      ⟨freeRest.1, fun other inside held => by
        rcases first.grown other inside with old | new
        · exact freeRest.2 other old held
        · exact apartRest _ new held⟩
    refine ⟨later.tame, first.moves.trans later.moves, fun n => ?_, fun run inside => ?_,
      fun run inside => later.kept run (first.kept run inside), fun context inside => ?_,
      fun record below => (later.retained record (first.moves.grows.issued below)).trans
        (first.retained record below), fun next inside => ?_,
      fun entry inside => later.scopesKept entry (first.scopesKept entry inside), fun context inside => ?_, ?_,
      fun other inside => ?_⟩
    · have one := first.counted n
      have two := later.counted n
      simp only [List.map_cons, childrenCompletions, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.count_append] at one two ⊢
      omega
    · rcases later.runs run inside with old | good
      · exact first.runs run old
      · exact .inr good
    · simp only [List.map_cons, List.mem_cons] at inside
      rcases inside with rfl | rest
      · have bounds := first.fresh _ (List.mem_singleton_self _)
        exact ⟨bounds.1, later.moves.grows.issued bounds.2⟩
      · have bounds := later.fresh _ rest
        exact ⟨fun held => bounds.1 (first.moves.grows.issued held), bounds.2⟩
    · rcases later.plain next inside with old | fresh
      · exact first.plain next old
      · exact .inr fun held => fresh (first.moves.grows.issued held)
    · simp only [List.map_cons, List.mem_cons] at inside
      rcases inside with rfl | rest
      · exact first.parented _ (List.mem_singleton_self _)
      · exact later.parented _ rest
    · simp only [List.map_cons]
      refine List.nodup_cons.mpr ⟨fun inside => ?_, later.distinct⟩
      exact (later.fresh _ inside).1 (first.fresh _ (List.mem_singleton_self _)).2
    · simp only [List.map_cons]
      rw [childrenCompletions_cons]
      rcases later.grown other inside with old | new
      · rcases first.grown other old with older | newer
        · exact .inl older
        · exact .inr (List.mem_append_left _ newer)
      · exact .inr (List.mem_append_right _ new)

/-- A run of another key is no `isRun` of that key. -/
theorem isRun_false {scope : ScopeOccurrenceId} {trigger : OccurrenceName} {run : CompensationRun} :
    Feature.Compensation.isRun scope trigger run = false ↔ ¬ Keyed scope trigger run := by
  rw [← Laws.Compensation.isRun_iff]
  simp

/-- An advance whose result holds the runs of `s` but those of its key keeps what `AdvanceKept` says. -/
theorem advanceFormed_filtered {precedes : Compensable → Compensable → Prop} {scope : ScopeOccurrenceId}
    {trigger : OccurrenceName} {s t : State} (tame : Tame t) (moves : Moves s t)
    (counted : ∀ n, (completions t.slots.compensation).count n ≤ (completions s.slots.compensation).count n)
    (runs : t.slots.compensation.runs = s.slots.compensation.runs.filter (!Feature.Compensation.isRun scope trigger ·))
    (retained : t.slots.compensation.retained = s.slots.compensation.retained) (scopes : t.scopes = s.scopes) :
    AdvanceFormed precedes scope trigger s t := by
  have left : ∀ run ∈ t.slots.compensation.runs, run ∈ s.slots.compensation.runs ∧ ¬ Keyed scope trigger run :=
    fun run inside => by
      rw [runs, List.mem_filter, Bool.not_eq_true', isRun_false] at inside
      exact inside
  refine ⟨tame, moves, counted, fun run inside => .inl (left run inside), fun _ run inside other => ?_,
    fun next inside keyed => absurd keyed (left next inside).2,
    fun next inside _ => .inr ⟨next, (left next inside).1, rfl, rfl, .inl rfl⟩,
    fun _ => ⟨fun record _ => by rw [retained], fun next inside => .inr (.inl (left next inside).1),
      fun record inside => .inl (by rw [← retained]; exact inside)⟩,
    fun _ _ inside => scopes ▸ inside⟩
  rw [runs, List.mem_filter, Bool.not_eq_true', isRun_false]
  exact ⟨inside, other⟩

/-- An advance under the kernel's dependency is one under the lane relation's. -/
theorem advances_of {ctx : Ctx} {precedes : Compensable → Compensable → Prop}
    (orders : ∀ record other, Feature.Compensation.precedes ctx record other = true ↔ precedes record other)
    {run after : CompensationRun} {started : List Compensable}
    (law : Advances (Feature.Compensation.precedes ctx · · = true) run after started) : Advances precedes run after started := by
  simpa only [Advances, ready_iff orders] using law

/-- Queuing an untriggered signal after an advance keeps what the advance kept. -/
theorem AdvanceFormed.quieted {precedes : Compensable → Compensable → Prop} {scope : ScopeOccurrenceId}
    {trigger : OccurrenceName} {s u t : State} (form : AdvanceFormed precedes scope trigger s u) (quieted : Quieted u t) :
    AdvanceFormed precedes scope trigger s t := by
  have slots := quieted.slots
  have scopes := quieted_scopes quieted
  refine ⟨quieted.tame form.tame, form.moves.trans quieted.moves, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [slots, scopes] <;>
    first | exact form.counted | exact form.runs | exact form.kept | exact form.keyedSteps | exact form.steps | exact form.direct | exact form.scopesKept

/-- Queuing readiness signals after an advance keeps what the advance kept (DC30). -/
theorem AdvanceFormed.readies {precedes : Compensable → Compensable → Prop} {scope : ScopeOccurrenceId}
    {trigger : OccurrenceName} {s : State} {signal : Issue → Signal}
    (shaped : ∀ completion, ∃ scope trigger ordinal, signal completion = .compensationReady scope trigger ordinal) :
    ∀ (marks : List Issue) {u : State}, AdvanceFormed precedes scope trigger s u →
      AdvanceFormed precedes scope trigger s (marks.foldl (fun current completion => current.signal (signal completion)) u)
  | [], _, form => form
  | completion :: rest, _, form => by
    obtain ⟨_, _, _, same⟩ := shaped completion
    simp only [List.foldl_cons]
    refine AdvanceFormed.readies shaped rest (form.quieted (.inr ⟨_, ?_, rfl⟩))
    rw [same]
    exact ⟨fun _ _ _ _ _ same => Signal.noConfusion same, fun _ _ same => Signal.noConfusion same⟩

/-- An advance keeps what a release keeps: each run of its key `Steps` from the first run of `s` of that key. -/
theorem AdvanceFormed.release {precedes : Compensable → Compensable → Prop} {scope : ScopeOccurrenceId}
    {trigger : OccurrenceName} {s t : State} (form : AdvanceFormed precedes scope trigger s t) : ReleaseFormed precedes s t := by
  refine ⟨form.tame, form.moves, form.counted, fun run inside => ?_, fun next inside => ?_⟩
  · rcases form.runs run inside with ⟨old, -⟩ | good
    · exact .inl old
    · exact .inr good
  · by_cases keyed : Keyed scope trigger next
    · obtain ⟨first, member, firstKeyed, stepped⟩ := form.keyedSteps next inside keyed
      exact .inr ⟨first, member, firstKeyed.1.trans keyed.1.symm, firstKeyed.2.trans keyed.2.symm, .inr stepped⟩
    · exact form.steps next inside keyed

/-- A readiness marked by a fold of inserts is one marked before or one of the marks. -/
theorem mem_marks {readied : Records Unit} {completion : Issue} :
    ∀ {marks : List Issue}, completion ∈ marks.foldl (fun readied mark => readied.insert mark ()) readied →
      completion ∈ readied ∨ completion ∈ marks
  | [], inside => .inl inside
  | mark :: rest, inside => by
    rw [List.foldl_cons] at inside
    rcases mem_marks inside with old | later
    · rcases Std.ExtTreeMap.mem_insert.mp old with same | older
      · exact .inr (List.mem_cons.mpr (.inl (Std.LawfulEqOrd.eq_of_compare same).symm))
      · exact .inl older
    · exact .inr (List.mem_cons_of_mem _ later)

/-- Marking the joins `Compensation.newlyReady` finds keeps a run's readied joins unblocked: it marks only pending joins
that no record the run holds blocks, each under its own position. -/
theorem marked_unblocked {ctx : Ctx} {precedes : Compensable → Compensable → Prop}
    (orders : ∀ record other, Feature.Compensation.precedes ctx record other = true ↔ precedes record other)
    {run : CompensationRun} (keyed : Laws.State.Keyed.KeyedOn (·.completion) run.pending)
    (unblocked : ReadiedUnblocked precedes run) :
    ReadiedUnblocked precedes { run with
      readied := (Feature.Compensation.newlyReady ctx run).foldl (fun readied completion => readied.insert completion ())
        run.readied } := by
  intro completion inside
  rcases mem_marks inside with old | new
  · exact unblocked completion old
  · obtain ⟨record, pending, named, none⟩ := Laws.Compensation.newlyReady_unblocked new
    obtain ⟨k, found⟩ := Laws.State.Keyed.mem_values_iff.mp pending
    obtain rfl : k = completion := (keyed k record found).symm.trans named
    exact ⟨record, found, fun other held first =>
      (List.any_eq_false.mp none) other held ((orders record other).mpr first)⟩

/-- The handlers begun in contexts apart from the running ones hold some of the running ones and the begun ones. -/
theorem withStarted_fewer {running : TreeMap ScopeOccurrenceId Compensable compare}
    {started : List (ScopeOccurrenceId × Compensable)} (apart : Laws.Compensation.StartsApart running started) :
    Laws.State.Fewer (Laws.Compensation.withStarted running started).values (running.values ++ started.map (·.2)) := by
  classical
  have pairs : Laws.State.Fewer (Laws.Compensation.withStarted running started).toList (running.toList ++ started) := by
    refine fewer_of_subset ?_ fun entry inside => ?_
    · exact (Std.ExtTreeMap.distinct_keys_toList).imp fun differ same => differ (by
        rw [same]; exact Std.ReflCmp.compare_self)
    · rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Laws.Compensation.getElem?_withStarted apart] at inside
      rcases inside with old | new
      · exact List.mem_append_left _ (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr old)
      · exact List.mem_append_right _ new
  have values := Fewer.map (·.2) pairs
  rw [List.map_append] at values
  rw [Laws.State.Keyed.values_eq, Laws.State.Keyed.values_eq]
  exact values

/-- The contexts handlers run in after beginning `started` are the running ones and the begun ones. -/
theorem mem_keys_withStarted {running : TreeMap ScopeOccurrenceId Compensable compare}
    {started : List (ScopeOccurrenceId × Compensable)} (apart : Laws.Compensation.StartsApart running started)
    {context : ScopeOccurrenceId} (inside : context ∈ (Laws.Compensation.withStarted running started).keys) :
    context ∈ running.keys ∨ context ∈ started.map (·.1) := by
  rw [Std.ExtTreeMap.mem_keys, Std.ExtTreeMap.mem_iff_isSome_getElem?, Option.isSome_iff_exists] at inside
  obtain ⟨record, found⟩ := inside
  rcases (Laws.Compensation.getElem?_withStarted apart context record).mp found with old | new
  · exact .inl (Std.ExtTreeMap.mem_keys.mpr (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [old]; rfl)))
  · exact .inr (List.mem_map.mpr ⟨_, new, rfl⟩)

/-- Beginning the handlers `started` of the run `run` of `s` keyed by `scope` and `trigger`, the advance `advanced`
of `run` with `readied` marked starts, and storing the advanced run under its key keeps what `AdvanceKept` says: what
`advance` and a join's `Signal.compensationReady` (DC30) store. -/
theorem stored_formed {precedes : Compensable → Compensable → Prop} {scope : ScopeOccurrenceId}
    {trigger : OccurrenceName} {s begun : State} {run : CompensationRun} {readied : Records Unit}
    {later : Records Compensable} {started : List (ScopeOccurrenceId × Compensable)} {reporting : List ScopeOccurrenceId}
    (runIn : run ∈ s.slots.compensation.runs) (keyed : Keyed scope trigger run)
    (post : BegunFormed precedes scope (started.map (·.2)) (started.map (·.1)) s begun)
    (apart : Laws.Compensation.StartsApart run.running started)
    (pendingKeyed : Laws.State.Keyed.KeyedOn (·.completion) run.pending)
    (laterKeyed : Laws.State.Keyed.KeyedOn (·.completion) later)
    (perm : (later.values ++ started.map (·.2)).Perm run.pending.values) (progress : run.pending ≠ ∅ ∨ run.running ≠ ∅)
    (advanced : Advances precedes { run with readied }
      { run with readied, pending := later, running := Laws.Compensation.withStarted run.running started }
      (started.map (·.2))) (unblocked : ReadiedUnblocked precedes { run with readied }) :
    AdvanceFormed precedes scope trigger s (stored begun (begun.slots.compensation.putRun
      { run with readied, pending := later, running := Laws.Compensation.withStarted run.running started }) reporting) := by
  have member := post.kept run runIn
  have split := Laws.Compensation.runList_mem_isRun _ member keyed
  have runsPerm : (stored begun (begun.slots.compensation.putRun
      { run with readied, pending := later, running := Laws.Compensation.withStarted run.running started })
        reporting).slots.compensation.runs.Perm (begun.slots.compensation.runs.filter
          (!Feature.Compensation.isRun scope trigger ·) ++
        [{ run with readied, pending := later, running := Laws.Compensation.withStarted run.running started }]) := by
    rw [stored_putRun_runs]; exact Laws.Compensation.runList_put_isRun _ keyed
  have runningKeys : ∀ context ∈ (Laws.Compensation.withStarted run.running started).keys,
      context ∈ run.running.keys ∨ context ∈ started.map (·.1) := fun context inside =>
    mem_keys_withStarted apart inside
  have startedIn : ∀ record ∈ started.map (·.2), record ∈ run.pending.values := fun record inside =>
    perm.subset (List.mem_append_right _ inside)
  refine ⟨⟨fun record inside => post.tame.retained record (by rwa [stored_putRun_retained] at inside), ?_,
    fun other inside => ?_, fun other inside context running => ?_, post.tame.scopes,
    post.tame.parents,
    fun other inside context running entry entered named => ?_, post.tame.issuer.same rfl rfl rfl rfl,
    fun other inside grouped => by
      rcases List.mem_append.mp (runsPerm.mem_iff.mp inside) with old | new
      · exact post.tame.groupsStanding other (List.mem_filter.mp old).1 grouped
      · rw [List.mem_singleton.mp new] at grouped ⊢; exact post.tame.groupsStanding run member grouped,
    post.tame.scopesKeyed, ⟨by rw [stored_putRun_retained]; exact post.tame.recordsKeyed.1, fun other inside => ?_⟩,
    fun other inside context running => ?_, Laws.State.putRun_retainedIndexed post.tame.retainedIn _⟩,
    ?_, fun n => ?_, fun other inside => ?_,
    fun _ other inside differs => ?_, fun other inside keyed' => ?_, fun other inside differs' => ?_,
    fun _ => ⟨fun record below => by rw [stored_putRun_retained]; exact post.retained record below,
      fun other inside => ?_, fun record inside => ?_⟩,
    fun _ entry inside => post.scopesKept entry inside⟩
  · exact runsKeyed _
  · rcases List.mem_append.mp (runsPerm.mem_iff.mp inside) with old | new
    · exact post.tame.runsIssued other (List.mem_filter.mp old).1
    · rw [List.mem_singleton.mp new]; exact post.tame.runsIssued run member
  · rcases List.mem_append.mp (runsPerm.mem_iff.mp inside) with old | new
    · exact post.tame.running other (List.mem_filter.mp old).1 context running
    · rw [List.mem_singleton.mp new] at running
      rcases runningKeys context running with held | begun'
      · exact post.tame.running run member context held
      · exact (post.fresh context begun').2
  · rcases List.mem_append.mp (runsPerm.mem_iff.mp inside) with old | new
    · exact post.tame.runningIn other (List.mem_filter.mp old).1 context running entry entered named
    · rw [List.mem_singleton.mp new] at running ⊢
      rcases runningKeys context running with held | begun'
      · exact post.tame.runningIn run member context held entry entered named
      · show entry.id.parent? = some run.scope
        rw [named, post.parented context begun', keyed.1]
  · rcases List.mem_append.mp (runsPerm.mem_iff.mp inside) with old | new
    · exact post.tame.recordsKeyed.2 other (List.mem_filter.mp old).1
    · rw [List.mem_singleton.mp new]; exact laterKeyed
  · rcases List.mem_append.mp (runsPerm.mem_iff.mp inside) with old | new
    · exact post.tame.children other (List.mem_filter.mp old).1 context running
    · rw [List.mem_singleton.mp new] at running ⊢
      rcases runningKeys context running with held | begun'
      · exact post.tame.children run member context held
      · exact Laws.State.ScopeOccurrenceId.parent?_eq_some.mp (by rw [post.parented context begun', keyed.1])
  · refine post.moves.trans ⟨.of_same rfl rfl (.of_eq rfl), fun entry inside => .inl inside, rfl, rfl,
      ⟨[], by simp [stored, Laws.State.allSignals], by simp⟩,
      fun key => ?_, fun other inside => ?_, fun _ inside => .inl inside, .of_eq rfl⟩
    · have same := ((split.filter (!endsGroup ·.onEnd)).map (·.trigger)).count_eq key
      unfold ungroupedTriggers
      rw [((runsPerm.filter _).map _).count_eq key]
      simp only [List.filter_append, List.map_append, List.count_append] at same ⊢
      rw [same]
      simp only [List.filter_cons, List.filter_nil]
      split <;> simp
    · rcases List.mem_append.mp (runsPerm.mem_iff.mp inside) with old | new
      · exact ⟨other, (List.mem_filter.mp old).1, rfl⟩
      · exact ⟨run, member, by rw [List.mem_singleton.mp new]⟩
  · have bound := post.counted n
    have whole := (List.Perm.flatMap_right runCompletions split).count_eq n
    have pendingCount := count_completionsIn_perm n perm
    have startedCount := count_completionsIn n (started.map (·.2))
    have runningCount := Fewer.count_le (Fewer.map (·.completion) (withStarted_fewer apart)) n
    rw [count_completions, ((runsPerm.flatMap_right runCompletions).count_eq n)]
    simp only [count_completions, stored, Laws.State.putRun_retained, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil,
      List.count_append, runCompletions, completionsIn_append, List.map_append, List.map_map, Compensations.runs]
      at bound whole pendingCount startedCount runningCount ⊢
    simp only [Function.comp_def] at startedCount runningCount ⊢
    omega
  · rcases List.mem_append.mp (runsPerm.mem_iff.mp inside) with old | new
    · have kept := List.mem_filter.mp old
      rw [Bool.not_eq_true', isRun_false] at kept
      rcases post.runs other kept.1 with older | good
      · exact .inl ⟨older, kept.2⟩
      · exact .inr good
    · rw [List.mem_singleton.mp new]
      refine .inr ⟨?_, fun record ready => Laws.Compensation.Advances.settles advanced record ready,
        unblocked.of_kept (fun _ inside => inside) (fun completion record found readiedIn => ?_)
          fun other member => ?_⟩
      · rcases progress with waiting | held
        · by_cases empty : later = ∅
          · refine .inr fun none => waiting ?_
            dsimp only at none
            have nothing : started = [] := by
              rcases started with _ | ⟨first, rest⟩
              · rfl
              · have found := (Laws.Compensation.getElem?_withStarted apart first.1 first.2).mpr
                  (.inr List.mem_cons_self)
                rw [none] at found
                simp at found
            rw [← Laws.State.Keyed.values_eq_nil]
            simp only [empty, nothing, Laws.State.Keyed.empty_values, List.map_nil, List.append_nil] at perm
            exact List.Perm.eq_nil perm.symm
          · exact .inl empty
        · refine .inr fun none => held ?_
          dsimp only at none
          rw [Std.ExtTreeMap.eq_empty_iff_forall_not_mem]
          intro context inside
          obtain ⟨record, found⟩ := Option.isSome_iff_exists.mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp inside)
          have kept := (Laws.Compensation.getElem?_withStarted apart context record).mpr (.inl found)
          rw [none] at kept
          simp at kept
      · have pending : record ∈ run.pending.values := Laws.State.Keyed.mem_values_iff.mpr ⟨_, found⟩
        have named : record.completion = completion := pendingKeyed completion record found
        have present : readied.contains completion = true := Std.ExtTreeMap.contains_iff_mem.mpr readiedIn
        have waits := (advanced.2.1 record).mpr ⟨pending, fun ready => by
          have absent : readied.contains record.completion = false := ready.2.1
          rw [named, present] at absent
          cases absent⟩
        obtain ⟨k, held⟩ := Laws.State.Keyed.mem_values_iff.mp waits
        obtain rfl : k = completion := (laterKeyed k record held).symm.trans named
        exact held
      · rcases List.mem_append.mp member with waiting | held
        · exact List.mem_append_left _ ((advanced.2.1 other).mp waiting).1
        · rcases (advanced.2.2.1 other).mp held with old | begun
          · exact List.mem_append_right _ old
          · exact List.mem_append_left _ ((advanced.1 other).mp begun).1
  · refine runsPerm.mem_iff.mpr (List.mem_append_left _ (List.mem_filter.mpr ⟨post.kept other inside, ?_⟩))
    rw [Bool.not_eq_true', isRun_false]
    exact differs
  · rcases List.mem_append.mp (runsPerm.mem_iff.mp inside) with old | new
    · have kept := List.mem_filter.mp old
      rw [Bool.not_eq_true', isRun_false] at kept
      exact absurd keyed' kept.2
    · rw [List.mem_singleton.mp new]
      exact ⟨run, runIn, keyed, { run with readied }, started.map (·.2), advanced, rfl, rfl⟩
  · rcases List.mem_append.mp (runsPerm.mem_iff.mp inside) with old | new
    · rcases post.plain other (List.mem_filter.mp old).1 with older | fresh
      · exact .inr ⟨other, older, rfl, rfl, .inl rfl⟩
      · exact .inl fresh
    · rw [List.mem_singleton.mp new] at differs'
      exact absurd keyed differs'
  · rcases List.mem_append.mp (runsPerm.mem_iff.mp inside) with old | new
    · rcases post.plain other (List.mem_filter.mp old).1 with older | fresh
      · exact .inr (.inl older)
      · exact .inr (.inr fresh)
    · rw [List.mem_singleton.mp new]
      exact .inl keyed
  · rw [stored_putRun_retained] at inside
    rcases post.grown record inside with old | new
    · exact .inl old
    · exact .inr ⟨run, runIn, keyed, childrenCompletions_mono startedIn new⟩

/-- `Compensation.advance` keeps what `AdvanceKept` says, given what the begins and releases it runs keep. -/
theorem advance_formed {precedes : Compensable → Compensable → Prop} {ctx : Ctx} {less : Nat}
    (orders : ∀ record other, Feature.Compensation.precedes ctx record other = true ↔ precedes record other)
    (begins : BeginKept precedes ctx less) (releases : ReleaseKept precedes ctx less) {scope : ScopeOccurrenceId}
    {trigger : OccurrenceName} {s t : State} (tame : Tame s) (readied : RunsReadied precedes s)
    (stands : scope ∈ scopeIds s) (free : AdvanceFree s scope trigger)
    (ran : Feature.Compensation.advance ctx scope trigger s (less + 1) = .ok t) :
    AdvanceFormed precedes scope trigger s t := by
  obtain ⟨less', run, same, rest⟩ := Laws.Compensation.advance_spec ran
  obtain rfl : less' = less := (Nat.succ.inj same).symm
  obtain ⟨first, ended | progressed⟩ := rest
  · obtain ⟨_, _, dropped, rest⟩ := ended
    obtain ⟨ended, droppedEq, endedEq, rest⟩ := rest
    obtain ⟨resumedNone, resumedComplete, resumedOccur, ⟨resumedGroup, resumedRaise⟩⟩ := rest
    rw [eraseRun_stored, Laws.State.removeRun_def] at droppedEq
    have fewer : (runList (s.slots.compensation.runMap.erase { scope, trigger })).Sublist s.slots.compensation.runs := by
      rw [Laws.Compensation.runList_erase_isRun]; exact List.filter_sublist
    have quieted : Quieted dropped ended := by
      rw [endedEq]
      cases run.leave with
      | none => exact .inl rfl
      | some occurrence => exact .inr ⟨_, Laws.Step.untriggered_cancel occurrence, rfl⟩
    subst droppedEq
    have tameEnded := quieted.tame (tame_fewer tame fewer)
    have movesEnded := (moves_fewer s fewer).trans quieted.moves
    have countedEnded : ∀ n, (completions ended.slots.compensation).count n ≤ (completions s.slots.compensation).count n :=
      fun n => by rw [quieted.slots]; exact counted_fewer s fewer n
    have runsEnded : ended.slots.compensation.runs =
        s.slots.compensation.runs.filter (!Feature.Compensation.isRun scope trigger ·) := by
      rw [quieted.slots]
      exact Laws.Compensation.runList_erase_isRun _ _ _
    have retainedEnded : ended.slots.compensation.retained = s.slots.compensation.retained := by
      rw [quieted.slots]
      rfl
    have scopesEnded : ended.scopes = s.scopes := (quieted_scopes quieted).trans rfl
    have left : ∀ other ∈ ended.slots.compensation.runs,
        other ∈ s.slots.compensation.runs ∧ ¬ Keyed scope trigger other := fun other inside => by
      rw [runsEnded, List.mem_filter, Bool.not_eq_true', isRun_false] at inside
      exact inside
    rcases resumed : run.onEnd with (_ | resume) | _
    · rw [resumedNone resumed]
      exact advanceFormed_filtered tameEnded movesEnded countedEnded runsEnded retainedEnded scopesEnded
    · have last : Quieted ended t := .inr (Laws.Compensation.resumed_untriggered resumedComplete resumedOccur
        (fun _ _ _ raised => (resumedRaise _ _ _ raised).elim fun _ facts => ⟨_, facts.2⟩) resumed)
      exact advanceFormed_filtered (last.tame tameEnded) (movesEnded.trans last.moves)
        (fun n => by rw [last.slots]; exact countedEnded n) (by rw [last.slots]; exact runsEnded)
        (by rw [last.slots]; exact retainedEnded) ((quieted_scopes last).trans scopesEnded)
    · obtain ⟨owner, found, released⟩ := resumedGroup resumed
      have never : ¬ Laws.Compensation.Unheld s scope := fun unheld => by
        obtain ⟨held, holding⟩ := Laws.Compensation.Holds.of_holder? found
        rw [runsEnded, List.mem_filter] at held
        exact absurd (Laws.Compensation.holds_iff_keys.mp holding) (unheld owner held.1)
      have freeEnded : FreeRuns ended := fun other inside => by
        rcases free.2 with unheld | freeRuns
        · exact absurd unheld never
        · exact (freeRuns other (left other inside).1).of_retained fun record member => by
            rw [retainedEnded] at member; exact member
      have post := releases _ _ _ _ tameEnded (fun other inside => readied other (left other inside).1)
        (by unfold scopeIds; rw [scopesEnded]; exact stands) freeEnded found released
      have below : Laws.State.ScopeIssued s scope := first.1.1 ▸ tame.runsIssued run first.mem
      refine ⟨post.tame, movesEnded.trans post.moves, fun n => Nat.le_trans (post.counted n) (countedEnded n),
        fun other inside => ?_, fun unheld => absurd unheld never, fun next inside keyed => ?_,
        fun next inside _ => Steps.mono (fun other member => (left other member).1) movesEnded.grows
          (post.steps next inside), fun unresumed => ?_, fun unheld => absurd unheld never⟩
      · rcases post.runs other inside with old | good
        · exact .inl (left other old)
        · exact .inr good
      · rcases post.steps next inside with fresh | ⟨other, member, rest⟩
        · exact absurd (movesEnded.grows.issued below) (by rw [← keyed.1]; exact fresh)
        · exact absurd ⟨rest.1.trans keyed.1, rest.2.1.trans keyed.2⟩ (left other member).2
      · rcases unresumed with unresumed | unheld
        · have ungrouped := unresumed run first.mem first.1
          rw [resumed] at ungrouped
          cases ungrouped
        · exact absurd unheld never
  · obtain ⟨started, begun, rest⟩ := progressed
    obtain ⟨advanced, perm, progress, rest⟩ := rest
    obtain ⟨-, chain, rfl⟩ := rest
    have pendingKeyed := tame.recordsKeyed.2 run first.mem
    refine AdvanceFormed.readies (fun _ => ⟨_, _, _, Laws.Compensation.joinReady_eq _ _⟩) _ ?_
    rw [Laws.Compensation.marked_eq] at advanced perm ⊢
    rw [storeRun_stored]
    have startedFree : Free s (started.map (·.2)) := (free.1 run first.mem first.1).of_fewer
      ((Laws.State.Fewer.of_perm perm).trans (Laws.State.Fewer.of_sublist List.filter_sublist))
    have post := chain_formed begins chain tame readied stands ⟨run, first.mem, first.1.2⟩ startedFree
    have apart : Laws.Compensation.StartsApart run.running started := by
      refine ⟨post.distinct, fun entry inside => ?_⟩
      cases held : run.running.contains entry.1
      · rfl
      · have issued := tame.running run first.mem entry.1
          (Std.ExtTreeMap.mem_keys.mpr (Std.ExtTreeMap.mem_iff_contains.mpr held))
        exact absurd issued (post.fresh entry.1 (List.mem_map_of_mem inside)).1
    refine stored_formed (run := run) first.mem first.1 post apart pendingKeyed
      (Laws.State.Keyed.keyedOn_filter pendingKeyed _) ?_ progress (advances_of orders (advanced apart))
      (marked_unblocked orders pendingKeyed (readied run first.mem))
    rw [Laws.State.Keyed.values_eq, Laws.State.Keyed.values_filter_val, ← Laws.State.Keyed.values_eq]
    exact (List.Perm.append_left _ perm).trans (List.perm_append_comm.trans (List.filter_append_perm _ _))

/-- Taking a context off one run's handlers trims the runs. -/
theorem unhold_trims (owner : CompensationRun) (context : ScopeOccurrenceId) :
    Trims fun candidate => if Feature.Compensation.isRun owner.scope owner.trigger candidate then
      { candidate with running := candidate.running.erase context } else candidate :=
  ⟨fun run => by split <;> rfl, fun run => by split <;> rfl, fun run => by split <;> rfl,
    fun run => by split <;> rfl, fun run => by split <;> rfl,
    fun run => by split <;> first | exact Laws.State.Keyed.Sub.erase _ _ | exact Laws.State.Keyed.Sub.refl _⟩

/-- A trim keeps what an advance starts from. -/
theorem trimmed_advances {precedes : Compensable → Compensable → Prop} {f : CompensationRun → CompensationRun} (trims : Trims f)
    {holders : Holders × TreeMap RunKey Unit compare} {u : State} (tame : Tame u) (readied : RunsReadied precedes u)
    (free : FreeRuns u) : Tame (mapped u f holders) ∧ RunsReadied precedes (mapped u f holders) ∧ FreeRuns (mapped u f holders) := by
  refine ⟨tame_mapped tame trims, fun run inside => ?_, fun run inside => ?_⟩ <;>
    rw [mapped_runs u trims] at inside <;> obtain ⟨source, member, rfl⟩ := List.mem_map.mp inside
  · exact trims.readied (readied source member)
  · rw [trims.samePending]
    exact free source member

/-- The map `Compensation.unhold` takes the context off with is the list view's trim of the run holding it. -/
theorem unhold_mapped (u : State) (owner : CompensationRun) (context : ScopeOccurrenceId) :
    stored u (u.slots.compensation.unholdContext owner.key context) =
    mapped u (fun candidate => if Feature.Compensation.isRun owner.scope owner.trigger candidate then
      { candidate with running := candidate.running.erase context } else candidate)
      (holdersUnmark u.slots.compensation.holders owner.key [context], u.slots.compensation.touchedRuns.insert owner.key ()) := by
  have maps : (fun key (record : RunRecord) =>
      if key == owner.key then { record with running := record.running.erase context } else record) =
      fun key record => ((fun candidate => if Feature.Compensation.isRun owner.scope owner.trigger candidate then
        { candidate with running := candidate.running.erase context } else candidate) (record.toRun key)).toRecord := by
    funext key record
    simp only [Laws.Compensation.isRun_key, Laws.State.key_toRun, ← Laws.State.key_mk owner]
    split <;> simp [Laws.State.toRun_eq, Laws.State.toRecord_mk]
  have runMap := Laws.State.unholdContext_runMap u.slots.compensation owner.key context
  rw [maps] at runMap
  unfold mapped
  rw [← runMap, Laws.State.unholdContext_def]

/-- An advance of the run `owner` from `u`, a state `s` moved to whose runs are some of `s`'s, with `owner`'s handler in
`context` no longer running, keeps what `ReleaseKept` says from `s`: what `release` and `Signal.compensationReady` run. -/
theorem mapped_formed {precedes : Compensable → Compensable → Prop} {ctx : Ctx} {less : Nat}
    (advances : AdvanceKept precedes ctx less) {context : ScopeOccurrenceId} {owner : CompensationRun} {s u t : State}
    {holders : Holders × TreeMap RunKey Unit compare} (tame : Tame u) (readied : RunsReadied precedes u) (moves : Moves s u)
    (counted : ∀ n, (completions u.slots.compensation).count n ≤ (completions s.slots.compensation).count n)
    (runsSub : u.slots.compensation.runs.Sublist s.slots.compensation.runs) (ownerStands : owner.scope ∈ scopeIds u)
    (free : FreeRuns u)
    (advanced : Feature.Compensation.advance ctx owner.scope owner.trigger (mapped u (fun candidate =>
      if Feature.Compensation.isRun owner.scope owner.trigger candidate then
        { candidate with running := candidate.running.erase context } else candidate) holders) less = .ok t) :
    ReleaseFormed precedes s t := by
  have trims := unhold_trims owner context
  obtain ⟨tameMapped, readiedMapped, freeMapped⟩ := trimmed_advances trims (holders := holders) tame readied free
  have post := advances _ _ _ _ tameMapped readiedMapped ownerStands (.of_freeRuns freeMapped) advanced
  refine ⟨post.tame, (moves.trans (moves_mapped u trims)).trans post.moves,
    fun n => Nat.le_trans (post.counted n) (Nat.le_trans (counted_mapped u trims n) (counted n)), fun run inside => ?_,
    fun next inside => ?_⟩
  rotate_left
  · by_cases keyed : Keyed owner.scope owner.trigger next
    · obtain ⟨first, member, rest⟩ := post.keyedSteps next inside keyed
      obtain ⟨firstKeyed, released, started, stepped⟩ := rest
      obtain ⟨law, pending, named⟩ := stepped
      simp only [mapped_runs u trims, List.mem_map] at member
      obtain ⟨source, sourceIn, rfl⟩ := member
      exact .inr ⟨source, runsSub.subset sourceIn,
        (trims.sameScope source).symm.trans (firstKeyed.1.trans keyed.1.symm),
        (trims.sameTrigger source).symm.trans (firstKeyed.2.trans keyed.2.symm),
        .inr ⟨released, started, law, pending.trans (trims.samePending source), named.trans (trims.sameTrigger source)⟩⟩
    · rcases post.steps next inside keyed with fresh | ⟨run, member, rest⟩
      · exact .inl fun held => fresh (moves.grows.issued held)
      · obtain ⟨sameScope, sameTrigger, which⟩ := rest
        simp only [mapped_runs u trims, List.mem_map] at member
        obtain ⟨source, sourceIn, rfl⟩ := member
        refine .inr ⟨source, runsSub.subset sourceIn, (trims.sameScope source).symm.trans sameScope,
          (trims.sameTrigger source).symm.trans sameTrigger, ?_⟩
        rcases which with same | ⟨released, started, rest⟩
        · by_cases run : Feature.Compensation.isRun owner.scope owner.trigger source = true
          · have sourceKeyed := (Laws.Compensation.isRun_iff _ _ _).mp run
            exact absurd ⟨((congrArg (·.scope) same).trans (trims.sameScope source)).trans sourceKeyed.1,
              ((congrArg (·.trigger) same).trans (trims.sameTrigger source)).trans sourceKeyed.2⟩ keyed
          · rw [ite_eq_right run] at same
            exact .inl same
        · obtain ⟨law, pending, named⟩ := rest
          exact .inr ⟨released, started, law, pending.trans (trims.samePending source),
            named.trans (trims.sameTrigger source)⟩
  rcases post.runs run inside with ⟨held, other⟩ | good
  · simp only [mapped_runs u trims, List.mem_map] at held
    obtain ⟨source, member, rfl⟩ := held
    by_cases keyed : Feature.Compensation.isRun owner.scope owner.trigger source = true
    · rw [ite_eq_left keyed] at other
      exact absurd ((Laws.Compensation.isRun_iff _ _ _).mp keyed) other
    · rw [ite_eq_right keyed]
      exact .inl (runsSub.subset member)
  · exact .inr good

/-- `Compensation.release` keeps what `ReleaseKept` says, given what the advance it runs keeps. -/
theorem release_formed {precedes : Compensable → Compensable → Prop} {ctx : Ctx} {less : Nat}
    (advances : AdvanceKept precedes ctx less) {context : ScopeOccurrenceId} {s t : State} (tame : Tame s)
    (readied : RunsReadied precedes s) (stands : context ∈ scopeIds s) (free : FreeRuns s) {owner : CompensationRun}
    (found : s.slots.compensation.holder? context = some owner)
    (ran : Feature.Compensation.release ctx context owner s (less + 1) = .ok t) : ReleaseFormed precedes s t := by
  obtain ⟨less', same, ⟨-, rfl⟩ | advanced⟩ := Laws.Compensation.release_spec ran
  · have quieted : Quieted (s.leaveScope ctx.positionLe context) (Feature.Compensation.holdEnd ctx context owner s) :=
      .inr ⟨_, ⟨fun _ _ _ _ _ same => Signal.noConfusion same, fun _ _ same => Signal.noConfusion same⟩,
        Laws.Compensation.holdEnd_eq⟩
    have sub : ∀ run ∈ (Feature.Compensation.holdEnd ctx context owner s).slots.compensation.runs,
        run ∈ s.slots.compensation.runs := fun run inside =>
      (left_runs (le := ctx.positionLe) s context).subset (by rw [quieted.slots] at inside; exact inside)
    exact ⟨quieted.tame (tame_left tame context), (moves_left tame.scopesKeyed context).trans quieted.moves,
      fun n => by rw [quieted.slots]; exact counted_left s context n, fun run inside => .inl (sub run inside),
      fun next inside => .inr ⟨next, sub next inside, rfl, rfl, .inl rfl⟩⟩
  obtain ⟨entry, entered, named⟩ := List.mem_map.mp stands
  have ownerStands : owner.scope ∈ scopeIds (s.leaveScope ctx.positionLe context) :=
    left_parent tame.scopesKeyed tame.parents entered named (tame.runningIn owner (Laws.Compensation.Holds.of_holder? found).1 context
      (Laws.Compensation.holds_iff_keys.mp (Laws.Compensation.Holds.of_holder? found).2) entry entered named)
  obtain rfl : less' = less := (Nat.succ.inj same).symm
  rw [unholdRun_stored, unhold_mapped] at advanced
  exact mapped_formed advances (tame_left tame context)
    (fun run inside => readied run ((left_runs (le := ctx.positionLe) s context).subset inside)) (moves_left tame.scopesKeyed context) (counted_left s context)
    (left_runs s context) ownerStands (fun run inside => (free run ((left_runs (le := ctx.positionLe) s context).subset
      inside)).of_retained fun record member => subValues (left_retained s context) member) advanced

/-! **An advance finds its run** (hub class H8): `Compensation.advance` looks up the run it is given the key of, and at
each of its four callers the state holds it: `compensate` (`startRun_found`) and `beginHandler` (`storeRun_found`) stored
it just before, `Signal.compensationReady` read it from the state it trims (`unhold_found`), and `release` found it
holding the context it leaves, whose scope occurrence is the context's parent and so stays (`release_found`). The
lookup's failure is unreachable from a tame state. -/

/-- **An Error exit's re-raise finds its owner** (`compensation-exit-owner-missing`): a run of a well-formed state that
resumes by a raise runs in a level that names an owner (`Laws.State.ExitsOwned.runs`) and stands (`RunsStanding`), and
the owner stands (`Owned.scopeOwners`). `advance` reads it once the run is erased and its leave's cancellation queued,
which touch neither scope occurrences nor occurrences (`exitOwner?_ended`). -/
theorem exitOwner_found {program : Program} {s : State} (formed : WellFormed program s) {run : CompensationRun}
    (member : run ∈ s.slots.compensation.runs) {code : String} {message : Option String} {decided : DecidedCatch}
    (resumed : run.resume = some (.raise code message decided)) : (s.exitOwner? run.scope).isSome := by
  obtain ⟨entry, inside, named⟩ := List.mem_map.mp (formed.covered.runsStanding run member)
  obtain ⟨owner, owns⟩ := Option.isSome_iff_exists.mp
    ((formed.exits.runs run member code message decided resumed).2 entry inside named)
  obtain ⟨occurrence, present, same, -⟩ := formed.owned.scopeOwners entry inside owner owns
  rw [Laws.State.exitOwner?_def, ← named, Laws.State.scopeOf?_of_mem formed.distinct.scopesKeyed inside, Option.bind_some,
    owns, Option.bind_some, ← same, Laws.State.occurrence?_of_mem formed.distinct.occurrencesKeyed present]
  rfl

theorem exitOwner?_ended (s : State) (key : RunKey) (leave : Option OccurrenceId) (scope : ScopeOccurrenceId) :
    (match leave with
      | some occurrence => (s.eraseRun key).signal (.cancel occurrence)
      | none => s.eraseRun key).exitOwner? scope = s.exitOwner? scope := by
  have keep : ∀ t : State, t.scopeMap = s.scopeMap → t.occurrenceMap = s.occurrenceMap →
      t.exitOwner? scope = s.exitOwner? scope := fun t scopes occurrences => by
    rw [Laws.State.exitOwner?_def, Laws.State.exitOwner?_def, Laws.State.scopeOf?_congr scopes]
    congr 1; funext id; rw [Laws.State.occurrence?_def, Laws.State.occurrence?_def, occurrences]
  cases leave <;> exact keep _ (by simp [Laws.State.signal_eq, Laws.State.eraseRun_eq])
    (by simp [Laws.State.signal_eq, Laws.State.eraseRun_eq])

theorem startRun_found (s : State) (run : CompensationRun) :
    (s.startRun run).slots.compensation.runMap[run.key]? = some run.toRecord := by
  simp [Laws.State.startRun_eq, Laws.State.RunMap.put_eq]

theorem storeRun_found (s : State) (run : CompensationRun) :
    (s.storeRun run).slots.compensation.runMap[run.key]? = some run.toRecord := by
  simp [Laws.State.storeRun_eq, Laws.State.RunMap.put_eq]

theorem unhold_found {s : State} {owner : CompensationRun} (context : ScopeOccurrenceId)
    (held : owner ∈ s.slots.compensation.runs) :
    ((Feature.Compensation.unhold context owner s).slots.compensation.runMap[owner.key]?).isSome := by
  rw [Laws.Compensation.unhold_eq]
  simp [Laws.State.unholdRun_eq, Std.ExtTreeMap.getElem?_map, Laws.State.mem_runList.mp held]

/-- The run holding a context that stands outlives the context's leaving: its scope occurrence is the context's
parent. -/
theorem owner_left {ctx : Ctx} {s : State} {context : ScopeOccurrenceId} {owner : CompensationRun} (tame : Tame s)
    (stands : context ∈ scopeIds s) (holder : s.slots.compensation.holder? context = some owner) :
    owner ∈ (s.leaveScope ctx.positionLe context).slots.compensation.runs := by
  obtain ⟨entry, entered, named⟩ := List.mem_map.mp stands
  have held := Laws.Compensation.Holds.of_holder? holder
  have left : owner.scope ∈ scopeIds (s.leaveScope ctx.positionLe context) :=
    left_parent tame.scopesKeyed tame.parents entered named
      (tame.runningIn owner held.1 context (Laws.Compensation.holds_iff_keys.mp held.2) entry entered named)
  have kept := Laws.State.leaveScope_compensation (le := ctx.positionLe) tame.scopesKeyed context
  rw [kept.1, List.mem_filter]
  refine ⟨held.1, ?_⟩
  rw [scopeIds, kept.2.1] at left
  obtain ⟨other, inside, same⟩ := List.mem_map.mp left
  simp only [List.mem_filter, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not, not_and, bne_iff_ne,
    Decidable.not_not] at inside
  simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
  exact fun below => inside.2 (inside.1.2 (same ▸ below))

theorem release_found {ctx : Ctx} {s : State} {context : ScopeOccurrenceId} {owner : CompensationRun} (tame : Tame s)
    (stands : context ∈ scopeIds s) (holder : s.slots.compensation.holder? context = some owner) :
    (((s.leaveScope ctx.positionLe context).unholdRun owner.key context).slots.compensation.runMap[owner.key]?).isSome :=
  Laws.Compensation.unhold_eq context owner _ ▸ unhold_found context (owner_left tame stands holder)

/-- What the advance a release runs starts from (`AdvanceKept`'s premises): the context left and taken off `owner`, the run
that held it, whose scope occurrence is the context's parent and so stays. -/
theorem release_advances {precedes : Compensable → Compensable → Prop} {ctx : Ctx} {context : ScopeOccurrenceId} {s : State}
    {owner : CompensationRun} (tame : Tame s) (readied : RunsReadied precedes s) (stands : context ∈ scopeIds s)
    (free : FreeRuns s) (found : s.slots.compensation.holder? context = some owner) :
    Tame ((s.leaveScope ctx.positionLe context).unholdRun owner.key context) ∧
      RunsReadied precedes ((s.leaveScope ctx.positionLe context).unholdRun owner.key context) ∧
      owner.scope ∈ scopeIds ((s.leaveScope ctx.positionLe context).unholdRun owner.key context) ∧
      AdvanceFree ((s.leaveScope ctx.positionLe context).unholdRun owner.key context) owner.scope owner.trigger := by
  obtain ⟨entry, entered, named⟩ := List.mem_map.mp stands
  have held := Laws.Compensation.Holds.of_holder? found
  have ownerStands : owner.scope ∈ scopeIds (s.leaveScope ctx.positionLe context) :=
    left_parent tame.scopesKeyed tame.parents entered named
      (tame.runningIn owner held.1 context (Laws.Compensation.holds_iff_keys.mp held.2) entry entered named)
  rw [unholdRun_stored, unhold_mapped]
  obtain ⟨tameMapped, readiedMapped, freeMapped⟩ := trimmed_advances (precedes := precedes) (unhold_trims owner context)
    (holders := _) (tame_left tame context)
    (fun run inside => readied run ((left_runs (le := ctx.positionLe) s context).subset inside))
    fun run inside => (free run ((left_runs (le := ctx.positionLe) s context).subset inside)).of_retained
      fun record member => subValues (left_retained s context) member
  exact ⟨tameMapped, readiedMapped, ownerStands, .of_freeRuns freeMapped⟩

/-- What every advance, release and begin keeps, at every fuel. -/
theorem runs_form {precedes : Compensable → Compensable → Prop} {ctx : Ctx}
    (orders : ∀ record other, Feature.Compensation.precedes ctx record other = true ↔ precedes record other) :
    ∀ fuel, AdvanceKept precedes ctx fuel ∧ ReleaseKept precedes ctx fuel ∧ BeginKept precedes ctx fuel
  | 0 => by
    refine ⟨fun _ _ _ _ _ _ _ _ ran => ?_, fun _ _ _ _ _ _ _ _ _ ran => ?_, fun _ _ _ _ _ _ _ _ _ _ _ ran => ?_⟩
    · obtain ⟨_, _, same, _⟩ := Laws.Compensation.advance_spec ran
      exact absurd same (by omega)
    · obtain ⟨_, same, _⟩ := Laws.Compensation.release_spec ran
      exact absurd same (by omega)
    · obtain ⟨_, _, _, ⟨_, same, _⟩⟩ := Laws.Compensation.beginHandler_spec ran
      exact absurd same (by omega)
  | less + 1 =>
    have ⟨advances, releases, begins⟩ := runs_form orders less
    ⟨fun _ _ _ _ tame readied stands free ran => advance_formed orders begins releases tame readied stands free ran,
      fun _ _ _ _ tame readied stands free found ran => release_formed advances tame readied stands free found ran,
      fun _ _ _ _ _ _ tame readied stands source free ran =>
        begin_formed advances tame readied stands source free ran⟩

/-! ## A join's readiness -/

/-- A join's readiness unit begins the readied join `record` of the run `owner` and stores the run with it running,
which keeps what `AdvanceKept` says: an advance that starts that join alone, since every other pending handler of the
run, settled before, is still readied or still waits (DC30). -/
theorem joined_formed {precedes : Compensable → Compensable → Prop} {ctx : Ctx}
    (orders : ∀ record other, Feature.Compensation.precedes ctx record other = true ↔ precedes record other)
    {scope : ScopeOccurrenceId} {trigger : OccurrenceName} {ordinal : Nat} {completion : Issue} {owner : CompensationRun}
    {record : Compensable} {s began : State} {context : ScopeOccurrenceId} (formed : Formed precedes s) (tame : Tame s)
    (stands : scope ∈ scopeIds s) (join : Laws.Compensation.JoinReady ctx scope trigger ordinal s owner completion record)
    (begun : Feature.Compensation.beginHandler ctx owner.trigger scope s record (Feature.Compensation.runBound ctx scope) =
      .ok (began, context)) :
    AdvanceFormed precedes scope trigger s (began.storeRun { owner with
        pending := owner.pending.erase completion, running := owner.running.insert context record
        readied := owner.readied.erase completion }) := by
  have keyed := (Laws.Compensation.isRun_iff scope trigger owner).1 (List.find?_some join.found)
  have member := List.mem_of_find?_eq_some join.found
  have pendingKeyed := tame.recordsKeyed.2 owner member
  have named : record.completion = completion := pendingKeyed completion record join.pending
  have recordIn : record ∈ owner.pending.values := Laws.State.Keyed.mem_values_iff.mpr ⟨_, join.pending⟩
  have unique : ∀ other ∈ owner.pending.values, other.completion = completion → other = record := fun other inside same => by
    obtain ⟨k, found⟩ := Laws.State.Keyed.mem_values_iff.mp inside
    obtain rfl : k = completion := (pendingKeyed k other found).symm.trans same
    exact Option.some.inj (found.symm.trans join.pending)
  have free : Free s [record] := (freeRuns_of_formed formed owner member).of_fewer (by
    classical
    exact fewer_of_subset ((List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩)) fun other inside => by
      rw [List.mem_singleton.mp inside]; exact recordIn)
  have post : BegunFormed precedes scope ([(context, record)].map (·.2)) ([(context, record)].map (·.1)) s began :=
    (runs_form orders _).2.2 owner.trigger scope s record began context tame formed.readied stands ⟨owner, member, rfl⟩
      free begun
  have apart : Laws.Compensation.StartsApart owner.running [(context, record)] := by
    refine ⟨(List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩), fun entry inside => ?_⟩
    rw [List.mem_singleton.mp inside]
    cases held : owner.running.contains context
    · rfl
    · have issued := tame.running owner member context
        (Std.ExtTreeMap.mem_keys.mpr (Std.ExtTreeMap.mem_iff_contains.mpr held))
      exact absurd issued (post.fresh context (List.mem_singleton_self _)).1
  have readyRecord : Ready precedes { owner with readied := owner.readied.erase completion } record := by
    refine ⟨recordIn, ?_, fun other inside first => ?_⟩
    · show (owner.readied.erase completion).contains record.completion = false
      rw [Std.ExtTreeMap.contains_erase, named, Std.ReflCmp.compare_self (cmp := (compare : Issue → Issue → Ordering))]
      rfl
    exact (List.any_eq_false.mp join.unblocked) other inside ((orders record other).mpr first)
  have readyOnly : ∀ other, Ready precedes { owner with readied := owner.readied.erase completion } other →
      other = record := fun other ready => by
    refine unique other ready.1 (Classical.byContradiction fun differs => ?_)
    have erased : (owner.readied.erase completion).contains other.completion = false := ready.2.1
    rw [Std.ExtTreeMap.contains_erase] at erased
    have apart : (compare completion other.completion != .eq) = true := by
      rw [bne_iff_ne]; exact fun same => differs (Std.LawfulEqOrd.eq_of_compare same).symm
    rw [apart, Bool.true_and] at erased
    exact formed.settled owner member other ⟨ready.1, erased, ready.2.2⟩
  rw [storeRun_stored]
  refine stored_formed (run := owner) (readied := owner.readied.erase completion) member keyed post apart pendingKeyed
    (Laws.State.Keyed.keyedOn_erase pendingKeyed _) ?_ (.inl fun none => by rw [none] at recordIn; simp [Laws.State.Keyed.empty_values] at recordIn)
    ⟨fun other => ?_, fun other => ?_, fun other => ?_, rfl⟩
    ((formed.readied owner member).of_kept
      (fun _ inside => (Std.ExtTreeMap.mem_erase.mp inside).2) (fun _ _ found _ => found) fun _ inside => inside)
  · have whole := List.filter_append_perm (fun other : Compensable => !(other.completion == completion))
      owner.pending.values
    simp only [Bool.not_not] at whole
    have single : owner.pending.values.filter (fun other => other.completion == completion) = [record] := by
      rw [Laws.State.Keyed.values_eq, Laws.State.Keyed.values_filter_key pendingKeyed, join.pending]
      rfl
    rw [single] at whole
    have values : (owner.pending.erase completion).values.Perm
        (owner.pending.values.filter fun other => !(other.completion == completion)) := by
      refine (List.perm_ext_iff_of_nodup ?_ ?_).mpr fun other => ?_
      · rw [Laws.State.Keyed.values_eq]
        exact Laws.State.Keyed.nodup_of_map
          (Laws.State.Keyed.values_nodup (Laws.State.Keyed.keyedOn_erase pendingKeyed completion))
      · rw [Laws.State.Keyed.values_eq]
        exact (Laws.State.Keyed.nodup_of_map (Laws.State.Keyed.values_nodup pendingKeyed)).sublist List.filter_sublist
      · rw [Laws.State.Keyed.values_eq, Laws.State.Keyed.mem_values_erase pendingKeyed, List.mem_filter,
          ← Laws.State.Keyed.values_eq]
        simp
    simp only [List.map_cons, List.map_nil]
    exact (values.append_right [record]).trans whole
  · simp only [List.map_cons, List.map_nil, List.mem_singleton]
    exact ⟨fun same => same ▸ readyRecord, readyOnly other⟩
  · rw [Laws.State.Keyed.values_eq, Laws.State.Keyed.mem_values_erase pendingKeyed, ← Laws.State.Keyed.values_eq]
    constructor
    · rintro ⟨inside, differs⟩
      exact ⟨inside, fun ready => differs ((congrArg (·.completion) (readyOnly other ready)).trans named)⟩
    · rintro ⟨inside, unready⟩
      exact ⟨inside, fun same => unready (unique other inside same ▸ readyRecord)⟩
  · exact Laws.Compensation.mem_withStarted apart other

end Kernel.Proofs.Compensation
