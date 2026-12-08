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

/-- So under any context of a program the kernel's dependency is the one the lane relation of an instance of the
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
no completion number more often, and every run it leaves either one of `s`'s of another key or one the lane relation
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
  direct : ((∀ run ∈ s.slots.compensation.runs, Keyed scope trigger run → resumesGroup run.resume = false) ∨
      Laws.Compensation.Unheld s scope) →
    (∀ record, Laws.State.ScopeIssued s record.scope →
      (record ∈ t.slots.compensation.retained ↔ record ∈ s.slots.compensation.retained)) ∧
    ∀ next ∈ t.slots.compensation.runs, Keyed scope trigger next ∨ next ∈ s.slots.compensation.runs ∨
      ¬ Laws.State.ScopeIssued s next.scope
  scopesKept : Laws.Compensation.Unheld s scope → ∀ entry ∈ s.scopes, entry ∈ t.scopes

/-- What `Compensation.advance` keeps at `fuel`, of a run whose scope occurrence stands (`Laws.Compensation.AdvanceKeeps`
reads the same premise). -/
def AdvanceKept (precedes : Compensable → Compensable → Prop) (ctx : Ctx) (fuel : Nat) : Prop :=
  ∀ scope trigger s t, Tame s → RunsReadied precedes s → scope ∈ scopeIds s →
    Feature.Compensation.advance ctx scope trigger s fuel = .ok t →
    AdvanceFormed precedes scope trigger s t

/-- What `Compensation.release` keeps at `fuel`, of a context that stands. -/
def ReleaseKept (precedes : Compensable → Compensable → Prop) (ctx : Ctx) (fuel : Nat) : Prop :=
  ∀ context s t, Tame s → RunsReadied precedes s → context ∈ scopeIds s →
    Feature.Compensation.release ctx context s fuel = .ok t →
    ReleaseFormed precedes s t

/-- What `Compensation.beginHandler` keeps at `fuel`, in a scope occurrence that stands, for a trigger a run of the
state holds. -/
def BeginKept (precedes : Compensable → Compensable → Prop) (ctx : Ctx) (fuel : Nat) : Prop :=
  ∀ trigger scope s record t context, Tame s → RunsReadied precedes s → scope ∈ scopeIds s →
    (∃ run ∈ s.slots.compensation.runs, run.trigger = trigger) →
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

theorem startRun_stored (s : State) (kept : List Compensable) (run : CompensationRun) :
    s.startRun kept run = stored s { s.slots.compensation.putRun run with
      retained := kept, touchedRetained := min kept.length s.slots.compensation.touchedRetained }
      (s.reachReported (s.slots.compensation.putReach run)) :=
  Laws.State.startRun_eq s kept run

theorem retain_stored (s : State) (kept added : List Compensable) :
    s.retain kept added = stored s { s.slots.compensation with
      retained := kept ++ added, touchedRetained := min kept.length s.slots.compensation.touchedRetained + added.length } :=
  Laws.State.retain_eq s kept added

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

/-- `Compensation.beginHandler` keeps what `BeginKept` says, given what the advance of a group's nested run keeps. -/
theorem begin_formed {precedes : Compensable → Compensable → Prop} {ctx : Ctx} {less : Nat}
    (advances : AdvanceKept precedes ctx less) {trigger : OccurrenceName} {scope : ScopeOccurrenceId} {s : State}
    {record : Compensable} {t : State} {context : ScopeOccurrenceId} (tame : Tame s) (readied : RunsReadied precedes s)
    (stands : scope ∈ scopeIds s) (source : ∃ run ∈ s.slots.compensation.runs, run.trigger = trigger)
    (ran : Feature.Compensation.beginHandler ctx trigger scope s record (less + 1) = .ok (t, context)) :
    BegunFormed precedes scope [record] [context] s t := by
  obtain ⟨less', entered, same, begun⟩ := Laws.Compensation.beginHandler_spec ran
  obtain rfl : less' = less := (Nat.succ.inj same).symm
  rcases begun with ⟨_, entering, nested⟩ | ⟨handler, element, _, rest⟩
  · obtain ⟨rfl, rfl⟩ : entered = _ ∧ context = _ :=
      ⟨(congrArg Prod.fst entering).symm, (congrArg Prod.snd entering).symm⟩
    obtain ⟨contextEq, slots, -⟩ := entered_eq s record.subject scope record.snapshot.toList
    have scopes := entered_scopes tame record.subject stands record.snapshot.toList
    obtain ⟨unissued, issuedNew, grows⟩ := entered_fresh tame record.subject stands record.snapshot.toList
    rw [storeRun_stored] at nested
    have post := advances _ _ _ _ (tame_withRun tame record.subject stands record.snapshot.toList rfl rfl
      fun context resumed => by cases resumed; rfl)
      (fun run inside => by
        simp only [withRun, stored, slots, Laws.State.putRun_runs] at inside
        rcases Laws.State.mem_put_or inside with old | rfl
        · exact readied run old
        · exact fun _ none => by cases none)
      ((entered_scopeIds tame record.subject stands record.snapshot.toList _).mpr (.inr rfl)) nested
    have unheld : Laws.Compensation.Unheld (withRun (s.enterScope record.subject scope record.snapshot.toList none).1
        { trigger, scope := (s.enterScope record.subject scope record.snapshot.toList none).2,
          pending := Feature.Compensation.begunChildren record (s.enterScope record.subject scope record.snapshot.toList none).2,
          leave := none, resume := some (.group (s.enterScope record.subject scope record.snapshot.toList none).2),
          joins := Feature.Compensation.joinsOf ctx (Feature.Compensation.begunChildren record
            (s.enterScope record.subject scope record.snapshot.toList none).2) })
        (s.enterScope record.subject scope record.snapshot.toList none).2 := fun run inside running => by
      simp only [withRun, stored, slots, Laws.State.putRun_runs] at inside
      rcases Laws.State.mem_put_or inside with old | rfl
      · exact unissued (tame.running run old _ running)
      · cases running
    have direct := post.direct (.inr unheld)
    have freshNew : ∀ other ∈ (s.enterScope record.subject scope record.snapshot.toList none).1.slots.compensation.runs,
        other.scope ≠ (s.enterScope record.subject scope record.snapshot.toList none).2 := fun other inside same => by
      rw [slots] at inside
      exact unissued (same ▸ tame.runsIssued other inside)
    refine ⟨post.tame, (moves_withRun tame record.subject stands record.snapshot.toList (by simp [resumesGroup])
      (source.imp fun _ found => ⟨found.1, found.2⟩)).trans post.moves, fun n => ?_, fun run inside => ?_,
      fun run inside => ?_, fun context' inside => ?_, fun record' below => ?_, fun later inside => ?_,
      fun entry inside => post.scopesKept unheld entry ((scopes entry).mpr (.inl inside)),
      fun context' inside => by
        rw [List.mem_singleton.mp inside, contextEq]; exact Laws.State.ScopeOccurrenceId.parent?_child _ _ _⟩
    · have bound := post.counted n
      have fewer : (completionsIn (Feature.Compensation.begunChildren record
          (s.enterScope record.subject scope record.snapshot.toList none).2)).count n ≤
            (record.children.map (·.completion)).count n :=
        Laws.Compensation.begunChildren_count record _ n
      have runsCount := ((withRun_runs (run :=
          { trigger, scope := (s.enterScope record.subject scope record.snapshot.toList none).2,
            pending := Feature.Compensation.begunChildren record (s.enterScope record.subject scope record.snapshot.toList none).2,
            leave := none, resume := some (.group (s.enterScope record.subject scope record.snapshot.toList none).2),
            joins := Feature.Compensation.joinsOf ctx (Feature.Compensation.begunChildren record
              (s.enterScope record.subject scope record.snapshot.toList none).2) }) freshNew).flatMap_right
        runCompletions).count_eq n
      simp only [count_completions] at bound
      rw [runsCount] at bound
      simp only [withRun, stored, slots, Laws.State.putRun_retained, count_completions, List.flatMap_append, List.count_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, runCompletions, List.map_nil, childrenCompletions_one] at bound ⊢
      omega
    · rcases post.runs run inside with ⟨old, other⟩ | good
      · simp only [withRun, stored, slots, Laws.State.putRun_runs] at old
        rcases Laws.State.mem_put_or old with older | rfl
        · exact .inl older
        · exact absurd ⟨rfl, rfl⟩ other
      · exact .inr good
    · refine post.kept unheld run (by
          simp only [withRun, stored, slots, Laws.State.putRun_runs]
          exact Laws.State.mem_put_old inside (Laws.State.key_ne_of_scope fun same => by
            simp only at same
            exact unissued (same ▸ tame.runsIssued run inside)))
        fun keyed => ?_
      exact absurd (tame.runsIssued run inside) (by rw [keyed.1]; exact unissued)
    · rw [List.mem_singleton.mp inside]
      exact ⟨unissued, post.moves.grows.issued issuedNew⟩
    · have kept := direct.1 record' (grows.issued below)
      simp only [withRun, stored, slots, Laws.State.putRun_retained] at kept
      exact kept
    · rcases direct.2 later inside with keyed | old | fresh
      · exact .inr (by rw [keyed.1]; exact unissued)
      · simp only [withRun, stored, slots, Laws.State.putRun_runs] at old
        rcases Laws.State.mem_put_or old with older | rfl
        · exact .inl older
        · exact .inr unissued
      · exact .inr fun held => fresh (grows.issued held)
  · obtain ⟨_, _, entering, rfl⟩ := rest
    obtain ⟨rfl, rfl⟩ : entered = _ ∧ context = _ :=
      ⟨(congrArg Prod.fst entering).symm, (congrArg Prod.snd entering).symm⟩
    obtain ⟨contextEq, slots, -⟩ := entered_eq s handler scope record.snapshot.toList
    have scopes := entered_scopes tame handler stands record.snapshot.toList
    obtain ⟨unissued, issuedNew, _⟩ := entered_fresh tame handler stands record.snapshot.toList
    rw [retain_stored]
    have tameHandled := tame_withRetained tame handler stands record.snapshot.toList
      (records := Feature.Compensation.begunChildren record (s.enterScope handler scope record.snapshot.toList none).2)
      (Laws.Compensation.begunChildren_scope record _)
    refine ⟨tame_signal tameHandled _, (moves_withRetained tame handler stands record.snapshot.toList _).trans
      (moves_signal _ (Laws.Step.untriggered_begin _)), fun n => ?_, fun run inside => .inl ?_, fun run inside => ?_,
      fun context' inside => ?_, fun record' below => ?_, fun next inside => .inl ?_, fun entry inside => ?_,
      fun context' inside => by
        rw [List.mem_singleton.mp inside, contextEq]; exact Laws.State.ScopeOccurrenceId.parent?_child _ _ _⟩
    · have fewer : (completionsIn (Feature.Compensation.begunChildren record
          (s.enterScope handler scope record.snapshot.toList none).2)).count n ≤
            (record.children.map (·.completion)).count n :=
        Laws.Compensation.begunChildren_count record _ n
      rw [Laws.State.signal_eq]
      simp only [stored, slots, count_completions, completionsIn_append, List.count_append, childrenCompletions_one,
        Compensations.runs]
      omega
    · rw [Laws.State.signal_eq] at inside
      simpa only [withRetained, stored, slots] using inside
    · rw [Laws.State.signal_eq]
      simpa only [withRetained, stored, slots] using inside
    · rw [List.mem_singleton.mp inside]
      exact ⟨unissued, by rw [Laws.State.signal_eq]; exact issuedNew⟩
    · rw [Laws.State.signal_eq]
      simp only [stored, slots, List.mem_append]
      constructor
      · rintro (old | new)
        · exact old
        · rw [Laws.Compensation.begunChildren_scope record _ _ new] at below
          exact absurd below unissued
      · exact .inl
    · rw [Laws.State.signal_eq] at inside
      simpa only [withRetained, stored, slots] using inside
    · rw [Laws.State.signal_eq]
      exact (scopes entry).mpr (.inl inside)

/-- Beginning the handlers of `started` one after another keeps what each begin keeps. -/
theorem chain_formed {precedes : Compensable → Compensable → Prop} {ctx : Ctx} {less : Nat}
    (begins : BeginKept precedes ctx less) {trigger : OccurrenceName} {scope : ScopeOccurrenceId} {s t : State}
    {started : List (ScopeOccurrenceId × Compensable)}
    (chain : BeginsEach (fun current record => Feature.Compensation.beginHandler ctx trigger scope current record less)
      s started t) (tame : Tame s) (readied : RunsReadied precedes s) (stands : scope ∈ scopeIds s)
    (source : ∃ run ∈ s.slots.compensation.runs, run.trigger = trigger) :
    BegunFormed precedes scope (started.map (·.2)) (started.map (·.1)) s t := by
  induction chain with
  | nil s =>
    exact ⟨tame, .refl s, fun n => by simp [childrenCompletions], fun run inside => .inl inside, fun _ inside => inside,
      fun _ inside => (by cases inside), fun _ _ => Iff.rfl, fun _ inside => .inl inside, fun _ inside => inside,
      fun _ inside => by cases inside⟩
  | cons began _ ih =>
    have first := begins _ _ _ _ _ _ tame readied stands source began
    obtain ⟨run, member, named⟩ := source
    have later := ih first.tame (readied.of_runs first.runs) (by
      obtain ⟨entry, inside, same⟩ := List.mem_map.mp stands
      exact List.mem_map.mpr ⟨entry, first.scopesKept entry inside, same⟩) ⟨run, first.kept run member, named⟩
    refine ⟨later.tame, first.moves.trans later.moves, fun n => ?_, fun run inside => ?_,
      fun run inside => later.kept run (first.kept run inside), fun context inside => ?_,
      fun record below => (later.retained record (first.moves.grows.issued below)).trans
        (first.retained record below), fun next inside => ?_,
      fun entry inside => later.scopesKept entry (first.scopesKept entry inside), fun context inside => ?_⟩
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
    fun _ => ⟨fun record _ => by rw [retained], fun next inside => .inr (.inl (left next inside).1)⟩,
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
    {trigger : OccurrenceName} {s : State} {signal : Nat → Signal}
    (shaped : ∀ completion, ∃ scope trigger ordinal, signal completion = .compensationReady scope trigger ordinal) :
    ∀ (marks : List Nat) {u : State}, AdvanceFormed precedes scope trigger s u →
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

/-- Marking the joins `Compensation.newlyReady` finds keeps a run's readied joins unblocked: it marks only pending joins
that no record the run holds blocks. -/
theorem marked_unblocked {ctx : Ctx} {precedes : Compensable → Compensable → Prop}
    (orders : ∀ record other, Feature.Compensation.precedes ctx record other = true ↔ precedes record other)
    {run : CompensationRun} (unblocked : ReadiedUnblocked precedes run) :
    ReadiedUnblocked precedes { run with readied := run.readied ++ Feature.Compensation.newlyReady ctx run } := by
  intro completion inside
  rcases List.mem_append.mp inside with old | new
  · exact unblocked completion old
  · obtain ⟨record, pending, named, none⟩ := Laws.Compensation.newlyReady_unblocked new
    exact ⟨record, pending, named, fun other held first =>
      (List.any_eq_false.mp none) other held ((orders record other).mpr first)⟩

/-- Beginning the handlers `started` of the run `run` of `s` keyed by `scope` and `trigger`, the advance `advanced`
of `run` with `readied` marked starts, and storing the advanced run under its key keeps what `AdvanceKept` says: what
`advance` and a join's `Signal.compensationReady` (DC30) store. -/
theorem stored_formed {precedes : Compensable → Compensable → Prop} {scope : ScopeOccurrenceId}
    {trigger : OccurrenceName} {s begun : State} {run : CompensationRun} {readied : List Nat} {later : List Compensable}
    {started : List (ScopeOccurrenceId × Compensable)} {reporting : List ScopeOccurrenceId}
    (runIn : run ∈ s.slots.compensation.runs) (keyed : Keyed scope trigger run)
    (post : BegunFormed precedes scope (started.map (·.2)) (started.map (·.1)) s begun)
    (perm : (later ++ started.map (·.2)).Perm run.pending) (progress : run.pending ≠ [] ∨ run.running ≠ [])
    (advanced : Advances precedes { run with readied } { run with readied, pending := later, running := run.running ++ started }
      (started.map (·.2))) (unblocked : ReadiedUnblocked precedes { run with readied }) :
    AdvanceFormed precedes scope trigger s (stored begun (begun.slots.compensation.putRun
      { run with readied, pending := later, running := run.running ++ started }) reporting) := by
  have member := post.kept run runIn
  have split := Laws.Compensation.runList_mem_isRun _ member keyed
  have runsPerm : (stored begun (begun.slots.compensation.putRun
      { run with readied, pending := later, running := run.running ++ started }) reporting).slots.compensation.runs.Perm (begun.slots.compensation.runs.filter (!Feature.Compensation.isRun scope trigger ·) ++
        [{ run with readied, pending := later, running := run.running ++ started }]) := by
    rw [stored_putRun_runs]; exact Laws.Compensation.runList_put_isRun _ keyed
  have resumed : ({ run with readied, pending := later, running := run.running ++ started } : CompensationRun).resume =
    run.resume := rfl
  refine ⟨⟨fun record inside => post.tame.retained record (by rwa [stored_putRun_retained] at inside), ?_, fun other inside => ?_, fun other inside context running => ?_, post.tame.scopes,
    fun other inside context resumed' => ?_, post.tame.parents,
    fun other inside context running entry entered named => ?_, post.tame.issuer.same rfl rfl rfl rfl,
    fun other inside grouped => by
      rcases List.mem_append.mp (runsPerm.mem_iff.mp inside) with old | new
      · exact post.tame.groupsStanding other (List.mem_filter.mp old).1 grouped
      · rw [List.mem_singleton.mp new] at grouped ⊢; exact post.tame.groupsStanding run member grouped,
    post.tame.scopesKeyed⟩,
    ?_, fun n => ?_, fun other inside => ?_,
    fun _ other inside differs => ?_, fun other inside keyed' => ?_, fun other inside differs' => ?_,
    fun _ => ⟨fun record below => by rw [stored_putRun_retained]; exact post.retained record below, fun other inside => ?_⟩,
    fun _ entry inside => post.scopesKept entry inside⟩
  · exact runsKeyed _
  · rcases List.mem_append.mp (runsPerm.mem_iff.mp inside) with old | new
    · exact post.tame.runsIssued other (List.mem_filter.mp old).1
    · rw [List.mem_singleton.mp new]; exact post.tame.runsIssued run member
  · rcases List.mem_append.mp (runsPerm.mem_iff.mp inside) with old | new
    · exact post.tame.running other (List.mem_filter.mp old).1 context running
    · rw [List.mem_singleton.mp new] at running
      simp only [List.map_append, List.mem_append] at running
      rcases running with held | begun'
      · exact post.tame.running run member context held
      · exact (post.fresh context begun').2
  · rcases List.mem_append.mp (runsPerm.mem_iff.mp inside) with old | new
    · exact post.tame.grouped other (List.mem_filter.mp old).1 context resumed'
    · rw [List.mem_singleton.mp new] at resumed' ⊢
      exact post.tame.grouped run member context resumed'
  · rcases List.mem_append.mp (runsPerm.mem_iff.mp inside) with old | new
    · exact post.tame.runningIn other (List.mem_filter.mp old).1 context running entry entered named
    · rw [List.mem_singleton.mp new] at running ⊢
      simp only [List.map_append, List.mem_append] at running
      rcases running with held | begun'
      · exact post.tame.runningIn run member context held entry entered named
      · show entry.id.parent? = some run.scope
        rw [named, post.parented context begun', keyed.1]
  · refine post.moves.trans ⟨Nat.le_refl _, .of_same rfl rfl (.of_eq rfl), fun entry inside => .inl inside, rfl, rfl,
      ⟨[], by simp [stored, Laws.State.allSignals], by simp⟩,
      fun key => ?_, fun other inside => ?_, fun _ inside => inside, .of_eq rfl⟩
    · have same := ((split.filter (!resumesGroup ·.resume)).map (·.trigger)).count_eq key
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
    rw [count_completions, ((runsPerm.flatMap_right runCompletions).count_eq n)]
    simp only [count_completions, stored, Laws.State.putRun_retained, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil,
      List.count_append, runCompletions, completionsIn_append, List.map_append, List.map_map, Compensations.runs]
      at bound whole pendingCount startedCount ⊢
    simp only [Function.comp_def] at startedCount
    omega
  · rcases List.mem_append.mp (runsPerm.mem_iff.mp inside) with old | new
    · have kept := List.mem_filter.mp old
      rw [Bool.not_eq_true', isRun_false] at kept
      rcases post.runs other kept.1 with older | good
      · exact .inl ⟨older, kept.2⟩
      · exact .inr good
    · rw [List.mem_singleton.mp new]
      refine .inr ⟨?_, fun record ready => Laws.Compensation.Advances.settles advanced record ready,
        unblocked.of_kept (fun _ inside => inside)
          (fun record inside readiedIn => (advanced.2.1 record).mpr ⟨inside, fun ready => ready.2.1 readiedIn⟩)
          fun other member => ?_⟩
      rotate_left
      · simp only [List.map_append, List.mem_append] at member
        rcases member with waiting | held | begun
        · exact List.mem_append_left _ ((advanced.2.1 other).mp waiting).1
        · exact List.mem_append_right _ held
        · exact List.mem_append_left _ ((advanced.1 other).mp begun).1
      rcases progress with waiting | held
      · cases later with
        | cons _ _ => exact .inl (List.cons_ne_nil _ _)
        | nil =>
          refine .inr fun none => waiting ?_
          simp only [List.append_eq_nil_iff] at none
          simpa [none.2] using perm.symm
      · exact .inr fun none => held (List.append_eq_nil_iff.mp none).1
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


/-- `Compensation.advance` keeps what `AdvanceKept` says, given what the begins and releases it runs keep. -/
theorem advance_formed {precedes : Compensable → Compensable → Prop} {ctx : Ctx} {less : Nat}
    (orders : ∀ record other, Feature.Compensation.precedes ctx record other = true ↔ precedes record other)
    (begins : BeginKept precedes ctx less) (releases : ReleaseKept precedes ctx less) {scope : ScopeOccurrenceId}
    {trigger : OccurrenceName} {s t : State} (tame : Tame s) (readied : RunsReadied precedes s)
    (stands : scope ∈ scopeIds s) (ran : Feature.Compensation.advance ctx scope trigger s (less + 1) = .ok t) :
    AdvanceFormed precedes scope trigger s t := by
  obtain ⟨less', run, same, rest⟩ := Laws.Compensation.advance_spec ran
  obtain rfl : less' = less := (Nat.succ.inj same).symm
  obtain ⟨first, ended | progressed⟩ := rest
  · obtain ⟨_, _, dropped, rest⟩ := ended
    obtain ⟨ended, droppedEq, endedEq, rest⟩ := rest
    obtain ⟨resumedNone, resumedComplete, resumedOccur, resumedGroup⟩ := rest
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
    rcases resumed : run.resume with _ | ⟨occurrence, leave⟩ | ⟨element, at_, leave⟩ | context
    · rw [resumedNone resumed]
      exact advanceFormed_filtered tameEnded movesEnded countedEnded runsEnded retainedEnded scopesEnded
    · have last : Quieted ended t := .inr ⟨_, Laws.Step.untriggered_complete _ _ _ _, resumedComplete _ _ resumed⟩
      exact advanceFormed_filtered (last.tame tameEnded) (movesEnded.trans last.moves)
        (fun n => by rw [last.slots]; exact countedEnded n) (by rw [last.slots]; exact runsEnded)
        (by rw [last.slots]; exact retainedEnded) ((quieted_scopes last).trans scopesEnded)
    · have last : Quieted ended t := .inr ⟨_, Laws.Step.untriggered_occur _ _ _ _ _, resumedOccur _ _ _ resumed⟩
      exact advanceFormed_filtered (last.tame tameEnded) (movesEnded.trans last.moves)
        (fun n => by rw [last.slots]; exact countedEnded n) (by rw [last.slots]; exact runsEnded)
        (by rw [last.slots]; exact retainedEnded) ((quieted_scopes last).trans scopesEnded)
    · have own : context = scope := (tame.grouped run first.mem context resumed).trans first.1.1
      rcases resumedGroup context resumed with ⟨owner, ends, rfl⟩ | ⟨-, released⟩
      · obtain ⟨member, holding⟩ := Laws.Compensation.Holds.of_holder? (Laws.Compensation.ending_found ends).1
        have ownerIn := (left owner member).1
        have never : ¬ Laws.Compensation.Unheld s scope := fun unheld => unheld owner ownerIn (own ▸ holding)
        have quieted : Quieted (ended.leaveScope ctx.positionLe context)
            (Feature.Compensation.holdEnd ctx context owner ended) :=
          .inr ⟨_, ⟨fun _ _ _ _ _ same => Signal.noConfusion same, fun _ _ same => Signal.noConfusion same⟩,
            Laws.Compensation.holdEnd_eq⟩
        have sub : ∀ other ∈ (Feature.Compensation.holdEnd ctx context owner ended).slots.compensation.runs,
            other ∈ ended.slots.compensation.runs := fun other inside =>
          (left_runs (le := ctx.positionLe) ended context).subset (by rw [quieted.slots] at inside; exact inside)
        refine ⟨quieted.tame (tame_left tameEnded context), (movesEnded.trans (moves_left tameEnded.scopesKeyed context)).trans quieted.moves,
          fun n => ?_, fun other inside => .inl (left other (sub other inside)), fun unheld => absurd unheld never,
          fun next inside keyed => absurd keyed (left next (sub next inside)).2,
          fun next inside _ => .inr ⟨next, (left next (sub next inside)).1, rfl, rfl, .inl rfl⟩,
          fun unresumed => ?_, fun unheld => absurd unheld never⟩
        · rw [quieted.slots]
          exact Nat.le_trans (counted_left ended context n) (countedEnded n)
        · rcases unresumed with unresumed | unheld
          · have ungrouped := unresumed run first.mem first.1
            rw [resumed] at ungrouped
            cases ungrouped
          · exact absurd unheld never
      have post := releases _ _ _ tameEnded (fun other inside => readied other (left other inside).1) (by unfold scopeIds; rw [scopesEnded, own]; exact stands) released
      have never : ¬ Laws.Compensation.Unheld s scope := fun unheld => by
        have own : context = scope := (tame.grouped run first.mem context resumed).trans first.1.1
        obtain ⟨_, owner, _, rest⟩ := Laws.Compensation.release_spec released
        obtain ⟨held, holding⟩ := Laws.Compensation.Holds.of_holder? rest.1
        rw [runsEnded, List.mem_filter] at held
        exact absurd (own ▸ holding) (unheld owner held.1)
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
  · obtain ⟨later, started, begun, rest⟩ := progressed
    obtain ⟨advanced, perm, progress, rest⟩ := rest
    obtain ⟨-, chain, rfl⟩ := rest
    refine AdvanceFormed.readies (fun _ => ⟨_, _, _, Laws.Compensation.joinReady_eq _ _⟩) _ ?_
    rw [Laws.Compensation.marked_eq] at advanced ⊢
    rw [storeRun_stored]
    exact stored_formed (run := run) (readied := run.readied ++ Feature.Compensation.newlyReady ctx run) first.mem first.1
      (chain_formed begins chain tame readied stands ⟨run, first.mem, first.1.2⟩) perm progress (advances_of orders advanced)
      (marked_unblocked orders (readied run first.mem))

/-- The map `Compensation.unhold` takes the context off with is the list view's trim of the run holding it. -/
theorem unhold_mapped (u : State) (owner : CompensationRun) (context : ScopeOccurrenceId) :
    stored u (u.slots.compensation.unholdContext owner.key context) =
    mapped u (fun candidate => if Feature.Compensation.isRun owner.scope owner.trigger candidate then
      { candidate with running := candidate.running.filter (·.1 != context) } else candidate)
      (holdersUnmark u.slots.compensation.holders owner.key [context], u.slots.compensation.touchedRuns.insert owner.key ()) := by
  have maps : (fun key (record : RunRecord) =>
      if key == owner.key then { record with running := record.running.filter (·.1 != context) } else record) =
      fun key record => ((fun candidate => if Feature.Compensation.isRun owner.scope owner.trigger candidate then
        { candidate with running := candidate.running.filter (·.1 != context) } else candidate) (record.toRun key)).toRecord := by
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
    (advanced : Feature.Compensation.advance ctx owner.scope owner.trigger (mapped u (fun candidate =>
      if Feature.Compensation.isRun owner.scope owner.trigger candidate then
        { candidate with running := candidate.running.filter (·.1 != context) } else candidate) holders) less = .ok t) :
    ReleaseFormed precedes s t := by
  have trims : Trims fun candidate => if Feature.Compensation.isRun owner.scope owner.trigger candidate then
      { candidate with running := candidate.running.filter (·.1 != context) } else candidate :=
    ⟨fun run => by split <;> rfl, fun run => by split <;> rfl, fun run => by split <;> rfl,
      fun run => by split <;> rfl, fun run => by split <;> rfl,
      fun run => by split <;> first | exact List.filter_sublist | exact .refl _⟩
  have post := advances _ _ _ _ (tame_mapped tame trims) (fun run inside => by
      rw [mapped_runs u trims] at inside
      obtain ⟨source, member, rfl⟩ := List.mem_map.mp inside
      exact trims.readied (readied source member)) ownerStands advanced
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
    (readied : RunsReadied precedes s) (stands : context ∈ scopeIds s)
    (ran : Feature.Compensation.release ctx context s (less + 1) = .ok t) : ReleaseFormed precedes s t := by
  obtain ⟨less', owner, same, rest⟩ := Laws.Compensation.release_spec ran
  have advanced := rest.2
  obtain ⟨entry, entered, named⟩ := List.mem_map.mp stands
  have ownerStands : owner.scope ∈ scopeIds (s.leaveScope ctx.positionLe context) :=
    left_parent tame.scopesKeyed tame.parents entered named (tame.runningIn owner (Laws.Compensation.Holds.of_holder? rest.1).1 context
      (Laws.Compensation.Holds.of_holder? rest.1).2 entry entered named)
  obtain rfl : less' = less := (Nat.succ.inj same).symm
  rw [unholdRun_stored, unhold_mapped] at advanced
  exact mapped_formed advances (tame_left tame context)
    (fun run inside => readied run ((left_runs (le := ctx.positionLe) s context).subset inside)) (moves_left tame.scopesKeyed context) (counted_left s context)
    (left_runs s context) ownerStands advanced

/-- What every advance, release and begin keeps, at every fuel. -/
theorem runs_form {precedes : Compensable → Compensable → Prop} {ctx : Ctx}
    (orders : ∀ record other, Feature.Compensation.precedes ctx record other = true ↔ precedes record other) :
    ∀ fuel, AdvanceKept precedes ctx fuel ∧ ReleaseKept precedes ctx fuel ∧ BeginKept precedes ctx fuel
  | 0 => by
    refine ⟨fun _ _ _ _ _ _ _ ran => ?_, fun _ _ _ _ _ _ ran => ?_, fun _ _ _ _ _ _ _ _ _ _ ran => ?_⟩
    · obtain ⟨_, _, same, _⟩ := Laws.Compensation.advance_spec ran
      exact absurd same (by omega)
    · obtain ⟨_, _, same, _⟩ := Laws.Compensation.release_spec ran
      exact absurd same (by omega)
    · obtain ⟨_, _, same, _⟩ := Laws.Compensation.beginHandler_spec ran
      exact absurd same (by omega)
  | less + 1 =>
    have ⟨advances, releases, begins⟩ := runs_form orders less
    ⟨fun _ _ _ _ tame readied stands ran => advance_formed orders begins releases tame readied stands ran,
      fun _ _ _ tame readied stands ran => release_formed advances tame readied stands ran,
      fun _ _ _ _ _ _ tame readied stands source ran => begin_formed advances tame readied stands source ran⟩

/-! ## A join's readiness -/

private theorem filter_single {α : Type} {p : α → Bool} {a : α} : ∀ {l : List α}, l.Nodup → a ∈ l → p a = true →
    (∀ x ∈ l, p x = true → x = a) → l.filter p = [a]
  | y :: l, apart, inside, holds, only => by
    rw [List.nodup_cons] at apart
    by_cases same : y = a
    · subst same
      rw [List.filter_cons_of_pos holds, List.filter_eq_nil_iff.mpr fun x xIn px =>
        apart.1 ((only x (List.mem_cons_of_mem _ xIn) px) ▸ xIn)]
    · have py : p y = false := by
        cases h : p y
        · rfl
        · exact absurd (only y (List.mem_cons_self) h) same
      rw [List.filter_cons_of_neg (by simp [py])]
      rcases List.mem_cons.mp inside with rfl | inside
      · exact absurd rfl same
      · exact filter_single apart.2 inside holds fun x xIn => only x (List.mem_cons_of_mem _ xIn)

/-- A join's readiness unit begins the readied join `record` of the run `owner` and stores the run with it running,
which keeps what `AdvanceKept` says: an advance that starts that join alone, since every other pending handler of the
run, settled before, is still readied or still waits (DC30). -/
theorem joined_formed {precedes : Compensable → Compensable → Prop} {ctx : Ctx}
    (orders : ∀ record other, Feature.Compensation.precedes ctx record other = true ↔ precedes record other)
    {scope : ScopeOccurrenceId} {trigger : OccurrenceName} {completion : Nat} {owner : CompensationRun}
    {record : Compensable} {s began : State} {context : ScopeOccurrenceId} (formed : Formed precedes s) (tame : Tame s)
    (stands : scope ∈ scopeIds s)
    (found : s.slots.compensation.runs.find? (Feature.Compensation.isRun scope trigger) = some owner)
    (pending : owner.pending.find? (·.completion == completion) = some record)
    (unblocked : (owner.pending ++ owner.running.map (·.2)).any (Feature.Compensation.precedes ctx record ·) = false)
    (begun : Feature.Compensation.beginHandler ctx owner.trigger scope s record (Feature.Compensation.runBound ctx scope) =
      .ok (began, context)) :
    AdvanceFormed precedes scope trigger s (began.storeRun { owner with
        pending := owner.pending.filter (·.completion != completion), running := owner.running ++ [(context, record)]
        readied := owner.readied.filter (· != completion) }) := by
  have keyed := (Laws.Compensation.isRun_iff scope trigger owner).1 (List.find?_some found)
  have member := List.mem_of_find?_eq_some found
  have recordIn := List.mem_of_find?_eq_some pending
  have named := List.find?_some pending
  simp only [beq_iff_eq] at named
  have apart := pending_apart formed.completions member
  have unique : ∀ other ∈ owner.pending, other.completion = completion → other = record := fun other inside same =>
    Laws.Compensation.same_of_nodup_map apart inside recordIn (same.trans named.symm)
  have post : BegunFormed precedes scope ([(context, record)].map (·.2)) ([(context, record)].map (·.1)) s began :=
    (runs_form orders _).2.2 owner.trigger scope s record began context tame formed.readied stands ⟨owner, member, rfl⟩
      begun
  have readyRecord : Ready precedes { owner with readied := owner.readied.filter (· != completion) } record := by
    refine ⟨recordIn, by simp [named], fun other inside first => ?_⟩
    rw [List.any_eq_false] at unblocked
    exact unblocked other inside ((orders record other).mpr first)
  have readyOnly : ∀ other, Ready precedes { owner with readied := owner.readied.filter (· != completion) } other →
      other = record := fun other ready => by
    refine unique other ready.1 (Classical.byContradiction fun differs => ?_)
    refine formed.settled owner member other ⟨ready.1, fun readied => ready.2.1 ?_, ready.2.2⟩
    simp [readied, differs]
  rw [storeRun_stored]
  refine stored_formed (readied := owner.readied.filter (· != completion)) member keyed post ?_
    (.inl (List.ne_nil_of_mem recordIn)) ⟨fun other => ?_, fun other => ?_, by simp, rfl⟩
    ((formed.readied owner member).of_kept (fun _ inside => (List.mem_filter.mp inside).1) (fun _ inside _ => inside)
      fun _ inside => inside)
  · rw [show owner.pending.filter (·.completion != completion) ++ [(context, record)].map (·.2) =
        owner.pending.filter (fun other => !(other.completion == completion)) ++
          owner.pending.filter (·.completion == completion) by
      rw [filter_single (Laws.State.Keyed.nodup_of_map apart) recordIn (by simp [named]) fun other inside same =>
        unique other inside (beq_iff_eq.mp same)]
      simp [bne]]
    exact List.perm_append_comm.trans (List.filter_append_perm _ _)
  · simp only [List.map_cons, List.map_nil, List.mem_singleton]
    exact ⟨fun same => same ▸ readyRecord, readyOnly other⟩
  · simp only [List.mem_filter, bne_iff_ne, ne_eq]
    constructor
    · rintro ⟨inside, differs⟩
      exact ⟨inside, fun ready => differs ((congrArg (·.completion) (readyOnly other ready)).trans named)⟩
    · rintro ⟨inside, unready⟩
      exact ⟨inside, fun same => unready (unique other inside same ▸ readyRecord)⟩

end Kernel.Proofs.Compensation
