module

public import Kernel.Proofs.Compensation.Formed
public import Kernel.Laws.State.RemovalIssuer

/-! # Proofs: what the states inside a compensation hook keep

The bookkeeping the compensation hook proofs (`Kernel.Proofs.Compensation.Hooks`) carry across the states inside one
hook, which keep neither `Laws.State.WellFormed` nor the lane relation `Formed`: completion numbers and triggers
counted, what such a state keeps (`Tame`) and moves (`Moves`) of an earlier one, the states a handler's begin and a
release pass through, and how the relation is assembled at a hook's end; the triggers a hook holds are
`Kernel.Proofs.Compensation.Triggers`'. It reads no feature, so it lies in no feature's rebuild cone (guard 15). Nothing executable
imports this module.
-/

@[expose] public section

namespace Kernel.Proofs.Compensation

variable {le : Issue → Issue → Bool}

open Kernel
open Kernel.Laws.State (WellFormed scopeIds Counted Untriggered Within)
open Kernel.Laws.Compensation (ClaimsApart Advances Ready claimed)

/-! ## Counting what a hook holds

Completion numbers and triggers are counted, so that a state inside a hook that holds a number twice, a run advanced
while the handlers it begins already hold their children, still bounds what the hook's result holds. -/

theorem completionsOf_eq (record : Compensable) :
    completionsOf record = record.completion :: record.children.map (·.completion) := rfl

theorem completionsIn_append (left right : List Compensable) :
    completionsIn (left ++ right) = completionsIn left ++ completionsIn right := by
  simp [completionsIn]

/-- A record moved into another scope occurrence keeps its completion numbers. -/
theorem completionsIn_rescope (records : List Compensable) (scope : ScopeOccurrenceId) :
    completionsIn (records.map fun record => { record with scope }) = completionsIn records := by
  simp only [completionsIn, List.flatMap_map]
  rfl

/-- The completion numbers of the records `records` keep. -/
def childrenCompletions (records : List Compensable) : List Nat :=
  records.flatMap fun record => record.children.map (·.completion)

theorem count_completionsIn (n : Nat) (records : List Compensable) :
    (completionsIn records).count n =
      (records.map (·.completion)).count n + (childrenCompletions records).count n := by
  induction records with
  | nil => simp [completionsIn, childrenCompletions]
  | cons record rest ih =>
    simp only [completionsIn, completionsOf_eq, childrenCompletions, List.map_cons, List.flatMap_cons,
      List.count_append, List.count_cons] at ih ⊢
    omega

theorem count_completionsIn_perm (n : Nat) {left right : List Compensable} (perm : left.Perm right) :
    (completionsIn left).count n = (completionsIn right).count n := by
  rw [count_completionsIn, count_completionsIn, (perm.map _).count_eq, childrenCompletions, childrenCompletions,
    (perm.flatMap_right _).count_eq]

/-- What a run holds of the completion numbers: its pending records with their children, its running ones alone. -/
def runCompletions (run : CompensationRun) : List Nat :=
  completionsIn run.pending ++ run.running.map (·.2.completion)

theorem count_completions (n : Nat) (compensation : Compensations) :
    (completions compensation).count n =
      (completionsIn compensation.retained).count n + (compensation.runs.flatMap runCompletions).count n := by
  simp only [completions, List.count_append]
  rfl

/-! ## What the states inside a hook keep -/

/-- A run in progress that the lane relation accepts: it holds a handler pending or running, none of its pending
handlers may start and its readied joins are unblocked. -/
def Good (precedes : Compensable → Compensable → Prop) (run : CompensationRun) : Prop :=
  (run.pending ≠ [] ∨ run.running ≠ []) ∧ (∀ record, ¬ Ready precedes run record) ∧ ReadiedUnblocked precedes run

/-- A run that readies no join but `run`'s, keeps each pending record of a join it readies, and holds only records
`run` holds keeps `run`'s readied joins unblocked. -/
theorem ReadiedUnblocked.of_kept {precedes : Compensable → Compensable → Prop} {run after : CompensationRun}
    (unblocked : ReadiedUnblocked precedes run) (readied : ∀ completion ∈ after.readied, completion ∈ run.readied)
    (kept : ∀ record ∈ run.pending, record.completion ∈ after.readied → record ∈ after.pending)
    (held : ∀ record ∈ after.pending ++ after.running.map (·.2), record ∈ run.pending ++ run.running.map (·.2)) :
    ReadiedUnblocked precedes after := fun completion inside => by
  obtain ⟨record, pending, named, free⟩ := unblocked completion (readied completion inside)
  exact ⟨record, kept record pending (named ▸ inside), named, fun other member => free other (held other member)⟩

/-- A state whose runs are `s`'s or in good standing keeps `s`'s readied joins unblocked. -/
theorem RunsReadied.of_runs {precedes : Compensable → Compensable → Prop} {s t : State}
    (readied : RunsReadied precedes s)
    (runs : ∀ run ∈ t.slots.compensation.runs, run ∈ s.slots.compensation.runs ∨ Good precedes run) :
    RunsReadied precedes t := fun run inside => by
  rcases runs run inside with old | good
  · exact readied run old
  · exact good.2.2

/-- Every standing scope occurrence's parent stands: what `WellFormed` roots, read off the keys. -/
def ParentsStand (s : State) : Prop :=
  ∀ entry ∈ s.scopes, ∀ segment rest, entry.id.segments = segment :: rest → (.ofSegments rest : ScopeOccurrenceId) ∈ scopeIds s

/-- What every state inside a compensation hook keeps of the lane relation and of `WellFormed`: retained records in
present scope occurrences, runs keyed apart in issued scope occurrences, running contexts and scope occurrences issued,
a group's nested run resuming from its own context, standing parents, and each running context, while it stands, lying
directly in its run's scope occurrence. The last two keep a context entered below a run's scope occurrence fresh: it
stands whenever a handler begins there (`entered_fresh`). Scope occurrences sitting under their own keys keep the old ones
standing beside the entered one (`entered_scopes`). -/
structure Tame (s : State) : Prop where
  retained : RetainedPresent s
  keyed : RunsKeyed s
  runsIssued : RunsIssued s
  running : ∀ run ∈ s.slots.compensation.runs, ∀ context ∈ run.running.map (·.1), Laws.State.ScopeIssued s context
  scopes : ∀ entry ∈ s.scopes, Laws.State.ScopeIssued s entry.id
  grouped : ∀ run ∈ s.slots.compensation.runs, ∀ context, run.resume = some (.group context) →
    context = run.scope
  parents : ParentsStand s
  runningIn : ∀ run ∈ s.slots.compensation.runs, ∀ context ∈ run.running.map (·.1), ∀ entry ∈ s.scopes,
    entry.id = context → entry.parent = some run.scope
  issuer : Laws.State.IssuerFresh s
  groupsStanding : GroupsStanding s
  scopesKeyed : Laws.State.ScopesKeyed s.scopeMap

/-- The triggers of the runs that are no group's nested run. -/
def ungroupedTriggers (s : State) : List OccurrenceName :=
  (s.slots.compensation.runs.filter (!resumesGroup ·.resume)).map (·.trigger)

theorem heldTriggers_eq (s : State) : heldTriggers s = ungroupedTriggers s ++ queuedTriggers s := rfl

/-- What a compensation hook's state `t` keeps of an earlier one `s`: it issues on, its scope occurrences stood or were
issued since, its counters, instance and queued signals but untriggered ones are `s`'s, it holds no trigger of a run
that is no group's more often, every run's trigger is one of a run of `s`, and every occurrence is one of `s`'s. -/
structure Moves (s t : State) : Prop where
  issued : s.nextCompletion ≤ t.nextCompletion
  grows : Laws.State.ScopeGrows s t
  scopes : ∀ entry ∈ t.scopes, entry ∈ s.scopes ∨ ¬ Laws.State.ScopeIssued s entry.id
  activations : t.activations = s.activations
  named : t.instanceId = s.instanceId
  signals : ∃ more, Laws.State.allSignals t = Laws.State.allSignals s ++ more ∧ ∀ signal ∈ more, Untriggered signal
  ungrouped : ∀ trigger, (ungroupedTriggers t).count trigger ≤ (ungroupedTriggers s).count trigger
  sources : ∀ run ∈ t.slots.compensation.runs, ∃ source ∈ s.slots.compensation.runs, source.trigger = run.trigger
  occurrences : ∀ o ∈ t.occurrences, o ∈ s.occurrences
  table : Laws.State.TableGrows s t

theorem Moves.refl (s : State) : Moves s s :=
  ⟨Nat.le_refl _, .refl _, fun _ member => .inl member, rfl, rfl, ⟨[], by simp, by simp⟩, fun _ => Nat.le_refl _,
    fun run member => ⟨run, member, rfl⟩, fun _ inside => inside, .refl _⟩

theorem Moves.trans {s t u : State} (first : Moves s t) (second : Moves t u) : Moves s u := by
  obtain ⟨more, signals, quiet⟩ := first.signals
  obtain ⟨further, signals', quiet'⟩ := second.signals
  refine ⟨Nat.le_trans first.issued second.issued, first.grows.trans second.grows, fun entry member => ?_,
    second.activations.trans first.activations,
    second.named.trans first.named, ⟨more ++ further, by rw [signals', signals, List.append_assoc], fun signal inside => ?_⟩,
    fun trigger => Nat.le_trans (second.ungrouped trigger) (first.ungrouped trigger), fun run member => ?_,
    fun o inside => first.occurrences o (second.occurrences o inside), first.table.trans second.table⟩
  · rcases second.scopes entry member with old | fresh
    · rcases first.scopes entry old with older | later
      · exact .inl older
      · exact .inr later
    · exact .inr fun held => fresh (first.grows.issued held)
  · rcases List.mem_append.mp inside with early | late
    · exact quiet signal early
    · exact quiet' signal late
  · obtain ⟨middle, inside, same⟩ := second.sources run member
    obtain ⟨source, origin, named⟩ := first.sources middle inside
    exact ⟨source, origin, named.trans same⟩

/-- Queuing an untriggered signal moves nothing else. -/
theorem moves_signal (s : State) {signal : Signal} (quiet : Untriggered signal) : Moves s (s.signal signal) := by
  rw [Laws.State.signal_eq]
  exact ⟨Nat.le_refl _, .of_same rfl rfl (.of_eq rfl), fun _ member => .inl member, rfl, rfl, ⟨[signal], Laws.State.allSignals_append _ _, by simpa using quiet⟩,
    fun _ => Nat.le_refl _, fun run member => ⟨run, member, rfl⟩, fun _ inside => inside, .of_eq rfl⟩

theorem tame_signal {s : State} (tame : Tame s) (signal : Signal) : Tame (s.signal signal) := by
  rw [Laws.State.signal_eq]
  exact ⟨tame.1, tame.2, tame.3, tame.4, tame.5, tame.6, tame.7, tame.8, tame.9.same rfl rfl rfl rfl, tame.groupsStanding,
    tame.scopesKeyed⟩

theorem flatMap_sublist_of {α β : Type} {f g : α → List β} {l : List α} (each : ∀ x ∈ l, (f x).Sublist (g x)) :
    (l.flatMap f).Sublist (l.flatMap g) := by
  induction l with
  | nil => exact .slnil
  | cons a rest ih =>
    simpa using (each a (List.mem_cons_self ..)).append (ih fun x inside => each x (List.mem_cons_of_mem _ inside))

/-- Fewer runs hold no trigger of a run that is no group's more often. -/
theorem ungrouped_sublist {s t : State} (sub : t.slots.compensation.runs.Sublist s.slots.compensation.runs)
    (trigger : OccurrenceName) : (ungroupedTriggers t).count trigger ≤ (ungroupedTriggers s).count trigger :=
  ((sub.filter _).map _).count_le _

/-- Fewer retained records and runs hold no completion number more often. -/
theorem count_completions_le {before after : Compensations} (retained : after.retained.Sublist before.retained)
    (runs : after.runs.Sublist before.runs) (n : Nat) :
    (completions after).count n ≤ (completions before).count n :=
  (completions_sublist retained runs).count_le n

theorem childrenCompletions_one (record : Compensable) :
    childrenCompletions [record] = record.children.map (·.completion) := by
  simp [childrenCompletions]

/-- `s` holding `compensation`: what each compensation primitive of `Kernel.State.Summarized` writes, read without its
body (`Proofs.Compensation.storeRun_stored` and its siblings). -/
def stored (s : State) (compensation : Compensations) (reporting : List ScopeOccurrenceId := s.reporting) : State :=
  { s with slots := { s.slots with compensation }, reporting }

theorem stored_putRun_retained (s : State) (c : Compensations) (run : CompensationRun) (reporting : List ScopeOccurrenceId) :
    (stored s (c.putRun run) reporting).slots.compensation.retained = c.retained :=
  Laws.State.putRun_retained c run

theorem stored_putRun_runs (s : State) (c : Compensations) (run : CompensationRun) (reporting : List ScopeOccurrenceId) :
    (stored s (c.putRun run) reporting).slots.compensation.runs = runList (c.runMap.put run) :=
  Laws.State.putRun_runs c run

/-- What entering a context changes: a scope occurrence at its parent's counter, that counter stepped, nothing else a
hook reads. -/
theorem entered_eq (s : State) (element : ElementId) (parent : ScopeOccurrenceId) (locals : List (String × Value)) :
    (s.enterScope element parent locals none).2 = parent.child element (.fresh s.issuing s.issueNext) ∧
      (s.enterScope element parent locals none).1.slots = s.slots ∧
      (s.enterScope element parent locals none).1.nextCompletion = s.nextCompletion ∧
      (s.enterScope element parent locals none).1.scopeMap =
        s.scopeMap.insert (parent.child element (.fresh s.issuing s.issueNext))
          { id := parent.child element (.fresh s.issuing s.issueNext), element := some element,
            position := .fresh s.issuing (s.issueNext + 1), occurrence := none } ∧
      (s.enterScope element parent locals none).1.activations = s.activations ∧
      (s.enterScope element parent locals none).1.instanceId = s.instanceId ∧
      Laws.State.allSignals (s.enterScope element parent locals none).1 = Laws.State.allSignals s := by
  rw [Laws.State.enterScope_eq]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A context entered below a scope occurrence that stands in a tame state takes a key the state never issued, and
every history grows into one that holds it. -/
theorem entered_fresh {s : State} (tame : Tame s) (element : ElementId) {parent : ScopeOccurrenceId}
    (stands : parent ∈ scopeIds s) (locals : List (String × Value)) :
    Laws.State.ScopeFresh s (s.enterScope element parent locals none).1 (s.enterScope element parent locals none).2 := by
  obtain ⟨entry, member, _⟩ := List.mem_map.mp stands
  exact Laws.State.enterScope_fresh (tame.scopes entry member).historic tame.issuer element stands locals none

/-- A context entered in a tame state stands beside the scope occurrences that stood: its key is fresh, so it displaces
none of them. -/
theorem entered_scopes {s : State} (tame : Tame s) (element : ElementId) {parent : ScopeOccurrenceId}
    (stands : parent ∈ scopeIds s) (locals : List (String × Value)) (found : ScopeOccurrence) :
    found ∈ (s.enterScope element parent locals none).1.scopes ↔
      found ∈ s.scopes ∨
        found = ({ id := parent.child element (.fresh s.issuing s.issueNext), element := some element,
                   position := .fresh s.issuing (s.issueNext + 1), occurrence := none } : ScopeOccurrence) := by
  obtain ⟨contextEq, -, -, rest⟩ := entered_eq s element parent locals
  have unissued := (entered_fresh tame element stands locals).1
  rw [contextEq] at unissued
  rw [Laws.State.scopes_eq, rest.1]
  exact Laws.State.mem_scopeList_insert_fresh tame.scopesKeyed
    (new := { id := parent.child element (.fresh s.issuing s.issueNext), element := some element,
              position := .fresh s.issuing (s.issueNext + 1), occurrence := none })
    fun old inside (same : old.id = parent.child element (.fresh s.issuing s.issueNext)) =>
      unissued (same ▸ tame.scopes old inside)

/-- `entered_scopes` read on keys. -/
theorem entered_scopeIds {s : State} (tame : Tame s) (element : ElementId) {parent : ScopeOccurrenceId}
    (stands : parent ∈ scopeIds s) (locals : List (String × Value)) (x : ScopeOccurrenceId) :
    x ∈ scopeIds (s.enterScope element parent locals none).1 ↔
      x ∈ scopeIds s ∨ x = (s.enterScope element parent locals none).2 := by
  rw [(entered_eq s element parent locals).1]
  simp only [scopeIds, List.mem_map, entered_scopes tame element stands locals]
  constructor
  · rintro ⟨entry, old | rfl, rfl⟩
    · exact .inl ⟨entry, old, rfl⟩
    · exact .inr rfl
  · rintro (⟨entry, old, rfl⟩ | rfl)
    · exact ⟨entry, .inl old, rfl⟩
    · exact ⟨_, .inr rfl, rfl⟩

/-- A context entered in a tame state sits under its own key. -/
theorem entered_keyed {s : State} (tame : Tame s) (element : ElementId) (parent : ScopeOccurrenceId)
    (locals : List (String × Value)) : Laws.State.ScopesKeyed (s.enterScope element parent locals none).1.scopeMap := by
  rw [(entered_eq s element parent locals).2.2.2.1]
  exact Laws.State.scopesKeyed_insert_at tame.scopesKeyed rfl

/-- Entering a context keeps a fresh issuer fresh: it takes the issuer's next issue. -/
theorem entered_issuer {s : State} (fresh : Laws.State.IssuerFresh s) (element : ElementId) (parent : ScopeOccurrenceId)
    (locals : List (String × Value)) : Laws.State.IssuerFresh (s.enterScope element parent locals none).1 := by
  rw [Laws.State.enterScope_eq]
  exact fresh.issue_issue rfl rfl rfl rfl

/-- Appending a scope occurrence below a standing parent keeps the parents standing. -/
theorem parents_append {s : State} (parents : ParentsStand s) {scopes : List ScopeOccurrence} {added : ScopeOccurrence}
    (shape : ∀ entry, entry ∈ scopes ↔ entry ∈ s.scopes ∨ entry = added) (parent : ScopeOccurrenceId)
    (stands : parent ∈ scopeIds s) (link : added.id.parent? = some parent) :
    ∀ entry ∈ scopes, ∀ segment rest, entry.id.segments = segment :: rest →
      (.ofSegments rest : ScopeOccurrenceId) ∈ scopes.map (·.id) := by
  intro entry inside segment rest keyed
  have kept : ∀ {x}, x ∈ scopeIds s → x ∈ scopes.map (·.id) := fun member => by
    obtain ⟨old, present, rfl⟩ := List.mem_map.mp member
    exact List.mem_map.mpr ⟨old, (shape old).mpr (.inl present), rfl⟩
  rcases (shape entry).mp inside with old | rfl
  · exact kept (parents entry old segment rest keyed)
  · have : (.ofSegments rest : ScopeOccurrenceId) = parent := by
      rw [Laws.State.ScopeOccurrenceId.parent?_cons_eq keyed] at link
      exact Option.some.inj link
    exact kept (this ▸ stands)

theorem left_scopes (s : State) (context : ScopeOccurrenceId) : (s.leaveScope le context).scopes.Sublist s.scopes := by
  exact (Laws.State.leaveScope_scopes_sublist s context).trans (Laws.State.clearInside_shrinks s context []).1

/-- A scope occurrence stays when a scope occurrence is left exactly when it is neither that one nor below it. -/
theorem left_mem {s : State} (scopesKeyed : Laws.State.ScopesKeyed s.scopeMap) {context : ScopeOccurrenceId}
    {entry : ScopeOccurrence} (member : entry ∈ s.scopes) :
    entry ∈ (s.leaveScope le context).scopes ↔ entry.id ≠ context ∧ State.below context.segments entry.id.segments = false := by
  have contains : ((s.subtree le context).filter (· != context)).contains entry.id = true ↔
      entry.id ≠ context ∧ State.below context.segments entry.id.segments = true := by
    rw [List.contains_iff_mem, List.mem_filter, Laws.State.mem_subtree_scopes scopesKeyed, bne_iff_ne]
    constructor
    · rintro ⟨same | ⟨_, _, _, below⟩, other⟩
      · exact absurd same other
      · exact ⟨other, below⟩
    · rintro ⟨other, below⟩
      exact ⟨.inr ⟨entry, member, rfl, below⟩, other⟩
  rw [(Laws.State.leaveScope_compensation scopesKeyed context).2.2.1, List.mem_filter, List.mem_filter]
  constructor
  · rintro ⟨⟨-, outside⟩, other⟩
    have other' : entry.id ≠ context := by simpa using other
    refine ⟨other', ?_⟩
    cases below : State.below context.segments entry.id.segments
    · rfl
    · simp at outside
      rcases outside with out | same
      · exact absurd ((Laws.State.mem_subtree_scopes scopesKeyed le context entry.id).mpr (.inr ⟨entry, member, rfl, below⟩)) out
      · exact absurd same other'
  · rintro ⟨other, below⟩
    refine ⟨⟨member, ?_⟩, by simpa using other⟩
    cases held : ((s.subtree le context).filter (· != context)).contains entry.id
    · rfl
    · have := (contains.mp held).2
      rw [below] at this; cases this

/-- Leaving a scope occurrence keeps the parents standing: a scope occurrence below a removed one is removed. -/
theorem parents_left {s : State} (scopesKeyed : Laws.State.ScopesKeyed s.scopeMap) (parents : ParentsStand s)
    (context : ScopeOccurrenceId) : ParentsStand (s.leaveScope le context) := by
  intro entry inside segment rest keyed
  have old : entry ∈ s.scopes := (left_scopes s context).subset inside
  obtain ⟨other, member, named⟩ := List.mem_map.mp (parents entry old segment rest keyed)
  have kept := (left_mem scopesKeyed old).mp inside
  refine List.mem_map.mpr ⟨other, (left_mem scopesKeyed member).mpr ⟨fun same => ?_, ?_⟩, named⟩
  · rw [named] at same
    have : State.below context.segments entry.id.segments = true := by
      rw [keyed, Laws.State.below_cons, ← same]; simp
    rw [kept.2] at this; cases this
  · cases deeper : State.below context.segments other.id.segments
    · rfl
    · have deep : State.below context.segments rest = true := by
        rw [named, Laws.State.ScopeOccurrenceId.ofSegments_segments] at deeper; exact deeper
      have : State.below context.segments entry.id.segments = true := by
        rw [keyed, Laws.State.below_cons, deep]; simp
      rw [kept.2] at this; cases this

/-- Leaving a standing scope occurrence keeps its parent standing. -/
theorem left_parent {s : State} (scopesKeyed : Laws.State.ScopesKeyed s.scopeMap) (parents : ParentsStand s)
    {context : ScopeOccurrenceId}
    {entry : ScopeOccurrence} (member : entry ∈ s.scopes) (named : entry.id = context) {outer : ScopeOccurrenceId}
    (link : entry.parent = some outer) : outer ∈ scopeIds (s.leaveScope le context) := by
  obtain ⟨segment, rest, keyed, rfl⟩ : ∃ segment rest, entry.id.segments = segment :: rest ∧ outer = .ofSegments rest := by
    change entry.id.parent? = some outer at link
    obtain ⟨segment, keyed⟩ := Laws.State.ScopeOccurrenceId.parent?_eq_some.mp link
    exact ⟨segment, outer.segments, keyed, (Laws.State.ScopeOccurrenceId.ofSegments_eta outer).symm⟩
  obtain ⟨other, inside, same⟩ := List.mem_map.mp (parents entry member segment rest keyed)
  refine List.mem_map.mpr ⟨other, (left_mem scopesKeyed inside).mpr ⟨fun equal => ?_, ?_⟩, same⟩
  · have := congrArg (fun x : ScopeOccurrenceId => x.segments.length) (same.symm.trans (equal.trans named.symm))
    simp [keyed] at this
  · cases deeper : State.below context.segments other.id.segments
    · rfl
    · have longer := Laws.State.below_length deeper
      have outerKey : context.segments = segment :: rest := named ▸ keyed
      rw [same, outerKey] at longer
      simp at longer
      omega

/-- `s` with `run` put under its key, as a group's handler begins its nested run. -/
def withRun (s : State) (run : CompensationRun) : State :=
  stored s (s.slots.compensation.putRun run) (s.reachReported (s.slots.compensation.putReach run))

/-- A run in a scope occurrence no run holds adds it to the runs, up to order. -/
theorem withRun_runs {s : State} {run : CompensationRun}
    (fresh : ∀ other ∈ s.slots.compensation.runs, other.scope ≠ run.scope) :
    (withRun s run).slots.compensation.runs.Perm (s.slots.compensation.runs ++ [run]) := by
  rw [show (withRun s run).slots.compensation.runs = runList (s.slots.compensation.runMap.put run) from
    Laws.State.putRun_runs _ _]
  exact Laws.State.runList_put_fresh fun other inside same => fresh other inside (Laws.State.key_eq_iff.mp same).1

/-- `s` with `records` added to its retained records, as a handler begins in a context holding its record's children. -/
def withRetained (s : State) (records : List Compensable) : State :=
  stored s { s.slots.compensation with
    retained := s.slots.compensation.retained ++ records,
    touchedRetained := min s.slots.compensation.retained.length s.slots.compensation.touchedRetained + records.length }

/-- A group's nested run in a context entered afresh keeps a tame state tame. -/
theorem tame_withRun {s : State} (tame : Tame s) (element : ElementId) {parent : ScopeOccurrenceId}
    (stands : parent ∈ scopeIds s) (locals : List (String × Value)) {run : CompensationRun}
    (placed : run.scope = (s.enterScope element parent locals none).2) (idle : run.running = [])
    (grouped : ∀ context, run.resume = some (.group context) → context = run.scope) :
    Tame (withRun (s.enterScope element parent locals none).1 run) := by
  obtain ⟨contextEq, slots, -⟩ := entered_eq s element parent locals
  have scopes := entered_scopes tame element stands locals
  have ids := entered_scopeIds tame element stands locals
  obtain ⟨unissued, issuedNew, grows⟩ := entered_fresh tame element stands locals
  rw [contextEq] at unissued
  have below : ∀ other ∈ s.slots.compensation.runs, Laws.State.ScopeIssued s other.scope := tame.runsIssued
  refine ⟨fun record inside => ?_, ?_, fun other inside => ?_, fun other inside context running => ?_,
    fun entry inside => ?_, fun other inside context resumed => ?_, ?_, ?_,
    (entered_issuer tame.issuer element parent locals).same rfl rfl rfl rfl, fun other inside grouped => ?_,
    entered_keyed tame element parent locals⟩
  · simp only [withRun, stored, slots, Laws.State.putRun_retained] at inside
    exact (ids _).mpr (.inl (tame.retained record inside))
  · exact runsKeyed _
  · simp only [withRun, stored, slots, Laws.State.putRun_runs] at inside
    rcases Laws.State.mem_put_or inside with old | rfl
    · exact grows.issued (below other old)
    · rw [placed]; exact issuedNew
  · simp only [withRun, stored, slots, Laws.State.putRun_runs] at inside
    rcases Laws.State.mem_put_or inside with old | rfl
    · exact grows.issued (tame.running other old context running)
    · rw [idle] at running; cases running
  · rcases (scopes entry).mp inside with old | rfl
    · exact grows.issued (tame.scopes entry old)
    · exact contextEq ▸ issuedNew
  · simp only [withRun, stored, slots, Laws.State.putRun_runs] at inside
    rcases Laws.State.mem_put_or inside with old | rfl
    · exact tame.grouped other old context resumed
    · exact grouped context resumed
  · exact parents_append tame.parents scopes parent stands (by simp [Laws.State.child_eq])
  · intro other inside context running entry member named
    simp only [withRun, stored, slots, Laws.State.putRun_runs] at inside
    rcases Laws.State.mem_put_or inside with old | rfl
    · rcases (scopes entry).mp member with older | rfl
      · exact tame.runningIn other old context running entry older named
      · exact absurd (tame.running other old context running) (by rw [← named]; exact unissued)
    · rw [idle] at running; cases running
  · simp only [withRun, stored, slots, Laws.State.putRun_runs] at inside
    rcases Laws.State.mem_put_or inside with old | rfl
    · exact (ids _).mpr (.inl (tame.groupsStanding other old grouped))
    · exact (ids _).mpr (.inr placed)

/-- A group's nested run, of a trigger a run of `s` holds, moves nothing a hook reads but its run. -/
theorem moves_withRun {s : State} (tame : Tame s) (element : ElementId) {parent : ScopeOccurrenceId}
    (stands : parent ∈ scopeIds s) (locals : List (String × Value))
    {run : CompensationRun} (grouped : resumesGroup run.resume = true)
    (source : ∃ other ∈ s.slots.compensation.runs, other.trigger = run.trigger) :
    Moves s (withRun (s.enterScope element parent locals none).1 run) := by
  obtain ⟨contextEq, slots, next, rest⟩ := entered_eq s element parent locals
  obtain ⟨-, activations, named, signals⟩ := rest
  obtain ⟨unissued, -, grows⟩ := entered_fresh tame element stands locals
  refine ⟨by simp only [withRun, stored, next]; exact Nat.le_refl _, grows, fun entry inside => ?_, activations, named,
    ⟨[], by rw [List.append_nil]; exact signals, by simp⟩, fun trigger => ?_, fun other inside => ?_,
    fun _ inside => by simpa [withRun, stored, Laws.State.enterScope_eq] using inside,
    .insert_insert (first := .scope { parent, element }) (second := .position) tame.issuer
      (by simp [withRun, stored, Laws.State.enterScope_eq])⟩
  · rcases (entered_scopes tame element stands locals entry).mp inside with old | rfl
    · exact .inl old
    · exact .inr (contextEq ▸ unissued)
  · simp only [withRun, stored, slots, ungroupedTriggers, Laws.State.putRun_runs]
    rw [(((Laws.State.runList_put_perm _ run).filter _).map _).count_eq]
    simp only [List.filter_append, List.filter_cons, grouped, Bool.not_true, List.filter_nil]
    simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]
    exact (((List.filter_sublist (p := fun other : CompensationRun => other.key != run.key)).filter _).map _).count_le _
  · simp only [withRun, stored, slots, Laws.State.putRun_runs] at inside
    rcases Laws.State.mem_put_or inside with old | rfl
    · exact ⟨other, old, rfl⟩
    · exact source

/-- **Multiplicity of a group's nested run at its creation** (K5a): put in a context entered afresh in a tame state, it
adds one run, since every run's scope occurrence was issued and the context was not (`entered_fresh`). -/
theorem withRun_size {s : State} (tame : Tame s) (element : ElementId) {parent : ScopeOccurrenceId}
    (stands : parent ∈ scopeIds s) (locals : List (String × Value)) {run : CompensationRun}
    (placed : run.scope = (s.enterScope element parent locals none).2) :
    (withRun (s.enterScope element parent locals none).1 run).slots.compensation.runMap.size =
      s.slots.compensation.runMap.size + 1 := by
  obtain ⟨contextEq, slots, -⟩ := entered_eq s element parent locals
  obtain ⟨unissued, -, -⟩ := entered_fresh tame element stands locals
  have unkeyed : (s.enterScope element parent locals none).1.slots.compensation.runMap.contains run.key = false := by
    rw [slots, Std.ExtTreeMap.contains_eq_isSome_getElem?]
    cases found : s.slots.compensation.runMap[run.key]? with
    | none => rfl
    | some record =>
      have member : record.toRun run.key ∈ s.slots.compensation.runs := by
        rw [Laws.State.runs_eq, Laws.State.mem_runList]
        simpa only [Laws.State.key_toRun, Laws.State.toRecord_toRun] using found
      exact absurd (tame.runsIssued _ member) (by rw [Laws.State.scope_toRun, Laws.State.key_scope, placed]; exact unissued)
  simp only [withRun, stored]
  rw [Laws.State.putRun_size _ run unkeyed, slots]

/-- A handler's context entered afresh, holding records in it, keeps a tame state tame. -/
theorem tame_withRetained {s : State} (tame : Tame s) (element : ElementId) {parent : ScopeOccurrenceId}
    (stands : parent ∈ scopeIds s) (locals : List (String × Value)) {records : List Compensable}
    (placed : ∀ record ∈ records, record.scope = (s.enterScope element parent locals none).2) :
    Tame (withRetained (s.enterScope element parent locals none).1 records) := by
  obtain ⟨contextEq, slots, -⟩ := entered_eq s element parent locals
  have scopes := entered_scopes tame element stands locals
  have ids := entered_scopeIds tame element stands locals
  obtain ⟨unissued, issuedNew, grows⟩ := entered_fresh tame element stands locals
  rw [contextEq] at unissued
  refine ⟨fun record inside => ?_, ?_, fun other inside => ?_, fun other inside context running => ?_,
    fun entry inside => ?_, fun other inside context resumed => ?_,
    parents_append tame.parents scopes parent stands (by simp [Laws.State.child_eq]),
    fun other inside context running entry member named => ?_,
    (entered_issuer tame.issuer element parent locals).same rfl rfl rfl rfl, fun other inside grouped => ?_,
    entered_keyed tame element parent locals⟩
  · simp only [withRetained, stored, slots, List.mem_append] at inside
    rcases inside with old | new
    · exact (ids _).mpr (.inl (tame.retained record old))
    · exact (ids _).mpr (.inr (placed record new))
  · simp only [RunsKeyed, withRetained, stored, slots]
    exact tame.keyed
  · simp only [withRetained, stored, slots] at inside
    exact grows.issued (tame.runsIssued other inside)
  · simp only [withRetained, stored, slots] at inside
    exact grows.issued (tame.running other inside context running)
  · rcases (scopes entry).mp inside with old | rfl
    · exact grows.issued (tame.scopes entry old)
    · exact contextEq ▸ issuedNew
  · simp only [withRetained, stored, slots] at inside
    exact tame.grouped other inside context resumed
  · simp only [withRetained, stored, slots] at inside
    rcases (scopes entry).mp member with older | rfl
    · exact tame.runningIn other inside context running entry older named
    · exact absurd (tame.running other inside context running) (by rw [← named]; exact unissued)
  · simp only [withRetained, stored, slots] at inside
    exact (ids _).mpr (.inl (tame.groupsStanding other inside grouped))

theorem moves_withRetained {s : State} (tame : Tame s) (element : ElementId) {parent : ScopeOccurrenceId}
    (stands : parent ∈ scopeIds s) (locals : List (String × Value)) (records : List Compensable) :
    Moves s (withRetained (s.enterScope element parent locals none).1 records) := by
  obtain ⟨contextEq, slots, next, rest⟩ := entered_eq s element parent locals
  obtain ⟨-, activations, named, signals⟩ := rest
  obtain ⟨unissued, -, grows⟩ := entered_fresh tame element stands locals
  refine ⟨by simp only [withRetained, stored, next]; exact Nat.le_refl _, grows, fun entry inside => ?_, activations, named,
    ⟨[], by rw [List.append_nil]; exact signals, by simp⟩, fun trigger => ?_, fun other inside => ?_,
    fun _ inside => by simpa [withRetained, stored, Laws.State.enterScope_eq] using inside,
    .insert_insert (first := .scope { parent, element }) (second := .position) tame.issuer
      (by simp [withRetained, stored, Laws.State.enterScope_eq])⟩
  · rcases (entered_scopes tame element stands locals entry).mp inside with old | rfl
    · exact .inl old
    · exact .inr (contextEq ▸ unissued)
  · simp [withRetained, stored, slots, ungroupedTriggers]
  · simp only [withRetained, stored, slots] at inside
    exact ⟨other, inside, rfl⟩

/-- Fewer runs, the retained records kept: what a tame state keeps. -/
theorem tame_fewer {s : State} (tame : Tame s) {runs : RunMap} {holders : Holders} {resumes : ReachIndex}
    {triggers : TreeMap InstanceName Nat compare} {reporting : List ScopeOccurrenceId}
    (fewer : (runList runs).Sublist s.slots.compensation.runs) :
    Tame (stored s { s.slots.compensation with runMap := runs, holders, resumes, triggers } reporting) :=
  ⟨tame.retained, runsKeyed _, fun run inside => tame.runsIssued run (fewer.subset inside),
    fun run inside => tame.running run (fewer.subset inside), tame.scopes,
    fun run inside => tame.grouped run (fewer.subset inside), tame.parents,
    fun run inside => tame.runningIn run (fewer.subset inside), tame.issuer.same rfl rfl rfl rfl,
    fun run inside => tame.groupsStanding run (fewer.subset inside), tame.scopesKeyed⟩

theorem moves_fewer (s : State) {runs : RunMap} {holders : Holders} {resumes : ReachIndex}
    {triggers : TreeMap InstanceName Nat compare} {reporting : List ScopeOccurrenceId}
    (fewer : (runList runs).Sublist s.slots.compensation.runs) :
    Moves s (stored s { s.slots.compensation with runMap := runs, holders, resumes, triggers } reporting) :=
  ⟨Nat.le_refl _, .of_same rfl rfl (.of_eq rfl), fun _ inside => .inl inside, rfl, rfl, ⟨[], by simp [stored, Laws.State.allSignals], by simp⟩,
    ungrouped_sublist (t := stored s { s.slots.compensation with runMap := runs, holders, resumes, triggers } reporting) fewer,
    fun run inside => ⟨run, fewer.subset inside, rfl⟩, fun _ inside => inside, .of_eq rfl⟩

theorem counted_fewer (s : State) {runs : RunMap} {holders : Holders} {resumes : ReachIndex}
    {triggers : TreeMap InstanceName Nat compare} {reporting : List ScopeOccurrenceId}
    (fewer : (runList runs).Sublist s.slots.compensation.runs)
    (n : Nat) : (completions (stored s { s.slots.compensation with runMap := runs, holders, resumes, triggers } reporting).slots.compensation).count n ≤
      (completions s.slots.compensation).count n :=
  count_completions_le (before := s.slots.compensation) (after := { s.slots.compensation with runMap := runs, holders, resumes, triggers })
    (List.Sublist.refl _) fewer n

/-- A state `t` is `s` or `s` with one untriggered signal queued. -/
def Quieted (s t : State) : Prop := t = s ∨ ∃ signal, Untriggered signal ∧ t = s.signal signal

theorem Quieted.tame {s t : State} (quieted : Quieted s t) (tame : Tame s) : Tame t := by
  rcases quieted with rfl | ⟨signal, _, rfl⟩
  · exact tame
  · exact tame_signal tame signal

theorem Quieted.moves {s t : State} (quieted : Quieted s t) : Moves s t := by
  rcases quieted with rfl | ⟨signal, quiet, rfl⟩
  · exact .refl _
  · exact moves_signal s quiet

theorem Quieted.slots {s t : State} (quieted : Quieted s t) : t.slots = s.slots := by
  rcases quieted with rfl | ⟨signal, _, rfl⟩
  · rfl
  · rw [Laws.State.signal_eq]

/-! ## Releases -/

/-- A map over runs keeping each run's keys, resume and pending records and shrinking what it runs: a release's. -/
structure Trims (f : CompensationRun → CompensationRun) : Prop where
  sameScope : ∀ run, (f run).scope = run.scope
  sameTrigger : ∀ run, (f run).trigger = run.trigger
  sameResume : ∀ run, (f run).resume = run.resume
  samePending : ∀ run, (f run).pending = run.pending
  sameReadied : ∀ run, (f run).readied = run.readied
  shrinks : ∀ run, (f run).running.Sublist run.running

/-- A trim keeps a run's readied joins unblocked: it holds fewer records. -/
theorem Trims.readied {f : CompensationRun → CompensationRun} (trims : Trims f)
    {precedes : Compensable → Compensable → Prop} {run : CompensationRun} (unblocked : ReadiedUnblocked precedes run) :
    ReadiedUnblocked precedes (f run) :=
  unblocked.of_kept (fun _ inside => by rw [← trims.sameReadied run]; exact inside)
    (fun _ inside _ => by rw [trims.samePending run]; exact inside) fun other member => by
      rw [trims.samePending] at member
      rcases List.mem_append.mp member with pending | running
      · exact List.mem_append_left _ pending
      · exact List.mem_append_right _ (((trims.shrinks run).map _).subset running)

/-- `s` with its runs mapped by `f` and its running-context index and run marks `holders`: what a deferred readiness
advances from (`Compensation.ready`). No law here reads the index or the marks, so each holds whatever the map's writer
keeps. -/
def mapped (s : State) (f : CompensationRun → CompensationRun) (holders : Holders × TreeMap RunKey Unit compare) : State :=
  stored s { s.slots.compensation with
    runMap := s.slots.compensation.runMap.map fun key record => (f (record.toRun key)).toRecord, holders := holders.1
    touchedRuns := holders.2 }

/-- A trim keeps each run's key, so mapping the map maps the list view in place. -/
theorem mapped_runs {holders : Holders × TreeMap RunKey Unit compare} (s : State) {f : CompensationRun → CompensationRun} (trims : Trims f) :
    (mapped s f holders).slots.compensation.runs = s.slots.compensation.runs.map f := by
  simp only [mapped, stored, Laws.State.runs_mk, Laws.State.runList_map, Laws.State.toRun_toRecord]
  refine List.map_congr_left fun run _ => ?_
  have keyed : (f run).key = run.key := Laws.State.key_eq_iff.mpr ⟨trims.sameScope run, trims.sameTrigger run⟩
  rw [← keyed, Laws.State.toRun_toRecord]

@[simp] theorem mapped_retained {holders : Holders × TreeMap RunKey Unit compare} (s : State) (f : CompensationRun → CompensationRun) :
    (mapped s f holders).slots.compensation.retained = s.slots.compensation.retained := rfl

/-- `s` with `context` left and its runs mapped by `f`: what a release advances from. -/
def trimmed (le : Issue → Issue → Bool) (s : State) (context : ScopeOccurrenceId) (f : CompensationRun → CompensationRun)
    (holders : Holders × TreeMap RunKey Unit compare) : State :=
  mapped (s.leaveScope le context) f holders

theorem left_runs (s : State) (context : ScopeOccurrenceId) :
    (s.leaveScope le context).slots.compensation.runs.Sublist s.slots.compensation.runs := by
  rw [(Laws.State.leaveScope_slots s context).2.2, Laws.State.clearInside_runs]; exact List.filter_sublist

theorem left_keyed {s : State} (keyed : Laws.State.ScopesKeyed s.scopeMap) (context : ScopeOccurrenceId) :
    Laws.State.ScopesKeyed (s.leaveScope le context).scopeMap :=
  Laws.State.leaveScope_keyed keyed context

theorem left_retained (s : State) (context : ScopeOccurrenceId) :
    (s.leaveScope le context).slots.compensation.retained.Sublist s.slots.compensation.retained := by
  rw [Laws.State.leaveScope_slots_eq]
  exact List.filter_sublist.trans (by rw [Laws.State.clearInside_retained]; exact List.filter_sublist)

theorem trims_ungrouped {f : CompensationRun → CompensationRun} (trims : Trims f) (runs : List CompensationRun) :
    ((runs.map f).filter (!resumesGroup ·.resume)).map (·.trigger) =
      (runs.filter (!resumesGroup ·.resume)).map (·.trigger) := by
  rw [List.filter_map, List.map_map]
  have same : ((!resumesGroup ·.resume) ∘ f) = (!resumesGroup ·.resume) := funext fun run => by simp [trims.sameResume]
  rw [same]
  exact List.map_congr_left fun run _ => by simp [trims.sameTrigger]

/-- Leaving a scope occurrence keeps what a hook keeps: a run holding the context left as running keeps it issued, and
lies in its run's scope occurrence only while it stands. -/
theorem tame_left {s : State} (tame : Tame s) (context : ScopeOccurrenceId) : Tame (s.leaveScope le context) := by
  have retainedEq := (Laws.State.leaveScope_compensation (le := le) tame.scopesKeyed context).1
  have scopesEq := (Laws.State.leaveScope_compensation (le := le) tame.scopesKeyed context).2.2.1
  have grows := Laws.State.leaveScope_grows (le := le) tame.scopesKeyed context
  have runsSub := left_runs (le := le) s context
  refine ⟨fun record inside => ?_, runsKeyed _,
    fun run inside => grows.issued (tame.runsIssued run (runsSub.subset inside)),
    fun run inside held running => grows.issued (tame.running run (runsSub.subset inside) held running),
    fun entry inside => grows.issued (tame.scopes entry ((left_scopes s context).subset inside)),
    fun run inside held resumed => tame.grouped run (runsSub.subset inside) held resumed, parents_left tame.scopesKeyed tame.parents context,
    fun run inside held running entry member named =>
      tame.runningIn run (runsSub.subset inside) held running entry ((left_scopes s context).subset member) named,
    Laws.State.leaveScope_issuerFresh tame.issuer context, fun run inside grouped => ?_,
    left_keyed tame.scopesKeyed context⟩
  · rw [retainedEq, List.mem_filter, List.mem_filter] at inside
    obtain ⟨⟨kept, outside⟩, other⟩ := inside
    obtain ⟨entry, present, named⟩ := List.mem_map.mp (tame.retained record kept)
    simp only [scopeIds, scopesEq]
    refine List.mem_map.mpr ⟨entry, List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨present, ?_⟩, ?_⟩, named⟩
    · simpa only [named] using outside
    · simpa only [named] using other
  · have kept := inside
    rw [(Laws.State.leaveScope_compensation tame.scopesKeyed context).2.1, List.mem_filter] at kept
    obtain ⟨old, outside⟩ := kept
    have out : run.scope ∉ s.subtree le context := by simpa using outside
    obtain ⟨entry, present, named⟩ := List.mem_map.mp (tame.groupsStanding run old grouped)
    rw [← named] at out
    simp only [scopeIds, scopesEq]
    refine List.mem_map.mpr ⟨entry, List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨present, ?_⟩, ?_⟩, named⟩
    · simpa using .inl out
    · simpa using fun (same : entry.id = context) => out (same ▸ (Laws.State.mem_subtree s le context context).mpr (.inl rfl))

/-- Mapping the runs by a release's trim keeps what a hook keeps. -/
theorem tame_mapped {holders : Holders × TreeMap RunKey Unit compare} {s : State} (tame : Tame s) {f : CompensationRun → CompensationRun} (trims : Trims f) :
    Tame (mapped s f holders) := by
  refine ⟨tame.retained, ?_, fun run inside => ?_, fun run inside held running => ?_, tame.scopes,
    fun run inside held resumed => ?_, tame.parents, fun run inside held running entry present named => ?_,
    tame.issuer.same rfl rfl rfl rfl, fun run inside grouped => ?_, tame.scopesKeyed⟩
  · exact runsKeyed _
  all_goals
    simp only [mapped_runs s trims, List.mem_map] at inside
    obtain ⟨source, member, rfl⟩ := inside
  · rw [trims.sameScope]
    exact tame.runsIssued source member
  · exact tame.running source member held (((trims.shrinks source).map _).subset running)
  · rw [trims.sameResume] at resumed
    rw [trims.sameScope]
    exact tame.grouped source member held resumed
  · rw [trims.sameScope]
    exact tame.runningIn source member held (((trims.shrinks source).map _).subset running) entry present named
  · rw [trims.sameResume] at grouped
    rw [trims.sameScope]
    exact tame.groupsStanding source member grouped

theorem tame_trimmed {holders : Holders × TreeMap RunKey Unit compare} {s : State} (tame : Tame s) (context : ScopeOccurrenceId) {f : CompensationRun → CompensationRun}
    (trims : Trims f) : Tame (trimmed le s context f holders) :=
  tame_mapped (tame_left tame context) trims

theorem moves_left {s : State} (scopesKeyed : Laws.State.ScopesKeyed s.scopeMap) (context : ScopeOccurrenceId) :
    Moves s (s.leaveScope le context) := by
  have runsSub := left_runs (le := le) s context
  refine ⟨Nat.le_of_eq (Laws.State.leaveScope_compensation scopesKeyed context).2.2.2.2.symm,
    Laws.State.leaveScope_grows scopesKeyed context, fun entry inside => .inl ((left_scopes s context).subset inside),
    (Laws.State.leaveScope_compensation scopesKeyed context).2.2.2.1,
    (Laws.State.leaveScope_eq s context).2, ⟨[], ?_, by simp⟩, fun trigger => ((runsSub.filter _).map _).count_le _,
    fun run inside => ⟨run, runsSub.subset inside, rfl⟩,
    fun _ inside => (Laws.State.leaveScope_occurrences s context).subset inside,
    .of_eq (by rw [(Laws.State.leaveScope_eq s context).1]; exact Laws.State.clearInside_issued s context [])⟩
  rw [List.append_nil]
  exact Laws.State.allSignals_leaveScope s context

theorem moves_mapped {holders : Holders × TreeMap RunKey Unit compare} (s : State) {f : CompensationRun → CompensationRun} (trims : Trims f) : Moves s (mapped s f holders) := by
  refine ⟨Nat.le_refl _, .of_same rfl rfl (.of_eq rfl), fun _ inside => .inl inside, rfl, rfl,
    ⟨[], by simp [mapped, stored, Laws.State.allSignals], by simp⟩, fun trigger => ?_, fun run inside => ?_,
    fun _ inside => inside, .of_eq rfl⟩
  · simp only [ungroupedTriggers, mapped_runs s trims]
    rw [trims_ungrouped trims]
    exact Nat.le_refl _
  · simp only [mapped_runs s trims, List.mem_map] at inside
    obtain ⟨source, member, rfl⟩ := inside
    exact ⟨source, member, (trims.sameTrigger source).symm⟩

theorem moves_trimmed {holders : Holders × TreeMap RunKey Unit compare} {s : State} (scopesKeyed : Laws.State.ScopesKeyed s.scopeMap) (context : ScopeOccurrenceId)
    {f : CompensationRun → CompensationRun} (trims : Trims f) : Moves s (trimmed le s context f holders) :=
  (moves_left scopesKeyed context).trans (moves_mapped _ trims)

theorem counted_left (s : State) (context : ScopeOccurrenceId) (n : Nat) :
    (completions (s.leaveScope le context).slots.compensation).count n ≤ (completions s.slots.compensation).count n :=
  count_completions_le (left_retained s context) (left_runs s context) n

theorem counted_mapped {holders : Holders × TreeMap RunKey Unit compare} (s : State) {f : CompensationRun → CompensationRun} (trims : Trims f) (n : Nat) :
    (completions (mapped s f holders).slots.compensation).count n ≤ (completions s.slots.compensation).count n := by
  have each : ∀ run ∈ s.slots.compensation.runs, (runCompletions (f run)).Sublist (runCompletions run) := fun run _ => by
    simp only [runCompletions, trims.samePending]
    exact ((trims.shrinks run).map _).append_left _
  have shrunk := (flatMap_sublist_of each).count_le n
  rw [count_completions, count_completions, mapped_retained, mapped_runs s trims]
  simp only [List.flatMap_map] at shrunk ⊢
  omega

theorem counted_trimmed {holders : Holders × TreeMap RunKey Unit compare} (s : State) (context : ScopeOccurrenceId) {f : CompensationRun → CompensationRun}
    (trims : Trims f) (n : Nat) :
    (completions (trimmed le s context f holders).slots.compensation).count n ≤ (completions s.slots.compensation).count n :=
  Nat.le_trans (counted_mapped _ trims n) (counted_left s context n)

/-- A run a hook's state holds, read against the state `s` the hook began from: one in a scope occurrence issued since,
or one of the key of a run of `s`, that run itself or one advance of it released, its pending records and trigger
kept. -/
def Steps (precedes : Compensable → Compensable → Prop) (s : State) (next : CompensationRun) : Prop :=
  ¬ Laws.State.ScopeIssued s next.scope ∨ ∃ run ∈ s.slots.compensation.runs, run.scope = next.scope ∧
    run.trigger = next.trigger ∧ (next = run ∨ ∃ released started, Advances precedes released next started ∧
      released.pending = run.pending ∧ released.trigger = run.trigger)

theorem Steps.mono {precedes : Compensable → Compensable → Prop} {s u : State}
    (runs : ∀ run ∈ u.slots.compensation.runs, run ∈ s.slots.compensation.runs) (grows : Laws.State.ScopeGrows s u)
    {next : CompensationRun} (steps : Steps precedes u next) : Steps precedes s next := by
  rcases steps with fresh | ⟨run, member, rest⟩
  · exact .inl fun held => fresh (grows.issued held)
  · exact .inr ⟨run, runs run member, rest⟩

/-- What a release keeps from `s` to `t`, each run it leaves `Steps` from `s`. -/
structure ReleaseFormed (precedes : Compensable → Compensable → Prop) (s t : State) : Prop where
  tame : Tame t
  moves : Moves s t
  counted : ∀ n, (completions t.slots.compensation).count n ≤ (completions s.slots.compensation).count n
  runs : ∀ run ∈ t.slots.compensation.runs, run ∈ s.slots.compensation.runs ∨ Good precedes run
  steps : ∀ next ∈ t.slots.compensation.runs, Steps precedes s next

/-- What beginning the handlers of `records` keeps from `s` to `t`, the children of the begun records added to what it
holds, each begun in a context issued meanwhile, keeping every record retained in a scope occurrence `s` had issued and
leaving no run but `s`'s and freshly scoped ones, keeping every scope occurrence, each context lying directly in
`scope`. -/
structure BegunFormed (precedes : Compensable → Compensable → Prop) (scope : ScopeOccurrenceId)
    (records : List Compensable) (contexts : List ScopeOccurrenceId) (s t : State) : Prop where
  tame : Tame t
  moves : Moves s t
  counted : ∀ n, (completions t.slots.compensation).count n ≤
    (completions s.slots.compensation).count n + (childrenCompletions records).count n
  runs : ∀ run ∈ t.slots.compensation.runs, run ∈ s.slots.compensation.runs ∨ Good precedes run
  kept : ∀ run ∈ s.slots.compensation.runs, run ∈ t.slots.compensation.runs
  fresh : ∀ context ∈ contexts, ¬ Laws.State.ScopeIssued s context ∧ Laws.State.ScopeIssued t context
  retained : ∀ record, Laws.State.ScopeIssued s record.scope →
    (record ∈ t.slots.compensation.retained ↔ record ∈ s.slots.compensation.retained)
  plain : ∀ next ∈ t.slots.compensation.runs, next ∈ s.slots.compensation.runs ∨ ¬ Laws.State.ScopeIssued s next.scope
  scopesKept : ∀ entry ∈ s.scopes, entry ∈ t.scopes
  parented : ∀ context ∈ contexts, context.parent? = some scope

/-! ## Assembling the relation -/

/-- A well-formed state whose retained records stand and whose runs are keyed apart is tame: `WellFormed` places every
run's handler contexts and group (`Laws.State.RunPlaced`) in issued scope occurrences, a group's standing
(`Laws.State.RenameCovered`). -/
theorem tame_of {program : Program} {s : State} (wf : WellFormed program s) (retained : RetainedPresent s)
    (keyed : RunsKeyed s) : Tame s :=
  ⟨retained, keyed, runsIssued_of wf, fun run inside context running => ((wf.settled.runsPlaced run inside).2 context running).1,
    wf.issued.scopes, fun run inside => (wf.settled.runsPlaced run inside).1,
    fun _ inside _ _ keyed => Laws.State.parent_stands wf inside keyed,
    fun run inside context running => ((wf.settled.runsPlaced run inside).2 context running).2, wf.issuer,
    fun run inside _ => wf.covered.runsStanding run inside, wf.distinct.scopesKeyed⟩

theorem completion_mem {record : Compensable} {records : List Compensable} (member : record ∈ records) :
    record.completion ∈ completionsIn records :=
  List.mem_flatMap.mpr ⟨record, member, by rw [completionsOf_eq]; exact List.mem_cons_self ..⟩

/-- A record list's own completion numbers are a sublist of all it holds. -/
theorem map_completion_sublist : ∀ records : List Compensable,
    (records.map (·.completion)).Sublist (completionsIn records)
  | [] => .slnil
  | record :: rest => by
    have tail := map_completion_sublist rest
    unfold completionsIn at tail ⊢
    rw [List.flatMap_cons, completionsOf_eq, List.map_cons, List.cons_append]
    exact (tail.trans (List.sublist_append_right _ _)).cons_cons _

private theorem sublist_flatMap {α β : Type} {f : α → List β} : ∀ {l : List α} {a : α}, a ∈ l → (f a).Sublist (l.flatMap f)
  | b :: l, a, member => by
    rw [List.flatMap_cons]
    rcases List.mem_cons.mp member with rfl | member
    · exact List.sublist_append_left _ _
    · exact (sublist_flatMap member).trans (List.sublist_append_right _ _)

/-- The pending records of a run hold their completion numbers apart, so no two share one. -/
theorem pending_apart {compensation : Compensations} (apart : CompletionsApart compensation) {run : CompensationRun}
    (member : run ∈ compensation.runs) : (run.pending.map (·.completion)).Nodup :=
  List.Nodup.sublist ((map_completion_sublist run.pending).trans ((List.sublist_append_left _ _).trans
    ((sublist_flatMap (f := fun run => completionsIn run.pending ++ run.running.map (·.2.completion)) member).trans
      (List.sublist_append_right _ _)))) apart

/-- Completion numbers held apart keep every claimed record out of retention. -/
theorem claims_of_apart {compensation : Compensations} (apart : CompletionsApart compensation) :
    ClaimsApart compensation := by
  intro run inside record claimedBy retainedAs
  have held : record.completion ∈ compensation.runs.flatMap runCompletions := by
    refine List.mem_flatMap.mpr ⟨run, inside, ?_⟩
    rcases List.mem_append.mp claimedBy with pending | running
    · exact List.mem_append_left _ (completion_mem pending)
    · obtain ⟨entry, entered, rfl⟩ := List.mem_map.mp running
      exact List.mem_append_right _ (List.mem_map.mpr ⟨entry, entered, rfl⟩)
  have split : (completionsIn compensation.retained ++ compensation.runs.flatMap runCompletions).Nodup := apart
  exact (List.nodup_append.mp split).2.2 _ (completion_mem retainedAs) _ held rfl

/-- No completion number held more often than in a state whose numbers are apart and issued, and issuing on. -/
theorem apart_of_counts {s t : State}
    (counted : ∀ n, (completions t.slots.compensation).count n ≤ (completions s.slots.compensation).count n)
    (apart : CompletionsApart s.slots.compensation) (issued : CompletionsIssued s) (later : s.nextCompletion ≤ t.nextCompletion) :
    CompletionsApart t.slots.compensation ∧ CompletionsIssued t :=
  ⟨List.nodup_iff_count.mpr fun n => Nat.le_trans (counted n) (List.nodup_iff_count.mp apart n),
    fun n inside => Nat.lt_of_lt_of_le (issued n (List.count_pos_iff.mp
      (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr inside) (counted n)))) later⟩

/-- The lane relation of a state whose parts were each shown: its runs the earlier state's, which kept the relation,
or in good standing. -/
theorem formed_of {precedes : Compensable → Compensable → Prop} {s t : State} (formed : Formed precedes s)
    (retained : RetainedPresent t) (keyed : RunsKeyed t)
    (numbers : CompletionsApart t.slots.compensation ∧ CompletionsIssued t)
    (runs : ∀ run ∈ t.slots.compensation.runs, run ∈ s.slots.compensation.runs ∨ Good precedes run)
    (triggers : TriggersApart t ∧ QueuedUngrouped t) : Formed precedes t := by
  refine ⟨claims_of_apart numbers.1, retained, fun run inside => ?_, numbers.1, numbers.2, fun run inside => ?_,
    formed.readied.of_runs runs, keyed, triggers.1, triggers.2⟩
  · rcases runs run inside with old | good
    · exact formed.unfinished run old
    · exact good.1
  · rcases runs run inside with old | good
    · exact formed.settled run old
    · exact good.2.1

end Kernel.Proofs.Compensation
