module

public import Kernel.Proofs.Compensation.Lane

/-! # Proofs: the triggers a compensation hook holds

The triggers the states inside one compensation hook hold (`Kernel.Proofs.Compensation.Lane`): at a hook's end no
more than the before-state's, whose queued Cancel raises name the same triggers while their scope occurrences stand
(`queuedTriggers_sublist`), and those a trigger's new run adds (`triggers_opened`). It reads no feature, so it lies in
no feature's rebuild cone (guard 15). Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Proofs.Compensation

open Kernel
open Kernel.Laws.State (WellFormed scopeIds Counted Untriggered Within triggerKey)
open Kernel.Laws.Compensation (ClaimsApart Advances Ready claimed)

/-! ## The triggers a hook holds -/

/-- A scope occurrence a later state holds that `base` had issued is one `base` holds. -/
theorem kept_entry {base t : State} (scopes : ∀ entry ∈ t.scopes, entry ∈ base.scopes ∨ ¬ Laws.State.ScopeIssued base entry.id)
    {entry : ScopeOccurrence} (member : entry ∈ t.scopes) (below : Laws.State.ScopeIssued base entry.id) : entry ∈ base.scopes :=
  (scopes entry member).resolve_right fun fresh => fresh below

/-- A scope occurrence that `base` had issued and a later well-formed state holds belongs to the same process instance
in both: its ancestors in `base` all stand in the later state, which holds no scope occurrence `base` issued but did not
hold. -/
theorem instanceOf_moved {program : Program} {base t : State} (before : WellFormed program base)
    (after : WellFormed program t)
    (scopes : ∀ entry ∈ t.scopes, entry ∈ base.scopes ∨ ¬ Laws.State.ScopeIssued base entry.id)
    (named : t.instanceId = base.instanceId) {x : ScopeOccurrenceId} (present : x ∈ scopeIds t)
    (below : Laws.State.ScopeIssued base x) : t.instanceOf x = base.instanceOf x := by
  obtain ⟨entry, member, same⟩ := List.mem_map.mp present
  have old := kept_entry scopes member (same ▸ below)
  refine Laws.State.instanceOf_kept before after.distinct.scopesKeyed
    (fun entry inside orphan => (after.rooted.2.1 entry inside).mp orphan) named (List.mem_map.mpr ⟨entry, old, same⟩) ?_
  suffices up : ∀ inner outer, Within base inner outer → inner ∈ scopeIds t →
      ∀ above ∈ base.scopes, above.id = outer → above ∈ t.scopes from
    fun above inside within => up _ _ within present above inside rfl
  intro inner outer within
  induction within with
  | refl scope =>
    intro standing above inside named'
    obtain ⟨found, foundIn, foundNamed⟩ := List.mem_map.mp standing
    have foundOld := kept_entry scopes foundIn (by rw [foundNamed, ← named']; exact before.issued.scopes above inside)
    rw [Laws.State.scope_unique before.distinct inside foundOld (named'.trans foundNamed.symm)]
    exact foundIn
  | parent child parent outer member link _ ih =>
    intro standing above inside named'
    obtain ⟨found, foundIn, foundNamed⟩ := List.mem_map.mp standing
    have foundOld := kept_entry scopes foundIn (by rw [foundNamed]; exact before.issued.scopes child member)
    obtain rfl := Laws.State.scope_unique before.distinct member foundOld foundNamed.symm
    obtain ⟨_, depth⟩ := (after.rooted.2.2 child foundIn).depth
    obtain ⟨_, _, up⟩ := depth.parent after foundIn link
    exact ih (up.present after) above inside named'

/-- What a hook's state `s` holds of a well-formed `base`'s scope occurrences, instance and issues. -/
structure Twin (base s : State) : Prop where
  scopeMap : s.scopeMap = base.scopeMap
  named : s.instanceId = base.instanceId
  ordinals : s.scopeOrdinals = base.scopeOrdinals
  occurrences : s.occurrences = base.occurrences
  table : s.issued = base.issued

theorem Twin.refl (s : State) : Twin s s := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem Twin.scopes {base s : State} (twin : Twin base s) : s.scopes = base.scopes := Laws.State.scopes_congr twin.scopeMap

/-- Twins issued the same scope keys: issue reads only the scope occurrences, their counters and the issue table. -/
theorem Twin.issued {base s : State} (twin : Twin base s) {x : ScopeOccurrenceId} :
    Laws.State.ScopeIssued s x ↔ Laws.State.ScopeIssued base x := by
  show (∃ H, Laws.State.ScopeHistoryOn s.scopes s.scopeOrdinals s.issued H ∧ H x) ↔
    ∃ H, Laws.State.ScopeHistoryOn base.scopes base.scopeOrdinals base.issued H ∧ H x
  rw [twin.scopes, twin.ordinals, twin.table]

/-- What a hook's state moved to holds of a twin's base: each scope occurrence stood in it or was not issued there. -/
theorem Twin.scopes_moved {base s t : State} (twin : Twin base s) (moves : Moves s t) :
    ∀ entry ∈ t.scopes, entry ∈ base.scopes ∨ ¬ Laws.State.ScopeIssued base entry.id := fun entry member =>
  (moves.scopes entry member).imp (twin.scopes ▸ ·) fun fresh held => fresh (twin.issued.mpr held)

/-- A later state names no queued trigger a state twin to a well-formed `base` does not: each queued Cancel raise's
scope occurrence was issued (`TriggersApart.issued`), so while it stands it is the one the earlier state held, in the
same process instance. -/
theorem queuedTriggers_sublist {program : Program} {base s t : State} (before : WellFormed program base)
    (twin : Twin base s) (after : WellFormed program t) (moves : Moves s t) (apart : TriggersApart s) :
    (queuedTriggers t).Sublist (queuedTriggers s) := by
  obtain ⟨more, signals, quiet⟩ := moves.signals
  have scopes := twin.scopes_moved moves
  unfold queuedTriggers
  rw [signals, Laws.Step.triggersOf_append, Laws.Step.triggersOf_untriggered quiet, List.append_nil]
  refine filterMap_sublist_of fun x inside => ?_
  cases x with
  | inl trigger => exact .inl rfl
  | inr origin =>
    by_cases standing : origin.scope ∈ scopeIds t
    · have below : Laws.State.ScopeIssued base origin.scope := twin.issued.mp (apart.issued origin inside)
      have old : origin.scope ∈ scopeIds s := by
        obtain ⟨entry, member, same⟩ := List.mem_map.mp standing
        rw [scopeIds, twin.scopes]
        exact List.mem_map.mpr ⟨entry, kept_entry scopes member (same ▸ below), same⟩
      have instances : s.instanceOf origin.scope = base.instanceOf origin.scope :=
        Laws.State.instanceOf_congr twin.scopeMap twin.named _
      refine .inl ?_
      simp [queuedTrigger, standing, old, instanceOf_moved before after scopes (moves.named.trans twin.named) standing
        below, instances]
    · exact .inr (by simp [queuedTrigger, standing])

theorem counted_moved {s t : State} (moves : Moves s t) {key : OccurrenceKey} (counted : Counted s key) :
    Counted t key :=
  Laws.State.Counted.congr moves.activations moves.table counted

/-- A later state that moved from one keeping its triggers apart keeps them apart. -/
theorem triggers_moved {program : Program} {base s t : State} (before : WellFormed program base) (twin : Twin base s)
    (after : WellFormed program t) (moves : Moves s t) (apart : TriggersApart s) (ungrouped : QueuedUngrouped s)
    (runsCounted : ∀ run ∈ s.slots.compensation.runs, Counted s (triggerKey run.trigger)) :
    TriggersApart t ∧ QueuedUngrouped t := by
  have queued := queuedTriggers_sublist before twin after moves apart
  obtain ⟨more, signals, quiet⟩ := moves.signals
  have split : (ungroupedTriggers s ++ queuedTriggers s).Nodup := apart.apart
  have held : ∀ trigger, (heldTriggers t).count trigger ≤ (heldTriggers s).count trigger := fun trigger => by
    rw [heldTriggers_eq, heldTriggers_eq, List.count_append, List.count_append]
    have fewer := moves.ungrouped trigger
    have queuedFewer := queued.count_le trigger
    omega
  refine ⟨⟨List.nodup_iff_count.mpr fun trigger => Nat.le_trans (held trigger)
      (List.nodup_iff_count.mp apart.apart trigger), fun run inside grouped queuedIn => ?_,
    fun trigger inside => ?_, fun origin inside => ?_, fun o inside unbegun trigger member => ?_⟩,
    fun scope activity trigger leave resume inside => ?_⟩
  · obtain ⟨source, member, same⟩ := moves.sources run inside
    have old : source.trigger ∈ queuedTriggers s := by rw [same]; exact queued.subset queuedIn
    cases sourced : resumesGroup source.resume
    · have free : source.trigger ∈ ungroupedTriggers s :=
        List.mem_map.mpr ⟨source, List.mem_filter.mpr ⟨member, by simp [sourced]⟩, rfl⟩
      exact (List.nodup_append.mp split).2.2 _ free _ old rfl
    · exact apart.grouped source member sourced old
  · exact counted_moved moves (apart.counted _ (queued.subset inside))
  · rw [signals, Laws.Step.triggersOf_append, Laws.Step.triggersOf_untriggered quiet, List.append_nil] at inside
    exact moves.grows.issued (apart.issued origin inside)
  · rcases moves.occurrences o inside with was | ⟨-, fresh⟩
    rotate_left
    · have numbered : ∀ trigger, triggerKey trigger = Laws.State.key t o → (triggerKey trigger).activation = o.activation :=
        fun trigger same => by rw [same]; rfl
      rcases List.mem_append.mp member with ran | queuedIn
      · obtain ⟨run, runMember, rfl⟩ := List.mem_map.mp ran
        obtain ⟨source, old, same⟩ := moves.sources run runMember
        exact fun keyed => fresh _ (same ▸ runsCounted source old) (numbered _ keyed)
      · exact fun keyed => fresh _ (apart.counted _ (queued.subset queuedIn)) (numbered _ keyed)
    have scopes := twin.scopes_moved moves
    obtain ⟨entry, entered, named⟩ := List.mem_map.mp (before.owned.occurrenceScopes o (twin.occurrences ▸ was))
    have below : Laws.State.ScopeIssued base o.scope := by rw [← named]; exact before.issued.scopes entry entered
    have keyed : Laws.State.key t o = Laws.State.key s o := by
      simp [Laws.State.key, instanceOf_moved before after scopes (moves.named.trans twin.named)
        (after.owned.occurrenceScopes o inside) below, Laws.State.instanceOf_congr twin.scopeMap twin.named]
    rw [keyed]
    rcases List.mem_append.mp member with ran | queuedIn
    · obtain ⟨run, runMember, rfl⟩ := List.mem_map.mp ran
      obtain ⟨source, old, same⟩ := moves.sources run runMember
      rw [← same]
      exact apart.unreserved o was unbegun _ (List.mem_append_left _ (List.mem_map.mpr ⟨source, old, rfl⟩))
    · exact apart.unreserved o was unbegun _ (List.mem_append_right _ (queued.subset queuedIn))
  · rw [signals] at inside
    rcases List.mem_append.mp inside with old | new
    · exact ungrouped scope activity trigger leave resume old
    · exact absurd rfl ((quiet _ new).1 scope activity trigger leave resume)

/-- A fresh position (`State.issuePosition`) is held by no record of a well-formed state: every held position is
tabled (`Laws.State.RecordsTabled`), and the issuer's next issue is not (`Laws.State.IssuerFresh`). -/
theorem issuePosition_unheld {program : Program} {s : State} (wf : WellFormed program s) :
    s.issuePosition.2 ∉ completions s.slots.compensation := fun held => by
  have fresh : s.issuePosition.2 = .fresh s.issuing s.issueNext := by rw [Laws.State.issuePosition_eq]
  have tabled : Laws.State.PositionTabled s (.fresh s.issuing s.issueNext) :=
    fresh ▸ completions_tabled wf.covered.records _ held
  have untabled : s.issued[Issue.fresh s.issuing s.issueNext]? = none := wf.issuer.next
  exact absurd (show s.issued[Issue.fresh s.issuing s.issueNext]? = some .position from tabled) (by rw [untabled]; simp)

/-- No completion position held more often than in a state whose positions are apart, but a fresh one it held
nowhere, keeps them apart. -/
theorem apart_of_fresh {s t : State} {fresh : Issue}
    (counted : ∀ n, (completions t.slots.compensation).count n ≤
      (completions s.slots.compensation).count n + [fresh].count n)
    (apart : CompletionsApart s.slots.compensation) (unheld : fresh ∉ completions s.slots.compensation) :
    CompletionsApart t.slots.compensation := by
  have none : (completions s.slots.compensation).count fresh = 0 := List.count_eq_zero.mpr unheld
  refine List.nodup_iff_count.mpr fun n => ?_
  have bound := counted n
  have once := List.nodup_iff_count.mp apart n
  by_cases same : n = fresh
  · subst same
    rw [none, List.count_singleton_self] at bound
    exact bound
  · have other : [fresh].count n = 0 := List.count_eq_zero.mpr (by simpa using same)
    omega

/-! ## A trigger's new run -/

/-- The queued triggers of a queue holding a compensation under `unit`: its trigger, and those the rest names. -/
theorem queuedTriggers_pop {s : State} {scope : ScopeOccurrenceId} {activity : Option ElementId}
    {trigger : OccurrenceName} {leave : Option OccurrenceId} {resume : Option Resume} {unit : UnitKey}
    (found : s.queuedSignals[unit]? = some (.compensate scope activity trigger leave resume)) :
    (queuedTriggers s).Perm (trigger :: (Laws.Step.triggersOf (Laws.State.allSignals { s with queuedSignals := s.queuedSignals.erase unit })).filterMap
      (queuedTrigger s)) := by
  unfold queuedTriggers
  have popped : (Laws.Step.triggersOf (Laws.State.allSignals s)).Perm (Laws.Step.triggersOf
      (Signal.compensate scope activity trigger leave resume :: Laws.State.allSignals { s with queuedSignals := s.queuedSignals.erase unit })) :=
    Laws.Step.triggersOf_perm (Laws.State.allSignals_pop found)
  refine (popped.filterMap _).trans ?_
  rw [show Signal.compensate scope activity trigger leave resume :: Laws.State.allSignals { s with queuedSignals := s.queuedSignals.erase unit } =
    [.compensate scope activity trigger leave resume] ++ Laws.State.allSignals { s with queuedSignals := s.queuedSignals.erase unit } from rfl,
    Laws.Step.triggersOf_append, Laws.Step.triggersOf_compensate]
  rfl

/-- `s` with `run` put under its key and its pending records' keys taken out of retention (`State.startRun`): what a
trigger's new run advances from. -/
def opened (s : State) (run : CompensationRun) : State :=
  stored s { s.slots.compensation.putRun run with
    retained := s.slots.compensation.retained.without run.pending.keys
    retainedIn := retainedReindex s.slots.compensation.retainedIn s.slots.compensation.retained
      (s.slots.compensation.retained.without run.pending.keys) run.pending.keys
    touchedRetained := s.slots.compensation.touchedRetained.without run.pending.keys }
    (s.reachReported (s.slots.compensation.putReach run))

theorem startRun_opened (s : State) (run : CompensationRun) : s.startRun run = opened s run :=
  Laws.State.startRun_eq s run

/-- Records without some keys hold only entries the records held. -/
theorem without_sub {α : Type} (records : Records α) (taken : List Issue) :
    Laws.State.Keyed.Sub (records.without taken) records := fun _ _ found => by
  rw [Laws.State.without_getElem?] at found
  split at found
  · cases found
  · exact found

theorem opened_runs_eq (s : State) (run : CompensationRun) :
    (opened s run).slots.compensation.runs = runList (s.slots.compensation.runMap.put run) :=
  Laws.State.putRun_runs s.slots.compensation run

theorem mem_opened {s : State} {run : CompensationRun} :
    run ∈ (opened s run).slots.compensation.runs := by
  rw [opened_runs_eq]; exact Laws.State.mem_put_new _ _

/-- A new run keyed apart from every run adds it to the runs, up to order. -/
theorem opened_runs {s : State} {run : CompensationRun}
    (fresh : ∀ other ∈ s.slots.compensation.runs, other.scope = run.scope → other.trigger ≠ run.trigger) :
    (opened s run).slots.compensation.runs.Perm (s.slots.compensation.runs ++ [run]) := by
  rw [Laws.State.runs_eq, show (opened s run).slots.compensation.runMap = s.slots.compensation.runMap.put run from
    Laws.State.putRun_runMap _ _]
  exact Laws.State.runList_put_fresh fun other inside same =>
    fresh other inside (Laws.State.key_eq_iff.mp same).1 (Laws.State.key_eq_iff.mp same).2

/-- A new run that is no group's, in an issued scope occurrence, with no handler running and keyed apart from every run,
keeps a tame state tame. -/
theorem tame_opened {s : State} (tame : Tame s) {run : CompensationRun}
    (issued : Laws.State.ScopeIssued s run.scope) (idle : run.running = ∅) (free : resumesGroup run.resume = false)
    (pendingKeyed : Laws.State.Keyed.KeyedOn (·.completion) run.pending) :
    Tame (opened s run) := by
  refine ⟨fun record inside => tame.retained record
      (subValues (without_sub s.slots.compensation.retained run.pending.keys) inside), ?_, fun other inside => ?_,
    fun other inside context running => ?_, tame.scopes, fun other inside context resumed => ?_, tame.parents,
    fun other inside context running => ?_, tame.issuer.same rfl rfl rfl rfl, fun other inside grouped => ?_,
    tame.scopesKeyed, tame.recordsKeyed.of (without_sub s.slots.compensation.retained run.pending.keys)
      fun other inside => ?_, fun other inside context running => ?_,
    Laws.State.startRun_retainedIn tame.retainedIn run.pending.keys⟩
  · exact runsKeyed _
  · simp only [opened, stored] at inside
    rcases Laws.State.mem_putRun_or inside with old | rfl
    · exact tame.runsIssued other old
    · exact issued
  · simp only [opened, stored] at inside
    rcases Laws.State.mem_putRun_or inside with old | rfl
    · exact tame.running other old context running
    · rw [idle] at running; simp at running
  · simp only [opened, stored] at inside
    rcases Laws.State.mem_putRun_or inside with old | rfl
    · exact tame.grouped other old context resumed
    · rw [resumed] at free; cases free
  · simp only [opened, stored] at inside
    rcases Laws.State.mem_putRun_or inside with old | rfl
    · exact tame.runningIn other old context running
    · rw [idle] at running; simp at running
  · simp only [opened, stored] at inside
    rcases Laws.State.mem_putRun_or inside with old | rfl
    · exact tame.groupsStanding other old grouped
    · rw [free] at grouped; cases grouped
  · simp only [opened, stored] at inside
    rcases Laws.State.mem_putRun_or inside with old | rfl
    · exact .inl old
    · exact .inr pendingKeyed
  · simp only [opened, stored] at inside
    rcases Laws.State.mem_putRun_or inside with old | rfl
    · exact tame.children other old context running
    · rw [idle] at running; simp at running

/-- A new run with no join readied keeps every run's readied joins unblocked. -/
theorem readied_opened {precedes : Compensable → Compensable → Prop} {s : State}
    {run : CompensationRun} (readied : RunsReadied precedes s) (none : run.readied = ∅) :
    RunsReadied precedes (opened s run) := fun other inside => by
  simp only [opened, stored] at inside
  rcases Laws.State.mem_putRun_or inside with old | rfl
  · exact readied other old
  · exact fun _ member => by rw [none] at member; simp at member

/-- Taking `taken`, the retained records a test selects, out of retention into a new run holding them pending and
nothing running holds the same completion positions, when every retained record sits under its own position. -/
theorem count_opened {s : State} (keyed : Laws.Compensation.RetainedKeyed s.slots.compensation)
    {test : Compensable → Bool} {taken : List Compensable}
    (perm : taken.Perm (s.slots.compensation.retained.values.filter test))
    {run : CompensationRun} (pending : run.pending = Laws.State.Keyed.ofList (·.completion) taken) (idle : run.running = ∅)
    (fresh : ∀ other ∈ s.slots.compensation.runs, other.scope = run.scope → other.trigger ≠ run.trigger) (n : Issue) :
    (completions (opened s run).slots.compensation).count n = (completions s.slots.compensation).count n := by
  have takenIn : ∀ record ∈ taken, record ∈ s.slots.compensation.retained.values := fun record member =>
    (List.mem_filter.mp (perm.subset member)).1
  have apart : (taken.map (·.completion)).Nodup := by
    refine (perm.map _).nodup_iff.mpr ?_
    rw [Laws.State.Keyed.values_eq]
    exact (Laws.State.Keyed.values_nodup keyed).sublist (List.filter_sublist.map _)
  have nodupTaken : taken.Nodup := Laws.State.Keyed.nodup_of_map apart
  have nodupRetained : s.slots.compensation.retained.values.Nodup := by
    rw [Laws.State.Keyed.values_eq]
    exact Laws.State.Keyed.nodup_of_map (Laws.State.Keyed.values_nodup keyed)
  have without := Laws.Compensation.mem_without_keyed (keys := run.pending.keys) keyed takenIn (fun k => by
    rw [pending]; exact Laws.State.Keyed.mem_ofList_keys)
  have nodupWithout : (s.slots.compensation.retained.without run.pending.keys).values.Nodup := by
    rw [Laws.State.Keyed.values_eq]
    exact Laws.State.Keyed.nodup_of_map
      (Laws.State.Keyed.values_nodup ((without_sub _ run.pending.keys).keyed keyed))
  have split : ((s.slots.compensation.retained.without run.pending.keys).values ++ taken).Perm
      s.slots.compensation.retained.values := by
    refine (List.perm_ext_iff_of_nodup (List.nodup_append.mpr ⟨nodupWithout, nodupTaken, fun a inA b inB same => ?_⟩)
      nodupRetained).mpr fun record => ?_
    · subst same
      exact ((without a).mp inA).2 inB
    · rw [List.mem_append, without]
      constructor
      · rintro (⟨member, -⟩ | member)
        · exact member
        · exact takenIn record member
      · intro member
        by_cases chosen : record ∈ taken
        · exact .inr chosen
        · exact .inl ⟨member, chosen⟩
  have pendingPerm : run.pending.values.Perm taken := by
    rw [pending]
    have nodupPending : (Laws.State.Keyed.ofList (·.completion) taken).values.Nodup := by
      rw [Laws.State.Keyed.values_eq]
      exact Laws.State.Keyed.nodup_of_map (Laws.State.Keyed.values_nodup (Laws.State.Keyed.keyedOn_ofList taken))
    exact (List.perm_ext_iff_of_nodup nodupPending nodupTaken).mpr fun record =>
      by rw [Laws.State.Keyed.values_eq]; exact Laws.State.Keyed.mem_ofList apart
  have whole := count_completionsIn_perm n split
  have moved := count_completionsIn_perm n pendingPerm
  rw [count_completions, ((opened_runs fresh).flatMap_right runCompletions).count_eq n, count_completions]
  simp only [completionsIn_append, List.count_append] at whole
  simp only [opened, stored, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.count_append,
    runCompletions, idle] at moved ⊢
  have empty : (∅ : TreeMap ScopeOccurrenceId Compensable compare).values = [] := by
    rw [Laws.State.Keyed.values_eq, Laws.State.Keyed.values_empty]
  simp only [empty, List.map_nil, List.count_nil, Nat.add_zero]
  omega

/-- A new run of the trigger of the compensation taken off a queue's head, no group's, keeps the queue's held triggers
apart: the trigger moves from the queued ones to the runs'. -/
theorem triggers_opened {queue s : State} {scope : ScopeOccurrenceId} {activity : Option ElementId}
    {trigger : OccurrenceName} {leave : Option OccurrenceId} {resume : Option Resume}
    {run : CompensationRun} (apart : TriggersApart queue) (ungrouped : QueuedUngrouped queue)
    {unit : UnitKey} (found : queue.queuedSignals[unit]? = some (.compensate scope activity trigger leave resume))
    (shape : s = { queue with queuedSignals := queue.queuedSignals.erase unit }) (named : run.trigger = trigger)
    (free : resumesGroup run.resume = false)
    (fresh : ∀ other ∈ s.slots.compensation.runs, other.scope = run.scope → other.trigger ≠ run.trigger) :
    TriggersApart (opened s run) ∧ QueuedUngrouped (opened s run) := by
  have slots : s.slots = queue.slots := by rw [shape]
  have scopeMap : s.scopeMap = queue.scopeMap := by rw [shape]
  have scopes : s.scopes = queue.scopes := Laws.State.scopes_congr scopeMap
  have instance_ : s.instanceId = queue.instanceId := by rw [shape]
  have activations : s.activations = queue.activations := by rw [shape]
  have queuedEq : (queuedTriggers queue).Perm (trigger :: queuedTriggers (opened s run)) := by
    refine (queuedTriggers_pop found).trans ?_
    rw [queuedTriggers, queuedTrigger_congr (t := opened s run) (s := queue) scopeMap instance_, shape]
    rfl
  have ungroupedEq : (ungroupedTriggers (opened s run)).Perm (ungroupedTriggers queue ++ [trigger]) := by
    refine (((opened_runs fresh).filter _).map _).trans (.of_eq ?_)
    simp only [ungroupedTriggers, List.filter_append, List.map_append, slots]
    simp [free, named]
  have later : ∀ signal ∈ Laws.State.allSignals s, signal ∈ Laws.State.allSignals queue := fun signal inside => by
    rw [shape] at inside; exact Laws.State.allSignals_unqueue _ inside
  have counted : ∀ key, Counted queue key → Counted (opened s run) key := fun key old =>
    Laws.State.Counted.congr (by simp only [opened, stored, activations]) (fun _ _ held => by
      simp only [opened, stored]; rw [shape]; exact held) old
  have runs : ∀ other ∈ s.slots.compensation.runs, other ∈ queue.slots.compensation.runs := fun other inside => by
    rw [← slots]; exact inside
  refine ⟨⟨?_, fun other inside grouped queuedIn => ?_, fun key inside => ?_, fun origin inside => ?_,
    fun o inside unbegun held member => ?_⟩,
    fun scope activity trigger leave resume inside => ungrouped scope activity trigger leave resume (later _ inside)⟩
  · have held : (heldTriggers (opened s run)).Perm (heldTriggers queue) := by
      rw [heldTriggers_eq, heldTriggers_eq]
      refine (ungroupedEq.append_right _).trans ?_
      rw [List.append_assoc, List.singleton_append]
      exact (queuedEq.append_left _).symm
    exact held.nodup_iff.mpr apart.apart
  · simp only [opened, stored] at inside
    rcases Laws.State.mem_putRun_or inside with old | rfl
    · exact apart.grouped other (runs other old) grouped (queuedEq.mem_iff.mpr (List.mem_cons_of_mem _ queuedIn))
    · rw [free] at grouped; cases grouped
  · exact counted _ (apart.counted _ (queuedEq.mem_iff.mpr (List.mem_cons_of_mem _ inside)))
  · have old : .inr origin ∈ Laws.Step.triggersOf (Laws.State.allSignals queue) :=
      Laws.Step.triggersOf_subset later _ inside
    have ordinals : s.scopeOrdinals = queue.scopeOrdinals := by rw [shape]
    exact (Laws.State.ScopeGrows.of_same (congrArg (List.map (·.id)) scopes) ordinals (.of_eq (by rw [shape]))).issued
      (apart.issued origin old)
  · have occurrences : s.occurrences = queue.occurrences := by rw [shape]
    have was : o ∈ queue.occurrences := by rw [← occurrences]; exact inside
    have keyed : Laws.State.key (opened s run) o = Laws.State.key queue o := by
      simp [Laws.State.key, Laws.State.instanceOf_congr (s := queue) (t := opened s run) scopeMap instance_]
    rw [keyed]
    refine apart.unreserved o was unbegun held ?_
    replace member := ((opened_runs fresh).map (·.trigger)).append_right _ |>.mem_iff.mp member
    simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton] at member
    rcases member with (old | rfl) | queuedIn
    · obtain ⟨other, member, rfl⟩ := List.mem_map.mp old
      exact List.mem_append_left _ (List.mem_map.mpr ⟨other, runs other member, rfl⟩)
    · rw [named]
      exact List.mem_append_right _ (queuedEq.mem_iff.mpr (List.mem_cons_self ..))
    · exact List.mem_append_right _ (queuedEq.mem_iff.mpr (List.mem_cons_of_mem _ queuedIn))

end Kernel.Proofs.Compensation
