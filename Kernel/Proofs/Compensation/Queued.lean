module

public import Kernel.Proofs.Compensation.Formed

/-! # Proofs: the queued readiness work fits its run (#196 L1b)

`Signal.compensationReady` names a run by its key and the work by an ordinal: the join of that readiness ordinal, or the
run's end where no join has it (`joinAt`, DC30). `Compensation.ready` refuses work that names a join not readied
(`compensation-join-unreadied`), a join with no pending record (`compensation-join-missing`) or an end the run does
not hold (`compensation-end-unheld`), and does nothing once the run went. `ReadinessFits` is what makes those three
arms unreachable: each queued work of a run that stands names a readied join or the run's held end (`Fits`), no two
queued works name one key and ordinal, and the key of every queued work is one no new run can take, since its trigger
is queued by no compensation or Cancel raise, was counted and names no reservation, and its scope occurrence was issued.
A run dropped while its work stays queued (`Compensation.dropWithin`) so leaves work that finds no run, never a new one.

`ReadiedInv` is the pair beside `WellFormed`, carried across `Step`'s own phases (`phases_readied`) and the
completion pipeline (`pipelinePhases_readied`), so across a closure from what the hooks must keep (`ReadinessHooks`),
which the registered hooks discharge with the feature bodies (K5b); the walk itself (`settle_readied`,
`reaches_readied`) lies beside the registered lift in `Kernel.Proofs.Compensation.Registered`, which already reads
`Laws.Step.Keeps`, whose importers guard 15 caps. Under it with the lane relation, the work a readiness unit takes off the queue finds its join readied and pending, or its run holding one
context (`queued_fits`, `popped_fits`). Nothing executable imports this module; it reads no hook body.
-/

@[expose] public section

namespace Kernel.Proofs.Compensation

variable {le : Issue → Issue → Bool}

open Kernel Kernel.Step
open Kernel.Laws.State (WellFormed scopeIds Counted triggerKey allSignals Fewer ScopeIssued ScopeGrows)
open Kernel.Laws.Step (readiness?)

/-! ## The queued readiness work -/

/-- The readiness work `s` queues, batch included, in queue order (`Laws.Step.readiness?`, the view `Signal`'s laws
owner keeps, so this module matches no `Signal`). -/
def readied (s : State) : List (RunKey × Nat) :=
  (allSignals s).filterMap readiness?

theorem mem_readied {s : State} {scope : ScopeOccurrenceId} {trigger : OccurrenceName} {ordinal : Nat}
    (queued : Signal.compensationReady scope trigger ordinal ∈ allSignals s) : ({ scope, trigger }, ordinal) ∈ readied s :=
  List.mem_filterMap.mpr ⟨_, queued, rfl⟩

/-- Fewer signals queue fewer readiness works. -/
theorem readied_fewer {s t : State} (signals : Fewer (allSignals t) (allSignals s)) : Fewer (readied t) (readied s) :=
  signals.filterMap _

/-- The join the readiness work at `ordinal` of `run` names, as `Compensation.ready` looks it up: the last join in
completion order whose readiness ordinal is `ordinal`, none when no join has it, where the work is the run's end. -/
def joinAt (run : CompensationRun) (ordinal : Nat) : Option Issue :=
  run.joins.foldl (fun found completion at_ => if at_ == ordinal then some completion else found) none

/-- The work at `ordinal` of `run` lands (Q1): at a join of the run that is readied, or, where it names no join, at the
run's held end, which `Compensation.holdEnd` queues once nothing is pending and the run's one running context, issued, is
left. -/
def Fits (s : State) (run : CompensationRun) (ordinal : Nat) : Prop :=
  (∃ completion, joinAt run ordinal = some completion ∧ completion ∈ run.readied) ∨
    (joinAt run ordinal = none ∧ run.pending = ∅ ∧ ∃ context record, run.running.toList = [(context, record)] ∧
      context ∉ scopeIds s ∧ ScopeIssued s context)

/-- The queued readiness work keyed apart from every new run (Q3): its trigger is held by no queued compensation or
Cancel raise, was counted and names no reservation, so no compensation `Step` performs takes it (`TriggersApart`), and
its scope occurrence was issued, so no context entered later is it. -/
def KeyedApart (s : State) (key : RunKey) : Prop :=
  key.trigger ∉ queuedTriggers s ∧ Counted s (triggerKey key.trigger) ∧
    (∀ o ∈ s.occurrences, o.begun = false → triggerKey key.trigger ≠ Laws.State.key s o) ∧ ScopeIssued s key.scope

/-- **The queued readiness work fits its run** (#196 L1b): the work of a run that stands lands (`Fits`, Q1), no key and
ordinal is queued twice (Q2), and every queued key is apart from the runs to come (`KeyedApart`, Q3). Without Q1 a
readiness unit would refuse; without Q2 the second of two works would find its join begun; without Q3 the work of a
dropped run would land in a new run of its key. -/
structure ReadinessFits (s : State) : Prop where
  fits : ∀ work ∈ readied s, ∀ run ∈ s.slots.compensation.runs, run.key = work.1 → Fits s run work.2
  apart : (readied s).Nodup
  keyed : ∀ work ∈ readied s, KeyedApart s work.1

/-- `WellFormed` with the queued readiness work fitting beside it. -/
def ReadiedInv (program : Program) (s : State) : Prop := WellFormed program s ∧ ReadinessFits s

/-! ## Carrying the relation -/

/-- A run's work still lands in a state whose scope occurrences stood before and whose issues grew. -/
theorem Fits.shrink {s t : State} {run : CompensationRun} {ordinal : Nat} (fit : Fits s run ordinal)
    (scopes : ∀ x ∈ scopeIds t, x ∈ scopeIds s) (grows : ScopeGrows s t) : Fits t run ordinal := by
  rcases fit with joined | ⟨length, idle, held⟩
  · exact .inl joined
  · obtain ⟨context, record, running, standing⟩ := held
    exact .inr ⟨length, idle, context, record, running, fun inside => standing.1 (scopes _ inside),
      grows.issued standing.2⟩

/-- The triggers a state queues are among another's when its queued triggers and Cancel origins are, and its scope
occurrences stood there in the same process instance. -/
theorem queuedTriggers_sub {s t : State} (scopes : ∀ x ∈ scopeIds t, x ∈ scopeIds s ∧ t.instanceOf x = s.instanceOf x)
    (triggers : ∀ held ∈ Laws.Step.triggersOf (allSignals t), held ∈ Laws.Step.triggersOf (allSignals s)) :
    ∀ trigger ∈ queuedTriggers t, trigger ∈ queuedTriggers s := fun trigger inside => by
  obtain ⟨held, member, named⟩ := List.mem_filterMap.mp inside
  exact List.mem_filterMap.mpr ⟨held, triggers held member, queuedTrigger_back scopes named⟩

/-- `ReadinessFits` carries over to a state whose scope occurrences stood before in the same process instance, whose
issues and counts grew, whose runs it had and whose queue is fewer, and which makes no reservation but at a fresh
activation (`ReservesFresh`). -/
theorem ReadinessFits.shrink {s t : State} (fits : ReadinessFits s)
    (scopes : ∀ x ∈ scopeIds t, x ∈ scopeIds s ∧ t.instanceOf x = s.instanceOf x) (grows : ScopeGrows s t)
    (counted : ∀ key, Counted s key → Counted t key)
    (runs : ∀ run ∈ t.slots.compensation.runs, run ∈ s.slots.compensation.runs)
    (signals : Fewer (allSignals t) (allSignals s)) (reserves : ReservesFresh s t) : ReadinessFits t := by
  have fewer := readied_fewer signals
  have queued := queuedTriggers_sub scopes (Laws.Step.triggersOf_fewer signals).subset
  refine ⟨fun work member run inside keyed => ?_, fewer.nodup fits.apart, fun work member => ?_⟩
  · exact (fits.fits work (fewer.subset member) run (runs run inside) keyed).shrink (fun x inside => (scopes x inside).1)
      grows
  · obtain ⟨unqueued, countedBefore, unreserved, issued⟩ := fits.keyed work (fewer.subset member)
    refine ⟨fun inQueued => unqueued (queued _ inQueued), counted _ countedBefore, fun o inside unbegun => ?_,
      grows.issued issued⟩
    rcases reserves o inside unbegun with ⟨prior, was, waiting, same⟩ | fresh
    · rw [same]
      exact unreserved prior was waiting
    · exact fresh.1 _ countedBefore

/-- `ReadinessFits` carries over to a state that keeps the runs, the counts, the scope occurrences and the instance
identity, issues only upward and keeps a sublist of the queue and of the occurrences. -/
theorem ReadinessFits.same {s t : State} (fits : ReadinessFits s) (scopeMap : t.scopeMap = s.scopeMap := by exact rfl)
    (instanceId : t.instanceId = s.instanceId := by exact rfl)
    (activations : t.activations = s.activations := by exact rfl)
    (runs : t.slots.compensation.runs = s.slots.compensation.runs := by exact rfl)
    (signals : Fewer (allSignals t) (allSignals s) := by exact .refl _)
    (occurrences : ∀ o ∈ t.occurrences, o ∈ s.occurrences := by exact fun _ held => held)
    (ordinals : t.scopeOrdinals = s.scopeOrdinals := by exact rfl)
    (table : Laws.State.TableGrows s t := by exact .of_eq rfl) : ReadinessFits t := by
  have ids : scopeIds t = scopeIds s := by rw [scopeIds, Laws.State.scopes_congr scopeMap]; rfl
  exact fits.shrink (fun x present => ⟨ids ▸ present, Laws.State.instanceOf_congr scopeMap instanceId x⟩)
    (.of_same ids ordinals table) (fun _ held => Laws.State.Counted.congr activations table held)
    (fun run inside => runs ▸ inside) signals (.same occurrences scopeMap instanceId)

/-- Queuing a signal that names no readiness work and carries no trigger keeps `ReadinessFits`. -/
theorem ReadinessFits.signal {s : State} (fits : ReadinessFits s) (signal : Signal)
    (quiet : readiness? signal = none := by exact rfl)
    (triggers : Laws.Step.triggersOf [signal] = [] := by exact rfl) : ReadinessFits (s.signal signal) := by
  rw [Laws.State.signal_eq]
  have same : readied { s with batchSignals := s.batchSignals ++ [signal] } = readied s := by
    rw [readied, Laws.State.allSignals_append, List.filterMap_append]
    simp [quiet, readied]
  have queued : queuedTriggers { s with batchSignals := s.batchSignals ++ [signal] } = queuedTriggers s :=
    queuedTriggers_congr rfl rfl (by rw [Laws.State.allSignals_append, Laws.Step.triggersOf_append, triggers, List.append_nil])
  refine ⟨fun work member run inside keyed => ?_, same ▸ fits.apart, fun work member => ?_⟩
  · rw [same] at member
    exact fits.fits work member run inside keyed
  · rw [same] at member
    obtain ⟨unqueued, counted, unreserved, issued⟩ := fits.keyed work member
    exact ⟨queued ▸ unqueued, counted, fun o inside unbegun => by rw [key_signals]; exact unreserved o inside unbegun,
      issued⟩

/-- A queue with no readiness work fits. -/
theorem ReadinessFits.quiet {s : State} (quiet : allSignals s = []) : ReadinessFits s := by
  have none_ : readied s = [] := by rw [readied, quiet]; rfl
  exact ⟨fun _ member => by simp [none_] at member, none_ ▸ List.nodup_nil, fun _ member => by simp [none_] at member⟩

/-- Leaving a scope occurrence that stands keeps `ReadinessFits`: the runs that stay are some of the runs, and every
scope occurrence that stays keeps its process instance. -/
theorem ReadinessFits.leaveScope (le : Issue → Issue → Bool) {program : Program} {s : State} {scope : ScopeOccurrenceId}
    (fits : ReadinessFits s) (well : WellFormed program s) (present : scope ∈ scopeIds s) :
    ReadinessFits (s.leaveScope le scope) := by
  have left := Laws.State.leaveScope_left (le := le) well present
  obtain ⟨runs, -⟩ := Laws.State.leaveScope_compensation (le := le) well.distinct.scopesKeyed scope
  have kept : ∀ x ∈ scopeIds (s.leaveScope le scope), x ∈ scopeIds s := fun x inside => by
    obtain ⟨entry, member, rfl⟩ := List.mem_map.mp inside
    exact List.mem_map.mpr ⟨entry, ((left.scopes entry).mp member).1, rfl⟩
  refine fits.shrink (fun x inside => ⟨kept x inside, left.instances x inside⟩) left.scopeGrows
    (fun _ held => Laws.State.Counted.congr left.activations (.of_eq left.issued) held)
    (fun run inside => by rw [runs] at inside; exact (List.mem_filter.mp inside).1) (by rw [left.signals]; exact .refl _)
    (.sub (fun o inside => ((left.occurrences o).mp inside).1) fun o inside => ?_)
  obtain ⟨was, outside⟩ := (left.occurrences o).mp inside
  obtain ⟨entry, member, named⟩ := List.mem_map.mp (well.owned.occurrenceScopes o was)
  refine left.instances _ (List.mem_map.mpr ⟨entry, (left.scopes entry).mpr ⟨member, ?_⟩, named⟩)
  rwa [named]

/-- Clearing a scope occurrence that stands keeps `ReadinessFits`: the runs that stay are some of the runs, and every
scope occurrence that stays keeps its process instance. -/
theorem ReadinessFits.clearInside (le : Issue → Issue → Bool) {program : Program} {s : State} {scope : ScopeOccurrenceId}
    (fits : ReadinessFits s) (well : WellFormed program s) (present : scope ∈ scopeIds s) (keep : List OccurrenceId)
    (housed : ∀ o ∈ s.occurrences, o.id ∈ keep → ¬ Laws.State.StrictlyWithin s o.scope scope) :
    ReadinessFits (s.clearInside le scope keep) := by
  have cleared := Laws.State.clearInside_cleared (le := le) well present keep
  have kept : ∀ x ∈ scopeIds (s.clearInside le scope keep), x ∈ scopeIds s := fun x inside => by
    obtain ⟨entry, member, rfl⟩ := List.mem_map.mp inside
    exact List.mem_map.mpr ⟨entry, ((cleared.scopes entry).mp member).1, rfl⟩
  refine fits.shrink (fun x inside => ⟨kept x inside, cleared.instances x inside⟩) cleared.scopeGrows
    (fun _ held => Laws.State.Counted.congr cleared.activations (.of_eq cleared.issued) held)
    (fun run inside => by
      rw [Laws.State.clearInside_runs] at inside
      exact (List.mem_filter.mp inside).1) (by rw [cleared.signals]; exact .refl _)
    (.sub (fun o inside => ((cleared.occurrences o).mp inside).1) fun o inside => ?_)
  obtain ⟨was, outside⟩ := (cleared.occurrences o).mp inside
  obtain ⟨entry, member, named⟩ := List.mem_map.mp (well.owned.occurrenceScopes o was)
  refine cleared.instances _ (List.mem_map.mpr ⟨entry, (cleared.scopes entry).mpr ⟨member, fun strictly => ?_⟩, named⟩)
  rw [named] at strictly
  rcases outside with away | held
  · exact away strictly.1
  · exact housed o was held strictly

/-- Removing an occurrence keeps `ReadinessFits`: it leaves the scope occurrences the occurrence owns and drops its
record (`Laws.State.removeOccurrence_kept`). -/
theorem ReadinessFits.removeOccurrence (le : Issue → Issue → Bool) {program : Program} {s : State} {id : OccurrenceId}
    (fits : ReadinessFits s) (well : WellFormed program s) : ReadinessFits (s.removeOccurrence le id) :=
  Laws.State.removeOccurrence_kept (le := le) well
    (fun _ entry well member _ kept => kept.leaveScope le well (List.mem_map.mpr ⟨entry, member, rfl⟩))
    (fun _ _ aligned kept => by obtain ⟨_, _, rfl⟩ := aligned; exact kept.same)
    (fun t _ _ kept => by
      have fewer := (Laws.State.withoutRecord_occurrences_sublist t id).subset
      rw [Laws.State.withoutRecord_eq] at fewer ⊢
      exact kept.same (occurrences := fun _ inside => fewer inside))
    fits

/-- Withdrawing the items inside scope occurrences, one after another, moves nothing `ReadinessFits` reads. -/
theorem ReadinessFits.withdrawAll : ∀ (scopes : List ScopeOccurrence) (t : State), ReadinessFits t →
    ReadinessFits (scopes.foldl (fun t entry => t.withdrawInside entry.id) t)
  | [], _, kept => kept
  | entry :: rest, t, kept => ReadinessFits.withdrawAll rest _
    (show ReadinessFits (t.withdrawInside entry.id) by rw [Laws.State.withdrawInside_eq]; exact kept.same)

/-- Withdrawing an occurrence's items moves nothing `ReadinessFits` reads but the occurrences, which it drops. -/
theorem ReadinessFits.withdrawOccurrence {program : Program} {s : State} (fits : ReadinessFits s)
    (well : WellFormed program s) (id : OccurrenceId) : ReadinessFits (s.withdrawOccurrence id) := by
  rw [Laws.State.withdrawOccurrence_eq well.owners]
  have closed : ReadinessFits (s.closeOwnItems id) := by rw [Laws.State.closeOwnItems_def]; exact fits.same
  have disarmed : ReadinessFits ((s.closeOwnItems id).disarm id) := by
    have within := fun o (inside : o ∈ ((s.closeOwnItems id).disarm id).occurrences) =>
      (Laws.State.disarm_occurrences _ id).subset inside
    rw [Laws.State.disarm_def] at within ⊢
    exact closed.same (occurrences := within)
  exact ReadinessFits.withdrawAll _ _ disarmed

/-- Cancelling an occurrence keeps `ReadinessFits`: it withdraws the occurrence's items, removes it and journals its
end. -/
theorem ReadinessFits.cancelOccurrence (le : Issue → Issue → Bool) {program : Program} {s : State} {id : OccurrenceId}
    (fits : ReadinessFits s) (well : WellFormed program s) : ReadinessFits (s.cancelOccurrence le id) := by
  cases found : s.occurrence? id with
  | none => rw [Laws.State.cancelOccurrence_absent found]; exact fits
  | some occurrence =>
    obtain ⟨ended, cancelled, cancels⟩ := Laws.State.cancelOccurrence_some (le := le) found
    have withdrawn := (Laws.State.withdrawAll (((s.closeOwnItems id).disarm id).scopes.filter (·.occurrence == some id)) _
      (Laws.State.disarm_wellFormed (Laws.State.closeOwnItems_wellFormed well id) id)).1
    rw [← Laws.State.withdrawOccurrence_eq well.owners] at withdrawn
    rw [cancels]
    exact ((fits.withdrawOccurrence well id).removeOccurrence le withdrawn).same

/-- A reservation keeps `ReadinessFits`: it changes only the occurrences, the counter of its key and the issue
counter, and reserves at a fresh activation. -/
theorem ReadinessFits.reserve {program : Program} {s : State} (fits : ReadinessFits s) (well : WellFormed program s)
    (element : ElementId) (scope : ScopeOccurrenceId) : ReadinessFits (s.reserve element scope).1 := by
  have made := Laws.State.reserve_reserves s element scope
  refine fits.shrink (fun x present => ⟨by rwa [scopeIds, made.scopes] at present, made.instances x⟩)
    (.of_same (congrArg (List.map ScopeOccurrence.id) made.scopes) made.scopeOrdinals (made.table well.issuer))
    (fun _ held => (made.activated well.activations).counted well.issuer held) (fun run inside => by rwa [made.slots] at inside)
    (by rw [made.signals]; exact .refl _) (fun o inside unbegun => ?_)
  rcases made.mem_occurrences inside with old | fresh
  · exact .inl ⟨o, old, unbegun, by simp [Laws.State.key, made.instances]⟩
  · subst fresh
    refine .inr ⟨fun key counted => ?_, well.covered.runTriggers⟩
    have apart := (made.activated well.activations).fresh well.issuer counted
    rwa [Laws.State.key, made.instances, made.placed, made.kind, made.role]

/-- A begin keeps `ReadinessFits`: it changes only the occurrences, which it begins, and the counters, which grow. -/
theorem ReadinessFits.begin {program : Program} {s : State} (fits : ReadinessFits s) (well : WellFormed program s)
    (request : BeginRequest) (role : ActivationRole) (sourceType : String) :
    ReadinessFits (s.beginOccurrence request role sourceType).1 := by
  have begins := Laws.State.beginOccurrence_begins (state := s) request (fun _ => well.distinct.occurrencesKeyed) role sourceType
  have counters : ∀ key, Counted s key → Counted (s.beginOccurrence request role sourceType).1 key := by
    rcases begins.source with ⟨_, reserved⟩ | ⟨_, reserved⟩ | issued
    · exact fun _ held => Laws.State.Counted.congr reserved.activations (begins.table well.issuer) held
    · exact fun _ held => Laws.State.Counted.congr reserved.activations (begins.table well.issuer) held
    · exact fun _ held => issued.activated.counted well.issuer held
  refine fits.shrink (fun x present => ⟨by rwa [scopeIds, begins.scopes] at present, begins.instances x⟩)
    (.of_same (congrArg (List.map ScopeOccurrence.id) begins.scopes) begins.scopeOrdinals (begins.table well.issuer))
    counters (fun run inside => by rwa [begins.slots] at inside) (by rw [begins.signals]; exact .refl _)
    (fun o inside unbegun => ?_)
  rcases begins.mem_occurrences inside with old | begun
  · exact .inl ⟨o, old, unbegun, by simp [Laws.State.key, begins.instances]⟩
  · rw [begun, begins.isBegun] at unbegun
    cases unbegun

/-! ## `Step`'s own phases -/

/-- The phases a micro-step's body runs keep the pair beside `WellFormed`: the reads are `WellFormed`'s, and each state
operation keeps the queued readiness work fitting, shortening the queue and the runs. -/
theorem bodyPhases_readied (phases : Laws.Step.BodyPhases WellFormed) : Laws.Step.BodyPhases ReadiedInv where
  clock _ _ atMs holds := ⟨phases.clock _ _ atMs holds.1, holds.2.same⟩
  dequeue _ _ signals holds fewer :=
    ⟨phases.dequeue _ _ signals holds.1 fewer, holds.2.same (signals := (Fewer.of_sublist fewer.sublist).append_left _)⟩
  unqueue _ _ unit issuer holds :=
    ⟨phases.unqueue _ _ unit issuer holds.1, holds.2.same (signals := Laws.State.values_erase_fewer.append_right _)⟩
  untoken _ _ unit issuer holds :=
    ⟨phases.untoken _ _ unit issuer holds.1, by rw [Laws.State.takeToken_eq]; exact holds.2.same⟩
  queueWrite _ _ scope writes rule holds := ⟨phases.queueWrite _ _ scope writes rule holds.1, holds.2.signal _⟩
  queueRemove _ _ scope names holds := ⟨phases.queueRemove _ _ scope names holds.1, holds.2.signal _⟩
  queueRelease _ _ occurrence holds := ⟨phases.queueRelease _ _ occurrence holds.1, holds.2.signal _⟩
  takeHeld _ _ id holds :=
    ⟨phases.takeHeld _ _ id holds.1, by rw [Laws.State.takeHeld_def, Laws.State.dropHeld_eq]; exact holds.2.same⟩
  recordActivation _ _ occurrence holds :=
    ⟨phases.recordActivation _ _ occurrence holds.1, by rw [Laws.Step.recordActivation_eq]; exact holds.2.same⟩
  armIssued _ _ host element scope holds := phases.armIssued _ _ host element scope holds.1
  fireUntimed _ _ key fired holds := phases.fireUntimed _ _ key fired holds.1
  armScopeIssued _ _ scope holds := phases.armScopeIssued _ _ scope holds.1
  ownsListed _ _ id holds := phases.ownsListed _ _ id holds.1
  armGatewayIssued _ _ occurrence gateway scope holds := phases.armGatewayIssued _ _ occurrence gateway scope holds.1
  endRecorded _ _ status failure holds := phases.endRecorded _ _ status failure holds.1
  admittedSignal _ _ unit request holds := phases.admittedSignal _ _ unit request holds.1
  admittedToken _ _ request popped holds := phases.admittedToken _ _ request popped holds.1
  completeQueued _ _ id leave writes rule holds := phases.completeQueued _ _ id leave writes rule holds.1
  resumable _ _ scope activity trigger leave resume unit holds :=
    phases.resumable _ _ scope activity trigger leave resume unit holds.1
  raisable _ _ raised origin unit holds := phases.raisable _ _ raised origin unit holds.1
  housed _ _ occurrence holds := phases.housed _ _ occurrence holds.1
  issued _ _ occurrence holds := phases.issued _ _ occurrence holds.1
  keyed _ _ holds := phases.keyed _ _ holds.1
  issuer _ _ holds := phases.issuer _ _ holds.1
  bodied _ _ occurrence holds := phases.bodied _ _ occurrence holds.1
  newest _ _ request role sourceType holds := phases.newest _ _ request role sourceType holds.1
  unrun _ _ request role sourceType holds := phases.unrun _ _ request role sourceType holds.1
  unowned _ _ request role sourceType holds := phases.unowned _ _ request role sourceType holds.1
  parkedBegun _ _ waiting occurrence holds := phases.parkedBegun _ _ waiting occurrence holds.1
  endInstance _ le _ status failure holds recorded := by
    refine ⟨phases.endInstance _ le _ status failure holds.1 recorded, ?_⟩
    rw [Laws.Step.endInstance_eq]
    exact (holds.2.clearInside le holds.1 holds.1.rooted.1 [] fun _ _ kept => by cases kept).same
  begin _ _ request role sourceType holds stands admitted roled bodied assigned origin :=
    have begun := phases.begin _ _ request role sourceType holds.1 stands admitted roled bodied assigned
      (origin.mono fun _ held => held.1)
    ⟨⟨begun.1, holds.2.begin holds.1 request role sourceType⟩, begun.2⟩
  reserve _ _ element scope holds stands pending popped :=
    have reserved := phases.reserve _ _ element scope holds.1 stands
      (let ⟨held, kept, waiting⟩ := pending; ⟨held, kept.1, waiting⟩)
      (let ⟨leave, writes, rule, queued⟩ := popped; ⟨leave, writes, rule, queued.imp fun _ held => held.1⟩)
    ⟨⟨reserved.1, holds.2.reserve holds.1 element scope⟩, reserved.2⟩
  cancel _ le _ id holds _ := ⟨Laws.State.cancel_wellFormed holds.1 id, holds.2.cancelOccurrence le holds.1⟩

/-- Ordering the journal leaves nothing queued, so the queued readiness work fits. -/
theorem orderJournal_readied {program : Program} {schedule : BranchSchedule} {start state : State} {log : Step.RunLog}
    {after : State} (formed : WellFormed program state) (counted : Laws.State.CountersFrom start state)
    (batches : state.batchSignals = [] ∧ state.batchTokens = [] ∧ state.batchIntents = [])
    (made : orderJournal schedule start (.ok (state, log)) = .ok after) : ReadinessFits after :=
  have facts := Laws.Step.ordered_facts log formed counted batches
  .quiet (Laws.Step.compact_quiet (Laws.Step.orderJournal_spec formed counted batches made)
    ⟨facts.quietSignals, facts.quietTokens⟩).1

/-- `Step`'s phases keep the pair beside `WellFormed`: the body's by `bodyPhases_readied`, journalling, moving the
batches, which keeps the queued work up to its order, and moving the issuer touching nothing else it reads, and the
ordering by `orderJournal_readied`. -/
theorem phases_readied (phases : Laws.Step.Phases WellFormed) : Laws.Step.Phases ReadiedInv :=
  { bodyPhases_readied phases.toBodyPhases with
    journal := fun _ _ unit transition holds fresh started ended =>
      ⟨phases.journal _ _ unit transition holds.1 fresh started ended, holds.2.same⟩
    queueBatch := fun _ s unit grouped groups apart journalled holds =>
      ⟨phases.queueBatch _ _ unit grouped groups apart journalled holds.1, by
        have fewer := Laws.State.allSignals_queueBatch s unit grouped
        rw [Laws.State.queueBatch_grouped_eq] at fewer ⊢
        exact holds.2.same (signals := fewer)⟩
    enterUnit := fun _ _ unit holds unrun unseeded untabled =>
      ⟨phases.enterUnit _ _ unit holds.1 unrun unseeded untabled, holds.2.same⟩
    leaveUnit := fun _ _ holds ran seed => ⟨phases.leaveUnit _ _ holds.1 ran seed, holds.2.same⟩
    unreport := fun _ _ holds => ⟨phases.unreport _ _ holds.1, holds.2.same⟩
    runOrder := fun _ start _ log holds counted batches keys after made =>
      ⟨phases.runOrder _ start _ log holds.1 counted batches keys after made,
        orderJournal_readied holds.1 counted batches made⟩ }

/-- The completion pipeline's own phases keep the pair: starting a reservation begins it under its key, closing its
items, removing its record and journalling its end shorten what the relation reads. -/
theorem pipelinePhases_readied (pipeline : Laws.Step.PipelinePhases WellFormed) :
    Laws.Step.PipelinePhases ReadiedInv where
  startReserved _ s occurrence sourceType holds member unnamed := by
    refine ⟨pipeline.startReserved _ _ occurrence sourceType holds.1 member unnamed, ?_⟩
    have started : ReadinessFits (s.startReserved occurrence sourceType).1 := by
      cases begun : occurrence.begun
      · have starts := Laws.State.startReserved_starts s sourceType begun
        refine holds.2.shrink (fun x present => ⟨by rwa [scopeIds, starts.scopes] at present, starts.instances x⟩)
          (.of_same (congrArg (List.map ScopeOccurrence.id) starts.scopes) starts.scopeOrdinals (.of_eq starts.issued))
          (fun _ held => Laws.State.Counted.congr starts.activations (.of_eq starts.issued) held)
          (fun run inside => by rwa [starts.slots] at inside) (by rw [starts.signals]; exact .refl _)
          (fun o inside unbegun => ?_)
        rcases starts.mem_occurrences inside with was | made
        · exact .inl ⟨o, was, unbegun, by simp [Laws.State.key, starts.instances]⟩
        · rw [made] at unbegun
          cases unbegun
      · rw [Laws.State.startReserved_begun s sourceType begun]
        exact holds.2
    rw [Laws.State.closeOwnItems_def]
    exact started.same
  removeOccurrence _ le _ occurrence holds member free :=
    have removed := pipeline.removeOccurrence _ le _ occurrence holds.1 member free
    ⟨⟨removed.1, holds.2.removeOccurrence le holds.1⟩, removed.2⟩
  recordEnd _ _ key terminal holds :=
    ⟨pipeline.recordEnd _ _ key terminal holds.1, by rw [Laws.State.recordEnd_eq]; exact holds.2.same⟩

/-! ## The closure -/

/-- **What the hooks must keep of the queued readiness work**, the hook contract of `ReadiedInv` (KD7), which the
registered hooks discharge with the feature bodies (K5b): the substance lies in the compensation hooks, where
`Compensation.advance` queues the work of the joins it readies (`marked`), `Compensation.holdEnd` queues the run's end,
`Compensation.ready` takes one work off (its contract field reads the queue it was taken from, `Laws.State.Popped`),
`Compensation.dropWithin` drops runs whose work stays, and a new run, of a queued trigger or a fresh context, takes no
queued key (`KeyedApart`). Apart from `HookContract`, so the registered hooks' contract of `WellFormed` stands
unchanged. -/
structure ReadinessHooks (hooks : Hooks) : Prop where
  contract : Laws.Step.HookContract hooks ReadiedInv

/-- A start's fresh instance queues no readiness work. -/
theorem initial_readied (instanceId : String) (variables : List (String × Value)) (businessKey : Option String) :
    ReadinessFits (State.initial instanceId variables businessKey) :=
  .quiet (by rw [Laws.State.initial_eq]; rfl)

/-! ## What a readiness unit finds -/

/-- **Queued readiness work names what a readiness unit finds** (#196 L1b): in a state where the lane relation and the
pair hold, queued work names, for a run of its key that stands, which `Compensation.ready` finds, a readied join whose
record is pending, or the run's end while it holds one running context; so `Compensation.ready` takes none of its
`compensation-join-unreadied`, `compensation-join-missing` and `compensation-end-unheld` arms, kept as the executable
guards. -/
theorem queued_fits {precedes : Compensable → Compensable → Prop} {s : State} (formed : Formed precedes s)
    (fits : ReadinessFits s) {scope : ScopeOccurrenceId} {trigger : OccurrenceName} {ordinal : Nat}
    (queued : Signal.compensationReady scope trigger ordinal ∈ allSignals s)
    {owner : CompensationRun} (member : owner ∈ s.slots.compensation.runs) (keyed : owner.key = { scope, trigger }) :
    (∃ completion record, joinAt owner ordinal = some completion ∧ owner.readied.contains completion = true ∧
        owner.pending[completion]? = some record) ∨
      (joinAt owner ordinal = none ∧ ∃ context record, owner.running.toList = [(context, record)]) := by
  rcases fits.fits _ (mem_readied queued) owner member keyed with ⟨completion, joined, readied⟩ | ⟨length, -, ended⟩
  · obtain ⟨record, pending, -⟩ := formed.readied owner member completion readied
    exact .inl ⟨completion, record, joined, Std.ExtTreeMap.contains_iff_mem.mpr readied, pending⟩
  · obtain ⟨context, record, running, -⟩ := ended
    exact .inr ⟨length, context, record, running⟩

/-- **A readiness unit finds what its work names**: the work `Step` takes off a queue where the lane relation and the
pair held (its contract field's `Laws.State.Popped`) finds what `queued_fits` says, the popped state holding the
queue's runs. -/
theorem popped_fits {precedes : Compensable → Compensable → Prop} {state : State}
    {scope : ScopeOccurrenceId} {trigger : OccurrenceName} {ordinal : Nat}
    (popped : Laws.State.Popped (fun s => Formed precedes s ∧ ReadinessFits s)
      (.compensationReady scope trigger ordinal) state)
    {owner : CompensationRun} (member : owner ∈ state.slots.compensation.runs) (keyed : owner.key = { scope, trigger }) :
    (∃ completion record, joinAt owner ordinal = some completion ∧ owner.readied.contains completion = true ∧
        owner.pending[completion]? = some record) ∨
      (joinAt owner ordinal = none ∧ ∃ context record, owner.running.toList = [(context, record)]) := by
  obtain ⟨queue, unit, held, taken⟩ := popped
  obtain ⟨queued, rfl⟩ := taken
  exact queued_fits held.1 held.2 (Laws.State.mem_allSignals_of queued) member keyed

/-! ## Non-vacuity

Each clause of `ReadinessFits` rejects a small state (`Relation`'s `holdingState`, `pendingRun` and `thrownBy`). -/

attribute [local simp] Laws.State.scopes_eq

/-- The work at ordinal 0 of the run `thrownBy` started in the root scope occurrence. -/
def rootWork : Signal := .compensationReady rootScope thrownBy 0

/-- A compensation of the root scope occurrence by `thrownBy`. -/
def rootCompensation : Signal := .compensate rootScope none thrownBy none none

/-- The end work of `pendingRun` queued while its record is still pending breaks Q1. -/
theorem unheld_end_rejected :
    ¬ ReadinessFits (holdingState { runMap := (∅ : RunMap).put pendingRun } [.compensationReady rootScope thrownBy 0]) :=
  fun fits => by
    have fit := fits.fits _ (mem_readied (scope := rootScope) (trigger := thrownBy) (ordinal := 0) (by simp [Laws.State.allSignals, holdingState])) pendingRun
      (by simp [holdingState]) (Laws.State.key_mk pendingRun)
    rcases fit with ⟨_, joined, _⟩ | ⟨_, idle, _⟩
    · simp only [joinAt, pendingRun, Std.ExtTreeMap.foldl_eq_foldl_toList] at joined
      simp at joined
    · simp [pendingRun] at idle

/-- One work queued twice breaks Q2. -/
theorem repeated_work_rejected :
    ¬ ReadinessFits (holdingState {} [rootWork, rootWork]) :=
  fun fits => by
    have apart := fits.apart
    simp [readied, rootWork, Laws.State.allSignals, holdingState] at apart

/-- Work whose trigger a queued compensation holds breaks Q3: the run that compensation starts would take its key. -/
theorem taken_key_rejected :
    ¬ ReadinessFits (holdingState {} [rootWork, rootCompensation]) :=
  fun fits => by
    refine (fits.keyed _ (mem_readied (scope := rootScope) (trigger := thrownBy) (ordinal := 0) (by simp [rootWork, Laws.State.allSignals, holdingState]))).1 ?_
    have signals : Laws.State.allSignals (holdingState {} [rootWork, rootCompensation]) = [rootWork] ++ [rootCompensation] := by
      simp [Laws.State.allSignals, holdingState]
    rw [queuedTriggers, signals, Laws.Step.triggersOf_append]
    simp only [rootWork, rootCompensation, Laws.Step.triggersOf_compensationReady, Laws.Step.triggersOf_compensate]
    simp [queuedTrigger]

end Kernel.Proofs.Compensation
