module

public import Kernel.Proofs.Compensation.Formed

/-! # Proofs: no readiness root is taken twice (#196 L2, the readiness half)

`Step.conclude` keys a compensation run's readiness work under the readiness root its run's anchor gives the work's
ordinal (`Step.readyKey?`, `UnitKey.readyUnit?`, `CompensationRun.anchor?`), and fails the micro-step with
`group-key-collision` when a root of the batch is queued already or taken twice in it (`Step.groupsFresh`). A root names
its ordinal (`Laws.State.readyUnit_ordinal`) and is no finish root (`Laws.State.finishUnit_ne_ready`), but not its run:
an anchor issued in the closure keys the root below its issuer, whatever the run's scope occurrence. `ReadyRoots` is
what keeps two works apart: a run with queued work reaches no root of another run that stands, and the queue holds
under a readiness root only readiness work at the root's ordinal whose run is the only one that stands and reaches it.
With the queued work's key and ordinal queued once (`ReadinessFits.apart`, Q2), a readiness root of the batch is then
fresh (`readyRoot_fresh`), so of `group-key-collision` only the finish roots' half stays open.

`RootedInv` is the pair beside `WellFormed`, carried across `Step`'s own phases (`phases_rooted`) and the completion
pipeline (`pipelinePhases_rooted`), so across a closure from what the hooks must keep (`RootsHooks`), which is
false of the registered hooks as stated; the walk itself lies beside the registered lift in
`Kernel.Proofs.Compensation.Registered`, as `ReadiedInv`'s does. Nothing executable imports this module; it reads no
hook body.
-/

@[expose] public section

/-! ## Proofs: the queued readiness work fits its run (#196 L1b)

`Signal.compensationReady` names a run by its key and the work by an ordinal: the join of that readiness ordinal, or the
run's end where no join has it (`joinAt`, DC30). `Compensation.ready` refuses work that names a join not readied
(`compensation-join-unreadied`), a join with no pending record (`compensation-join-missing`) or an end the run does
not hold (`compensation-end-unheld`), and answers `interrupted-before-wait` once the run went. `ReadinessFits` is what makes those three
arms unreachable: each queued work of a run that stands names a readied join or the run's held end (`Fits`), no two
queued works name one key and ordinal, and the key of every queued work is one no new run can take, since its trigger
is queued by no compensation or Cancel raise, was counted and names no reservation, and its scope occurrence was issued.
A run dropped while its work stays queued (`Compensation.dropWithin`) so leaves work that finds no run, never a new one.

`ReadiedInv` is the pair beside `WellFormed`, carried across `Step`'s own phases (`phases_readied`) and the
completion pipeline (`pipelinePhases_readied`), so across a closure from what the hooks must keep (`ReadinessHooks`),
which is false of the registered hooks as stated; the walk itself (`settle_readied`,
`reaches_readied`) lies beside the registered lift in `Kernel.Proofs.Compensation.Registered`, which already reads
`Laws.Step.Keeps`, whose importers guard 15 caps. Under it with the lane relation, the work a readiness unit takes off the queue finds its join readied and pending, or its run holding one
context (`queued_fits`, `popped_fits`). Nothing executable imports this module; it reads no hook body.
-/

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
ordinal is queued twice (Q2), every queued key is apart from the runs to come (`KeyedApart`, Q3), and every group's
context is held (`GroupsHeld`, Q4). Without Q1 a readiness unit would refuse; without Q2 the second of two works would
find its join begun; without Q3 the work of a dropped run would land in a new run of its key; without Q4 a group's nested
run would end with no run to go on (`compensation-run-missing`). Q4 stands here since it rests on Q1: the unit that ends
a run lets go of the context the run holds, which only Q1 says is left. -/
structure ReadinessFits (s : State) : Prop where
  fits : ∀ work ∈ readied s, ∀ run ∈ s.slots.compensation.runs, run.key = work.1 → Fits s run work.2
  apart : (readied s).Nodup
  keyed : ∀ work ∈ readied s, KeyedApart s work.1
  held : GroupsHeld s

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
issues and counts grew, whose runs it had, the groups' contexts still held, and whose queue is fewer, and which makes no
reservation but at a fresh activation (`ReservesFresh`). -/
theorem ReadinessFits.shrink {s t : State} (fits : ReadinessFits s)
    (scopes : ∀ x ∈ scopeIds t, x ∈ scopeIds s ∧ t.instanceOf x = s.instanceOf x) (grows : ScopeGrows s t)
    (counted : ∀ key, Counted s key → Counted t key)
    (runs : ∀ run ∈ t.slots.compensation.runs, run ∈ s.slots.compensation.runs)
    (held : GroupsHeld t) (signals : Fewer (allSignals t) (allSignals s)) (reserves : ReservesFresh s t) :
    ReadinessFits t := by
  have fewer := readied_fewer signals
  have queued := queuedTriggers_sub scopes (Laws.Step.triggersOf_fewer signals).subset
  refine ⟨fun work member run inside keyed => ?_, fewer.nodup fits.apart, fun work member => ?_, held⟩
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
    (fun run inside => runs ▸ inside) (fits.held.same runs) signals (.same occurrences scopeMap instanceId)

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
  refine ⟨fun work member run inside keyed => ?_, same ▸ fits.apart, fun work member => ?_, fits.held.same rfl⟩
  · rw [same] at member
    exact fits.fits work member run inside keyed
  · rw [same] at member
    obtain ⟨unqueued, counted, unreserved, issued⟩ := fits.keyed work member
    exact ⟨queued ▸ unqueued, counted, fun o inside unbegun => by rw [key_signals]; exact unreserved o inside unbegun,
      issued⟩

/-- A queue with no readiness work fits where the groups' contexts are held. -/
theorem ReadinessFits.quiet {s : State} (quiet : allSignals s = []) (held : GroupsHeld s) : ReadinessFits s := by
  have none_ : readied s = [] := by rw [readied, quiet]; rfl
  exact ⟨fun _ member => by simp [none_] at member, none_ ▸ List.nodup_nil, fun _ member => by simp [none_] at member, held⟩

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
    (fun run inside => by rw [runs] at inside; exact (List.mem_filter.mp inside).1)
    (fits.held.leaveScope le (runsHoldChildren_of well) (groupsStanding_of well)
      well.distinct.scopesKeyed scope) (by rw [left.signals]; exact .refl _)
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
      exact (List.mem_filter.mp inside).1)
    (fits.held.clearInside le (runsHoldChildren_of well) (groupsStanding_of well)
      well.distinct.scopesKeyed scope keep) (by rw [cleared.signals]; exact .refl _)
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
    (fits.held.same (by rw [made.slots])) (by rw [made.signals]; exact .refl _) (fun o inside unbegun => ?_)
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
    counters (fun run inside => by rwa [begins.slots] at inside) (fits.held.same (by rw [begins.slots])) (by rw [begins.signals]; exact .refl _)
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
  offered _ _ count holds := ⟨phases.offered _ _ count holds.1, holds.2.same⟩
  dequeue _ _ signals holds fewer :=
    ⟨phases.dequeue _ _ signals holds.1 fewer, holds.2.same (signals := (Fewer.of_sublist fewer.sublist).append_left _)⟩
  unqueue _ _ unit issuer holds :=
    ⟨phases.unqueue _ _ unit issuer holds.1, holds.2.same (signals := Laws.State.values_erase_fewer.append_right _)⟩
  untoken _ _ unit issuer holds :=
    ⟨phases.untoken _ _ unit issuer holds.1, by rw [Laws.State.takeToken_eq]; exact holds.2.same⟩
  queueWrite _ _ scope writes writer holds := ⟨phases.queueWrite _ _ scope writes writer holds.1, holds.2.signal _⟩
  queueRemove _ _ scope names source holds := ⟨phases.queueRemove _ _ scope names source holds.1, holds.2.signal _⟩
  queueRelease _ _ occurrence holds := ⟨phases.queueRelease _ _ occurrence holds.1, holds.2.signal _⟩
  takeHeld _ _ id holds :=
    ⟨phases.takeHeld _ _ id holds.1, by rw [Laws.State.takeHeld_def, Laws.State.dropHeld_eq]; exact holds.2.same⟩
  holdWrites _ _ id writes holds :=
    ⟨phases.holdWrites _ _ id writes holds.1, by rw [Laws.State.holdWrites_eq]; exact holds.2.same⟩
  recordActivation _ _ occurrence holds :=
    ⟨phases.recordActivation _ _ occurrence holds.1, by rw [Laws.Step.recordActivation_eq]; exact holds.2.same⟩
  fireUntimed _ _ key fired holds := phases.fireUntimed _ _ key fired holds.1
  ownsListed _ _ id holds := phases.ownsListed _ _ id holds.1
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
      (let ⟨leave, writes, rule, rest⟩ := popped; ⟨leave, writes, rule, rest.imp fun _ queued => queued.imp fun _ held => held.1⟩)
    ⟨⟨reserved.1, holds.2.reserve holds.1 element scope⟩, reserved.2⟩
  cancel _ le _ id holds _ := ⟨Laws.State.cancel_wellFormed holds.1 id, holds.2.cancelOccurrence le holds.1⟩
  interrupt ctx s _ _ holds stands := Laws.Step.interruptInside_jobs holds.1 holds.2 stands
    (fun host => by
      have within := fun o (inside : o ∈ (s.disarm host).occurrences) => (Laws.State.disarm_occurrences s host).subset inside
      rw [Laws.State.disarm_def] at within ⊢
      exact holds.2.same (occurrences := within))
    (fun _ formed present kept fits => fits.clearInside ctx.positionLe formed present _ kept)
    (fun _ _ fits => fits.same) fun _ _ fits => fits.same

/-- Ordering the journal leaves nothing queued, so the queued readiness work fits, and the groups' contexts held. -/
theorem orderJournal_readied {program : Program} {schedule : BranchSchedule} {start state : State} {log : Step.RunLog}
    {after : State} (formed : WellFormed program state) (counted : Laws.State.CountersFrom start state)
    (batches : state.batchSignals = [] ∧ state.batchTokens = [] ∧ state.batchIntents = []) (held : GroupsHeld state)
    (made : orderJournal schedule start (.ok (state, log)) = .ok after) : ReadinessFits after :=
  have facts := Laws.Step.ordered_facts log formed counted batches
  .quiet (Laws.Step.compact_quiet (Laws.Step.orderJournal_spec formed counted batches made)
    ⟨facts.quietSignals, facts.quietTokens⟩).1 (orderJournal_groupsHeld formed counted batches held made)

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
        orderJournal_readied holds.1 counted batches holds.2.held made⟩ }

/-- The completion pipeline's own phases keep the pair: starting a reservation begins it under its key, closing its
items, removing its record and journalling its end shorten what the relation reads. -/
theorem pipelinePhases_readied (pipeline : Laws.Step.PipelinePhases WellFormed) :
    Laws.Step.PipelinePhases ReadiedInv where
  startReserved _ s occurrence sourceType holds member unnamed origin := by
    refine ⟨pipeline.startReserved _ _ occurrence sourceType holds.1 member unnamed (origin.mono fun _ held => held.1), ?_⟩
    have started : ReadinessFits (s.startReserved occurrence sourceType).1 := by
      cases begun : occurrence.begun
      · have starts := Laws.State.startReserved_starts s sourceType begun
        refine holds.2.shrink (fun x present => ⟨by rwa [scopeIds, starts.scopes] at present, starts.instances x⟩)
          (.of_same (congrArg (List.map ScopeOccurrence.id) starts.scopes) starts.scopeOrdinals (.of_eq starts.issued))
          (fun _ held => Laws.State.Counted.congr starts.activations (.of_eq starts.issued) held)
          (fun run inside => by rwa [starts.slots] at inside) (holds.2.held.same (by rw [starts.slots]))
          (by rw [starts.signals]; exact .refl _)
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

/-- **What the hooks must keep of the queued readiness work**, the hook contract of `ReadiedInv` (KD7). It is
false of the registered hooks: `HookContract.arriveThrow` accepts a state in which the begin's earlier stages queued
readiness work under the thrower's own key, which `Step` never does (docs/kernel/k5b/PILOT-FINDINGS-LEDGER.md, PF1). The
substance lies in the compensation hooks, where
`Compensation.advance` queues the work of the joins it readies (`marked`), `Compensation.holdEnd` queues the run's end,
`Compensation.ready` takes one work off (its contract field reads the queue it was taken from, `Laws.State.Popped`),
`Compensation.dropWithin` drops runs whose work stays, and a new run, of a queued trigger or a fresh context, takes no
queued key (`KeyedApart`). The groups' contexts (Q4) only the compensation hooks move beyond the state operations, and
each is proved to keep them held (`Kernel.Proofs.Compensation.runs_held`, `Compensation.ready` from Q1); another feature's
hooks keep them by the frame every property beside `WellFormed` has (`groupsHeld_alongside`, `groupsHeld_occurs`). Apart from `HookContract`, so the registered hooks' contract of `WellFormed` stands
unchanged. -/
structure ReadinessHooks (hooks : Hooks) (hookWrites : Laws.Step.PipelineWrites) : Prop where
  contract : Laws.Step.HookContract hooks hookWrites ReadiedInv

/-- A start's fresh instance queues no readiness work and holds no run. -/
theorem initial_readied (instanceId : String) (variables : List (String × Value)) (businessKey : Option String) :
    ReadinessFits (State.initial instanceId variables businessKey) :=
  .quiet (by rw [Laws.State.initial_eq]; rfl) fun run inside => by simp [Laws.State.initial_eq] at inside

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

namespace Kernel.Proofs.Compensation

variable {le : Issue → Issue → Bool}

open Kernel Kernel.Step
open Kernel.Laws.State (WellFormed allSignals Fewer)
open Kernel.Laws.Step (readiness?)

/-! ## The relation -/

/-- `run`'s anchor gives its work at `ordinal` the readiness root `key` (`Step.readyKey?`). -/
def Reaches (run : CompensationRun) (ordinal : Nat) (key : UnitKey) : Prop :=
  UnitKey.readyUnit? run.scope run.anchor? ordinal = some key

/-- The signal the queue holds under the readiness root `key` is readiness work at the root's ordinal, and the only run
that stands and reaches the root is the work's own. -/
def RootHeld (s : State) (key : UnitKey) (signal : Signal) : Prop :=
  ∃ scope trigger ordinal, signal = .compensationReady scope trigger ordinal ∧
    (∃ other anchor, UnitKey.readyUnit? other anchor ordinal = some key) ∧
    ∀ run ∈ s.slots.compensation.runs, ∀ index, Reaches run index key → run.key = { scope, trigger }

/-- **No readiness root is reached by two runs that matter** (#196 L2): a run whose work is queued, batch included,
reaches with that work a root no other run that stands reaches, and every signal queued under a readiness root is held
there (`RootHeld`). Without the first, two works of the batch under one root would collide; without the second, a
work's root could be queued already. -/
structure ReadyRoots (s : State) : Prop where
  apart : ∀ work ∈ readied s, ∀ one ∈ s.slots.compensation.runs, one.key = work.1 →
    ∀ two ∈ s.slots.compensation.runs, ∀ index key, Reaches one work.2 key → Reaches two index key → two.key = one.key
  held : ∀ key signal, s.queuedSignals[key]? = some signal →
    (∃ scope anchor ordinal, UnitKey.readyUnit? scope anchor ordinal = some key) → RootHeld s key signal

/-- `WellFormed` with the readiness roots apart beside it. -/
def RootedInv (program : Program) (s : State) : Prop := WellFormed program s ∧ ReadyRoots s

/-! ## Carrying the relation -/

theorem RootHeld.shrink {s t : State} {key : UnitKey} {signal : Signal} (held : RootHeld s key signal)
    (runs : ∀ run ∈ t.slots.compensation.runs, run ∈ s.slots.compensation.runs) : RootHeld t key signal := by
  obtain ⟨scope, trigger, ordinal, rest⟩ := held
  obtain ⟨named, rooted, only⟩ := rest
  exact ⟨scope, trigger, ordinal, named, rooted, fun run inside => only run (runs run inside)⟩

/-- `ReadyRoots` carries over to a state whose runs it had, whose readiness work it queued and whose queue holds under
a key only what it held there. -/
theorem ReadyRoots.shrink {s t : State} (roots : ReadyRoots s)
    (runs : ∀ run ∈ t.slots.compensation.runs, run ∈ s.slots.compensation.runs)
    (works : ∀ work ∈ readied t, work ∈ readied s)
    (queued : ∀ (key : UnitKey) (signal : Signal), t.queuedSignals[key]? = some signal → s.queuedSignals[key]? = some signal) :
    ReadyRoots t :=
  ⟨fun work member one inside named two other => roots.apart work (works work member) one (runs one inside) named two
      (runs two other),
    fun key signal found rooted => (roots.held key signal (queued key signal found) rooted).shrink runs⟩

/-- `ReadyRoots` carries over to a state that keeps the runs and the keyed queue, and keeps fewer signals. -/
theorem ReadyRoots.same {s t : State} (roots : ReadyRoots s)
    (runs : t.slots.compensation.runs = s.slots.compensation.runs := by exact rfl)
    (signals : Fewer (allSignals t) (allSignals s) := by exact .refl _)
    (queuedSignals : t.queuedSignals = s.queuedSignals := by exact rfl) : ReadyRoots t :=
  roots.shrink (fun _ inside => runs ▸ inside) (readied_fewer signals).subset fun _ _ found => queuedSignals ▸ found

/-- A frame that keeps the queued signals under their keys keeps `ReadyRoots` with fewer runs and signals. -/
theorem ReadyRoots.kept {s t : State} (roots : ReadyRoots s) (queues : Laws.State.QueuesKept s t)
    (runs : ∀ run ∈ t.slots.compensation.runs, run ∈ s.slots.compensation.runs)
    (signals : Fewer (allSignals t) (allSignals s)) : ReadyRoots t :=
  roots.shrink runs (readied_fewer signals).subset queues.queuedSignals

/-- Queuing a signal that names no readiness work keeps `ReadyRoots`. -/
theorem ReadyRoots.signal {s : State} (roots : ReadyRoots s) (signal : Signal)
    (quiet : readiness? signal = none := by exact rfl) : ReadyRoots (s.signal signal) := by
  rw [Laws.State.signal_eq]
  refine roots.shrink (fun _ => id) (fun work member => ?_) fun _ _ found => found
  rw [readied, Laws.State.allSignals_append, List.filterMap_append] at member
  simpa [quiet, readied] using member

/-- A queue with nothing in it keeps the readiness roots apart. -/
theorem ReadyRoots.quiet {s : State} (quiet : allSignals s = []) : ReadyRoots s := by
  have none_ : readied s = [] := by rw [readied, quiet]; rfl
  refine ⟨fun _ member => by simp [none_] at member, fun _ _ found _ => ?_⟩
  have inside := Laws.State.mem_allSignals_of found
  rw [quiet] at inside
  cases inside

theorem ReadyRoots.leaveScope (le : Issue → Issue → Bool) {program : Program} {s : State} {scope : ScopeOccurrenceId}
    (roots : ReadyRoots s) (well : WellFormed program s) (present : scope ∈ Laws.State.scopeIds s) :
    ReadyRoots (s.leaveScope le scope) := by
  have left := Laws.State.leaveScope_left (le := le) well present
  obtain ⟨runs, -⟩ := Laws.State.leaveScope_compensation (le := le) well.distinct.scopesKeyed scope
  exact roots.kept left.queues (fun run inside => by rw [runs] at inside; exact (List.mem_filter.mp inside).1)
    (by rw [left.signals]; exact .refl _)

theorem ReadyRoots.clearInside (le : Issue → Issue → Bool) {program : Program} {s : State} {scope : ScopeOccurrenceId}
    (roots : ReadyRoots s) (well : WellFormed program s) (present : scope ∈ Laws.State.scopeIds s)
    (keep : List OccurrenceId) : ReadyRoots (s.clearInside le scope keep) := by
  have cleared := Laws.State.clearInside_cleared (le := le) well present keep
  exact roots.kept cleared.queues (fun run inside => by
      rw [Laws.State.clearInside_runs] at inside
      exact (List.mem_filter.mp inside).1) (by rw [cleared.signals]; exact .refl _)

theorem ReadyRoots.removeOccurrence (le : Issue → Issue → Bool) {program : Program} {s : State} {id : OccurrenceId}
    (roots : ReadyRoots s) (well : WellFormed program s) : ReadyRoots (s.removeOccurrence le id) :=
  Laws.State.removeOccurrence_kept (le := le) well
    (fun _ entry well member _ kept => kept.leaveScope le well (List.mem_map.mpr ⟨entry, member, rfl⟩))
    (fun _ _ aligned kept => by obtain ⟨_, _, rfl⟩ := aligned; exact kept.same)
    (fun t _ _ kept => by rw [Laws.State.withoutRecord_eq]; exact kept.same)
    roots

theorem ReadyRoots.withdrawAll : ∀ (scopes : List ScopeOccurrence) (t : State), ReadyRoots t →
    ReadyRoots (scopes.foldl (fun t entry => t.withdrawInside entry.id) t)
  | [], _, kept => kept
  | entry :: rest, t, kept => ReadyRoots.withdrawAll rest _
    (show ReadyRoots (t.withdrawInside entry.id) by rw [Laws.State.withdrawInside_eq]; exact kept.same)

theorem ReadyRoots.withdrawOccurrence {program : Program} {s : State} (roots : ReadyRoots s)
    (well : WellFormed program s) (id : OccurrenceId) : ReadyRoots (s.withdrawOccurrence id) := by
  rw [Laws.State.withdrawOccurrence_eq well.owners]
  have closed : ReadyRoots (s.closeOwnItems id) := by rw [Laws.State.closeOwnItems_def]; exact roots.same
  have disarmed : ReadyRoots ((s.closeOwnItems id).disarm id) := by rw [Laws.State.disarm_def]; exact closed.same
  exact ReadyRoots.withdrawAll _ _ disarmed

theorem ReadyRoots.cancelOccurrence (le : Issue → Issue → Bool) {program : Program} {s : State} {id : OccurrenceId}
    (roots : ReadyRoots s) (well : WellFormed program s) : ReadyRoots (s.cancelOccurrence le id) := by
  cases found : s.occurrence? id with
  | none => rw [Laws.State.cancelOccurrence_absent found]; exact roots
  | some occurrence =>
    obtain ⟨ended, cancelled, cancels⟩ := Laws.State.cancelOccurrence_some (le := le) found
    have withdrawn := (Laws.State.withdrawAll (((s.closeOwnItems id).disarm id).scopes.filter (·.occurrence == some id)) _
      (Laws.State.disarm_wellFormed (Laws.State.closeOwnItems_wellFormed well id) id)).1
    rw [← Laws.State.withdrawOccurrence_eq well.owners] at withdrawn
    rw [cancels]
    exact ((roots.withdrawOccurrence well id).removeOccurrence le withdrawn).same

theorem ReadyRoots.reserve {s : State} (roots : ReadyRoots s) (element : ElementId) (scope : ScopeOccurrenceId) : ReadyRoots (s.reserve element scope).1 :=
  have made := Laws.State.reserve_reserves s element scope
  roots.kept made.queues (fun run inside => by rwa [made.slots] at inside) (by rw [made.signals]; exact .refl _)

theorem ReadyRoots.begin {program : Program} {s : State} (roots : ReadyRoots s) (well : WellFormed program s)
    (request : BeginRequest) (role : ActivationRole) (sourceType : String) :
    ReadyRoots (s.beginOccurrence request role sourceType).1 :=
  have begins := Laws.State.beginOccurrence_begins (state := s) request (fun _ => well.distinct.occurrencesKeyed) role
    sourceType
  roots.kept begins.queues (fun run inside => by rwa [begins.slots] at inside) (by rw [begins.signals]; exact .refl _)

/-! ## Moving the batch -/

/-- The run a readiness key found stands. -/
theorem found_run {s : State} {key : RunKey} {record : RunRecord}
    (found : s.slots.compensation.runMap.get? key = some record) : record.toRun key ∈ s.slots.compensation.runs := by
  rw [Laws.State.runs_eq, Laws.State.mem_runList, Laws.State.key_toRun, Laws.State.toRecord_toRun]
  simpa using found

/-- A readiness root of the batch is reached by its work's run, which stands, and by no other run that stands. -/
theorem ReadyRoots.batch {s : State} (roots : ReadyRoots s) {index : Nat} {scope : ScopeOccurrenceId}
    {trigger : OccurrenceName} {ordinal : Nat} {record : RunRecord} {key : UnitKey}
    (queued : s.batchSignals[index]? = some (.compensationReady scope trigger ordinal))
    (found : s.slots.compensation.runMap.get? { scope, trigger } = some record)
    (keyed : UnitKey.readyUnit? scope (record.toRun { scope, trigger }).anchor? ordinal = some key) :
    ∀ run ∈ s.slots.compensation.runs, ∀ other, Reaches run other key → run.key = { scope, trigger } := by
  have work : ({ scope, trigger }, ordinal) ∈ readied s :=
    mem_readied (List.mem_append_right _ (List.mem_of_getElem? queued))
  intro run inside other reaches
  have same := roots.apart _ work _ (found_run found) (Laws.State.key_toRun _ _) run inside other key
    (by rw [Reaches, Laws.State.scope_toRun]; exact keyed) reaches
  rwa [Laws.State.key_toRun] at same

/-- Moving the running batch keeps `ReadyRoots`: a batch signal goes under its unit's signal step, which is no
readiness root, under a finish root, which is none either, or, as readiness work, under the root its run reaches, which
no other run that stands reaches. -/
theorem ReadyRoots.queueBatch {s : State} (roots : ReadyRoots s) (unit : UnitKey) {grouped : Nat → Option UnitKey}
    (groups : Laws.Step.GroupsRoots s grouped) : ReadyRoots (s.queueBatch unit grouped) := by
  have fewer := Laws.State.allSignals_queueBatch s unit grouped
  rw [Laws.State.queueBatch_grouped_eq] at fewer ⊢
  refine ⟨fun work member => roots.apart work ((readied_fewer fewer).subset member), fun key signal found rooted => ?_⟩
  rcases Laws.State.foldl_insert_getElem? (Laws.State.batchKey unit grouped) _ _ key signal found
    with ⟨index, named, inside⟩ | old
  · have queued := List.mem_zipIdx_iff_getElem?.mp inside
    obtain ⟨scope, trigger, ordinal, keyed⟩ := rooted
    cases slot : grouped index with
    | none =>
      rw [Laws.State.batchKey_none slot] at named
      exact absurd named (Laws.State.readyUnit_apart keyed unit _)
    | some root =>
      rw [Laws.State.batchKey_some slot] at named
      subst named
      rcases groups index _ slot with ⟨-, finish⟩ | ⟨scope', trigger', ordinal', readiness⟩
      · obtain ⟨_, _, _, finished⟩ := finish
        exact absurd keyed (Laws.State.finishUnit_ne_ready finished)
      · obtain ⟨batched, record, found', readyKey⟩ := readiness
        rw [queued] at batched
        cases batched
        exact ⟨scope', trigger', ordinal', rfl, ⟨_, _, readyKey⟩, roots.batch queued found' readyKey⟩
  · exact roots.held key signal old rooted

/-! ## `Step`'s own phases -/

/-- The phases a micro-step's body runs keep the pair beside `WellFormed`: each state operation keeps the runs, the
readiness work and the keyed queue, or fewer of them. -/
theorem bodyPhases_rooted (phases : Laws.Step.BodyPhases WellFormed) : Laws.Step.BodyPhases RootedInv where
  clock _ _ atMs holds := ⟨phases.clock _ _ atMs holds.1, holds.2.same⟩
  offered _ _ count holds := ⟨phases.offered _ _ count holds.1, holds.2.same⟩
  dequeue _ _ signals holds fewer :=
    ⟨phases.dequeue _ _ signals holds.1 fewer, holds.2.same (signals := (Fewer.of_sublist fewer.sublist).append_left _)⟩
  unqueue _ _ unit issuer holds := ⟨phases.unqueue _ _ unit issuer holds.1, holds.2.shrink (fun _ => id)
    (readied_fewer (Laws.State.values_erase_fewer.append_right _)).subset fun _ _ found => by
      rw [Std.ExtTreeMap.getElem?_erase] at found
      split at found
      · cases found
      · exact found⟩
  untoken _ _ unit issuer holds :=
    ⟨phases.untoken _ _ unit issuer holds.1, by rw [Laws.State.takeToken_eq]; exact holds.2.same⟩
  queueWrite _ _ scope writes writer holds := ⟨phases.queueWrite _ _ scope writes writer holds.1, holds.2.signal _⟩
  queueRemove _ _ scope names source holds := ⟨phases.queueRemove _ _ scope names source holds.1, holds.2.signal _⟩
  queueRelease _ _ occurrence holds := ⟨phases.queueRelease _ _ occurrence holds.1, holds.2.signal _⟩
  takeHeld _ _ id holds :=
    ⟨phases.takeHeld _ _ id holds.1, by rw [Laws.State.takeHeld_def, Laws.State.dropHeld_eq]; exact holds.2.same⟩
  holdWrites _ _ id writes holds :=
    ⟨phases.holdWrites _ _ id writes holds.1, by rw [Laws.State.holdWrites_eq]; exact holds.2.same⟩
  recordActivation _ _ occurrence holds :=
    ⟨phases.recordActivation _ _ occurrence holds.1, by rw [Laws.Step.recordActivation_eq]; exact holds.2.same⟩
  fireUntimed _ _ key fired holds := phases.fireUntimed _ _ key fired holds.1
  ownsListed _ _ id holds := phases.ownsListed _ _ id holds.1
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
    exact (holds.2.clearInside le holds.1 holds.1.rooted.1 []).same
  begin _ _ request role sourceType holds stands admitted roled bodied assigned origin :=
    have begun := phases.begin _ _ request role sourceType holds.1 stands admitted roled bodied assigned
      (origin.mono fun _ held => held.1)
    ⟨⟨begun.1, holds.2.begin holds.1 request role sourceType⟩, begun.2⟩
  reserve _ _ element scope holds stands pending popped :=
    have reserved := phases.reserve _ _ element scope holds.1 stands
      (let ⟨held, kept, waiting⟩ := pending; ⟨held, kept.1, waiting⟩)
      (let ⟨leave, writes, rule, rest⟩ := popped; ⟨leave, writes, rule, rest.imp fun _ queued => queued.imp fun _ held => held.1⟩)
    ⟨⟨reserved.1, holds.2.reserve element scope⟩, reserved.2⟩
  cancel _ le _ id holds _ := ⟨Laws.State.cancel_wellFormed holds.1 id, holds.2.cancelOccurrence le holds.1⟩
  interrupt ctx _ _ _ holds stands := Laws.Step.interruptInside_jobs holds.1 holds.2 stands
    (fun _ => by rw [Laws.State.disarm_def]; exact holds.2.same)
    (fun _ formed present _ roots => roots.clearInside ctx.positionLe formed present _)
    (fun _ _ roots => roots.same) fun _ _ roots => roots.same

/-- `Step`'s phases keep the pair beside `WellFormed`: the body's by `bodyPhases_rooted`, moving the batches by
`ReadyRoots.queueBatch`, and ordering the journal, which leaves nothing queued. -/
theorem phases_rooted (phases : Laws.Step.Phases WellFormed) : Laws.Step.Phases RootedInv :=
  { bodyPhases_rooted phases.toBodyPhases with
    journal := fun _ _ unit transition holds fresh started ended =>
      ⟨phases.journal _ _ unit transition holds.1 fresh started ended, holds.2.same⟩
    queueBatch := fun _ _ unit grouped groups apart journalled holds =>
      ⟨phases.queueBatch _ _ unit grouped groups apart journalled holds.1, holds.2.queueBatch unit groups⟩
    enterUnit := fun _ _ unit holds unrun unseeded untabled =>
      ⟨phases.enterUnit _ _ unit holds.1 unrun unseeded untabled, holds.2.same⟩
    leaveUnit := fun _ _ holds ran seed => ⟨phases.leaveUnit _ _ holds.1 ran seed, holds.2.same⟩
    unreport := fun _ _ holds => ⟨phases.unreport _ _ holds.1, holds.2.same⟩
    runOrder := fun _ start _ log holds counted batches keys after made =>
      ⟨phases.runOrder _ start _ log holds.1 counted batches keys after made,
        have facts := Laws.Step.ordered_facts log holds.1 counted batches
        .quiet (Laws.Step.compact_quiet (Laws.Step.orderJournal_spec holds.1 counted batches made)
          ⟨facts.quietSignals, facts.quietTokens⟩).1⟩ }

/-- The completion pipeline's own phases keep the pair: starting a reservation, closing its items, removing its record
and journalling its end keep the runs and the keyed queue. -/
theorem pipelinePhases_rooted (pipeline : Laws.Step.PipelinePhases WellFormed) :
    Laws.Step.PipelinePhases RootedInv where
  startReserved _ s occurrence sourceType holds member unnamed origin := by
    refine ⟨pipeline.startReserved _ _ occurrence sourceType holds.1 member unnamed (origin.mono fun _ held => held.1), ?_⟩
    have started : ReadyRoots (s.startReserved occurrence sourceType).1 := by
      cases begun : occurrence.begun
      · have starts := Laws.State.startReserved_starts s sourceType begun
        exact holds.2.kept starts.queues (fun run inside => by rwa [starts.slots] at inside)
          (by rw [starts.signals]; exact .refl _)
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

/-- **What the hooks must keep of the readiness roots**, the hook contract of `RootedInv` (KD7). It is false of the
registered hooks: `ReadyRoots` keeps only the roots of runs with queued work apart, so `HookContract.handlerCompleted`
may queue the end of one of two runs that share an anchor (docs/kernel/k5b/PILOT-FINDINGS-LEDGER.md, PF3). The
substance lies in the compensation hooks, where
`Compensation.advance` and `Compensation.holdEnd` queue work whose root no other run that stands reaches, a run that
starts reaches no root of a run with queued work nor one the queue holds, and no hook changes the anchor of a run with
queued work (`CompensationRun.anchor?` reads its resume and the occurrence it leaves). Apart from `HookContract`, so the
registered hooks' contract of `WellFormed` stands unchanged. -/
structure RootsHooks (hooks : Hooks) (hookWrites : Laws.Step.PipelineWrites) : Prop where
  contract : Laws.Step.HookContract hooks hookWrites RootedInv

/-- A start's fresh instance queues nothing, so its readiness roots are apart. -/
theorem initial_rooted (instanceId : String) (variables : List (String × Value)) (businessKey : Option String) :
    ReadyRoots (State.initial instanceId variables businessKey) :=
  .quiet (by rw [Laws.State.initial_eq]; rfl)

/-! ## A batch's readiness roots are fresh -/

/-- Two entries of a list whose readiness the filter keeps, at two positions, are one entry when the kept list
repeats nothing. -/
theorem filterMap_index_apart {α β : Type} {f : α → Option β} :
    ∀ {l : List α}, (l.filterMap f).Nodup → ∀ {i j : Nat} {a : α} {b : β}, l[i]? = some a → l[j]? = some a →
      f a = some b → i = j
  | [], _, _, _, _, _, first, _, _ => by simp at first
  | x :: rest, apart, i, j, a, b, first, second, kept => by
    have tail : (rest.filterMap f).Nodup := apart.sublist ((List.sublist_cons_self x rest).filterMap f)
    have head : ∀ k, rest[k]? = some a → x = a → False := fun k later same => by
      subst same
      rw [List.filterMap_cons, kept] at apart
      exact (List.nodup_cons.mp apart).1 (List.mem_filterMap.mpr ⟨x, List.mem_of_getElem? later, kept⟩)
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j => exact absurd (Option.some.inj first) (fun same => head j second same)
    | succ i =>
      cases j with
      | zero => exact absurd (Option.some.inj second) (fun same => head i first same)
      | succ j => exact congrArg (· + 1) (filterMap_index_apart tail first second kept)

/-- **A readiness root of the batch is fresh** (#196 L2, the readiness half): under the queued readiness work fitting
(`ReadinessFits`, whose Q2 queues each work once) and the readiness roots apart, the root a batch's readiness work takes
in `Step.conclude` (`Laws.Step.GroupsRoots`) is queued nowhere and taken by no other signal of the batch, so of
`Step.groupsFresh`'s checks only those between finish roots can fail. -/
theorem readyRoot_fresh {s : State} (fits : ReadinessFits s) (roots : ReadyRoots s) {grouped : Nat → Option UnitKey}
    (groups : Laws.Step.GroupsRoots s grouped) {index : Nat} {key : UnitKey} (keyed : grouped index = some key)
    {scope : ScopeOccurrenceId} {trigger : OccurrenceName} {ordinal : Nat}
    (queued : s.batchSignals[index]? = some (.compensationReady scope trigger ordinal)) :
    key ∉ s.queuedSignals ∧ ∀ other, grouped other = some key → other = index := by
  have split_ := fits.apart
  rw [readied, allSignals, List.filterMap_append, List.nodup_append] at split_
  obtain ⟨-, batchApart, disjoint⟩ := split_
  rcases groups index key keyed with ⟨⟨_, _, ⟨_, _, completes⟩⟩, -⟩ | ⟨scope', trigger', ordinal', readiness⟩
  · rw [queued] at completes
    have kinds := congrArg (·.bind readiness?) completes
    simp at kinds
  obtain ⟨batched, record, found, readyKey⟩ := readiness
  rw [queued] at batched
  obtain ⟨rfl, rfl, rfl⟩ := Laws.Step.readiness?_inj (Option.some.inj batched)
  have only := roots.batch queued found readyKey
  have reaches : Reaches (record.toRun { scope, trigger }) ordinal key := by
    rw [Reaches, Laws.State.scope_toRun]; exact readyKey
  have inBatch : ({ scope, trigger }, ordinal) ∈ s.batchSignals.filterMap readiness? :=
    List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? queued, rfl⟩
  refine ⟨fun inside => ?_, fun other otherKeyed => ?_⟩
  · obtain ⟨signal, held⟩ := Option.isSome_iff_exists.mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp inside)
    obtain ⟨scope', trigger', ordinal', rest⟩ := roots.held key signal held ⟨_, _, _, readyKey⟩
    obtain ⟨rfl, ⟨_, _, rootKey⟩, sole⟩ := rest
    have named := sole _ (found_run found) ordinal reaches
    rw [Laws.State.key_toRun, RunKey.mk.injEq] at named
    obtain ⟨rfl, rfl⟩ := named
    obtain rfl := Laws.State.readyUnit_ordinal readyKey rootKey
    exact disjoint _ (List.mem_filterMap.mpr ⟨_, Laws.State.mem_values.mpr ⟨key, held⟩, rfl⟩) _ inBatch rfl
  · rcases groups other key otherKeyed with ⟨-, finish⟩ | ⟨scope2, trigger2, ordinal2, readiness2⟩
    · obtain ⟨_, _, _, finished⟩ := finish
      exact absurd readyKey (Laws.State.finishUnit_ne_ready finished)
    obtain ⟨batched2, record2, found2, readyKey2⟩ := readiness2
    have named := only _ (found_run found2) ordinal2 (by rw [Reaches, Laws.State.scope_toRun]; exact readyKey2)
    rw [Laws.State.key_toRun, RunKey.mk.injEq] at named
    obtain ⟨rfl, rfl⟩ := named
    obtain rfl := Laws.State.readyUnit_ordinal readyKey readyKey2
    exact filterMap_index_apart batchApart batched2 queued rfl

/-- **A finish root of a batch is queued nowhere** (#196 L2, the finish half's queue), from `finishOrdinal`'s search
alone: what stays open of `group-key-collision` is two finishes of one body in one batch. -/
theorem finishRoot_free {ctx : Ctx} {state : State} {work : SignalWork} {key : UnitKey}
    (keyed : finishKey? ctx state work = .ok (some key)) : state.queuedSignals.contains key = false :=
  Laws.Step.finishKey_free (fun one two => Laws.State.finishUnit_ordinal one two) keyed

/-! ## The finish roots of one batch (#196 L2, the finish half)

`Step.conclude` keys a body's finish under its finish root at the least ordinal whose root is neither queued nor run
(`finishRoot_free`), computed once per batch, so two finishes of one batch would take one root: two of one body, and
also two of different bodies in one scope occurrence issued in the closure, whose finish roots it keys below its issuer
whatever the element (`UnitKey.finishUnit?`). `FinishesOnce` keeps a batch to one finish; `freeOrdinal` already keeps
finishes of different batches apart. -/

/-- `signal` finishes a Multi-Instance body in `s` (`Step.finishOf?`): under `orderInvariant`, it completes an
occurrence a Multi-Instance record keys. -/
def Finishing (program : Program) (s : State) (signal : Signal) : Prop :=
  program.options.branchSchedule = .orderInvariant ∧
    ∃ body, Laws.Step.completed? signal = some body ∧ (s.slots.multiInstanceMap[body]?).isSome = true

/-- **A batch finishes at most one body**: no two signals of the running batch both finish one. A micro-step's body
completes one instance, whose completion finishes at most its own body, and admission refuses a loop whose instances
complete together under a completion condition (`multiInstance.concurrentInstances`). -/
def FinishesOnce (program : Program) (s : State) : Prop :=
  s.batchSignals.Pairwise fun a b => ¬ (Finishing program s a ∧ Finishing program s b)

/-- `WellFormed` with the batch finishing at most one body beside it. -/
def FinishedInv (program : Program) (s : State) : Prop := WellFormed program s ∧ FinishesOnce program s

theorem Finishing.shrink {program : Program} {s t : State} {signal : Signal} (finishing : Finishing program t signal)
    (records : ∀ (k : OccurrenceId) (v : MultiInstanceRecord), t.slots.multiInstanceMap[k]? = some v →
      s.slots.multiInstanceMap[k]? = some v) : Finishing program s signal := by
  obtain ⟨schedule, body, named, keyed⟩ := finishing
  obtain ⟨v, found⟩ := Option.isSome_iff_exists.mp keyed
  exact ⟨schedule, body, named, by rw [records _ _ found]; rfl⟩

/-- `FinishesOnce` carries over to a state whose batch is a sublist and whose Multi-Instance records it had. -/
theorem FinishesOnce.shrink {program : Program} {s t : State} (once : FinishesOnce program s)
    (batch : t.batchSignals.Sublist s.batchSignals)
    (records : ∀ (k : OccurrenceId) (v : MultiInstanceRecord), t.slots.multiInstanceMap[k]? = some v →
      s.slots.multiInstanceMap[k]? = some v) : FinishesOnce program t :=
  (once.sublist batch).imp fun apart both => apart ⟨both.1.shrink records, both.2.shrink records⟩

theorem FinishesOnce.same {program : Program} {s t : State} (once : FinishesOnce program s)
    (batch : t.batchSignals = s.batchSignals := by exact rfl) (slots : t.slots = s.slots := by exact rfl) :
    FinishesOnce program t :=
  once.shrink (batch ▸ List.Sublist.refl _) fun _ _ found => slots ▸ found

/-- An empty batch finishes no body. -/
theorem FinishesOnce.empty {program : Program} {s : State} (empty : s.batchSignals = []) : FinishesOnce program s := by
  unfold FinishesOnce
  rw [empty]
  exact .nil

/-- Queuing a signal that completes nothing keeps `FinishesOnce`. -/
theorem FinishesOnce.signal {program : Program} {s : State} (once : FinishesOnce program s) (signal : Signal)
    (quiet : Laws.Step.completed? signal = none := by exact rfl) : FinishesOnce program (s.signal signal) := by
  rw [Laws.State.signal_eq]
  refine List.pairwise_append.mpr ⟨once, List.pairwise_singleton _ _, fun _ _ b member both => ?_⟩
  obtain ⟨-, body, named, -⟩ := both.2
  rw [List.mem_singleton.mp member, quiet] at named
  cases named

/-- Two signals of a batch that finishes at most one body that both finish one are one signal. -/
theorem FinishesOnce.index {program : Program} {s : State} (once : FinishesOnce program s) {i j : Nat} {a b : Signal}
    (first : s.batchSignals[i]? = some a) (second : s.batchSignals[j]? = some b) (finishesA : Finishing program s a)
    (finishesB : Finishing program s b) : i = j := by
  obtain ⟨inI, rfl⟩ := List.getElem?_eq_some_iff.mp first
  obtain ⟨inJ, rfl⟩ := List.getElem?_eq_some_iff.mp second
  rcases Nat.lt_trichotomy i j with less | same | more
  · exact absurd ⟨finishesA, finishesB⟩ (List.pairwise_iff_getElem.mp once i j inI inJ less)
  · exact same
  · exact absurd ⟨finishesB, finishesA⟩ (List.pairwise_iff_getElem.mp once j i inJ inI more)

theorem FinishesOnce.leaveScope (le : Issue → Issue → Bool) {program : Program} {s : State} {scope : ScopeOccurrenceId}
    (once : FinishesOnce program s) (well : WellFormed program s) (present : scope ∈ Laws.State.scopeIds s) :
    FinishesOnce program (s.leaveScope le scope) :=
  once.shrink (Laws.State.leaveScope_left (le := le) well present).queues.signals
    fun _ _ found => Laws.State.leaveScope_records (le := le) scope found

theorem FinishesOnce.clearInside (le : Issue → Issue → Bool) {program : Program} {s : State}
    {scope : ScopeOccurrenceId} (once : FinishesOnce program s) (well : WellFormed program s)
    (present : scope ∈ Laws.State.scopeIds s) (keep : List OccurrenceId) : FinishesOnce program (s.clearInside le scope keep) :=
  once.shrink (Laws.State.clearInside_cleared (le := le) well present keep).queues.signals
    fun _ _ found => Laws.State.clearInside_records (le := le) scope keep found

theorem FinishesOnce.removeOccurrence (le : Issue → Issue → Bool) {program : Program} {s : State} {id : OccurrenceId}
    (once : FinishesOnce program s) (well : WellFormed program s) : FinishesOnce program (s.removeOccurrence le id) :=
  Laws.State.removeOccurrence_kept (le := le) well
    (fun _ entry well member _ kept => kept.leaveScope le well (List.mem_map.mpr ⟨entry, member, rfl⟩))
    (fun _ _ aligned kept => by obtain ⟨_, _, rfl⟩ := aligned; exact kept.same)
    (fun t _ _ kept => by rw [Laws.State.withoutRecord_eq]; exact kept.same)
    once

theorem FinishesOnce.withdrawAll {program : Program} : ∀ (scopes : List ScopeOccurrence) (t : State),
    FinishesOnce program t → FinishesOnce program (scopes.foldl (fun t entry => t.withdrawInside entry.id) t)
  | [], _, kept => kept
  | entry :: rest, t, kept => FinishesOnce.withdrawAll rest _
    (show FinishesOnce program (t.withdrawInside entry.id) by rw [Laws.State.withdrawInside_eq]; exact kept.same)

theorem FinishesOnce.withdrawOccurrence {program : Program} {s : State} (once : FinishesOnce program s)
    (well : WellFormed program s) (id : OccurrenceId) : FinishesOnce program (s.withdrawOccurrence id) := by
  rw [Laws.State.withdrawOccurrence_eq well.owners]
  have closed : FinishesOnce program (s.closeOwnItems id) := by rw [Laws.State.closeOwnItems_def]; exact once.same
  have disarmed : FinishesOnce program ((s.closeOwnItems id).disarm id) := by
    rw [Laws.State.disarm_def]; exact closed.same
  exact FinishesOnce.withdrawAll _ _ disarmed

theorem FinishesOnce.cancelOccurrence (le : Issue → Issue → Bool) {program : Program} {s : State} {id : OccurrenceId}
    (once : FinishesOnce program s) (well : WellFormed program s) : FinishesOnce program (s.cancelOccurrence le id) := by
  cases found : s.occurrence? id with
  | none => rw [Laws.State.cancelOccurrence_absent found]; exact once
  | some occurrence =>
    obtain ⟨ended, cancelled, cancels⟩ := Laws.State.cancelOccurrence_some (le := le) found
    have withdrawn := (Laws.State.withdrawAll (((s.closeOwnItems id).disarm id).scopes.filter (·.occurrence == some id)) _
      (Laws.State.disarm_wellFormed (Laws.State.closeOwnItems_wellFormed well id) id)).1
    rw [← Laws.State.withdrawOccurrence_eq well.owners] at withdrawn
    rw [cancels]
    exact ((once.withdrawOccurrence well id).removeOccurrence le withdrawn).same

/-- The phases a micro-step's body runs keep the pair beside `WellFormed`: each state operation keeps a sublist of the
batch, adding only signals that complete nothing, and the Multi-Instance records or fewer. -/
theorem bodyPhases_finished (phases : Laws.Step.BodyPhases WellFormed) : Laws.Step.BodyPhases FinishedInv where
  clock _ _ atMs holds := ⟨phases.clock _ _ atMs holds.1, holds.2.same⟩
  offered _ _ count holds := ⟨phases.offered _ _ count holds.1, holds.2.same⟩
  dequeue _ _ signals holds fewer :=
    ⟨phases.dequeue _ _ signals holds.1 fewer, holds.2.shrink fewer.sublist fun _ _ found => found⟩
  unqueue _ _ unit issuer holds := ⟨phases.unqueue _ _ unit issuer holds.1, holds.2.same⟩
  untoken _ _ unit issuer holds :=
    ⟨phases.untoken _ _ unit issuer holds.1, by rw [Laws.State.takeToken_eq]; exact holds.2.same⟩
  queueWrite _ _ scope writes writer holds := ⟨phases.queueWrite _ _ scope writes writer holds.1, holds.2.signal _⟩
  queueRemove _ _ scope names source holds := ⟨phases.queueRemove _ _ scope names source holds.1, holds.2.signal _⟩
  queueRelease _ _ occurrence holds := ⟨phases.queueRelease _ _ occurrence holds.1, holds.2.signal _⟩
  takeHeld _ _ id holds := ⟨phases.takeHeld _ _ id holds.1, by
    rw [Laws.State.takeHeld_def, Laws.State.dropHeld_eq]
    exact holds.2.shrink (List.Sublist.refl _) fun _ _ found => found⟩
  holdWrites _ _ id writes holds := ⟨phases.holdWrites _ _ id writes holds.1, by
    rw [Laws.State.holdWrites_eq]
    exact holds.2.shrink (List.Sublist.refl _) fun _ _ found => found⟩
  recordActivation _ _ occurrence holds :=
    ⟨phases.recordActivation _ _ occurrence holds.1, by rw [Laws.Step.recordActivation_eq]; exact holds.2.same⟩
  fireUntimed _ _ key fired holds := phases.fireUntimed _ _ key fired holds.1
  ownsListed _ _ id holds := phases.ownsListed _ _ id holds.1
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
    exact (holds.2.clearInside le holds.1 holds.1.rooted.1 []).same
  begin _ _ request role sourceType holds stands admitted roled bodied assigned origin :=
    have begun := phases.begin _ _ request role sourceType holds.1 stands admitted roled bodied assigned
      (origin.mono fun _ held => held.1)
    have begins := Laws.State.beginOccurrence_begins (state := _) request
      (fun _ => holds.1.distinct.occurrencesKeyed) role sourceType
    ⟨⟨begun.1, holds.2.shrink begins.queues.signals fun _ _ found => by rwa [begins.slots] at found⟩, begun.2⟩
  reserve _ s element scope holds stands pending popped :=
    have reserved := phases.reserve _ _ element scope holds.1 stands
      (let ⟨held, kept, waiting⟩ := pending; ⟨held, kept.1, waiting⟩)
      (let ⟨leave, writes, rule, rest⟩ := popped; ⟨leave, writes, rule, rest.imp fun _ queued => queued.imp fun _ held => held.1⟩)
    have made := Laws.State.reserve_reserves s element scope
    ⟨⟨reserved.1, holds.2.shrink made.queues.signals fun _ _ found => by rwa [made.slots] at found⟩, reserved.2⟩
  cancel _ le _ id holds _ := ⟨Laws.State.cancel_wellFormed holds.1 id, holds.2.cancelOccurrence le holds.1⟩
  interrupt ctx _ _ _ holds stands := Laws.Step.interruptInside_jobs holds.1 holds.2 stands
    (fun _ => by rw [Laws.State.disarm_def]; exact holds.2.same)
    (fun _ formed present _ roots => roots.clearInside ctx.positionLe formed present _)
    (fun _ _ roots => roots.same) fun _ _ roots => roots.same

/-- `Step`'s phases keep the pair: moving the batches and ordering the journal leave the batch empty. -/
theorem phases_finished (phases : Laws.Step.Phases WellFormed) : Laws.Step.Phases FinishedInv :=
  { bodyPhases_finished phases.toBodyPhases with
    journal := fun _ _ unit transition holds fresh started ended =>
      ⟨phases.journal _ _ unit transition holds.1 fresh started ended, holds.2.same⟩
    queueBatch := fun _ _ unit grouped groups apart journalled holds =>
      ⟨phases.queueBatch _ _ unit grouped groups apart journalled holds.1,
        .empty (by rw [Laws.State.queueBatch_grouped_eq])⟩
    enterUnit := fun _ _ unit holds unrun unseeded untabled =>
      ⟨phases.enterUnit _ _ unit holds.1 unrun unseeded untabled, holds.2.same⟩
    leaveUnit := fun _ _ holds ran seed => ⟨phases.leaveUnit _ _ holds.1 ran seed, holds.2.same⟩
    unreport := fun _ _ holds => ⟨phases.unreport _ _ holds.1, holds.2.same⟩
    runOrder := fun _ start _ log holds counted batches keys after made =>
      ⟨phases.runOrder _ start _ log holds.1 counted batches keys after made,
        have facts := Laws.Step.ordered_facts log holds.1 counted batches
        have quiet := (Laws.Step.compact_quiet (Laws.Step.orderJournal_spec holds.1 counted batches made)
          ⟨facts.quietSignals, facts.quietTokens⟩).1
        .empty (List.append_eq_nil_iff.mp quiet).2⟩ }

/-- The completion pipeline's own phases keep the pair. -/
theorem pipelinePhases_finished (pipeline : Laws.Step.PipelinePhases WellFormed) :
    Laws.Step.PipelinePhases FinishedInv where
  startReserved program s occurrence sourceType holds member unnamed origin := by
    refine ⟨pipeline.startReserved _ _ occurrence sourceType holds.1 member unnamed (origin.mono fun _ held => held.1), ?_⟩
    have started : FinishesOnce program (s.startReserved occurrence sourceType).1 := by
      cases begun : occurrence.begun
      · have starts := Laws.State.startReserved_starts s sourceType begun
        exact holds.2.shrink starts.queues.signals fun _ _ found => by rwa [starts.slots] at found
      · rw [Laws.State.startReserved_begun s sourceType begun]
        exact holds.2
    rw [Laws.State.closeOwnItems_def]
    exact started.same
  removeOccurrence _ le _ occurrence holds member free :=
    have removed := pipeline.removeOccurrence _ le _ occurrence holds.1 member free
    ⟨⟨removed.1, holds.2.removeOccurrence le holds.1⟩, removed.2⟩
  recordEnd _ _ key terminal holds :=
    ⟨pipeline.recordEnd _ _ key terminal holds.1, by rw [Laws.State.recordEnd_eq]; exact holds.2.same⟩

/-- **What the hooks must keep of the bodies a batch finishes**, the hook contract of `FinishedInv` (KD7). It is
false of the registered hooks: `HookContract.arriveLink` accepts a body whose completion the batch already holds, which
the hook completes again (docs/kernel/k5b/PILOT-FINDINGS-LEDGER.md, PF2). In the calls `Step` makes, the Multi-Instance
completion hooks queue a body's completion
only into a batch that finishes no body yet (one instance completes per micro-step, and admission's
`multiInstance.concurrentInstances` refuses instances completing together under a completion condition), no other hook
queues the completion of an occurrence a Multi-Instance record keys, and no hook keys a record for an occurrence whose
completion the batch holds beside another finish. Apart from `HookContract`, so the registered hooks' contract of
`WellFormed` stands unchanged. -/
structure FinishHooks (hooks : Hooks) (hookWrites : Laws.Step.PipelineWrites) : Prop where
  contract : Laws.Step.HookContract hooks hookWrites FinishedInv

/-- A start's fresh instance has an empty batch. -/
theorem initial_finished (program : Program) (instanceId : String) (variables : List (String × Value))
    (businessKey : Option String) : FinishesOnce program (State.initial instanceId variables businessKey) :=
  .empty (by rw [Laws.State.initial_eq])

/-- A work that finishes a body is a finishing signal (`Finishing`). -/
theorem finishing_of {hooks : Hooks} {ctx : Ctx} {s : State} {signal : Signal}
    (finishes : (finishOf? ctx s (signalWork hooks ctx signal)).isSome = true) : Finishing ctx.program s signal := by
  obtain ⟨schedule, completes, bodied⟩ := Laws.Step.finishOf_isSome finishes
  obtain ⟨body, acts, keyed⟩ := bodied
  exact ⟨schedule, body, Laws.Step.signalWork_completed completes acts, keyed⟩

/-! ## Non-vacuity

Each clause of `ReadyRoots` rejects a small state (`Relation`'s `holdingState`, `pendingRun` and `thrownBy`): two runs
anchored at one occurrence issued in the closure reach one root whatever their scope occurrences. -/

/-- An occurrence of `T` issued in the closure by the seed's unit. -/
def freshThrow : OccurrenceId := { scope := rootScope, element := thrower, ordinal := .fresh (.ofRoot .seed) 0 }

/-- The root `freshThrow`'s runs reach at ordinal 0. -/
def freshRoot : UnitKey := (UnitKey.ofRoot .seed).push (.ready 0 0)

/-- `pendingRun`, leaving `freshThrow`. -/
def leavingRun : CompensationRun := { pendingRun with leave := some freshThrow }

/-- A second run leaving `freshThrow`, in another scope occurrence. -/
def otherRun : CompensationRun := { leavingRun with scope := unissuedScope }

theorem leaving_reaches (run : CompensationRun) (unresumed : run.onEnd = .resume none) (leaves : run.leave = some freshThrow) :
    Reaches run 0 freshRoot := by
  rw [Reaches, Laws.State.anchor_unresumed unresumed, leaves]
  exact Laws.State.readyUnit_fresh _ rfl 0

theorem unissued_apart : unissuedScope ≠ rootScope := fun same =>
  List.cons_ne_self _ _ (Laws.State.ScopeOccurrenceId.child_eq_iff.mp same)

theorem runs_apart : leavingRun.key ≠ otherRun.key := fun same => by
  have scopes := congrArg RunKey.scope same
  simp only [Laws.State.key_scope] at scopes
  exact unissued_apart scopes.symm

/-- Queued work of a run whose root another run that stands reaches breaks `apart`. -/
theorem shared_root_rejected :
    ¬ ReadyRoots (holdingState { runMap := ((∅ : RunMap).put leavingRun).put otherRun } [rootWork]) := fun roots => by
  have same := roots.apart _ (mem_readied (scope := rootScope) (trigger := thrownBy) (ordinal := 0)
      (by simp [rootWork, Laws.State.allSignals, holdingState])) leavingRun
    (show leavingRun ∈ runList (((∅ : RunMap).put leavingRun).put otherRun) from
      Laws.State.mem_put_old (Laws.State.mem_put_new _ _) runs_apart) (Laws.State.key_mk _) otherRun
    (show otherRun ∈ runList (((∅ : RunMap).put leavingRun).put otherRun) from Laws.State.mem_put_new _ _) 0 freshRoot
    (leaving_reaches _ rfl rfl) (leaving_reaches _ rfl rfl)
  exact runs_apart same.symm

/-- A compensation queued under a readiness root breaks `held`. -/
theorem foreign_root_rejected :
    ¬ ReadyRoots { holdingState {} [] with queuedSignals := (∅ : TreeMap UnitKey Signal compare).insert freshRoot rootCompensation } :=
  fun roots => by
    obtain ⟨_, _, _, rest⟩ := roots.held freshRoot rootCompensation (by simp)
      ⟨rootScope, some freshThrow, 0, Laws.State.readyUnit_fresh _ rfl 0⟩
    obtain ⟨named, -⟩ := rest
    have kinds := congrArg readiness? named
    simp [rootCompensation] at kinds

/-- A Multi-Instance record for `freshThrow`'s occurrence, standing for a body. -/
def bodyRecord : MultiInstanceRecord :=
  { scope := rootScope, element := thrower, members := #[], strings := false, iterations := ∅ }

/-- The completion of that body. -/
def bodyFinish : Signal := .complete freshThrow .outgoing (.values []) .outward

/-- A batch holding the body's completion twice. -/
def finishingState : State :=
  { holdingState {} [bodyFinish, bodyFinish] with
    slots := { multiInstanceMap := (∅ : MultiInstanceMap).insert freshThrow bodyRecord } }

/-- A batch that finishes one body twice breaks `FinishesOnce` under `orderInvariant`. -/
theorem twice_finished_rejected (program : Program) (ordered : program.options.branchSchedule = .orderInvariant) :
    ¬ FinishesOnce program finishingState := fun once => by
  have finishes : Finishing program finishingState bodyFinish :=
    ⟨ordered, freshThrow, Laws.Step.completed?_complete _ _ _ _, by simp [finishingState]⟩
  have same := once.index (i := 0) (j := 1) (by simp [finishingState, holdingState])
    (by simp [finishingState, holdingState]) finishes finishes
  cases same

end Kernel.Proofs.Compensation
