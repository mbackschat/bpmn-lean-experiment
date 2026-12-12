module

public import Kernel.Proofs.Compensation.Queued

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
pipeline (`pipelinePhases_rooted`), so across a closure from what the hooks must keep (`RootsHooks`), which the
registered hooks discharge with the feature bodies (K5b); the walk itself lies beside the registered lift in
`Kernel.Proofs.Compensation.Registered`, as `ReadiedInv`'s does. Nothing executable imports this module; it reads no
hook body.
-/

@[expose] public section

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
  rcases Laws.State.foldl_insert_getElem? (fun index => (grouped index).getD (unit.signalUnit index)) _ _ key signal found
    with ⟨index, named, inside⟩ | old
  · have queued := List.mem_zipIdx_iff_getElem?.mp inside
    obtain ⟨scope, trigger, ordinal, keyed⟩ := rooted
    cases slot : grouped index with
    | none =>
      simp only [slot, Option.getD_none] at named
      exact absurd named (Laws.State.readyUnit_apart keyed unit index)
    | some root =>
      simp only [slot, Option.getD_some] at named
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
    exact (holds.2.clearInside le holds.1 holds.1.rooted.1 []).same
  begin _ _ request role sourceType holds stands admitted roled bodied assigned origin :=
    have begun := phases.begin _ _ request role sourceType holds.1 stands admitted roled bodied assigned
      (origin.mono fun _ held => held.1)
    ⟨⟨begun.1, holds.2.begin holds.1 request role sourceType⟩, begun.2⟩
  reserve _ _ element scope holds stands pending popped :=
    have reserved := phases.reserve _ _ element scope holds.1 stands
      (let ⟨held, kept, waiting⟩ := pending; ⟨held, kept.1, waiting⟩)
      (let ⟨leave, writes, rule, queued⟩ := popped; ⟨leave, writes, rule, queued.imp fun _ held => held.1⟩)
    ⟨⟨reserved.1, holds.2.reserve element scope⟩, reserved.2⟩
  cancel _ le _ id holds _ := ⟨Laws.State.cancel_wellFormed holds.1 id, holds.2.cancelOccurrence le holds.1⟩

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
  startReserved _ s occurrence sourceType holds member unnamed := by
    refine ⟨pipeline.startReserved _ _ occurrence sourceType holds.1 member unnamed, ?_⟩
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

/-- **What the hooks must keep of the readiness roots**, the hook contract of `RootedInv` (KD7), which the registered
hooks discharge with the feature bodies (K5b): the substance lies in the compensation hooks, where
`Compensation.advance` and `Compensation.holdEnd` queue work whose root no other run that stands reaches, a run that
starts reaches no root of a run with queued work nor one the queue holds, and no hook changes the anchor of a run with
queued work (`CompensationRun.anchor?` reads its resume and the occurrence it leaves). Apart from `HookContract`, so the
registered hooks' contract of `WellFormed` stands unchanged. -/
structure RootsHooks (hooks : Hooks) : Prop where
  contract : Laws.Step.HookContract hooks RootedInv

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
  dequeue _ _ signals holds fewer :=
    ⟨phases.dequeue _ _ signals holds.1 fewer, holds.2.shrink fewer.sublist fun _ _ found => found⟩
  unqueue _ _ unit issuer holds := ⟨phases.unqueue _ _ unit issuer holds.1, holds.2.same⟩
  untoken _ _ unit issuer holds :=
    ⟨phases.untoken _ _ unit issuer holds.1, by rw [Laws.State.takeToken_eq]; exact holds.2.same⟩
  queueWrite _ _ scope writes rule holds := ⟨phases.queueWrite _ _ scope writes rule holds.1, holds.2.signal _⟩
  queueRemove _ _ scope names holds := ⟨phases.queueRemove _ _ scope names holds.1, holds.2.signal _⟩
  queueRelease _ _ occurrence holds := ⟨phases.queueRelease _ _ occurrence holds.1, holds.2.signal _⟩
  takeHeld _ _ id holds := ⟨phases.takeHeld _ _ id holds.1, by
    rw [Laws.State.takeHeld_def, Laws.State.dropHeld_eq]
    exact holds.2.shrink (List.Sublist.refl _) fun _ _ found => found⟩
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
      (let ⟨leave, writes, rule, queued⟩ := popped; ⟨leave, writes, rule, queued.imp fun _ held => held.1⟩)
    have made := Laws.State.reserve_reserves s element scope
    ⟨⟨reserved.1, holds.2.shrink made.queues.signals fun _ _ found => by rwa [made.slots] at found⟩, reserved.2⟩
  cancel _ le _ id holds _ := ⟨Laws.State.cancel_wellFormed holds.1 id, holds.2.cancelOccurrence le holds.1⟩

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
  startReserved program s occurrence sourceType holds member unnamed := by
    refine ⟨pipeline.startReserved _ _ occurrence sourceType holds.1 member unnamed, ?_⟩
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

/-- **What the hooks must keep of the bodies a batch finishes**, the hook contract of `FinishedInv` (KD7), which the
registered hooks discharge with the feature bodies (K5b): the Multi-Instance completion hooks queue a body's completion
only into a batch that finishes no body yet (one instance completes per micro-step, and admission's
`multiInstance.concurrentInstances` refuses instances completing together under a completion condition), no other hook
queues the completion of an occurrence a Multi-Instance record keys, and no hook keys a record for an occurrence whose
completion the batch holds beside another finish. Apart from `HookContract`, so the registered hooks' contract of
`WellFormed` stands unchanged. -/
structure FinishHooks (hooks : Hooks) : Prop where
  contract : Laws.Step.HookContract hooks FinishedInv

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

theorem leaving_reaches (run : CompensationRun) (unresumed : run.resume = none) (leaves : run.leave = some freshThrow) :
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
def bodyFinish : Signal := .complete freshThrow .outgoing [] .outward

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
