module

public import Kernel.Proofs.Compensation.Roots

/-! # Proofs: every readied join's readiness runs before the closure ends (#196, the closure end)

A compensation run readies a join (`Compensation.advance`) by marking its completion readied and queuing the join's
readiness work, which `Step.conclude` keys under the readiness root its run's anchor gives the join's index in the run
(`Step.readyKey?`, `UnitKey.readyUnit?`). `ReadiedQueued` says where that work stands while the join stays readied: in
the queue under its root alone, or in the running batch; the unit of its root running; or run in the closure. Each
state operation keeps that place or moves it one step on: the issuer taking the work off the queue runs as its root
(`Laws.Step.ClosurePhases.unqueue`'s `issuing = unit`), `State.queueBatch` keys the batch's readiness under its root
(`Laws.Step.GroupsReadied`), and a unit that leaves has journalled its transition. At a closure's end nothing is queued
and the seed issues, so the root of every join still readied ran in the closure (`ReadiedQueued.ran`); the readiness
unit of a join takes it out of `readied`, which with K0.11's refusal of a reused unit key gives the closure-end
statement of #196 (`readied_unkeyed`, from `ReadyCleared`).

`ReadiedQueuedInv` is the pair beside `WellFormed`, carried across `Step`'s closure phases (`closurePhases_queued`) and
the completion pipeline (`pipelinePhases_queued`), so across a closure from what the hooks must keep (`ReadiedHooks`),
which is false of the registered hooks as stated; the walk lies beside the registered lift in
`Kernel.Proofs.Compensation.Registered`, as `ReadiedInv`'s does. Nothing executable imports this module; it reads no
hook body.
-/

@[expose] public section

namespace Kernel.Proofs.Compensation

variable {le : Issue → Issue → Bool} {β : Type}

open Kernel Kernel.Step
open Kernel.Laws.State (WellFormed allSignals)

/-! ## The relation -/

/-- The readiness work of the join `completion` of `run`: the work at the join's readiness ordinal in the run. -/
abbrev joinWork (run : CompensationRun) (completion : Issue) : Signal :=
  .compensationReady run.scope run.trigger (run.joins.getD completion 0)

/-- Where readiness work under the root `key` stands: queued under `key` alone, or in the running batch; the unit of
`key` running; or run in the closure. -/
def Lands (s : State) (signal : Signal) (key : UnitKey) : Prop :=
  (signal ∈ allSignals s ∧ ∀ unit, s.queuedSignals[unit]? = some signal → unit = key) ∨ s.issuing = key ∨
    s.transitions.contains key = true

/-- **Every readied join's readiness work stands where it will run or ran** (#196, the closure end): for each run that
stands and each join it holds readied, the join's work stands at the readiness root the run reaches with it (`Lands`).
Without it a join could stay readied while its readiness work was dropped, and the closure would end with it. -/
def ReadiedQueued (s : State) : Prop :=
  ∀ run ∈ s.slots.compensation.runs, ∀ completion ∈ run.readied, ∀ key, Reaches run (run.joins.getD completion 0) key →
    Lands s (joinWork run completion) key

/-- `WellFormed` with every readied join's readiness work placed beside it. -/
def ReadiedQueuedInv (program : Program) (s : State) : Prop := WellFormed program s ∧ ReadiedQueued s

/-- A readiness root is no seed's: a readiness step below an issuer, or a readiness root of its own. -/
theorem reaches_unseeded {run : CompensationRun} {ordinal : Nat} {key : UnitKey} (reaches : Reaches run ordinal key) :
    key ≠ .ofRoot .seed := by
  rintro rfl
  rcases Laws.State.readyUnit_shape reaches with ⟨unit, _, named⟩ | ⟨_, _, named⟩
  · exact Laws.State.UnitKey.push_ne_ofRoot unit _ _ named
  · simpa using congrArg UnitKey.root named

/-! ## Carrying the relation -/

/-- `ReadiedQueued` carries over to a state whose runs it had, when each readied join's work lands there as before. -/
theorem ReadiedQueued.carry {s t : State} (held : ReadiedQueued s)
    (runs : ∀ run ∈ t.slots.compensation.runs, run ∈ s.slots.compensation.runs)
    (lands : ∀ run ∈ s.slots.compensation.runs, ∀ completion key, Reaches run (run.joins.getD completion 0) key →
      Lands s (joinWork run completion) key → Lands t (joinWork run completion) key) : ReadiedQueued t :=
  fun run inside completion readied key reaches =>
    have stands := runs run inside
    lands run stands completion key reaches (held run stands completion readied key reaches)

/-- A frame that keeps the queued signals under their keys, the signals, the issuer and the transitions keeps
`ReadiedQueued` with fewer runs. -/
theorem ReadiedQueued.kept {s t : State} (held : ReadiedQueued s) (queues : Laws.State.QueuesKept s t)
    (signals : allSignals t = allSignals s)
    (runs : ∀ run ∈ t.slots.compensation.runs, run ∈ s.slots.compensation.runs)
    (issuing : t.issuing = s.issuing) (transitions : t.transitions = s.transitions) : ReadiedQueued t :=
  held.carry runs fun _ _ _ _ _ landed => by
    rw [Lands, signals, issuing, transitions]
    exact landed.imp_left fun ⟨member, only⟩ => ⟨member, fun unit found => only unit (queues.queuedSignals _ _ found)⟩

/-- `ReadiedQueued` carries over to a state that keeps the runs, the queues, the issuer and the transitions. -/
theorem ReadiedQueued.same {s t : State} (held : ReadiedQueued s)
    (runs : t.slots.compensation.runs = s.slots.compensation.runs := by exact rfl)
    (batch : t.batchSignals = s.batchSignals := by exact rfl)
    (queued : t.queuedSignals = s.queuedSignals := by exact rfl) (issuing : t.issuing = s.issuing := by exact rfl)
    (transitions : t.transitions = s.transitions := by exact rfl) : ReadiedQueued t :=
  have signals : allSignals t = allSignals s := by rw [allSignals, allSignals, batch, queued]
  held.carry (fun _ inside => runs ▸ inside) fun _ _ _ _ _ landed => by
    rw [Lands, signals, queued, issuing, transitions]
    exact landed

/-- Queuing a signal in the running batch keeps `ReadiedQueued`. -/
theorem ReadiedQueued.signal {s : State} (held : ReadiedQueued s) (signal : Signal) : ReadiedQueued (s.signal signal) := by
  rw [Laws.State.signal_eq]
  refine held.carry (fun _ => id) fun _ _ _ _ _ landed => landed.imp_left fun ⟨member, only⟩ => ⟨?_, only⟩
  rw [Laws.State.allSignals_append]
  exact List.mem_append_left _ member

/-- Dropping batch signals other than readiness work keeps `ReadiedQueued`. -/
theorem ReadiedQueued.dequeue {s : State} {signals : List Signal} (held : ReadiedQueued s)
    (fewer : Laws.Step.Unqueues s signals) : ReadiedQueued { s with batchSignals := signals } :=
  held.carry (fun _ => id) fun _ _ _ _ _ landed => landed.imp_left fun ⟨member, only⟩ => ⟨by
    rcases List.mem_append.mp member with queued | batched
    · exact List.mem_append_left _ queued
    · exact List.mem_append_right _ (fewer.kept _ _ _ batched), only⟩

/-- The issuer taking its signal off the queue keeps `ReadiedQueued`: the signal it takes runs as its key. -/
theorem ReadiedQueued.unqueue {s : State} {unit : UnitKey} (held : ReadiedQueued s) (issuer : s.issuing = unit) :
    ReadiedQueued { s with queuedSignals := s.queuedSignals.erase unit } :=
  held.carry (fun _ => id) fun _ _ _ key _ landed => by
    rcases landed with ⟨member, only⟩ | ran
    · rcases List.mem_append.mp member with queued | batched
      · obtain ⟨other, found⟩ := Laws.State.mem_values.mp queued
        by_cases taken : other = unit
        · exact .inr (.inl (issuer.trans (taken ▸ only other found)))
        · refine .inl ⟨List.mem_append_left _ (Laws.State.mem_values.mpr ⟨other, ?_⟩), fun named inside => ?_⟩
          · rw [Std.ExtTreeMap.getElem?_erase]
            split
            · next same => exact absurd (Std.LawfulEqOrd.eq_of_compare same).symm taken
            · exact found
          · rw [Std.ExtTreeMap.getElem?_erase] at inside
            split at inside
            · cases inside
            · exact only named inside
      · refine .inl ⟨List.mem_append_right _ batched, fun named inside => ?_⟩
        rw [Std.ExtTreeMap.getElem?_erase] at inside
        split at inside
        · cases inside
        · exact only named inside
    · exact .inr ran

/-- `Step.microStep` making a unit the issuer of a state whose issuer is the seed's keeps `ReadiedQueued`: no readiness
root is the seed's (`reaches_unseeded`). -/
theorem ReadiedQueued.enter {s : State} (held : ReadiedQueued s) (seeded : s.issuing = .ofRoot .seed) (unit : UnitKey) :
    ReadiedQueued { s with issuing := unit, issueNext := 0 } :=
  held.carry (fun _ => id) fun _ _ _ _ reaches landed =>
    landed.imp_right (Or.imp_left fun same => absurd (seeded ▸ same).symm (reaches_unseeded reaches))

/-- `Step.conclude` making the seed the issuer again once the issuer's transition is journalled keeps
`ReadiedQueued`. -/
theorem ReadiedQueued.leave {s : State} (held : ReadiedQueued s) (ran : s.transitions.contains s.issuing = true) :
    ReadiedQueued { s with issuing := .ofRoot .seed, issueNext := 0 } :=
  held.carry (fun _ => id) fun _ _ _ _ _ landed =>
    landed.imp_right fun later => .inr (later.elim (fun same => same ▸ ran) id)

/-- Journalling a transition keeps `ReadiedQueued`: a unit that ran stays run. -/
theorem ReadiedQueued.journal {s : State} (held : ReadiedQueued s) (unit : UnitKey) (transition : Transition) :
    ReadiedQueued { s with transitions := s.transitions.insert unit transition, offerRounds := s.offerCounted unit, draft := {}, writes := [] } :=
  held.carry (fun _ => id) fun _ _ _ key _ landed =>
    landed.imp_right (Or.imp_right fun ran => by simp [Std.ExtTreeMap.contains_insert, ran])

theorem ReadiedQueued.clearInside (le : Issue → Issue → Bool) {program : Program} {s : State}
    {scope : ScopeOccurrenceId} (held : ReadiedQueued s) (well : WellFormed program s)
    (present : scope ∈ Laws.State.scopeIds s) (keep : List OccurrenceId) : ReadiedQueued (s.clearInside le scope keep) :=
  have cleared := Laws.State.clearInside_cleared (le := le) well present keep
  held.kept cleared.queues cleared.signals (fun run inside => by
      rw [Laws.State.clearInside_runs] at inside
      exact (List.mem_filter.mp inside).1) cleared.issuing cleared.transitions

theorem ReadiedQueued.leaveScope (le : Issue → Issue → Bool) {program : Program} {s : State} {scope : ScopeOccurrenceId}
    (held : ReadiedQueued s) (well : WellFormed program s) (present : scope ∈ Laws.State.scopeIds s) :
    ReadiedQueued (s.leaveScope le scope) :=
  have left := Laws.State.leaveScope_left (le := le) well present
  have runs := (Laws.State.leaveScope_compensation (le := le) well.distinct.scopesKeyed scope).1
  held.kept left.queues left.signals (fun run inside => by rw [runs] at inside; exact (List.mem_filter.mp inside).1)
    left.issuing left.transitions

theorem ReadiedQueued.removeOccurrence (le : Issue → Issue → Bool) {program : Program} {s : State} {id : OccurrenceId}
    (held : ReadiedQueued s) (well : WellFormed program s) : ReadiedQueued (s.removeOccurrence le id) :=
  Laws.State.removeOccurrence_kept (le := le) well
    (fun _ entry well member _ kept => kept.leaveScope le well (List.mem_map.mpr ⟨entry, member, rfl⟩))
    (fun _ _ aligned kept => by obtain ⟨_, _, rfl⟩ := aligned; exact kept.same)
    (fun t _ _ kept => by rw [Laws.State.withoutRecord_eq]; exact kept.same)
    held

theorem ReadiedQueued.withdrawAll : ∀ (scopes : List ScopeOccurrence) (t : State), ReadiedQueued t →
    ReadiedQueued (scopes.foldl (fun t entry => t.withdrawInside entry.id) t)
  | [], _, kept => kept
  | entry :: rest, t, kept => ReadiedQueued.withdrawAll rest _
    (show ReadiedQueued (t.withdrawInside entry.id) by rw [Laws.State.withdrawInside_eq]; exact kept.same)

theorem ReadiedQueued.cancelOccurrence (le : Issue → Issue → Bool) {program : Program} {s : State} {id : OccurrenceId}
    (held : ReadiedQueued s) (well : WellFormed program s) : ReadiedQueued (s.cancelOccurrence le id) := by
  cases found : s.occurrence? id with
  | none => rw [Laws.State.cancelOccurrence_absent found]; exact held
  | some occurrence =>
    obtain ⟨ended, cancelled, cancels⟩ := Laws.State.cancelOccurrence_some (le := le) found
    have withdrawn := (Laws.State.withdrawAll (((s.closeOwnItems id).disarm id).scopes.filter (·.occurrence == some id)) _
      (Laws.State.disarm_wellFormed (Laws.State.closeOwnItems_wellFormed well id) id)).1
    rw [← Laws.State.withdrawOccurrence_eq well.owners] at withdrawn
    rw [cancels]
    have closed : ReadiedQueued ((s.closeOwnItems id).disarm id) := by
      rw [Laws.State.disarm_def]
      exact (show ReadiedQueued (s.closeOwnItems id) by rw [Laws.State.closeOwnItems_def]; exact held.same).same
    have outdrawn : ReadiedQueued (s.withdrawOccurrence id) := by
      rw [Laws.State.withdrawOccurrence_eq well.owners]
      exact ReadiedQueued.withdrawAll _ _ closed
    exact (outdrawn.removeOccurrence le withdrawn).same

theorem ReadiedQueued.reserve {s : State} (held : ReadiedQueued s) (element : ElementId) (scope : ScopeOccurrenceId) :
    ReadiedQueued (s.reserve element scope).1 :=
  have made := Laws.State.reserve_reserves s element scope
  held.kept made.queues made.signals (fun run inside => by rwa [made.slots] at inside) made.issuing made.transitions

theorem ReadiedQueued.begin {program : Program} {s : State} (held : ReadiedQueued s) (well : WellFormed program s)
    (request : BeginRequest) (role : ActivationRole) (sourceType : String) :
    ReadiedQueued (s.beginOccurrence request role sourceType).1 :=
  have begins := Laws.State.beginOccurrence_begins (state := s) request (fun _ => well.distinct.occurrencesKeyed) role
    sourceType
  held.kept begins.queues begins.signals (fun run inside => by rwa [begins.slots] at inside) begins.issuing
    begins.transitions

/-! ## Moving the batch -/

/-- Inserting entries none of which is keyed `k` keeps what the map holds under `k`. -/
theorem foldl_insert_keeps (key : Nat → UnitKey) :
    ∀ (batch : List (β × Nat)) (m : TreeMap UnitKey β compare) (k : UnitKey) (value : β), m[k]? = some value →
      (∀ entry ∈ batch, key entry.2 ≠ k) →
      (batch.foldl (fun queued (entry, index) => queued.insert (key index) entry) m)[k]? = some value
  | [], _, _, _, found, _ => found
  | (entry, index) :: rest, m, k, value, found, apart => by
    refine foldl_insert_keeps key rest _ k value ?_ fun other inside => apart other (List.mem_cons_of_mem _ inside)
    rw [Std.ExtTreeMap.getElem?_insert]
    split
    · next same => exact absurd (Std.LawfulEqOrd.eq_of_compare same) (apart _ List.mem_cons_self)
    · exact found

/-- Inserting entries every one of which keyed `k` is `value` puts `value` under `k` when one is. -/
theorem foldl_insert_places (key : Nat → UnitKey) :
    ∀ (batch : List (β × Nat)) (m : TreeMap UnitKey β compare) (k : UnitKey) (value : β) (index : Nat),
      (value, index) ∈ batch → key index = k → (∀ entry ∈ batch, key entry.2 = k → entry.1 = value) →
      (batch.foldl (fun queued (entry, index) => queued.insert (key index) entry) m)[k]? = some value
  | [], _, _, _, _, inside, _, _ => nomatch inside
  | (entry, at_) :: rest, m, k, value, index, inside, keyed, only => by
    have rest_only : ∀ other ∈ rest, key other.2 = k → other.1 = value := fun other member =>
      only other (List.mem_cons_of_mem _ member)
    by_cases later : ∃ other ∈ rest, key other.2 = k
    · obtain ⟨other, member, named⟩ := later
      have same := rest_only other member named
      exact foldl_insert_places key rest _ k value other.2 (same ▸ member) named rest_only
    · have head := only _ List.mem_cons_self
      rcases List.mem_cons.mp inside with first | member
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj first
        refine foldl_insert_keeps key rest _ k value ?_ fun other member named => later ⟨other, member, named⟩
        show (m.insert (key index) value)[k]? = some value
        rw [keyed, Std.ExtTreeMap.getElem?_insert_self]
      · exact absurd ⟨_, member, keyed⟩ later

/-- Moving the running batch keeps `ReadiedQueued`: a readiness work of the batch goes under the root its run reaches
(`Laws.Step.GroupsReadied`), which no other signal of the batch takes (`Laws.Step.GroupsFresh`), and a queued one stays
under its root, which no group root takes, being queued, and which is no unit's signal step
(`Laws.State.readyUnit_apart`). -/
theorem ReadiedQueued.queueBatch {s : State} (held : ReadiedQueued s) (unit : UnitKey) {grouped : Nat → Option UnitKey}
    (queued : Laws.Step.GroupsQueued s grouped) : ReadiedQueued (s.queueBatch unit grouped) := by
  rw [Laws.State.queueBatch_grouped_eq]
  refine held.carry (fun _ => id) fun run stands completion key reaches landed => ?_
  rcases landed with ⟨member, only⟩ | later
  · let slot := Laws.State.batchKey unit grouped
    have found : s.slots.compensation.runMap.get? { scope := run.scope, trigger := run.trigger } = some run.toRecord := by
      rw [Std.ExtTreeMap.get?_eq_getElem?, ← Laws.State.key_mk]
      exact Laws.State.mem_runList.mp stands
    have rooted : UnitKey.readyUnit? run.scope (run.toRecord.toRun { scope := run.scope, trigger := run.trigger }).anchor?
        (run.joins.getD completion 0) = some key := by
      rw [← Laws.State.key_mk, Laws.State.toRun_toRecord]
      exact reaches
    have grouping : ∀ index, s.batchSignals[index]? = some (joinWork run completion) → grouped index = some key :=
      fun index batched => queued.readied index _ _ _ _ _ batched found rooted
    have keyed : ∀ index, s.batchSignals[index]? = some (joinWork run completion) → slot index = key := fun index batched => by
      exact Laws.State.batchKey_some (grouping index batched)
    have taken : ∀ index root, grouped index = some root → slot index = key → root = key := fun index root group named => by
      exact (Laws.State.batchKey_some group).symm.trans named
    have unsignalled : ∀ index, grouped index = none → slot index ≠ key := fun index none named => by
      exact Laws.State.readyUnit_apart reaches unit _ (named.symm.trans (Laws.State.batchKey_none none))
    have placed : (s.batchSignals.zipIdx.foldl (fun queued (signal, index) => queued.insert (slot index) signal)
        s.queuedSignals)[key]? = some (joinWork run completion) := by
      rcases List.mem_append.mp member with inQueue | batched
      · obtain ⟨other, old⟩ := Laws.State.mem_values.mp inQueue
        cases only other old
        refine foldl_insert_keeps slot _ _ _ _ old fun entry _ named => ?_
        cases group : grouped entry.2 with
        | none => exact unsignalled _ group named
        | some root =>
          cases taken _ _ group named
          exact queued.fresh.1 _ _ group (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by simp [old]))
      · obtain ⟨index, batchedAt⟩ := List.mem_iff_getElem?.mp batched
        refine foldl_insert_places slot _ _ _ _ index (List.mem_zipIdx_iff_getElem?.mpr batchedAt) (keyed index batchedAt)
          fun entry inside named => ?_
        have entryAt := List.mem_zipIdx_iff_getElem?.mp inside
        cases group : grouped entry.2 with
        | none => exact absurd named (unsignalled _ group)
        | some root =>
          cases taken _ _ group named
          rw [queued.fresh.2 _ _ _ group (grouping index batchedAt), batchedAt] at entryAt
          exact (Option.some.inj entryAt).symm
    exact .inl ⟨Laws.State.mem_allSignals_of placed, fun other inside => by
      rcases Laws.State.foldl_insert_getElem? slot _ _ other _ inside with ⟨index, rfl, entry⟩ | old
      · exact keyed index (List.mem_zipIdx_iff_getElem?.mp entry)
      · exact only other old⟩
  · exact .inr later

/-! ## `Step`'s own phases -/

/-- The phases a micro-step's body runs keep the pair beside `WellFormed`: each state operation keeps where every
readied join's readiness work stands, the issuer taking work off the queue running as its root. -/
theorem bodyPhases_queued (phases : Laws.Step.BodyPhases WellFormed) : Laws.Step.BodyPhases ReadiedQueuedInv where
  clock _ _ atMs holds := ⟨phases.clock _ _ atMs holds.1, holds.2.same⟩
  offered _ _ count holds := ⟨phases.offered _ _ count holds.1, holds.2.same⟩
  dequeue _ _ signals holds fewer := ⟨phases.dequeue _ _ signals holds.1 fewer, holds.2.dequeue fewer⟩
  unqueue _ _ unit issuer holds := ⟨phases.unqueue _ _ unit issuer holds.1, holds.2.unqueue issuer⟩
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
    (fun _ formed present _ queued => queued.clearInside ctx.positionLe formed present _)
    (fun _ _ queued => queued.same) fun _ _ queued => queued.same

/-- `Step`'s closure phases keep the pair beside `WellFormed`: the body's by `bodyPhases_queued`, journalling keeping
what ran, moving the batches by `ReadiedQueued.queueBatch`, and the issuer entering from the seed's, which is no
readiness root, and leaving once journalled. -/
theorem closurePhases_queued (phases : Laws.Step.ClosurePhases WellFormed) :
    Laws.Step.ClosurePhases ReadiedQueuedInv :=
  { bodyPhases_queued phases.toBodyPhases with
    journal := fun _ _ unit transition holds fresh started ended =>
      ⟨phases.journal _ _ unit transition holds.1 fresh started ended, holds.2.journal unit transition⟩
    queueBatch := fun _ _ unit grouped groups queued journalled holds =>
      ⟨phases.queueBatch _ _ unit grouped groups queued journalled holds.1, holds.2.queueBatch unit queued⟩
    enterUnit := fun _ _ unit holds unrun unseeded between =>
      ⟨phases.enterUnit _ _ unit holds.1 unrun unseeded between, holds.2.enter between.seeded unit⟩
    leaveUnit := fun _ _ holds ran seed => ⟨phases.leaveUnit _ _ holds.1 ran seed, holds.2.leave ran⟩
    unreport := fun _ _ holds => ⟨phases.unreport _ _ holds.1, holds.2.same⟩ }

/-- The completion pipeline's own phases keep the pair: starting a reservation, closing its items, removing its record
and journalling its end keep the runs, the keyed queue, the issuer and the transitions, or fewer runs. -/
theorem pipelinePhases_queued (pipeline : Laws.Step.PipelinePhases WellFormed) :
    Laws.Step.PipelinePhases ReadiedQueuedInv where
  startReserved _ s occurrence sourceType holds member unnamed origin := by
    refine ⟨pipeline.startReserved _ _ occurrence sourceType holds.1 member unnamed (origin.mono fun _ held => held.1), ?_⟩
    have started : ReadiedQueued (s.startReserved occurrence sourceType).1 := by
      cases begun : occurrence.begun
      · have starts := Laws.State.startReserved_starts s sourceType begun
        exact holds.2.kept starts.queues starts.signals (fun run inside => by rwa [starts.slots] at inside)
          starts.issuing starts.transitions
      · rw [Laws.State.startReserved_begun s sourceType begun]
        exact holds.2
    rw [Laws.State.closeOwnItems_def]
    exact started.same
  removeOccurrence _ le _ occurrence holds member free :=
    have removed := pipeline.removeOccurrence _ le _ occurrence holds.1 member free
    ⟨⟨removed.1, holds.2.removeOccurrence le holds.1⟩, removed.2⟩
  recordEnd _ _ key terminal holds :=
    ⟨pipeline.recordEnd _ _ key terminal holds.1, by rw [Laws.State.recordEnd_eq]; exact holds.2.same⟩

/-! ## The closure and its end -/

/-- **What the hooks must keep of the readied joins' readiness work**, the hook contract of `ReadiedQueuedInv` (KD7).
It is false of the registered hooks: `ReadiedQueued` says nothing of a join not yet readied, whose work may already stand
under a wrong unit when `HookContract.handlerCompleted` readies it (docs/kernel/k5b/PILOT-FINDINGS-LEDGER.md, PF4). In the
calls `Step` makes, `Compensation.advance` marks a join readied in the
same state that queues the join's readiness work in the running batch (`marked`); no hook marks a join readied without
queuing its work, drops the queued work of a join it leaves readied, or moves the anchor of a run or the index of a join
while the join stays readied (`CompensationRun.anchor?`, `CompensationRun.joins`). Apart from `HookContract`, so the
registered hooks' contract of `WellFormed` stands unchanged. -/
structure ReadiedHooks (hooks : Hooks) (hookWrites : Laws.Step.PipelineWrites) : Prop where
  contract : Laws.Step.HookContract hooks hookWrites ReadiedQueuedInv

/-- **At a closure's end every readied join's readiness root ran** (#196): nothing is queued and the seed issues,
which is no readiness root, so the work of each join a standing run holds readied found its root run in the closure. -/
theorem ReadiedQueued.ran {s : State} (held : ReadiedQueued s) (quiet : allSignals s = [])
    (seeded : s.issuing = .ofRoot .seed) : ∀ run ∈ s.slots.compensation.runs, ∀ completion ∈ run.readied, ∀ key,
      Reaches run (run.joins.getD completion 0) key → s.transitions.contains key = true :=
  fun run inside completion readied key reaches => by
    rcases held run inside completion readied key reaches with ⟨member, -⟩ | issuing | ran
    · rw [quiet] at member
      cases member
    · exact absurd (seeded ▸ issuing).symm (reaches_unseeded reaches)
    · exact ran

/-- **K5b's readiness obligation** (#196): at a closure's end no join a standing run holds readied has its readiness
root run. It is neither proved nor refuted for the registered hooks; the argument is that
the readiness unit of a join takes the join out of
`readied` (`Compensation.ready`), and a join readied again once its root ran queues its work under that root, which
`Step.microStep` refuses before the body runs as a unit key the closure already ran (K0.11), so no closure that settles
ends with it. -/
structure ReadyCleared (s : State) : Prop where
  cleared : ∀ run ∈ s.slots.compensation.runs, ∀ completion ∈ run.readied, ∀ key,
    Reaches run (run.joins.getD completion 0) key → s.transitions.contains key = false

/-- **No readied join keeps a readiness root at a closure's end** (#196's closure-end statement), from K5b's readiness
obligation (`ReadyCleared`): a join a standing run still holds readied has no readiness root, which `Step.conclude`
refuses for its work (`ready-unit-unkeyed`). -/
theorem readied_unkeyed {s : State} (held : ReadiedQueued s) (quiet : allSignals s = [])
    (seeded : s.issuing = .ofRoot .seed) (ready : ReadyCleared s) :
    ∀ run ∈ s.slots.compensation.runs, ∀ completion ∈ run.readied, ∀ key, ¬ Reaches run (run.joins.getD completion 0) key :=
  fun run inside completion readied key reaches => by
    have ran := held.ran quiet seeded run inside completion readied key reaches
    rw [ready.cleared run inside completion readied key reaches] at ran
    cases ran

/-! ## Non-vacuity

`ReadiedQueued` rejects a small state (`Relation`'s `holdingState`, `Roots`' `leavingRun` and `freshRoot`): a run
holding a join readied whose readiness work stands nowhere. -/

/-- `leavingRun` holding the join of completion 5, its first, readied. -/
def readiedRun : CompensationRun :=
  { leavingRun with joins := (∅ : Records Nat).insert (.committed 5) 0, readied := (∅ : Records Unit).insert (.committed 5) () }

/-- A readied join whose work is neither queued nor running nor run breaks `ReadiedQueued`. -/
theorem unplaced_readiness_rejected :
    ¬ ReadiedQueued (holdingState { runMap := (∅ : RunMap).put readiedRun } []) := fun held => by
  have reaches : Reaches readiedRun (readiedRun.joins.getD (.committed 5) 0) freshRoot := by
    simpa [readiedRun] using leaving_reaches readiedRun rfl rfl
  rcases held readiedRun (show readiedRun ∈ runList ((∅ : RunMap).put readiedRun) from Laws.State.mem_put_new _ _)
    (.committed 5) (by simp [readiedRun]) freshRoot reaches with ⟨member, -⟩ | issuing | ran
  · simp [Laws.State.allSignals, holdingState] at member
  · exact reaches_unseeded reaches issuing.symm
  · simp [holdingState] at ran

end Kernel.Proofs.Compensation
