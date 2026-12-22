module

public import Kernel.Laws.State.Fire
public import Kernel.Laws.Hooks
import Kernel.Laws.Step.Commit
import Kernel.Laws.State.Begin

/-! # Proofs: queuing a signal under `Laws.State.WellFormed`

`Laws.State.signal_queueSound` asks which signal a phase queues, which only `Signal`'s owners may tell: `Queueable`
says, signal by signal, what queuing it asks of a well-formed state, and `queue_wellFormed` is the one place that tells
them apart. The helpers here queue the signals of the phases and of the registered hooks' operations records, which
`Kernel.Proofs.Step` fills.
-/

@[expose] public section

namespace Kernel.Proofs.Step

variable {program : Program}

open Kernel

/-- What queuing `signal` asks of a well-formed state `s`: a begin names no reservation and a scope occurrence that stands (one that names a reservation
goes through `Laws.State.signal_named_wellFormed`) and continues as issued, a completion completes an issued occurrence, no reservation a
queued begin names and none a start Event's item of `program` waits on, an instance end records a failure exactly when
it fails, a compensation may end as it asks, a raise names an origin it finds (`Laws.State.Raisable`) and a settled
host, and a firing names a key whose open item waits for it (`Laws.State.FireSound`). -/
def Queueable (program : Program) (s : State) : Signal → Prop
  | .begin request => Laws.State.names request = [] ∧ request.scope ∈ Laws.State.scopeIds s ∧
    Laws.State.ContinuationIssued s request.continuation
  | .complete id _ _ _ => (∀ request, Laws.State.Queued s request → id ∉ Laws.State.names request) ∧
    (Laws.State.OccurrenceIssued s id ∧ ∀ o ∈ s.occurrences, o.id = id → ¬ Laws.State.StagedInstance o) ∧
    ∀ item ∈ itemList s.openItems, ((program.element? item.element).bind (·.start?)).isSome = true → item.id.occurrence ≠ id
  | .endInstance status failure => failure.isSome = true ↔ status = .failed
  | .compensate _ _ trigger leave resume => (∀ next, resume = some next → Laws.State.Resumable s next) ∧
      Laws.State.Counted s (Laws.State.triggerKey trigger) ∧ Laws.State.LeaveIssued s leave
  | .raise raised origin => Laws.State.Raisable program s origin ∧
      (∀ host, origin.host = some host → Laws.State.Settled s host) ∧ Laws.State.CancelCounted s raised origin
  | .write _ _ _ => True
  | .remove _ _ _ => True
  | .occur _ _ _ _ _ _ => True
  | .cancel _ => True
  | .fire id fired => Laws.State.FireSound s id fired ∧ ∀ at_, fired ≠ .timer at_
  | .compensationReady _ _ _ => True
  | .release _ => True

/-- A compensation that may end as it asks resumes where an issued scope occurrence holds it. -/
theorem resumeIssued_of {s : State} {resume : Option Resume}
    (ready : ∀ next, resume = some next → Laws.State.Resumable s next) : Laws.State.ResumeIssued s resume :=
  ⟨fun waiting held => by
    cases resumed : resume with
    | none => simp [resumed] at held
    | some next => rw [resumed] at held; exact (ready next resumed).2.1 waiting held,
  fun code message decided raised => (ready _ raised).2.2 code message decided rfl⟩

/-- An open item may be fired by what it waits for: its fresh key stays tabled (`ItemIssued`), and keys are distinct,
so the only open item under its key is itself. -/
theorem fireSound_of_open {state : State} (formed : Laws.State.WellFormed program state) {item : OpenItem}
    {fired : Fired} (member : item ∈ itemList state.openItems) (fits : Laws.State.FiredFits fired item.kind) :
    Laws.State.FireSound state item.id fired :=
  ⟨(formed.issued.items item member).2.2, fun other inside same => by
    rw [formed.distinct.items.eq_of_id inside member same]
    exact fits⟩

/-- Queuing a signal a well-formed state is ready for keeps it well-formed. The default `exits` refutes a non-raising
resume through `Laws.State`'s `Resume` lemmas, never a split here: it elaborates at each caller, and this module does not
own `Resume` (guard 3). -/
theorem queue_wellFormed {state : State} (formed : Laws.State.WellFormed program state) {signal : Signal}
    (ready : Queueable program state signal)
    (exits : ∀ scope, Laws.State.ExitsAt signal scope → Laws.State.ExitLevel state scope := by
      exact fun _ ⟨_, _, _, _, _, _, same⟩ => by
        first
        | exact absurd (Option.some.inj (Signal.compensate.inj same).2.2.2.2) Laws.State.complete_ne_raise
        | exact absurd (Option.some.inj (Signal.compensate.inj same).2.2.2.2) Laws.State.occur_ne_raise
        | cases same)
    (resumed : Laws.State.SignalResumeEvent program signal := by
      exact fun _ _ _ _ _ same => by first | (cases same; done) | (cases same; intro _ _ completes; cases completes)) :
    Laws.State.WellFormed program (state.signal signal) := by
  cases signal
  case begin request =>
    exact Laws.State.signal_wellFormed formed (Laws.State.signal_queueSound formed (fun _ _ same => by simp at same)
        (fun _ _ _ _ same => by simp at same) (fun _ _ _ _ _ same => by simp at same) (fun _ _ same => by simp at same)
        (fun _ _ same => by simp at same))
      (Laws.State.signal_claimed_begin formed ready.1 ready.2.1 fun _ _ _ _ same => by simp at same)
      (Laws.State.signal_settled_begin formed ready.1 (fun _ _ _ _ _ same => by simp at same) fun _ _ same => by
        simp at same)
      (fun _ _ _ _ same => by simp at same) (fun _ _ same => by simp at same) (fun _ same => by
        cases same
        refine ⟨ready.2.2, fun reserved => ?_⟩
        have unnamed : Laws.State.names request = [] := ready.1
        simp only [Laws.State.names, List.append_eq_nil_iff, Option.toList_eq_nil_iff] at unnamed
        simp [unnamed.1] at reserved) exits resumed
      (starts := fun _ same => by
        cases same
        have unnamed : Laws.State.names request = [] := ready.1
        simp only [Laws.State.names, List.append_eq_nil_iff, Option.toList_eq_nil_iff] at unnamed
        exact Laws.State.InnerStarted.none unnamed.2)
  all_goals
    refine Laws.State.signal_wellFormed formed (Laws.State.signal_queueSound formed (fun _ _ same => ?_)
        (fun _ _ _ _ same => ?_) (fun _ _ _ _ _ same => ?_)
        (fun _ _ same => ?_) (fun _ _ same => ?_))
      (Laws.State.signal_claimed formed (fun _ same => by simp at same) fun _ _ _ _ same => ?_)
      (Laws.State.signal_settled formed (fun _ same => by simp at same) (fun _ _ _ _ _ same => ?_)
        fun _ _ _ same named => ?_)
      (fun _ _ _ _ same => ?_) (fun _ _ same => ?_) (fun _ same => ?_) exits resumed <;>
    first | (simp at same; done) | (cases same; exact ready) | (cases same; exact ready _ rfl) |
      (cases same; exact ready.1) | (cases same; exact ready.2.1) | (cases same; exact ready.2.2) |
      (cases same; exact ready.1 _ rfl) | (cases same; exact ⟨resumeIssued_of ready.1, ready.2.1, ready.2.2⟩) |
      (cases same; exact ready.2.1 _ named)

/-- An Error exit's compensation queued (`State.failExit`, R-22) keeps a state well-formed: the level it re-raises from
names its owner, which `Laws.State.ExitsOwned.queued` carries to the run. -/
theorem failExit_wellFormed (le : Issue → Issue → Bool) {state : State} {level : ScopeOccurrenceId} {owner : Occurrence}
    {code : String} {message : Option String} {decided : DecidedCatch} (formed : Laws.State.WellFormed program state)
    (found : state.exitOwner? level = some owner) (catcher : decided.scope ∈ Laws.State.scopeIds state) :
    Laws.State.WellFormed program (state.failExit le level owner code message decided) := by
  obtain ⟨entry, standing, named, owns⟩ := (Laws.State.exitOwner?_some found).2
  have disarmed := Laws.State.disarm_wellFormed formed owner.id
  have kept : (state.disarm owner.id).scopes = state.scopes := by rw [Laws.State.disarm_def]
  have stands : level ∈ Laws.State.scopeIds (state.disarm owner.id) := by
    unfold Laws.State.scopeIds; rw [kept]; exact List.mem_map.mpr ⟨entry, standing, named⟩
  have cleared := Laws.State.clearAll_wellFormed (le := le) disarmed stands
  have recorded : Laws.State.ScopeIssued state decided.scope := by
    obtain ⟨entry, inside, named⟩ := List.mem_map.mp catcher
    exact named ▸ formed.issued.scopes entry inside
  have grows : Laws.State.ScopeGrows state ((state.disarm owner.id).clearInside le level) :=
    (Laws.State.ScopeGrows.of_same (by simp only [Laws.State.standingKeys, kept]) (by rw [Laws.State.disarm_def])
      (.of_eq (by rw [Laws.State.disarm_def]))).trans
      (Laws.State.clearInside_grows disarmed.distinct.scopesKeyed level [])
  rw [Laws.State.failExit_eq]
  dsimp only
  rw [Laws.State.activate_eq, Laws.State.issue_eq]
  refine queue_wellFormed (Laws.State.issue_wellFormed cleared _ fun _ same => by
    cases same; exact Laws.State.instanceOf_tabled cleared.issued _) ⟨fun next same => ?_, ?_, ?_⟩
    fun scope ⟨_, _, _, _, _, _, same⟩ => ?_
  rotate_left 3
  · cases same
    refine ⟨(grows.trans ?_).issued (named ▸ formed.issued.scopes entry standing), fun other inside same => ?_⟩
    · exact .of_same rfl rfl (Laws.State.TableGrows.insert cleared.issuer.next rfl)
    have old : other ∈ state.scopes := by
      rw [← kept]; exact (Laws.State.clearInside_shrinks _ level []).1.subset inside
    rw [formed.distinct.scopesKeyed.eq_of_id old standing (same.trans named.symm), owns]; rfl
  · cases same
    exact ⟨fun _ _ wrong => absurd wrong.symm Laws.State.complete_ne_raise,
      fun _ held => (by simp [Laws.State.suspended?_raise] at held), fun _ _ _ raised => by
        obtain ⟨-, -, rfl⟩ := Resume.raise.inj (Option.some.inj raised)
        refine (grows.trans ?_).issued recorded
        exact .of_same rfl rfl (Laws.State.TableGrows.insert cleared.issuer.next rfl)⟩
  · simp [Laws.State.Counted, Laws.State.triggerKey]
  · simp [Laws.State.LeaveIssued]

/-- A queued Error exit's compensation, taken off the queue, re-raises from a level that names its owner. -/
theorem exitsFrom_erased {state : State} (formed : Laws.State.WellFormed program state) {unit : UnitKey} {scope : ScopeOccurrenceId}
    {activity : Option ElementId} {trigger : OccurrenceName} {leave : Option OccurrenceId} {resume : Resume}
    (found : state.queuedSignals[unit]? = some (.compensate scope activity trigger leave (some resume))) :
    ∀ code message decided, resume = .raise code message decided →
      Laws.State.ExitLevel { state with queuedSignals := state.queuedSignals.erase unit } scope := fun _ _ _ same => by
  subst same
  exact (formed.exits.queued _ _ _ _ _ _ _ (Laws.State.mem_allSignals_of found)).transport (.of_same rfl rfl (.of_eq rfl))
    fun _ member => .inl member

/-- A variable command queues its write (`Laws.Step.Phases.queueWrite`). -/
theorem queueWrite_wellFormed {state : State} (formed : Laws.State.WellFormed program state) (scope : ScopeOccurrenceId)
    (writes : List (String × Value)) (writer : Writer) :
    Laws.State.WellFormed program (state.signal (.write scope writes writer)) :=
  queue_wellFormed formed trivial

/-- A micro-step's writes queue a release (`Laws.Step.Phases.queueRelease`). -/
theorem queueRelease_wellFormed {state : State} (formed : Laws.State.WellFormed program state) (occurrence : OccurrenceId) :
    Laws.State.WellFormed program (state.signal (.release occurrence)) :=
  queue_wellFormed formed trivial

/-- A variable command queues its removal (`Laws.Step.Phases.queueRemove`). -/
theorem queueRemove_wellFormed {state : State} (formed : Laws.State.WellFormed program state) (scope : ScopeOccurrenceId)
    (names : List String) (source : WriteSource) : Laws.State.WellFormed program (state.signal (.remove scope names source)) :=
  queue_wellFormed formed trivial

/-- No start Event's item waits on a settled occurrence: each holds an unbegun reservation, which stands. -/
theorem settled_unstarted {state : State} (formed : Laws.State.WellFormed program state) {id : OccurrenceId}
    (settled : Laws.State.Settled state id) : ∀ item ∈ itemList state.openItems,
      ((program.element? item.element).bind (·.start?)).isSome = true → item.id.occurrence ≠ id := fun item inside start same => by
  obtain ⟨occurrence, present, named, _⟩ := formed.owned.itemOccurrences item inside
  have unbegun := (formed.typed item inside start).1 occurrence present named
  rw [settled.2.1 occurrence present (named.trans same)] at unbegun
  cases unbegun

/-- A settled occurrence's completion, queued, keeps `WellFormed`. -/
theorem settled_wellFormed {state : State} (formed : Laws.State.WellFormed program state) {id : OccurrenceId}
    (settled : Laws.State.Settled state id) (leave : Leave) (writes : Outputs) (rule : WriteRule) :
    Laws.State.WellFormed program (state.signal (.complete id leave writes rule)) :=
  queue_wellFormed formed ⟨settled.2.2, ⟨settled.1, fun o present named staged => by
    have begun := settled.2.1 o present named
    rw [staged.1] at begun; cases begun⟩, settled_unstarted formed settled⟩

/-- A begun occurrence's completion, queued, keeps `WellFormed`. -/
theorem complete_wellFormed {state : State} (formed : Laws.State.WellFormed program state) {occurrence : Occurrence}
    (member : occurrence ∈ state.occurrences) (begun : occurrence.begun = true) (leave : Leave)
    (writes : Outputs) (rule : WriteRule) :
    Laws.State.WellFormed program (state.signal (.complete occurrence.id leave writes rule)) :=
  settled_wellFormed formed (Laws.State.begun_settled formed member begun) leave writes rule

/-- The completion of what an item of no start Event waits on, queued, keeps `WellFormed`: a start Event's item waits
alone. -/
theorem waited_wellFormed {state : State} (formed : Laws.State.WellFormed program state) {item : OpenItem}
    (member : item ∈ itemList state.openItems) (unstarted : (program.element? item.element).bind (·.start?) = none)
    (unstaged : item.site ≠ .staged) (leave : Leave) (writes : Outputs) (rule : WriteRule) :
    Laws.State.WellFormed program (state.signal (.complete item.id.occurrence leave writes rule)) :=
  have ⟨occurrence, present, named, _⟩ := formed.owned.itemOccurrences item member
  queue_wellFormed formed ⟨Laws.State.waited_unnamed formed member, ⟨named ▸ formed.issued.occurrences occurrence present,
    fun o inside same staged => unstaged (formed.stagedItems o inside staged item member same.symm).1⟩,
    fun other inside start same => by
      rw [← (formed.typed other inside start).2.1 item member same.symm, unstarted] at start
      cases start⟩

/-- A begin naming no reservation, queued in a scope occurrence that stands, keeps `WellFormed`. -/
theorem bareBegin_wellFormed {state : State} (formed : Laws.State.WellFormed program state) {request : BeginRequest}
    (bare : Laws.State.names request = []) (stands : request.scope ∈ Laws.State.scopeIds state)
    (continued : Laws.State.ContinuationIssued state request.continuation) :
    Laws.State.WellFormed program (state.signal (.begin request)) :=
  queue_wellFormed formed ⟨bare, stands, continued⟩

/-- An occurrence numbered under its element's own counter is counted under the key a compensation trigger or a
raise's thrower names. -/
theorem thrower_counted {state : State} (formed : Laws.State.WellFormed program state) {occurrence : Occurrence}
    (member : occurrence ∈ state.occurrences) (role : occurrence.role = .element) :
    Laws.State.Counted state
      { processInstanceId := state.instanceOf occurrence.scope, element := occurrence.element,
        activation := occurrence.activation, role := .element } := by
  have counted := formed.occurrencesCounted occurrence member
  unfold Laws.State.key at counted
  rw [role] at counted
  exact counted

/-- A raise from a begun occurrence that stands, at its element, scope occurrence and activation, thrown by and hosted,
if at all, by the occurrence itself, queued, keeps `WellFormed`: the occurrence is the settled host, and the origin names
it by its key, which it issued and no other occurrence holds. What it carries to offer (`offers`) names nothing. -/
theorem raiseFrom_wellFormed {state : State} (formed : Laws.State.WellFormed program state) {occurrence : Occurrence}
    (present : occurrence ∈ state.occurrences) (begun : occurrence.begun = true) (event : Raised) {host : Option OccurrenceId}
    (hosted : ∀ id, host = some id → id = occurrence.id) (patch : List (String × Value))
    (role : event.isCancel = true → occurrence.role = .element) (offers : List WriteEvent := []) :
    Laws.State.WellFormed program (state.signal (.raise event
      { element := occurrence.element, scope := occurrence.scope, activation := occurrence.activation,
        thrower := some occurrence.id, host, patch, offers })) := by
  refine queue_wellFormed formed ⟨fun _ => ?_, fun id same => ?_, fun cancel => ?_⟩
  · obtain ⟨entry, inside, entryNamed⟩ := List.mem_map.mp (formed.owned.occurrenceScopes occurrence present)
    refine ⟨entryNamed ▸ formed.issued.scopes entry inside,
      fun _ same => Option.some.inj same ▸ formed.issued.occurrences occurrence present, fun other inside named => ?_⟩
    rw [Laws.State.nodup_map_eq formed.distinct.occurrences inside present (Option.some.inj named).symm]
    exact begun
  · rw [hosted id same]
    exact Laws.State.begun_settled formed present begun
  · obtain ⟨entry, inside, entryNamed⟩ := List.mem_map.mp (formed.owned.occurrenceScopes occurrence present)
    exact ⟨entryNamed ▸ formed.issued.scopes entry inside, fun _ => thrower_counted formed present (role cancel)⟩

/-- Marking the micro-step's writes offered to carry them (`Kernel.State.carryUnoffered`) keeps `WellFormed`: the mark is
the draft's alone. -/
theorem carryUnoffered_wellFormed {state : State} (formed : Laws.State.WellFormed program state) (carried : List WriteEvent) :
    Laws.State.WellFormed program (state.carryUnoffered carried).1 := by
  rw [Laws.State.carryUnoffered_eq]
  exact Laws.State.offered_wellFormed formed _

/-- A listener's raise from a begun occurrence that stands, carrying `carried` and the writes no stage offered
(`Kernel.State.raiseCarrying`), keeps `WellFormed`. -/
theorem raiseCarrying_wellFormed {state : State} (formed : Laws.State.WellFormed program state) {occurrence : Occurrence}
    (present : occurrence ∈ state.occurrences) (begun : occurrence.begun = true) (code : String) (message : Option String)
    (carried : List WriteEvent) :
    Laws.State.WellFormed program (state.raiseCarrying (.error code message)
      { element := occurrence.element, scope := occurrence.scope, activation := occurrence.activation,
        thrower := some occurrence.id, host := some occurrence.id, offers := carried }) := by
  have marked := carryUnoffered_wellFormed formed carried
  rw [Laws.State.carryUnoffered_eq] at marked
  rw [Laws.State.raiseCarrying_eq]
  exact raiseFrom_wellFormed marked present begun _
    (fun _ same => (Option.some.inj same).symm) [] (fun cancel => by rw [Laws.State.isCancel_error] at cancel; cases cancel)
    (carried ++ state.writes.drop state.draft.offered)

/-- A business Error raised from an effect item's occurrence, carrying the writes no stage offered
(`Kernel.State.raiseCarrying`), keeps `WellFormed`: the item waits for work, so its occurrence has begun
(`Laws.State.Worked`), and the item lies in its occurrence's scope occurrence. -/
theorem effectRaise_wellFormed {state : State} (formed : Laws.State.WellFormed program state) {item : OpenItem}
    (member : item ∈ itemList state.openItems) (effect : item.kind.view.effect.isSome = true) (code : String)
    (message : Option String) (patch : List (String × Value)) {owner : Occurrence} (inside : owner ∈ state.occurrences)
    (same : owner.id = item.id.occurrence) :
    Laws.State.WellFormed program (state.raiseCarrying (.error code message)
      { element := item.element, scope := item.scope, thrower := some item.id.occurrence, host := some item.id.occurrence,
        patch := patch, activation := owner.activation }) := by
  obtain ⟨occurrence, present, named, placed⟩ := formed.owned.itemOccurrences item member
  have begun := formed.worked item member (.inl fun waits => by rw [waits.1] at effect; cases effect) occurrence present named
  have activation : owner.activation = occurrence.activation := by
    rw [Laws.State.nodup_map_eq formed.distinct.occurrences inside present (same.trans named.symm)]
  have marked := carryUnoffered_wellFormed formed []
  rw [Laws.State.carryUnoffered_eq] at marked
  rw [Laws.State.raiseCarrying_eq, activation, ← placed.1, ← placed.2, ← named]
  exact raiseFrom_wellFormed marked present begun _ (fun _ same => (Option.some.inj same).symm) patch
    (fun cancel => by rw [Laws.State.isCancel_error] at cancel; cases cancel) _

/-- Holding an occurrence keeps `WellFormed`: no clause reads the held occurrences or the Ready list. -/
theorem hold_wellFormed {state : State} (formed : Laws.State.WellFormed program state) {occurrence : Occurrence}
    (member : occurrence ∈ state.occurrences) : Laws.State.WellFormed program (state.hold occurrence) := by
  have draft : (state.putHeld occurrence).draft = state.draft := by rw [Laws.State.putHeld_eq]
  rw [Laws.Hooks.hold_eq, ← draft]
  have slotted := Laws.State.putHeld_wellFormed formed member
  exact slotted.narrow {
      scopeMap := rfl, scopeOrdinals := rfl, occurrenceMap := rfl, activations := rfl, occurrenceOrdinals := rfl,
      instances := fun _ => by apply Laws.State.instanceOf_congr <;> rfl, recorded := id, items := .refl _,
      tokens := .refl _, signals := .refl _, starts := fun _ => id, slots := .same rfl, issued := rfl, issuing := rfl, issueNext := rfl } rfl slotted.startedOnce
    (slotted.busy.frame rfl (Laws.State.busyScopes_congr rfl rfl rfl rfl rfl)) slotted.busyCompact (slotted.reach.kept rfl rfl rfl rfl rfl rfl)

/-- Keeping a held occurrence's start values keeps a state well-formed: no clause reads them (R-24). -/
theorem holdWrites_wellFormed {state : State} (formed : Laws.State.WellFormed program state) (id : OccurrenceId)
    (writes : List (String × Value)) : Laws.State.WellFormed program (state.holdWrites id writes) := by
  have held := Laws.State.holdWrites_held state id writes
  have slots := formed.covered.slots.holdWrites id writes
  have busy : (state.holdWrites id writes).busyScopes = state.busyScopes := by
    rw [Laws.State.busyScopes_eq, Laws.State.busyScopes_eq, Laws.State.keptAlive_eq, Laws.State.keptAlive_eq,
      ← Laws.State.held_eq, ← Laws.State.held_eq, held, Laws.State.holdWrites_eq]; rfl
  have reach : (state.holdWrites id writes).reachEntries = state.reachEntries := by
    rw [Laws.State.reachEntries_eq, Laws.State.reachEntries_eq, held, Laws.State.holdWrites_eq]; rfl
  rw [Laws.State.holdWrites_eq] at busy reach ⊢
  exact Laws.State.slots_wellFormed formed ⟨formed.settled.parked, formed.settled.bodies, formed.settled.resumed,
    formed.settled.queued, formed.settled.placed, formed.settled.coherent, formed.settled.runsPlaced,
    formed.settled.raised, formed.settled.apart⟩ (formed.busy.frame rfl busy) formed.busyCompact (formed.reach.frame rfl reach)
    formed.holders formed.registryCompact formed.retainedIn formed.resumes formed.triggers formed.owned.parkedScopes formed.parkedTargets
    formed.parkedArrived formed.parkedIndexed slots

/-- The scope occurrence an occurrence runs in stands. -/
theorem housed_of {state : State} (formed : Laws.State.WellFormed program state) {occurrence : Occurrence}
    (member : occurrence ∈ state.occurrences) : ∃ entry ∈ state.scopes, entry.id = occurrence.scope :=
  List.mem_map.mp (formed.owned.occurrenceScopes occurrence member)

/-- The occurrence that owns a scope occurrence is begun. -/
theorem owner_begun {state : State} (formed : Laws.State.WellFormed program state) {scope : ScopeOccurrence}
    {occurrence : Occurrence} (member : scope ∈ state.scopes) (owned : occurrence ∈ state.occurrences)
    (link : scope.occurrence = some occurrence.id) : occurrence.begun = true := by
  obtain ⟨found, inside, named, begunFlag⟩ := formed.owned.scopeOwners scope member _ link
  rw [Laws.State.nodup_map_eq formed.distinct.occurrences inside owned named] at begunFlag
  exact begunFlag

/-- A begun occurrence is settled: it completes no reservation a queued begin names. -/
theorem begun_settled {state : State} (formed : Laws.State.WellFormed program state) {occurrence : Occurrence}
    (member : occurrence ∈ state.occurrences) (begun : occurrence.begun = true) :
    Laws.State.Settled state occurrence.id :=
  ⟨formed.issued.occurrences occurrence member, fun found inside same => by
    rw [Laws.State.nodup_map_eq formed.distinct.occurrences inside member same]
    exact begun, Laws.State.begun_unnamed formed member begun⟩

/-- A fired item's scope occurrence stands, and so does its host, if any, begun there. -/
theorem fired_hangs {state : State} (formed : Laws.State.WellFormed program state) {item : OpenItem}
    (member : item ∈ itemList state.openItems) : ∀ id, item.site.host? = some id → ∃ occurrence ∈ (state.closeItem item.id).occurrences,
      occurrence.id = id ∧ occurrence.begun = true ∧ occurrence.scope = item.scope := by
  rw [Laws.State.closeItem_eq]
  exact fun id hung => formed.owned.attachments item member id (by rwa [Laws.State.openItem_attachedTo_def])

/-- What a fired item waited on, completed, keeps `WellFormed` (`Laws.State.Fired`). -/
theorem fired_complete {state : State} (formed : Laws.State.WellFormed program state) {item : OpenItem}
    (fired : Laws.State.Fired program state item) (unstaged : item.site ≠ .staged) (leave : Leave)
    (writes : Outputs) (rule : WriteRule) :
    Laws.State.WellFormed program (state.signal (.complete item.id.occurrence leave writes rule)) :=
  queue_wellFormed formed ⟨fired.2.2.1, ⟨fired.2.1, fired.2.2.2.2.2.1 unstaged⟩, fired.2.2.2.1⟩

/-- A fired start Event's Event Sub-Process, begun with its reservation in the item's scope occurrence, keeps
`WellFormed`. -/
theorem fired_begin {state : State} (formed : Laws.State.WellFormed program state) {item : OpenItem}
    (fired : Laws.State.Fired program state item) (site : item.site = .start) (start : ((program.element? item.element).bind (·.start?)).isSome = true)
    (element : ElementId) (writes : List (String × Value)) {locals : List (String × Value)}
    (under : Laws.State.StartsUnder program item.element element) : Laws.State.WellFormed program
      (state.signal (.begin { element, scope := item.scope, writes, inner := some item.id.occurrence, locals })) :=
  have ⟨beginnable, unclaimed, placed⟩ := fired.2.2.2.2.1 site start
  Laws.State.signal_named_wellFormed formed fired.1 (by simp [Laws.State.names])
    (fun id named => by
      simp only [Laws.State.names, Option.toList, List.nil_append, List.mem_singleton] at named
      subst named
      exact ⟨beginnable.1, unclaimed⟩)
    (fun id named found inside same => by
      simp only [Option.toList, List.mem_singleton] at named
      exact (placed found inside (same.trans named)).1)
    (fun id named found inside same => by
      simp only [Option.toList, List.mem_singleton] at named
      rw [(placed found inside (same.trans named)).2]
      exact ⟨rfl, under⟩)
    (fun id named => by
      simp only [Laws.State.names, Option.toList, List.nil_append, List.mem_singleton] at named
      subst named
      exact beginnable.fits _) ⟨.flow, fun _ => .flow⟩
    (Laws.State.signal_queueSound formed
      (fun _ _ same => by simp at same) (fun _ _ _ _ same => by simp at same)
      (fun _ _ _ _ _ same => by simp at same) (fun _ _ same => by simp at same) (fun _ _ same => by simp at same))
    (fun _ _ _ _ same => by simp at same) (fun _ _ _ _ _ same => by simp at same) fun _ _ same => by simp at same

/-- A staged instance's release (R-01), its job's item closed and the begin of its reservation queued as its input's first
work, keeps `WellFormed`: the item is its reservation's only one (`Laws.State.StagedItems`), so nothing waits on the
reservation once it is closed; nothing hangs on it, since a host is begun; no completion is queued for it
(`Laws.State.QueueSound.completes`) and no slot completes it, since what a slot completes has begun; and its body was
issued before the input, so the commit renames nothing it names (`Laws.State.continuation_committed`). -/
theorem released_wellFormed {state : State} (formed : Laws.State.WellFormed program state) {item : OpenItem}
    (member : item ∈ itemList state.openItems) (site : item.site = .staged) {held : Occurrence}
    (present : held ∈ state.occurrences) (named : held.id = item.id.occurrence) (first : Laws.State.InputStart state) :
    Laws.State.WellFormed program ((state.closeItem item.id).signal (.begin
      { element := item.element, scope := item.scope, continuation := held.continuation, reserved := some held.id })) := by
  obtain ⟨closedFormed, fired⟩ := Laws.State.closeItem_fired formed member
  have fits := (formed.sited item member).2.2.2
  rw [site] at fits
  obtain ⟨job, kind, phase⟩ := fits
  obtain ⟨unbegun, -, stands⟩ := (formed.sited item member).2.1 job (by rw [kind, Laws.State.job_view]) held present named
  obtain ⟨(role : held.role = .element), into, -⟩ := Laws.State.stands_staged.mp (phase ▸ stands)
  obtain ⟨body, continues⟩ := Continuation.body?_isSome.mp into
  have stagedHeld : Laws.State.StagedInstance held := ⟨unbegun, role, body, continues⟩
  obtain ⟨waited, waitedIn, waitedNamed, ⟨element, placed⟩⟩ := formed.owned.itemOccurrences item member
  have atHeld : ∀ found ∈ state.occurrences, found.id = held.id → found = held := fun found inside same =>
    Laws.State.nodup_map_eq formed.distinct.occurrences inside present same
  have heldScope : held.scope = item.scope := by
    rw [← atHeld waited waitedIn (waitedNamed.trans named.symm)]; exact placed
  have heldElement : held.element = item.element := by
    rw [← atHeld waited waitedIn (waitedNamed.trans named.symm)]; exact element
  have occurrences : (state.closeItem item.id).occurrences = state.occurrences := by
    rw [Laws.State.closeItem_eq]
  have closed : ∀ other ∈ itemList (state.closeItem item.id).openItems, other ∈ itemList state.openItems ∧ other ≠ item :=
    fun other inside => by
      rw [Laws.State.closeItem_eq] at inside
      have ⟨old, differ⟩ := (Laws.State.mem_itemList_erase formed.distinct.items).mp inside
      exact ⟨old, fun same => differ (same ▸ rfl)⟩
  refine Laws.State.signal_named_wellFormed closedFormed fired.1 (by simp [Laws.State.names])
    (fun id inside => ?_) (by simp [Laws.State.InnerPlaced]) (Laws.State.InnerStarted.none rfl)
    (fun id inside found present same _ => by
      simp only [Laws.State.names, Option.toList, List.mem_singleton, List.append_nil] at inside
      subst inside
      rw [occurrences] at present
      obtain rfl := atHeld found present same
      exact ⟨rfl, heldElement.symm, rfl⟩)
    ⟨closedFormed.covered.continuations held (occurrences ▸ present), fun _ =>
      Laws.State.continuation_committed first.2.2.2.2.2 (formed.covered.continuations held present)⟩
    (Laws.State.signal_queueSound closedFormed
      (fun _ _ same => by simp at same) (fun _ _ _ _ same => by simp at same)
      (fun _ _ _ _ _ same => by simp at same) (fun _ _ same => by simp at same) (fun _ _ same => by simp at same))
    (fun _ _ _ _ same => by simp at same) (fun _ _ _ _ _ same => by simp at same) fun _ _ same => by simp at same
  simp only [Laws.State.names, Option.toList, List.mem_singleton, List.append_nil] at inside
  subst inside
  refine ⟨⟨named ▸ fired.2.1, fun found inside same => ?_⟩, ⟨named ▸ fired.2.2.1, fun leave writes rule queued => ?_, ?_⟩⟩
  · rw [occurrences] at inside
    obtain rfl := atHeld found inside same
    refine ⟨unbegun, fun other kept => ⟨fun same => ?_, fun hung => ?_⟩, fun _ => by rw [heldScope], ?_⟩
    · obtain ⟨old, differ⟩ := closed other kept
      exact differ ((formed.stagedItems found inside stagedHeld item member named.symm).2 other old same)
    · obtain ⟨host, hostIn, hostNamed, ⟨hostBegun, _⟩⟩ :=
        formed.owned.attachments other (closed other kept).1 found.id hung
      rw [atHeld host hostIn hostNamed, unbegun] at hostBegun
      cases hostBegun
    · simp [role]
  · exact (closedFormed.queue.completes held.id leave writes rule queued).2 held (occurrences ▸ present) rfl stagedHeld
  · intro completes
    have settled : Laws.State.Settled (state.closeItem item.id) held.id := by
      rcases completes with ⟨parked, inParked, same⟩ | ⟨run, inRuns, same⟩ | ⟨run, inRuns, leave, resume⟩ |
        ⟨scope, activity, trigger, ⟨leave, resume, queued⟩⟩ | ⟨raised, origin, queued, host⟩
      · exact same ▸ closedFormed.settled.parked parked inParked
      · exact same ▸ closedFormed.settled.bodies run inRuns
      · exact closedFormed.settled.resumed run inRuns _ leave resume
      · exact closedFormed.settled.queued scope activity trigger leave _ resume queued
      · exact closedFormed.settled.raised raised origin _ queued host
    have begun := settled.2.1 held (occurrences ▸ present) rfl
    rw [unbegun] at begun
    cases begun

end Kernel.Proofs.Step
