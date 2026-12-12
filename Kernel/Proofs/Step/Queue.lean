module

public import Kernel.Laws.State.Fire
public import Kernel.Laws.Hooks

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

/-- What queuing `signal` asks of a well-formed state `s`: an arming names issued identities and a host begun in the
scope occurrence it names, a begin names no reservation and a scope occurrence that stands (one that names a reservation
goes through `Laws.State.signal_named_wellFormed`) and continues as issued, a completion completes an issued occurrence, no reservation a
queued begin names and none a start Event's item of `program` waits on, an instance end records a failure exactly when
it fails, a compensation may end as it asks, a raise names an origin it finds (`Laws.State.Raisable`) and a settled
host, and a firing names a key whose open item waits for it (`Laws.State.FireSound`). -/
def Queueable (program : Program) (s : State) : Signal → Prop
  | .arm host element scope => Laws.State.OccurrenceIssued s host ∧ Laws.State.ScopeIssued s scope ∧
    ∀ occurrence ∈ s.occurrences, occurrence.id = host →
      occurrence.begun = true ∧ occurrence.scope = scope ∧ occurrence.element = element
  | .armScope scope => Laws.State.ScopeIssued s scope
  | .armGateway occurrence gateway scope => Laws.State.OccurrenceIssued s occurrence ∧ Laws.State.ScopeIssued s scope ∧
    ∀ found ∈ s.occurrences, found.id = occurrence → found.begun = true ∧ found.scope = scope ∧ found.element = gateway
  | .begin request => Laws.State.names request = [] ∧ request.scope ∈ Laws.State.scopeIds s ∧
    Laws.State.ContinuationIssued s request.continuation
  | .complete id _ _ _ => (∀ request, Laws.State.Queued s request → id ∉ Laws.State.names request) ∧
    (Laws.State.OccurrenceIssued s id ∧ ∀ o ∈ s.occurrences, o.id = id → ¬ Laws.State.StagedInstance o) ∧
    ∀ item ∈ itemList s.openItems, ((program.element? item.element).bind (·.start?)).isSome = true → item.id.occurrence ≠ id
  | .endInstance status failure => failure.isSome = true ↔ status = .failed
  | .compensate scope _ trigger leave resume => (∀ next, resume = some next → Laws.State.Resumable s scope next) ∧
      Laws.State.Counted s (Laws.State.triggerKey trigger) ∧ Laws.State.LeaveIssued s leave
  | .raise raised origin => Laws.State.Raisable program s origin ∧
      (∀ host, origin.host = some host → Laws.State.Settled s host) ∧ Laws.State.CancelCounted s raised origin
  | .write _ _ _ => True
  | .remove _ _ => True
  | .occur _ _ _ _ _ => True
  | .cancel _ => True
  | .fire id fired => Laws.State.FireSound s id fired ∧ ∀ at_, fired ≠ .timer at_
  | .compensationFailed _ _ _ _ => True
  | .compensationReady _ _ _ => True
  | .release _ => True

/-- A compensation that may end as it asks resumes where an issued scope occurrence holds it. -/
theorem resumeIssued_of {s : State} {scope : ScopeOccurrenceId} {resume : Option Resume}
    (ready : ∀ next, resume = some next → Laws.State.Resumable s scope next) : Laws.State.ResumeIssued s resume :=
  fun waiting held => by
    cases resumed : resume with
    | none => simp [resumed] at held
    | some next => rw [resumed] at held; exact (ready next resumed).2.2 waiting held

/-- An open item may be fired by what it waits for: its fresh key stays tabled (`ItemIssued`), and keys are distinct,
so the only open item under its key is itself. -/
theorem fireSound_of_open {state : State} (formed : Laws.State.WellFormed program state) {item : OpenItem}
    {fired : Fired} (member : item ∈ itemList state.openItems) (fits : Laws.State.FiredFits fired item.kind) :
    Laws.State.FireSound state item.id fired :=
  ⟨(formed.issued.items item member).2.2, fun other inside same => by
    rw [formed.distinct.items.eq_of_id inside member same]
    exact fits⟩

/-- Queuing a signal a well-formed state is ready for keeps it well-formed. -/
theorem queue_wellFormed {state : State} (formed : Laws.State.WellFormed program state) {signal : Signal}
    (ready : Queueable program state signal) : Laws.State.WellFormed program (state.signal signal) := by
  cases signal
  case begin request =>
    exact Laws.State.signal_wellFormed formed (Laws.State.signal_queueSound formed (fun _ _ _ same => by simp at same)
        (fun _ same => by simp at same) (fun _ _ _ same => by simp at same) (fun _ _ same => by simp at same)
        (fun _ _ _ _ same => by simp at same) (fun _ _ _ _ _ same => by simp at same) (fun _ _ same => by simp at same)
        (fun _ _ same => by simp at same))
      (Laws.State.signal_claimed_begin formed ready.1 ready.2.1 fun _ _ _ _ same => by simp at same)
      (Laws.State.signal_settled_begin formed ready.1 (fun _ _ _ _ _ same => by simp at same) fun _ _ same => by
        simp at same)
      (fun _ _ _ _ same => by simp at same) (fun _ _ same => by simp at same) fun _ same => by
        cases same
        refine ⟨ready.2.2, fun reserved => ?_⟩
        have unnamed : Laws.State.names request = [] := ready.1
        simp only [Laws.State.names, List.append_eq_nil_iff, Option.toList_eq_nil_iff] at unnamed
        simp [unnamed.1] at reserved
  all_goals
    refine Laws.State.signal_wellFormed formed (Laws.State.signal_queueSound formed (fun _ _ _ same => ?_)
        (fun _ same => ?_) (fun _ _ _ same => ?_) (fun _ _ same => ?_) (fun _ _ _ _ same => ?_) (fun _ _ _ _ _ same => ?_)
        (fun _ _ same => ?_) (fun _ _ same => ?_))
      (Laws.State.signal_claimed formed (fun _ same => by simp at same) fun _ _ _ _ same => ?_)
      (Laws.State.signal_settled formed (fun _ same => by simp at same) (fun _ _ _ _ _ same => ?_)
        fun _ _ _ same named => ?_)
      (fun _ _ _ _ same => ?_) (fun _ _ same => ?_) (fun _ same => ?_) <;>
    first | (simp at same; done) | (cases same; exact ready) | (cases same; exact ready _ rfl) |
      (cases same; exact ready.1) | (cases same; exact ready.2.1) | (cases same; exact ready.2.2) |
      (cases same; exact ready.1 _ rfl) | (cases same; exact ⟨resumeIssued_of ready.1, ready.2.1, ready.2.2⟩) |
      (cases same; exact ready.2.1 _ named)

/-- A variable command queues its write (`Laws.Step.Phases.queueWrite`). -/
theorem queueWrite_wellFormed {state : State} (formed : Laws.State.WellFormed program state) (scope : ScopeOccurrenceId)
    (writes : List (String × Value)) (rule : WriteRule) :
    Laws.State.WellFormed program (state.signal (.write scope writes rule)) :=
  queue_wellFormed formed trivial

/-- A micro-step's writes queue a release (`Laws.Step.Phases.queueRelease`). -/
theorem queueRelease_wellFormed {state : State} (formed : Laws.State.WellFormed program state) (occurrence : OccurrenceId) :
    Laws.State.WellFormed program (state.signal (.release occurrence)) :=
  queue_wellFormed formed trivial

/-- A variable command queues its removal (`Laws.Step.Phases.queueRemove`). -/
theorem queueRemove_wellFormed {state : State} (formed : Laws.State.WellFormed program state) (scope : ScopeOccurrenceId)
    (names : List String) : Laws.State.WellFormed program (state.signal (.remove scope names)) :=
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
    (settled : Laws.State.Settled state id) (leave : Leave) (writes : List (String × Value)) (rule : WriteRule) :
    Laws.State.WellFormed program (state.signal (.complete id leave writes rule)) :=
  queue_wellFormed formed ⟨settled.2.2, ⟨settled.1, fun o present named staged => by
    have begun := settled.2.1 o present named
    rw [staged.1] at begun; cases begun⟩, settled_unstarted formed settled⟩

/-- A begun occurrence's completion, queued, keeps `WellFormed`. -/
theorem complete_wellFormed {state : State} (formed : Laws.State.WellFormed program state) {occurrence : Occurrence}
    (member : occurrence ∈ state.occurrences) (begun : occurrence.begun = true) (leave : Leave)
    (writes : List (String × Value)) (rule : WriteRule) :
    Laws.State.WellFormed program (state.signal (.complete occurrence.id leave writes rule)) :=
  settled_wellFormed formed (Laws.State.begun_settled formed member begun) leave writes rule

/-- The completion of what an item of no start Event waits on, queued, keeps `WellFormed`: a start Event's item waits
alone. -/
theorem waited_wellFormed {state : State} (formed : Laws.State.WellFormed program state) {item : OpenItem}
    (member : item ∈ itemList state.openItems) (unstarted : (program.element? item.element).bind (·.start?) = none)
    (unstaged : item.site ≠ .staged) (leave : Leave) (writes : List (String × Value)) (rule : WriteRule) :
    Laws.State.WellFormed program (state.signal (.complete item.id.occurrence leave writes rule)) :=
  have ⟨occurrence, present, named, _⟩ := formed.owned.itemOccurrences item member
  queue_wellFormed formed ⟨Laws.State.waited_unnamed formed member, ⟨named ▸ formed.issued.occurrences occurrence present,
    fun o inside same staged => unstaged (formed.stagedItems o inside staged item member same.symm).1⟩,
    fun other inside start same => by
      rw [← (formed.typed other inside start).2.1 item member same.symm, unstarted] at start
      cases start⟩

/-- A begun occurrence's arming, queued in its own scope occurrence, keeps `WellFormed`. -/
theorem queueArm_wellFormed {state : State} (formed : Laws.State.WellFormed program state) {occurrence : Occurrence}
    (member : occurrence ∈ state.occurrences) (begun : occurrence.begun = true) {element : ElementId}
    (armed : element = occurrence.element) :
    Laws.State.WellFormed program (state.signal (.arm occurrence.id element occurrence.scope)) :=
  have scopeBelow : Laws.State.ScopeIssued state occurrence.scope := by
    obtain ⟨entry, inside, named⟩ := List.mem_map.mp (formed.owned.occurrenceScopes occurrence member)
    exact named ▸ formed.issued.scopes entry inside
  queue_wellFormed formed ⟨formed.issued.occurrences occurrence member, scopeBelow, fun found inside named => by
    rw [Laws.State.nodup_map_eq formed.distinct.occurrences inside member named]
    exact ⟨begun, rfl, armed.symm⟩⟩

/-- The arming of a standing scope occurrence's Event Sub-Processes, queued, keeps `WellFormed`. -/
theorem armScope_wellFormed {state : State} (formed : Laws.State.WellFormed program state) {scope : ScopeOccurrenceId}
    (stands : ∃ entry ∈ state.scopes, entry.id = scope) : Laws.State.WellFormed program (state.signal (.armScope scope)) :=
  have ⟨entry, inside, named⟩ := stands
  queue_wellFormed formed (named ▸ formed.issued.scopes entry inside)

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
it by its key, which it issued and no other occurrence holds. -/
theorem raiseFrom_wellFormed {state : State} (formed : Laws.State.WellFormed program state) {occurrence : Occurrence}
    (present : occurrence ∈ state.occurrences) (begun : occurrence.begun = true) (event : Raised) {host : Option OccurrenceId}
    (hosted : ∀ id, host = some id → id = occurrence.id) (patch : List (String × Value))
    (role : event.isCancel = true → occurrence.role = .element) :
    Laws.State.WellFormed program (state.signal (.raise event
      { element := occurrence.element, scope := occurrence.scope, activation := occurrence.activation,
        thrower := occurrence.id, host, patch })) := by
  refine queue_wellFormed formed ⟨fun _ => ?_, fun id same => ?_, fun cancel => ?_⟩
  · obtain ⟨entry, inside, entryNamed⟩ := List.mem_map.mp (formed.owned.occurrenceScopes occurrence present)
    refine ⟨entryNamed ▸ formed.issued.scopes entry inside, formed.issued.occurrences occurrence present,
      fun other inside named => ?_⟩
    rw [Laws.State.nodup_map_eq formed.distinct.occurrences inside present named]
    exact begun
  · rw [hosted id same]
    exact Laws.State.begun_settled formed present begun
  · obtain ⟨entry, inside, entryNamed⟩ := List.mem_map.mp (formed.owned.occurrenceScopes occurrence present)
    exact ⟨entryNamed ▸ formed.issued.scopes entry inside, fun _ => thrower_counted formed present (role cancel)⟩

/-- A business Error raised from an effect item's occurrence, queued, keeps `WellFormed`: the item waits for work, so its
occurrence has begun (`Laws.State.Worked`), and the item lies in its occurrence's scope occurrence. -/
theorem effectRaise_wellFormed {state : State} (formed : Laws.State.WellFormed program state) {item : OpenItem}
    (member : item ∈ itemList state.openItems) (effect : item.kind.view.effect.isSome = true) (event : Raised)
    (uncancelled : event.isCancel = false)
    (patch : List (String × Value)) {owner : Occurrence} (found : state.occurrence? item.id.occurrence = some owner) :
    Laws.State.WellFormed program (state.signal (.raise event
      { element := item.element, scope := item.scope, thrower := item.id.occurrence, host := some item.id.occurrence,
        patch := patch, activation := owner.activation })) := by
  obtain ⟨occurrence, present, named, placed⟩ := formed.owned.itemOccurrences item member
  have begun := formed.worked item member (fun waits => by rw [waits.1] at effect; cases effect) occurrence present named
  have activation : owner.activation = occurrence.activation := by
    obtain ⟨inside, same⟩ := Laws.State.occurrence?_some found
    rw [Laws.State.nodup_map_eq formed.distinct.occurrences inside present (same.trans named.symm)]
  rw [activation, ← placed.1, ← placed.2, ← named]
  exact raiseFrom_wellFormed formed present begun event (fun _ same => (Option.some.inj same).symm) patch
    fun cancel => by rw [uncancelled] at cancel; cases cancel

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
    (slotted.busy.frame rfl (Laws.State.busyScopes_congr rfl rfl rfl rfl rfl)) (slotted.reach.kept rfl rfl rfl rfl rfl rfl)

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

/-- What a fired item waited on, completed, keeps `WellFormed` (`Laws.State.Fired`). -/
theorem fired_complete {state : State} (formed : Laws.State.WellFormed program state) {item : OpenItem}
    (fired : Laws.State.Fired program state item) (unstaged : item.site ≠ .staged) (leave : Leave)
    (writes : List (String × Value)) (rule : WriteRule) :
    Laws.State.WellFormed program (state.signal (.complete item.id.occurrence leave writes rule)) :=
  queue_wellFormed formed ⟨fired.2.2.1, ⟨fired.2.1, fired.2.2.2.2.2 unstaged⟩, fired.2.2.2.1⟩

/-- A fired start Event's Event Sub-Process, begun with its reservation in the item's scope occurrence, keeps
`WellFormed`. -/
theorem fired_begin {state : State} (formed : Laws.State.WellFormed program state) {item : OpenItem}
    (fired : Laws.State.Fired program state item) (start : ((program.element? item.element).bind (·.start?)).isSome = true)
    (element : ElementId) (writes : List (String × Value)) : Laws.State.WellFormed program
      (state.signal (.begin { element, scope := item.scope, writes, inner := some item.id.occurrence })) :=
  have ⟨beginnable, unclaimed, placed⟩ := fired.2.2.2.2.1 start
  Laws.State.signal_named_wellFormed formed fired.1 (by simp [Laws.State.names])
    (fun id named => by
      simp only [Laws.State.names, Option.toList, List.nil_append, List.mem_singleton] at named
      subst named
      exact ⟨beginnable.1, unclaimed⟩)
    (fun id named found inside same => by
      simp only [Option.toList, List.mem_singleton] at named
      exact placed found inside (same.trans named))
    (fun id named => by
      simp only [Laws.State.names, Option.toList, List.nil_append, List.mem_singleton] at named
      subst named
      exact beginnable.fits _) ⟨.flow, fun _ => .flow⟩
    (Laws.State.signal_queueSound formed (fun _ _ _ same => by simp at same) (fun _ same => by simp at same)
      (fun _ _ _ same => by simp at same) (fun _ _ same => by simp at same) (fun _ _ _ _ same => by simp at same)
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
  obtain ⟨unbegun, -, -, ⟨-, staged⟩⟩ := (formed.sited item member).2.1 job (by rw [kind, Laws.State.job_view]) held present
    named
  obtain ⟨role, body, continues⟩ := staged phase
  have stagedHeld : Laws.State.StagedInstance held := ⟨unbegun, body, continues⟩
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
    (fun id inside => ?_) (by simp [Laws.State.InnerPlaced])
    (fun id inside found present same _ => by
      simp only [Laws.State.names, Option.toList, List.mem_singleton, List.append_nil] at inside
      subst inside
      rw [occurrences] at present
      obtain rfl := atHeld found present same
      exact ⟨rfl, heldElement.symm, rfl⟩)
    ⟨closedFormed.covered.continuations held (occurrences ▸ present), fun _ =>
      Laws.State.continuation_committed first.2.2.2.2.2 (formed.covered.continuations held present)⟩
    (Laws.State.signal_queueSound closedFormed (fun _ _ _ same => by simp at same) (fun _ same => by simp at same)
      (fun _ _ _ same => by simp at same) (fun _ _ same => by simp at same) (fun _ _ _ _ same => by simp at same)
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
    · rw [role]; nofun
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
