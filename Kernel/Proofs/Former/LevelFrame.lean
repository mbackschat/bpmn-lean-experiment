module

public import Kernel.Proofs.Former.LevelSteps

/-! # Proofs: the former lanes, the level lane across the state operations

What the state operations the hooks apply keep of the level lane (`Kernel.Proofs.Former.LevelLane`): every removal, a
scope occurrence entered for whom `Laws.Flow.EntrySource` says, a Call's entry of its called root, and work queued, runs
stored and tokens emitted that lie as the lane reads them, which their producers owe. Then the commit's renaming
(`orderJournal_levelLane`) and a start's fresh instance. Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Proofs.Former

open Kernel
open Kernel.Laws.State (WellFormed scopeIds ilParent Queued Within StrictlyWithin)

variable {program : Program} {s t : State} {le : Issue → Issue → Bool}

/-! ## Removals -/

/-- Leaving a standing scope occurrence keeps the lane. -/
theorem LevelLane.left {scope : ScopeOccurrenceId} (formed : WellFormed program s) (lane : LevelLane program s)
    (present : scope ∈ scopeIds s) : LevelLane program (s.leaveScope le scope) := by
  have left := Laws.State.leaveScope_left (le := le) formed present
  exact lane.shrink (fun entry inside => ((left.scopes entry).mp inside).1)
    (fun entry inside o member owned => (left.occurrences o).mpr ⟨member, fun within =>
      have ⟨old, outside⟩ := (left.scopes entry).mp inside
      outside (.parent entry o.scope scope old (formed.ownedBelow entry old o member owned) within)⟩)
    (fun o inside => ((left.occurrences o).mp inside).1) left.slots.bodies
    (fun token inside => ((left.tokens token).mp inside).1) fun _ inside => left.signals ▸ inside

/-- Clearing a standing scope occurrence keeps the lane. -/
theorem LevelLane.cleared {scope : ScopeOccurrenceId} {keep : List OccurrenceId} (formed : WellFormed program s)
    (lane : LevelLane program s) (present : scope ∈ scopeIds s) : LevelLane program (s.clearInside le scope keep) := by
  have cleared := Laws.State.clearInside_cleared (le := le) formed present keep
  exact lane.shrink (fun entry inside => ((cleared.scopes entry).mp inside).1)
    (fun entry inside o member owned => (cleared.occurrences o).mpr ⟨member, .inl fun within =>
      have ⟨old, outside⟩ := (cleared.scopes entry).mp inside
      have link := formed.ownedBelow entry old o member owned
      outside ⟨.parent entry o.scope scope old link within, fun same =>
        Laws.State.parent_not_within formed old link (same ▸ within)⟩⟩)
    (fun o inside => ((cleared.occurrences o).mp inside).1) cleared.slots.bodies
    (fun token inside => ((cleared.tokens token).mp inside).1) fun _ inside => cleared.signals ▸ inside

/-- Disarming a host keeps the lane: it drops reservations only. -/
theorem LevelLane.disarmed (formed : WellFormed program s) (lane : LevelLane program s) (host : OccurrenceId) :
    LevelLane program (s.disarm host) := by
  have after := Laws.State.disarm_wellFormed formed host
  have within := fun o (inside : o ∈ (s.disarm host).occurrences) => (Laws.State.disarm_occurrences s host).subset inside
  refine lane.shrink ?_ (fun entry inside o member owned => ?_) within ?_ ?_ ?_
  case refine_2 =>
    obtain ⟨own, stands, id, -⟩ := after.owned.scopeOwners entry inside o.id owned
    exact Laws.State.nodup_map_eq formed.distinct.occurrences (within own stands) member id ▸ stands
  all_goals rw [Laws.State.disarm_def]; exact fun _ inside => inside

/-- Dropping a record that owns no scope occurrence keeps the lane. -/
theorem LevelLane.withoutRecord (lane : LevelLane program s) (id : OccurrenceId)
    (keyed : Laws.State.OccurrencesKeyed s.occurrenceMap) (unowned : ∀ entry ∈ s.scopes, entry.occurrence ≠ some id) :
    LevelLane program (State.withoutRecord s id) := by
  have fewer := (Laws.State.withoutRecord_occurrences_sublist s id).subset
  have under : ∀ scope, Under s (State.withoutRecord s id) scope := fun _ _ inside _ => by
    rw [Laws.State.withoutRecord_eq] at inside; exact inside
  refine lane.carry (lane.split.shrink (fun _ inside => under _ _ inside rfl) fun entry inside owner owned o member same =>
      ⟨o, ?_, same, rfl⟩) (fun _ _ => under _) (fun run inside => .inl ⟨by rw [Laws.State.withoutRecord_eq] at inside; exact inside, under _⟩)
    (fun _ inside => .inl (fewer inside)) (fun _ inside => .inl (by rw [Laws.State.withoutRecord_eq] at inside; exact inside))
    (fun _ inside => .inl (by rw [Laws.State.withoutRecord_eq] at inside; exact inside)) (fun _ _ _ _ => under _) (fun _ _ => under _)
    (fun _ _ _ _ _ _ _ => under _) fun _ _ _ => under _
  have other : o.id ≠ id := fun named => unowned entry (under _ _ inside rfl) (by rw [owned, ← same, named])
  rw [Laws.State.withoutRecord_eq, Laws.State.occurrences_eq]
  rw [Laws.State.occurrences_eq, Laws.State.mem_occurrenceList_keyed keyed] at member
  refine Laws.State.mem_occurrenceList.mpr ⟨o.id, ?_⟩
  rw [Std.ExtTreeMap.getElem?_erase, ite_eq_right fun (equal : compare id o.id = .eq) =>
    other (Std.LawfulEqCmp.eq_of_compare equal).symm]
  exact member

/-- A change of nothing the lane reads keeps it. -/
theorem LevelLane.requeued (lane : LevelLane program s) (scopes : t.scopeMap = s.scopeMap)
    (occurrences : t.occurrenceMap = s.occurrenceMap) (slots : t.slots = s.slots)
    (tokens : Laws.State.allQueuedTokens t = Laws.State.allQueuedTokens s)
    (signals : Laws.State.allSignals t = Laws.State.allSignals s) : LevelLane program t := by
  have scopes := Laws.State.scopes_congr scopes
  have occurrences := Laws.State.occurrences_congr occurrences
  exact lane.shrink (fun _ inside => scopes ▸ inside) (fun _ _ _ member _ => occurrences ▸ member)
    (fun _ inside => occurrences ▸ inside) (fun _ inside => slots ▸ inside) (fun _ inside => tokens ▸ inside)
    fun _ inside => signals ▸ inside

/-- **Removing an occurrence** keeps the lane: it leaves the scope occurrences it owns, then drops its record. -/
theorem LevelLane.removed (formed : WellFormed program s) (lane : LevelLane program s) (id : OccurrenceId) :
    LevelLane program (s.removeOccurrence le id) :=
  Laws.State.removeOccurrence_kept (le := le) (P := LevelLane program) formed
    (fun _ entry formed member _ kept => kept.left formed (List.mem_map.mpr ⟨entry, member, rfl⟩))
    (fun _ _ aligned kept => by
      obtain ⟨_, perm, rfl⟩ := aligned
      exact kept.requeued rfl rfl rfl rfl rfl)
    (fun _ keyed unowned kept => kept.withoutRecord id keyed unowned) lane

/-- **Cancelling an occurrence** keeps the lane: its items withdrawn, its record removed and its end journalled. -/
theorem LevelLane.cancelled (formed : WellFormed program s) (lane : LevelLane program s) (id : OccurrenceId) :
    LevelLane program (s.cancelOccurrence le id) := by
  cases found : s.occurrence? id with
  | none => rw [Laws.State.cancelOccurrence_absent found]; exact lane
  | some occurrence =>
    obtain ⟨ended, cancelled, cancels⟩ := Laws.State.cancelOccurrence_some (le := le) found
    rw [cancels]
    have closed := Laws.State.closeOwnItems_wellFormed formed id
    have disarmed := Laws.State.disarm_wellFormed closed id
    have withdrawn := (Laws.State.withdrawAll (((s.closeOwnItems id).disarm id).scopes.filter (·.occurrence == some id)) _
      disarmed).1
    rw [← Laws.State.withdrawOccurrence_eq formed.owners] at withdrawn
    have closedLane : LevelLane program (s.closeOwnItems id) := by
      rw [Laws.State.closeOwnItems_def]; exact lane.requeued rfl rfl rfl rfl rfl
    have disarmedLane := closedLane.disarmed closed id
    have kept : LevelLane program (s.withdrawOccurrence id) := by
      rw [Laws.State.withdrawOccurrence_eq formed.owners]
      have all : ∀ (scopes : List ScopeOccurrence) (u : State), LevelLane program u →
          LevelLane program (scopes.foldl (fun t entry => t.withdrawInside entry.id) u) := by
        intro scopes
        induction scopes with
        | nil => exact fun _ kept => kept
        | cons entry rest next =>
          exact fun u kept => next _ (by dsimp only; rw [Laws.State.withdrawInside_eq]; exact kept.requeued rfl rfl rfl rfl rfl)
      exact all _ _ disarmedLane
    exact (kept.removed withdrawn id).requeued rfl rfl rfl rfl rfl

/-- A change of the variable sets alone keeps the lane. -/
theorem LevelLane.sameBut (formed : WellFormed program s) (lane : LevelLane program s)
    (same : Laws.State.SameButVariables s t) : LevelLane program t :=
  lane.within formed (Laws.State.scopes_congr same.scopeMap)
    (fun _ inside _ => Laws.State.occurrences_congr same.occurrenceMap ▸ inside)
    (fun _ inside => .inl (Laws.State.occurrences_congr same.occurrenceMap ▸ inside)) (fun _ inside => .inl (same.slots ▸ inside))
    (fun _ inside => .inl (same.tokens ▸ inside)) fun _ inside => .inl (same.signals ▸ inside)

/-! ## Entering -/

/-- An entry source places the entry; in stage one no compensation run stands. -/
theorem entrySource_at (lane : LevelLane program s) (uncompensated : s.slots.compensation.runs = [])
    (keyed : (s.scopes.map (·.id)).Nodup) {element : ElementId} {holder : ScopeOccurrence} (inside : holder ∈ s.scopes)
    {owner : Option OccurrenceId} (source : Laws.Flow.EntrySource s element holder.id owner) :
    EntryAt program s holder element owner := by
  rcases source with ⟨o, member, rfl, ⟨begun, rfl, scope⟩⟩ | ⟨rfl, ⟨run, held, rfl, scope⟩ | ⟨entry, member, id, ⟨named, called⟩⟩ | ⟨run, held, -⟩⟩
  · exact ⟨o, member, rfl, lane.begun o member begun holder inside scope.symm⟩
  · exact lane.runs run held holder inside scope.symm
  · obtain rfl := Laws.State.nodup_map_eq keyed member inside id
    exact ⟨named, by rw [called]; rfl⟩
  · rw [uncompensated] at held; cases held

/-- A scope occurrence inserted under the next issue, for the owner its source names, keeps the lane: nothing that stands
or is queued names its key. -/
theorem LevelLane.inserted (formed : WellFormed program s) (placed : PlacedLane program s) (lane : LevelLane program s)
    (uncompensated : s.slots.compensation.runs = []) {element : ElementId} {parent : ScopeOccurrenceId}
    (stands : parent ∈ scopeIds s) {entry : ScopeOccurrence}
    (named : entry.id = parent.child element (.fresh s.issuing s.issueNext)) (own : entry.element = some element)
    (source : Laws.Flow.EntrySource s element parent entry.occurrence)
    (scopes : t.scopeMap = s.scopeMap.insert (parent.child element (.fresh s.issuing s.issueNext)) entry)
    (occurrences : t.occurrences = s.occurrences) (bodies : t.slots.multiInstances = s.slots.multiInstances)
    (tokens : Laws.State.allQueuedTokens t = Laws.State.allQueuedTokens s)
    (signals : Laws.State.allSignals t = Laws.State.allSignals s) : LevelLane program t := by
  have keyed : (s.scopes.map (·.id)).Nodup := formed.distinct.scopes
  have unissued : ¬ Laws.State.ScopeIssued s entry.id := named ▸ Laws.State.entered_unissued parent element formed.issuer.next
  have absent : entry.id ∉ scopeIds s := fun standing => unissued (present_issued formed standing)
  have above : entry.parent = some parent := by
    rw [Laws.State.ScopeOccurrence.parent_eq, named, Laws.State.ScopeOccurrenceId.parent?_child]
  have split_ : ∀ x ∈ t.scopes, x = entry ∨ x ∈ s.scopes := fun x inside => by
    rw [Laws.State.scopes_eq, scopes] at inside
    exact (Laws.State.mem_scopeList_insert_sub inside).imp_right fun old => by rw [Laws.State.scopes_eq]; exact old
  have under : ∀ {scope}, Laws.State.ScopeIssued s scope → Under s t scope := fun issued holder inside at_ => by
    rcases split_ holder inside with rfl | old
    · exact absurd (at_ ▸ issued) unissued
    · exact old
  have carried : ∀ {holder : ScopeOccurrence} {id owner}, EntryAt program s holder id owner → EntryAt program t holder id owner := by
    intro holder id owner at_
    cases owner with
    | none => exact at_
    | some owner => obtain ⟨o, member, rest⟩ := at_; exact ⟨o, occurrences ▸ member, rest⟩
  refine lane.carry (fun child inside holder held linked => ?_)
    (fun o inside => under (present_issued formed (formed.owned.occurrenceScopes o (occurrences ▸ inside))))
    (fun run inside => .inl ⟨bodies ▸ inside, under (placed.issued _ (.inr (.inr (.inr (.inr ⟨run, bodies ▸ inside, rfl⟩)))))⟩)
    (fun _ inside => .inl (occurrences ▸ inside)) (fun _ inside => .inl (tokens ▸ inside))
    (fun _ inside => .inl (signals ▸ inside))
    (fun _ _ _ queued => under (present_issued formed (flow_present formed queued)))
    (fun request queued => under (formed.claimed.scopesIssued request queued))
    (fun element scope leave writes rule offers queued =>
      under (placed.issued _ (.inl ⟨element, leave, .inl ⟨writes, rule, offers, queued⟩⟩)))
    fun raised origin queued => under (placed.issued _ (.inr (.inl ⟨raised, origin, queued, rfl⟩)))
  rcases split_ holder held with rfl | old
  · -- Nothing lies below a key never issued.
    exfalso
    rcases split_ child inside with rfl | kept
    · rw [above] at linked
      exact absent (Option.some.inj linked ▸ stands)
    · exact absent (parent_present formed kept linked)
  · rcases split_ child inside with rfl | kept
    · obtain rfl := Option.some.inj (above.symm.trans linked)
      exact ⟨element, own, carried (entrySource_at lane uncompensated keyed old source)⟩
    · obtain ⟨id, was, at_⟩ := lane.split child kept holder old linked
      exact ⟨id, was, carried at_⟩

/-- **Entering a scope occurrence keeps the lane.** -/
theorem LevelLane.enteredScope {frame : Bool} (formed : WellFormed program s) (placed : PlacedLane program s)
    (lane : LevelLane program s) (uncompensated : s.slots.compensation.runs = []) {element : ElementId}
    {parent : ScopeOccurrenceId} (stands : parent ∈ scopeIds s) {owner : Option OccurrenceId}
    (source : Laws.Flow.EntrySource s element parent owner) (locals : List (String × Value)) :
    LevelLane program (s.enterScope element parent locals owner frame).1 := by
  rw [Laws.State.enterScope_eq]
  exact lane.inserted formed placed uncompensated stands
    (entry := { id := _, element := _, position := _, occurrence := _, frame := _ }) rfl rfl source rfl rfl rfl rfl rfl

/-- **Entering a called process keeps the lane**: its root is the Call occurrence's, where the Call lies. -/
theorem LevelLane.enteredCalled (formed : WellFormed program s) (placed : PlacedLane program s) (lane : LevelLane program s)
    (uncompensated : s.slots.compensation.runs = []) (called : Program) {call : Occurrence} (member : call ∈ s.occurrences)
    (begun : call.begun = true) (variables : List (String × Value)) (definition : DefinitionRef)
    (businessKey : Option String) : LevelLane program (s.enterCalled called call variables definition businessKey).1 := by
  rw [Laws.State.enterCalled_eq]
  exact lane.inserted formed placed uncompensated (formed.owned.occurrenceScopes call member)
    (entry := { id := _, element := _, position := _, occurrence := _, calledInstance := _ }) rfl rfl
    (.inl ⟨call, member, rfl, begun, rfl, rfl⟩) rfl rfl rfl rfl rfl

/-! ## Work queued -/

/-- Work that lies in `s` lies in a state with its scope occurrences. -/
theorem SignalLies.same {signal : Signal} (lies : SignalLies program s signal) (scopes : t.scopes = s.scopes)
    (occurrences : t.occurrences = s.occurrences) : SignalLies program t signal where
  begin request same := (lies.begin request same).under fun _ inside _ => scopes ▸ inside
  occur element scope leave writes rule offers same :=
    (lies.occur element scope leave writes rule offers same).under fun _ inside _ => scopes ▸ inside
  complete id selected writes rule same o member named flows flow listed target ends :=
    (lies.complete id selected writes rule same o (occurrences ▸ member) named flows flow listed target ends).under
      fun _ inside _ => scopes ▸ inside
  raise raised origin same := (lies.raise raised origin same).under fun _ inside _ => scopes ▸ inside

/-- **Queuing a signal** that lies as the lane reads one keeps it. -/
theorem LevelLane.signalled (formed : WellFormed program s) (lane : LevelLane program s) {signal : Signal}
    (lies : SignalLies program s signal) : LevelLane program (s.signal signal) := by
  rw [Laws.State.signal_eq]
  refine lane.within formed rfl (fun _ inside _ => inside) (fun _ inside => .inl inside) (fun _ inside => .inl inside)
    (fun _ inside => .inl inside) fun x inside => ?_
  rw [Laws.State.allSignals_append] at inside
  rcases List.mem_append.mp inside with old | new
  · exact .inl old
  · obtain rfl := List.mem_singleton.mp new
    exact .inr (lies.same rfl rfl)

theorem SignalLies.ofBegin {request : BeginRequest} (lies : BeginLies program s request) :
    SignalLies program s (.begin request) where
  begin _ same := by cases same; exact lies
  occur _ _ _ _ _ _ same := by cases same
  complete _ _ _ _ same := by cases same
  raise _ _ same := by cases same

theorem SignalLies.ofOccur {element : ElementId} {scope : ScopeOccurrenceId} {leave : Leave}
    {writes : List (String × Value)} {rule : WriteRule} {offers : List WriteEvent} (on : OnLevel program s element scope) :
    SignalLies program s (.occur element scope leave writes rule offers) where
  begin _ same := by cases same
  occur _ _ _ _ _ _ same := by cases same; exact on
  complete _ _ _ _ same := by cases same
  raise _ _ same := by cases same

theorem SignalLies.ofComplete {id : OccurrenceId} {leave : Leave} {writes : Outputs} {rule : WriteRule}
    (lies : ∀ selected, leave = .flows selected → ∀ o ∈ s.occurrences, o.id = id → o.continuation = .flow →
      ∀ flow ∈ selected, ∀ target, program.target? flow = some target → OnLevel program s target o.scope) :
    SignalLies program s (.complete id leave writes rule) where
  begin _ same := by cases same
  occur _ _ _ _ _ _ same := by cases same
  complete _ _ _ _ same := by cases same; exact lies _ rfl
  raise _ _ same := by cases same

theorem SignalLies.ofRaise {raised : Raised} {origin : Origin} (lies : OriginLies program s origin) :
    SignalLies program s (.raise raised origin) where
  begin _ same := by cases same
  occur _ _ _ _ _ _ same := by cases same
  complete _ _ _ _ same := by cases same
  raise _ _ same := by cases same; exact lies

/-- **Deferring begins** that lie where they begin keeps the lane. -/
theorem LevelLane.deferred (formed : WellFormed program s) (lane : LevelLane program s) {requests : List BeginRequest}
    (lies : ∀ request ∈ requests, BeginLies program s request) : LevelLane program (s.deferBegins requests) := by
  have tokens := Laws.State.allQueuedTokens_deferBegins s requests
  rw [Laws.State.deferBegins_eq] at tokens ⊢
  refine lane.within formed rfl (fun _ inside _ => inside) (fun _ inside => .inl inside) (fun _ inside => .inl inside)
    (fun x inside => ?_) fun _ inside => .inl inside
  rw [tokens] at inside
  rcases List.mem_append.mp inside with old | new
  · exact .inl old
  · obtain ⟨request, member, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp new)
    exact .inr ⟨fun _ _ _ same => Token.noConfusion same, fun _ same => by
      cases same; exact (lies _ member).under fun _ inside _ => inside⟩

/-- **Emitting flow tokens** whose flows end on the level of the scope occurrence keeps the lane. -/
theorem LevelLane.emitted (formed : WellFormed program s) (lane : LevelLane program s) {flows : List FlowId}
    {scope : ScopeOccurrenceId} {source : Option FlowSource}
    (on : ∀ flow ∈ flows, ∀ target, program.target? flow = some target → OnLevel program s target scope) :
    LevelLane program (s.emit flows scope source) := by
  have tokens := Laws.State.allQueuedTokens_emit s flows scope source
  rw [Laws.State.emit_eq] at tokens ⊢
  refine lane.within formed rfl (fun _ inside _ => inside) (fun _ inside => .inl inside) (fun _ inside => .inl inside)
    (fun x inside => ?_) fun _ inside => .inl inside
  rw [tokens] at inside
  rcases List.mem_append.mp inside with old | new
  · exact .inl old
  · obtain ⟨flow, member, rfl⟩ := List.mem_map.mp new
    exact .inr ⟨fun _ _ _ same _ ends => by
      cases same; exact (on _ member _ ends).under fun _ inside _ => inside, fun _ same => Token.noConfusion same⟩

/-- **Storing Multi-Instance runs** whose scope occurrences are of their elements keeps the lane. -/
theorem LevelLane.bodied (formed : WellFormed program s) (lane : LevelLane program s) {runs : MultiInstanceMap}
    {marks : TreeMap OccurrenceId Unit compare}
    (own : ∀ run ∈ multiInstanceList runs, run ∈ s.slots.multiInstances ∨
      ∀ holder ∈ s.scopes, holder.id = run.scope → OfOwn holder run.element) :
    LevelLane program { s with slots := { s.slots with multiInstanceMap := runs, touchedBodies := marks } } :=
  lane.within formed rfl (fun _ inside _ => inside) (fun _ inside => .inl inside) (fun run inside => own run inside)
    (fun _ inside => .inl inside) fun _ inside => .inl inside

/-- Parking an arrival keeps the lane, which reads no join wait. -/
theorem LevelLane.parkedAt (formed : WellFormed program s) (lane : LevelLane program s) (waiting : Parked) :
    LevelLane program (s.park waiting) := by
  rw [Laws.State.park_eq]
  exact lane.within formed rfl (fun _ inside _ => inside) (fun _ inside => .inl inside) (fun _ inside => .inl inside)
    (fun _ inside => .inl inside) fun _ inside => .inl inside

/-! ## The commit and the start -/

section Commit
open Kernel.Laws.State Kernel.Laws.Step
open Kernel.Step (RunLog orderJournal)

variable {schedule : BranchSchedule} {start after : State} {log : RunLog}

/-- **The commit keeps the lane** (DC12): it renames scope occurrences and occurrences apart, keeps their elements, and
leaves nothing queued. -/
theorem orderJournal_levelLane (formed : WellFormed program s) (counted : CountersFrom start s)
    (batches : s.batchSignals = [] ∧ s.batchTokens = [] ∧ s.batchIntents = [])
    (keys : ∀ occurrence ∈ s.occurrences, occurrence.id.scope = occurrence.scope) (placed : PlacedLane program s)
    (lane : LevelLane program s) (made : orderJournal schedule start (.ok (s, log)) = .ok after) :
    LevelLane program after := by
  have ran := orderJournal_spec formed counted batches made
  have facts := ordered_facts log formed counted batches
  have formed' := orderJournal_wellFormed formed counted batches keys made
  have quiet := compact_quiet ran ⟨facts.quietSignals, facts.quietTokens⟩
  have fixes : Fixes (commitRenaming schedule start log (ordered log s)) := renameBy_fixes _
  have historic := historic_of facts.issued facts.rooted
  -- A renamed scope occurrence holds what the one it was did.
  have level : ∀ {h : ScopeOccurrence} {id}, OfOwn h id →
      OfOwn (renamedScope (commitRenaming schedule start log (ordered log s)) h) id := fun ⟨own, uncalled⟩ =>
    ⟨by simpa using own, by simpa using uncalled⟩
  have lies : ∀ {continuation : Continuation} {h : ScopeOccurrence} {id}, At program continuation h id →
      At program (continuation.rekey (renameId (commitRenaming schedule start log (ordered log s)))
        (renameScope (commitRenaming schedule start log (ordered log s))))
        (renamedScope (commitRenaming schedule start log (ordered log s)) h) id := by
    intro continuation h id at_
    rcases at_ with ⟨rfl, on⟩ | ⟨body, loops, own, unowned⟩
    · exact .inl ⟨Continuation.rekey_flow _ _, by simpa [scopeLevel] using on⟩
    · exact .inr ⟨by rw [Continuation.body?_rekey, Option.isSome_map]; exact body, loops, level own, by simp [unowned]⟩
  -- One standing under a renamed key is the renamed one that stood under it.
  have back : ∀ {holder : ScopeOccurrence} {x : ScopeOccurrenceId}, holder ∈ after.scopes → ScopeIssued s x →
      holder.id = renameScope (commitRenaming schedule start log (ordered log s)) x →
      ∃ h ∈ s.scopes, h.id = x ∧ holder = renamedScope (commitRenaming schedule start log (ordered log s)) h := by
    intro holder x inside issued named
    obtain ⟨h, hIn, rfl⟩ := compact_scope_eq ran inside
    have same := renameScope_apart facts.counted facts.rooted (s := ordered log s) issued (List.mem_map_of_mem hIn)
      (by simpa using named.symm)
    exact ⟨h, hIn, same.symm, rfl⟩
  refine ⟨fun entry inside holder held linked => ?_, fun o inside begun holder held named => ?_, fun o inside begun => ?_,
    ?bodies, fun run inside holder held named => ?_, ?tokens, fun request queued => absurd queued (quiet_queued quiet), ?occurs, ?completes,
    ?raises⟩
  case bodies =>
    intro o inside body
    obtain ⟨old, oldIn, rfl⟩ := compact_occurrence_eq ran inside
    obtain ⟨begun, free⟩ := lane.bodies old oldIn body
    exact ⟨begun, by simp only [Continuation.body?_rekey, free, Option.map_none]⟩
  case tokens => intro _ _ _ queued; rw [quiet.2] at queued; cases queued
  case occurs => intro _ _ _ _ _ _ queued; rw [quiet.1] at queued; cases queued
  case completes => intro _ _ _ _ queued; rw [quiet.1] at queued; cases queued
  case raises => intro _ _ queued; rw [quiet.1] at queued; cases queued
  · obtain ⟨e, eIn, rfl⟩ := compact_scope_eq ran inside
    have eIn : e ∈ s.scopes := eIn
    simp only [ScopeOccurrence.parent_eq] at linked
    rw [renamed_parent fixes (ScopeIssued.layered (historic.issued eIn))] at linked
    obtain ⟨p, oldLink, same⟩ := Option.map_eq_some_iff.mp linked
    obtain ⟨h, hIn, named, rfl⟩ := back held (issued_parent (historic.issued eIn) oldLink) same.symm
    obtain ⟨element, own, at_⟩ := lane.split e eIn h hIn (by rw [ScopeOccurrence.parent_eq, named]; exact oldLink)
    refine ⟨element, by simpa using own, ?_⟩
    cases owned : e.occurrence with
    | none =>
      rw [owned] at at_
      simp only [owned, Option.map_none]
      exact level at_
    | some owner =>
      rw [owned] at at_
      obtain ⟨o, member, rfl, at_⟩ := at_
      obtain ⟨kept, stands, id, -⟩ := formed'.owned.scopeOwners _ inside
        (renameId (commitRenaming schedule start log (ordered log s)) o.id) (by simp only [owned, Option.map_some])
      obtain ⟨old, oldIn, rfl⟩ := compact_occurrence_eq ran stands
      have oldIn : old ∈ s.occurrences := oldIn
      obtain rfl := nodup_map_eq formed.distinct.occurrences oldIn member
        (renamed_apart facts.counted facts.issued facts.owned facts.rooted keys (facts.issued.occurrences old oldIn) member id)
      simp only [owned, Option.map_some]
      exact ⟨_, stands, rfl, lies at_⟩
  · obtain ⟨old, oldIn, rfl⟩ := compact_occurrence_eq ran inside
    have oldIn : old ∈ s.occurrences := oldIn
    obtain ⟨h, hIn, at_, rfl⟩ := back held (present_issued formed (formed.owned.occurrenceScopes old oldIn)) named
    exact lies (lane.begun old oldIn begun h hIn at_)
  · obtain ⟨old, oldIn, rfl⟩ := compact_occurrence_eq ran inside
    have oldIn : old ∈ s.occurrences := oldIn
    have issued := present_issued formed (formed.owned.occurrenceScopes old oldIn)
    rcases lane.reserved old oldIn begun with here | ⟨role, flows, sub, ⟨starts, on⟩⟩
    · refine .inl fun holder held named => ?_
      obtain ⟨h, hIn, at_, rfl⟩ := back held issued named
      exact lies (here h hIn at_)
    · refine .inr ⟨role, by simp only [flows]; exact Continuation.rekey_flow _ _, sub, starts, fun holder held named => ?_⟩
      obtain ⟨h, hIn, at_, rfl⟩ := back held issued named
      simpa [scopeLevel] using on h hIn at_
  · obtain ⟨run, runIn, rfl⟩ := compact_bodies ran inside
    have runIn : run ∈ s.slots.multiInstances := runIn
    obtain ⟨h, hIn, at_, rfl⟩ := back held (placed.issued run.scope (.inr (.inr (.inr (.inr ⟨run, runIn, rfl⟩))))) named
    exact level (lane.runs run runIn h hIn at_)

end Commit

/-- A start's fresh instance holds the lane: it holds the process root alone and queues nothing. -/
theorem levelLane_initial (program : Program) (instanceId : String) (variables : List (String × Value))
    (businessKey : Option String) : LevelLane program (State.initial instanceId variables businessKey) := by
  have only : ∀ x ∈ (State.initial instanceId variables businessKey).scopes,
      x = { id := State.root, element := none, position := 0 } := fun x inside => by
    simpa only [Laws.State.initial_eq, Laws.State.scopes_eq, Laws.State.mem_scopeList_single] using inside
  refine ⟨fun entry inside _ _ linked => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [only entry inside] at linked
    simp only [Laws.State.ScopeOccurrence.parent_eq, Laws.State.root_eq, Laws.State.ScopeOccurrenceId.parent?_nil,
      reduceCtorEq] at linked
  all_goals
    rw [Laws.State.initial_eq]
    simp [Laws.State.Queued, Laws.State.allSignals, Laws.State.allQueuedTokens, Laws.State.occurrences_eq,
      Laws.State.occurrenceList_empty]

end Kernel.Proofs.Former
