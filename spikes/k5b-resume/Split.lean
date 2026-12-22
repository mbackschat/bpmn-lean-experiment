module

public import Kernel.Laws.Step.Nested
public import Kernel.Laws.Step.Context
public import Kernel.Laws.Propagation
public import Kernel.Laws.Step.CompactedKeys
public import Kernel.Proofs.MultiInstance.Registered
public import Kernel.Proofs.Former.PlacedFrame
import all Kernel.Laws.MultiInstance
import all Kernel.Hooks
import all Kernel.State.MultiInstanceRun
import all Kernel.Laws.State.Nested

/-! Trial T1: a scope occurrence lies on its parent's level, or on its parent's own element as a loop's instance does.
Stage one only: no handler's context stands. A scope occurrence without an owner belongs to a running loop; while a loop
enters its instances this is false, so it is a fact of the hook contract, proved per Multi-Instance hook, and not of the
frame. -/

@[expose] public section
namespace K5bSplit
open Kernel Kernel.Laws.State
open Kernel.Laws.MultiInstance (Shaped begunRun recorded leftWith)

variable {program : Program} {s t : State} {le : Issue → Issue → Bool}

/-- The IL level a scope occurrence holds work of. -/
def level (holder : ScopeOccurrence) : Option ElementId := if holder.calledInstance.isSome then none else holder.element

/-- `holder` is a scope occurrence of `id` that calls no instance. -/
def Self (holder : ScopeOccurrence) (id : ElementId) : Prop :=
  holder.element = some id ∧ holder.calledInstance.isSome = false

/-- Where work of `id` lies by its continuation: on the level if it continues by its flows, in its element's own scope
occurrence, an instance's and so unowned, if it continues into its loop's body. -/
def At (program : Program) (continuation : Continuation) (holder : ScopeOccurrence) (id : ElementId) : Prop :=
  (continuation = .flow ∧ ilParent program id = level holder) ∨
    (continuation.body?.isSome = true ∧ Self holder id ∧ holder.occurrence = none)

/-- An entry lies where its owner does, and one without an owner is a loop's instance. -/
def EntryAt (program : Program) (s : State) (holder : ScopeOccurrence) (element : ElementId) : Option OccurrenceId → Prop
  | none => Self holder element
  | some owner => ∃ o ∈ s.occurrences, o.id = owner ∧ At program o.continuation holder element

/-- **The split.** -/
def Split (program : Program) (s : State) : Prop :=
  ∀ entry ∈ s.scopes, ∀ holder ∈ s.scopes, entry.parent = some holder.id →
    ∃ element, entry.element = some element ∧ EntryAt program s holder element entry.occurrence

/-- What the split reads of the work that stands, clauses of the lane it belongs to. `uncompensated` is stage one's. -/
structure Work (program : Program) (s : State) : Prop where
  begun : ∀ o ∈ s.occurrences, o.begun = true → ∀ holder ∈ s.scopes, holder.id = o.scope →
    At program o.continuation holder o.element
  runs : ∀ run ∈ s.slots.multiInstances, ∀ holder ∈ s.scopes, holder.id = run.scope → Self holder run.element
  uncompensated : s.slots.compensation.runs = []

/-- **An entry names its owner's own element and stands where its owner does**, so neither `G` for `W` inside `G`
(`anchor23.bpmn`) nor `G` below its own instance for the loop's body is an entry. -/
theorem source_owner {element : ElementId} {parent : ScopeOccurrenceId} {o : Occurrence} (distinct : Distinct s)
    (member : o ∈ s.occurrences) (source : Laws.Flow.EntrySource s element parent (some o.id)) :
    o.element = element ∧ o.scope = parent ∧ o.begun = true := by
  rcases source with ⟨other, inside, same, begun, rest⟩ | ⟨none_, -⟩
  · obtain rfl := nodup_map_eq distinct.occurrences inside member (Option.some.inj same).symm
    exact ⟨rest.1, rest.2, begun⟩
  · cases none_

/-- Control `anchor23.bpmn`: no entry of `element` names an owner of another element. -/
theorem refused_element {element : ElementId} {parent : ScopeOccurrenceId} {o : Occurrence} (distinct : Distinct s)
    (member : o ∈ s.occurrences) (other : o.element ≠ element) :
    ¬ Laws.Flow.EntrySource s element parent (some o.id) := fun source => other (source_owner distinct member source).1

/-- Control: no entry below one scope occurrence names an owner that stands in another, the loop's body at the root for
an entry below its instance included. -/
theorem refused_scope {element : ElementId} {parent : ScopeOccurrenceId} {o : Occurrence} (distinct : Distinct s)
    (member : o ∈ s.occurrences) (other : o.scope ≠ parent) :
    ¬ Laws.Flow.EntrySource s element parent (some o.id) := fun source => other (source_owner distinct member source).2.1

/-- An entry source places the entry. -/
theorem source_at (work : Work program s) {element : ElementId} {holder : ScopeOccurrence} (inside : holder ∈ s.scopes)
    {owner : Option OccurrenceId} (keyed : (s.scopes.map (·.id)).Nodup)
    (source : Laws.Flow.EntrySource s element holder.id owner) : EntryAt program s holder element owner := by
  rcases source with ⟨o, member, rfl, begun, rfl, scope⟩ | ⟨rfl, ⟨run, held, rfl, scope⟩ | ⟨entry, member, id, named, called⟩ | ⟨run, held, -⟩⟩
  · exact ⟨o, member, rfl, work.begun o member begun holder inside scope.symm⟩
  · exact work.runs run held holder inside scope.symm
  · obtain rfl := nodup_map_eq keyed member inside id
    exact ⟨named, by rw [called]; rfl⟩
  · rw [work.uncompensated] at held; cases held

/-- A scope occurrence inserted under the next issue, for the owner its source names, keeps the split. -/
theorem inserted_split (formed : WellFormed program s) (split : Split program s) (work : Work program s)
    {element : ElementId} {parent : ScopeOccurrenceId} (stands : parent ∈ scopeIds s) {entry : ScopeOccurrence}
    (named : entry.id = parent.child element (.fresh s.issuing s.issueNext)) (own : entry.element = some element)
    (source : Laws.Flow.EntrySource s element parent entry.occurrence)
    (scopes : t.scopeMap = s.scopeMap.insert (parent.child element (.fresh s.issuing s.issueNext)) entry)
    (occurrences : t.occurrences = s.occurrences) : Split program t := by
  have keyed : (s.scopes.map (·.id)).Nodup := formed.distinct.scopes
  have fresh := scopes_fresh formed (parent := parent) (element := element)
  have above : entry.parent = some parent := by
    rw [ScopeOccurrence.parent_eq, named, ScopeOccurrenceId.parent?_child]
  have carried : ∀ {holder : ScopeOccurrence} {id owner}, EntryAt program s holder id owner → EntryAt program t holder id owner := by
    intro holder id owner at_
    cases owner with
    | none => exact at_
    | some owner => obtain ⟨o, member, rest⟩ := at_; exact ⟨o, occurrences ▸ member, rest⟩
  intro child inside holder held linked
  rw [scopes_eq, scopes] at inside held
  rcases mem_scopeList_insert_sub held with rfl | old
  · -- Nothing lies below a key never issued.
    exfalso
    rcases mem_scopeList_insert_sub inside with rfl | kept
    · obtain ⟨old, member, same⟩ := List.mem_map.mp stands
      exact fresh old member (same.trans ((Option.some.inj (above.symm.trans linked)).trans named))
    · obtain ⟨old, member, same⟩ := List.mem_map.mp (parent_mem formed.rooted (by rw [scopes_eq]; exact kept) linked)
      exact fresh old member (same.trans named)
  · have old : holder ∈ s.scopes := by rw [scopes_eq]; exact old
    rcases mem_scopeList_insert_sub inside with rfl | kept
    · obtain rfl := Option.some.inj (above.symm.trans linked)
      exact ⟨element, own, carried (source_at work old keyed source)⟩
    · obtain ⟨id, was, at_⟩ := split child (by rw [scopes_eq]; exact kept) holder old linked
      exact ⟨id, was, carried at_⟩

/-- **Entering a scope occurrence keeps the split.** -/
theorem enterScope_split {frame : Bool} (formed : WellFormed program s) (split : Split program s) (work : Work program s)
    {element : ElementId} {parent : ScopeOccurrenceId} (stands : parent ∈ scopeIds s) {owner : Option OccurrenceId}
    (source : Laws.Flow.EntrySource s element parent owner) (locals : List (String × Value)) :
    Split program (s.enterScope element parent locals owner frame).1 := by
  rw [enterScope_eq]
  exact inserted_split formed split work stands (entry := { id := _, element := _, position := _, occurrence := _, frame := _ })
    rfl rfl source rfl rfl

/-- **Entering a called process keeps the split**: its root is the Call occurrence's, on the Call's level. -/
theorem enterCalled_split (formed : WellFormed program s) (split : Split program s) (work : Work program s)
    (called : Program) {call : Occurrence} (member : call ∈ s.occurrences) (begun : call.begun = true)
    (variables : List (String × Value)) (definition : DefinitionRef) (businessKey : Option String) :
    Split program (s.enterCalled called call variables definition businessKey).1 := by
  rw [enterCalled_eq]
  exact inserted_split formed split work (formed.owned.occurrenceScopes call member)
    (entry := { id := _, element := _, position := _, occurrence := _, calledInstance := _ }) rfl rfl
    (.inl ⟨call, member, rfl, begun, rfl, rfl⟩) rfl rfl

/-- What a change must keep for the split: no new scope occurrence, and each kept one's owner as it was. -/
theorem Split.shrink (split : Split program s) (scopes : ∀ entry ∈ t.scopes, entry ∈ s.scopes)
    (owners : ∀ entry ∈ t.scopes, ∀ owner, entry.occurrence = some owner → ∀ o ∈ s.occurrences, o.id = owner →
      ∃ kept ∈ t.occurrences, kept.id = owner ∧ kept.continuation = o.continuation) : Split program t := by
  intro entry inside holder held linked
  obtain ⟨element, named, at_⟩ := split entry (scopes entry inside) holder (scopes holder held) linked
  refine ⟨element, named, ?_⟩
  cases owned : entry.occurrence with
  | none => rw [owned] at at_; exact at_
  | some owner =>
    rw [owned] at at_
    obtain ⟨o, member, same, lies⟩ := at_
    obtain ⟨kept, stands, id, continuation⟩ := owners entry inside owner owned o member same
    exact ⟨kept, stands, id, continuation ▸ lies⟩

/-- **Every removal keeps the split**: a scope occurrence that still stands has its owner still (`Owned.scopeOwners`). -/
theorem Split.removed (split : Split program s) (formed : WellFormed program s) (after : WellFormed program t)
    (scopes : ∀ entry ∈ t.scopes, entry ∈ s.scopes) (occurrences : ∀ o ∈ t.occurrences, o ∈ s.occurrences) :
    Split program t :=
  split.shrink scopes fun entry inside owner owned o member same => by
    obtain ⟨kept, stands, id, -⟩ := after.owned.scopeOwners entry inside owner owned
    obtain rfl := nodup_map_eq formed.distinct.occurrences (occurrences kept stands) member (id.trans same.symm)
    exact ⟨kept, stands, id, rfl⟩

/-- **Putting an occurrence keeps the split**: an owner has begun, so a reservation begun or replaced is none. -/
theorem Split.put (split : Split program s) (formed : WellFormed program s) (scopes : t.scopes = s.scopes)
    (occurrences : ∀ o ∈ s.occurrences, o.begun = true → o ∈ t.occurrences) : Split program t :=
  split.shrink (fun _ inside => scopes ▸ inside) fun entry inside owner owned o member same => by
    obtain ⟨own, stands, id, begun⟩ := formed.owned.scopeOwners entry (scopes ▸ inside) owner owned
    obtain rfl := nodup_map_eq formed.distinct.occurrences stands member (id.trans same.symm)
    exact ⟨own, occurrences own stands begun, id, rfl⟩

/-! ## The commit's renaming -/

section Commit
open Kernel.Laws.Step
open Kernel.Step (RunLog orderJournal)

variable {schedule : BranchSchedule} {start after : State} {log : RunLog}

/-- **The commit keeps the split**: it renames scope occurrences and occurrences apart and keeps their elements. -/
theorem commit_split (formed : WellFormed program s) (counted : CountersFrom start s)
    (batches : s.batchSignals = [] ∧ s.batchTokens = [] ∧ s.batchIntents = [])
    (keys : ∀ occurrence ∈ s.occurrences, occurrence.id.scope = occurrence.scope) (split : Split program s)
    (made : orderJournal schedule start (.ok (s, log)) = .ok after) : Split program after := by
  have ran := orderJournal_spec formed counted batches made
  have facts := ordered_facts log formed counted batches
  have formed' := orderJournal_wellFormed formed counted batches keys made
  have fixes : Fixes (commitRenaming schedule start log (ordered log s)) := renameBy_fixes _
  have historic := historic_of facts.issued facts.rooted
  intro entry inside holder held linked
  obtain ⟨e, eIn, rfl⟩ := compact_scope_eq ran inside
  obtain ⟨h, hIn, rfl⟩ := compact_scope_eq ran held
  have eIn : e ∈ s.scopes := eIn
  have hIn : h ∈ s.scopes := hIn
  simp only [ScopeOccurrence.parent_eq] at linked
  rw [renamed_parent fixes (ScopeIssued.layered (historic.issued eIn))] at linked
  obtain ⟨p, oldLink, same⟩ := Option.map_eq_some_iff.mp linked
  obtain rfl := renameScope_apart facts.counted facts.rooted (Kernel.Proofs.Former.issued_parent (historic.issued eIn) oldLink)
    (List.mem_map_of_mem hIn) same
  have lies : ∀ {continuation : Continuation} {id}, At program continuation h id →
      At program (continuation.rekey (renameId (commitRenaming schedule start log (ordered log s)))
        (renameScope (commitRenaming schedule start log (ordered log s))))
        { h with id := renameScope (commitRenaming schedule start log (ordered log s)) h.id
                 position := commitRenaming schedule start log (ordered log s) h.position
                 occurrence := h.occurrence.map (renameId (commitRenaming schedule start log (ordered log s)))
                 calledInstance := h.calledInstance.map (·.rename (commitRenaming schedule start log (ordered log s))) } id := by
    intro continuation id at_
    rcases at_ with ⟨rfl, on⟩ | ⟨body, ⟨own, uncalled⟩, unowned⟩
    · exact .inl ⟨Continuation.rekey_flow _ _, by simpa only [level, Option.isSome_map] using on⟩
    · refine .inr ⟨?_, ⟨own, by simpa only [Option.isSome_map] using uncalled⟩, by simp only [unowned, Option.map_none]⟩
      rw [Continuation.body?_rekey, Option.isSome_map]; exact body
  obtain ⟨element, named, at_⟩ := split e eIn h hIn (by simpa only [ScopeOccurrence.parent_eq] using oldLink)
  refine ⟨element, named, ?_⟩
  cases owned : e.occurrence with
  | none =>
    rw [owned] at at_
    exact ⟨at_.1, by simpa only [Option.isSome_map] using at_.2⟩
  | some owner =>
    rw [owned] at at_
    obtain ⟨o, member, rfl, at_⟩ := at_
    obtain ⟨kept, stands, id, -⟩ := formed'.owned.scopeOwners _ inside 
      (renameId (commitRenaming schedule start log (ordered log s)) o.id) (by simp only [owned, Option.map_some])
    obtain ⟨old, oldIn, rfl⟩ := compact_occurrence_eq ran stands
    have oldIn : old ∈ s.occurrences := oldIn
    obtain rfl := nodup_map_eq formed.distinct.occurrences oldIn member
      (renamed_apart facts.counted facts.issued facts.owned facts.rooted keys (facts.issued.occurrences old oldIn) member id)
    exact ⟨_, stands, rfl, lies at_⟩

end Commit

/-! ## Who owns a scope occurrence -/

/-- A scope occurrence below another without an owner is an active instance of a run. -/
def Covered (s : State) : Prop :=
  ∀ entry ∈ s.scopes, entry.occurrence = none → entry.parent.isSome = true →
    ∃ run ∈ s.slots.multiInstances, run.scope ∈ scopeIds s ∧ entry.parent = some run.scope ∧
      Iteration.active entry.id ∈ run.instances

/-- What a search reads (`search_level`). -/
theorem Covered.running (covered : Covered s) (formed : WellFormed program s) {entry : ScopeOccurrence}
    (inside : entry ∈ s.scopes) (unowned : entry.occurrence = none) (below : entry.parent.isSome = true) :
    instanceRunning (fun body => (s.scopeOf? body).bind (·.occurrence)) s.slots.multiInstanceMap entry.id = true := by
  obtain ⟨run, held, -, -, active⟩ := covered entry inside unowned below
  rw [instanceRunning_eq formed.settled.coherent formed.bodiesOwned, List.any_eq_true]
  refine ⟨run, held, ?_⟩
  rw [(formed.settled.coherent run held).contains_eq, List.any_eq_true]
  exact ⟨_, active, beq_iff_eq.mpr (runningIn?_active _)⟩

/-- Neither the scope occurrences nor the runs changed. -/
theorem Covered.same (covered : Covered s) (scopes : t.scopes = s.scopes)
    (runs : t.slots.multiInstances = s.slots.multiInstances) : Covered t := fun entry inside unowned below => by
  obtain ⟨run, held, stands, rest⟩ := covered entry (scopes ▸ inside) unowned below
  exact ⟨run, runs ▸ held, by simpa only [scopeIds, scopes] using stands, rest⟩

/-- **Entering a scope occurrence for an owner** keeps it: what every feature but Multi-Instance and Compensation does. -/
theorem Covered.enterOwned {frame : Bool} (covered : Covered s) (formed : WellFormed program s) {element : ElementId}
    {parent : ScopeOccurrenceId} {owner : OccurrenceId} (locals : List (String × Value)) :
    Covered (s.enterScope element parent locals (some owner) frame).1 := by
  have fresh := scopes_fresh formed (parent := parent) (element := element)
  rw [enterScope_eq]
  intro entry inside unowned below
  rw [scopes_eq] at inside
  rcases mem_scopeList_insert_sub inside with rfl | old
  · cases unowned
  · obtain ⟨run, held, stands, rest⟩ := covered entry (by rw [scopes_eq]; exact old) unowned below
    refine ⟨run, held, ?_, rest⟩
    obtain ⟨body, member, named⟩ := List.mem_map.mp stands
    exact List.mem_map.mpr ⟨body, by
      rw [scopes_eq] at member ⊢
      exact mem_scopeList_insert_of formed.distinct.scopesKeyed member (fresh body (by rw [scopes_eq]; exact member)), named⟩

/-- **Clearing a scope occurrence's inside** keeps it: a run goes only with what lies below its body's scope occurrence. -/
theorem Covered.cleared (covered : Covered s) (formed : WellFormed program s) {scope : ScopeOccurrenceId}
    (present : scope ∈ scopeIds s) {keep : List OccurrenceId} (cleared : Cleared s t scope keep) : Covered t := by
  intro entry inside unowned below
  obtain ⟨old, outside⟩ := (cleared.scopes entry).mp inside
  obtain ⟨run, held, stands, linked, active⟩ := covered entry old unowned below
  have away : ¬ Within s run.scope scope := fun within =>
    outside ⟨.parent entry run.scope scope old linked within, fun same =>
      parent_not_within formed old linked (same ▸ within)⟩
  obtain ⟨body, member, named⟩ := List.mem_map.mp stands
  refine ⟨run, ?_, List.mem_map.mpr ⟨body, (cleared.scopes body).mpr ⟨member, fun strictly => away (named ▸ strictly.1)⟩, named⟩,
    linked, active⟩
  rw [cleared.bodies]
  refine List.mem_filter.mpr ⟨held, ?_⟩
  simp only [Bool.not_eq_true']
  exact Bool.eq_false_iff.mpr fun contains => away ((inside_iff formed present _).mp (List.contains_iff_mem.mp contains))

/-- **Storing a body's run once its instances are entered** covers each of them, and keeps the others covered. -/
theorem shaped_covered {ctx : Ctx} {loop : MultiInstance} {queued : State} {base : MultiInstanceRun}
    {instances : List Iteration} {count : Nat} {running : ActiveIndex} (covered : Covered s)
    (shaped : Shaped ctx loop s base queued instances count running)
    (body : base.scope ∈ scopeIds s)
    (parents : ∀ entry ∈ queued.scopes, Iteration.active entry.id ∈ instances → entry.parent = some base.scope)
    (only : ∀ run ∈ s.slots.multiInstances, run.occurrence = base.occurrence → run = base) :
    Covered (Feature.MultiInstance.setRun queued (begunRun base instances count running)) := by
  have scopes : (Feature.MultiInstance.setRun queued (begunRun base instances count running)).scopes = queued.scopes := by
    rw [Laws.MultiInstance.setRun_eq]
  have stay : ∀ {x}, x ∈ scopeIds s →
      x ∈ scopeIds (Feature.MultiInstance.setRun queued (begunRun base instances count running)) := fun stands => by
    obtain ⟨entry, member, named⟩ := List.mem_map.mp stands
    exact List.mem_map.mpr ⟨entry, scopes ▸ shaped.kept entry member, named⟩
  have mine : begunRun base instances count running ∈
      (Feature.MultiInstance.setRun queued (begunRun base instances count running)).slots.multiInstances := by
    rw [multiInstances_eq, Laws.MultiInstance.setRun_runs, mem_multiInstanceList_insert]; exact .inl rfl
  have view : (begunRun base instances count running).instances = instances := by
    unfold begunRun; exact instances_mk_slotsOf
  have entered : ∀ entry ∈ queued.scopes, Iteration.active entry.id ∈ instances →
      ∃ run ∈ (Feature.MultiInstance.setRun queued (begunRun base instances count running)).slots.multiInstances,
        run.scope ∈ scopeIds (Feature.MultiInstance.setRun queued (begunRun base instances count running)) ∧
        entry.parent = some run.scope ∧ Iteration.active entry.id ∈ run.instances :=
    fun entry inside active => ⟨_, mine, stay body, parents entry inside active, by rw [view]; exact active⟩
  intro entry inside unowned below
  rw [scopes] at inside
  rcases shaped.covered entry inside with old | active
  · obtain ⟨run, held, stands, linked, active⟩ := covered entry old unowned below
    by_cases same : run.occurrence = base.occurrence
    · obtain rfl := only run held same
      refine entered entry inside ?_
      obtain ⟨index, slot⟩ := List.mem_iff_getElem?.mp active
      have closed : index ∉ Feature.MultiInstance.opening loop.mode run := fun opening => by
        rw [shaped.opens.waits index opening] at slot; cases slot
      have kept := shaped.opens.unopened index closed
      rw [view, slot] at kept
      exact List.mem_of_getElem? kept
    · refine ⟨run, ?_, stay stands, linked, active⟩
      rw [multiInstances_eq, Laws.MultiInstance.setRun_runs, mem_multiInstanceList_insert, ← multiInstances_eq, shaped.slots]
      exact .inr ⟨held, same⟩
  · exact entered entry inside active

/-- **Leaving a scope occurrence** keeps it. -/
theorem Covered.left (covered : Covered s) (formed : WellFormed program s) {scope : ScopeOccurrenceId}
    (present : scope ∈ scopeIds s) : Covered (s.leaveScope le scope) := by
  have left := leaveScope_left (le := le) formed present
  have cleared := clearInside_cleared (le := le) formed present []
  intro entry inside unowned below
  obtain ⟨old, outside⟩ := (left.scopes entry).mp inside
  obtain ⟨run, held, stands, linked, active⟩ := covered entry old unowned below
  have away : ¬ Within s run.scope scope := fun within => outside (.parent entry run.scope scope old linked within)
  obtain ⟨body, member, named⟩ := List.mem_map.mp stands
  refine ⟨run, ?_, List.mem_map.mpr ⟨body, (left.scopes body).mpr ⟨member, fun within => away (named ▸ within)⟩, named⟩,
    linked, active⟩
  rw [(leaveScope_slots s scope).2.1, cleared.bodies]
  refine List.mem_filter.mpr ⟨held, ?_⟩
  simp only [Bool.not_eq_true']
  exact Bool.eq_false_iff.mpr fun contains => away ((inside_iff formed present _).mp (List.contains_iff_mem.mp contains))

/-- Setting a body's run that keeps every slot of a scope occurrence that stands keeps it. -/
theorem Covered.setRun (covered : Covered s) {next : MultiInstanceRun}
    (kept : ∀ run ∈ s.slots.multiInstances, run.occurrence = next.occurrence → next.scope = run.scope ∧
      ∀ entry ∈ s.scopes, Iteration.active entry.id ∈ run.instances → Iteration.active entry.id ∈ next.instances) :
    Covered (Feature.MultiInstance.setRun s next) := by
  have scopes : (Feature.MultiInstance.setRun s next).scopes = s.scopes := by rw [Laws.MultiInstance.setRun_eq]
  intro entry inside unowned below
  rw [scopes] at inside
  obtain ⟨run, held, stands, linked, active⟩ := covered entry inside unowned below
  have stands' : ∀ {x}, x ∈ scopeIds s → x ∈ scopeIds (Feature.MultiInstance.setRun s next) := fun stands => by
    simpa only [scopeIds, scopes] using stands
  by_cases same : run.occurrence = next.occurrence
  · obtain ⟨scope, slots⟩ := kept run held same
    refine ⟨next, ?_, scope ▸ stands' stands, scope ▸ linked, slots entry inside active⟩
    rw [multiInstances_eq, Laws.MultiInstance.setRun_runs, mem_multiInstanceList_insert]; exact .inl rfl
  · refine ⟨run, ?_, stands' stands, linked, active⟩
    rw [multiInstances_eq, Laws.MultiInstance.setRun_runs, mem_multiInstanceList_insert, ← multiInstances_eq]
    exact .inr ⟨held, same⟩

/-- **An instance that ends leaves the others covered**: its own scope occurrence is gone, the rest keep their slots. -/
theorem leftWith_covered (covered : Covered s) (formed : WellFormed program s) {run : MultiInstanceRun}
    (held : run ∈ s.slots.multiInstances) {index : Nat} {scope : ScopeOccurrenceId} (present : scope ∈ scopeIds s)
    (slot : run.instances[index]? = some (.active scope)) {how : InstanceEnd} {results : List String} :
    Covered (leftWith le s scope (recorded run index how results)) := by
  have left := leaveScope_left (le := le) formed present
  refine (covered.left formed present).setRun fun other inside same => ?_
  have old : other ∈ s.slots.multiInstances := by
    rw [(leaveScope_slots s scope).2.1, (clearInside_cleared (le := le) formed present []).bodies] at inside
    exact (List.mem_filter.mp inside).1
  obtain rfl : other = run := Proofs.MultiInstance.runs_unique old held same
  refine ⟨rfl, fun entry stands active => ?_⟩
  obtain ⟨at_, found⟩ := List.mem_iff_getElem?.mp active
  have differs : index ≠ at_ := fun equal => by
    rw [← equal, slot] at found
    exact ((left.scopes entry).mp stands).2 (Iteration.active.inj (Option.some.inj found) ▸ .refl _)
  rw [(Laws.MultiInstance.recorded_instances other index how results).trans (endedBy_instances_of slot how)]
  exact List.mem_of_getElem? (i := at_) (by rw [List.getElem?_set_ne differs]; exact found)

section CommitCovered
open Kernel.Laws.Step
open Kernel.Step (RunLog orderJournal)

variable {schedule : BranchSchedule} {start after : State} {log : RunLog}

/-- **The commit keeps it**: each run stands after it under its renamed body, since standing bodies are renamed apart. -/
theorem commit_covered (formed : WellFormed program s) (framed : Kernel.Proofs.MultiInstance.RunsFramed program s) (counted : CountersFrom start s)
    (batches : s.batchSignals = [] ∧ s.batchTokens = [] ∧ s.batchIntents = [])
    (keys : ∀ occurrence ∈ s.occurrences, occurrence.id.scope = occurrence.scope) (covered : Covered s)
    (made : orderJournal schedule start (.ok (s, log)) = .ok after) : Covered after := by
  have ran := orderJournal_spec formed counted batches made
  have facts := ordered_facts log formed counted batches
  have fixes : Fixes (commitRenaming schedule start log (ordered log s)) := renameBy_fixes _
  have historic := historic_of facts.issued facts.rooted
  have stands : ∀ k v, s.slots.multiInstanceMap[k]? = some v → ∃ o ∈ s.occurrences, o.id = k := fun k v found => by
    obtain ⟨⟨o, member, same, -⟩, -⟩ := (framed.framed (v.asRun k)
      (mem_multiInstanceList.mpr (by simpa only [run_occurrence, record_run] using found))).owned
    exact ⟨o, member, by simpa only [run_occurrence] using same⟩
  have kept : ∀ run ∈ s.slots.multiInstances,
      renamedBody (commitRenaming schedule start log (ordered log s)) run ∈ after.slots.multiInstances := fun run held => by
    have apart : ∀ a b a' b', s.slots.multiInstanceMap[a]? = some a' → s.slots.multiInstanceMap[b]? = some b' →
        renameId (commitRenaming schedule start log (ordered log s)) a =
          renameId (commitRenaming schedule start log (ordered log s)) b → a = b := fun a b _ _ foundA foundB same => by
      obtain ⟨oa, aIn, rfl⟩ := stands a _ foundA
      obtain ⟨ob, bIn, rfl⟩ := stands b _ foundB
      exact renamed_apart facts.counted facts.issued facts.owned facts.rooted keys (facts.issued.occurrences oa aIn) bIn same
    have moved := Keyed.rekey_getElem?_of (g := fun record : MultiInstanceRecord =>
      { record with
        scope := renameScope (commitRenaming schedule start log (ordered log s)) record.scope
        iterations := record.iterations.map fun _ => renameIteration (commitRenaming schedule start log (ordered log s))
        active := record.active.foldl (fun renamed scope items =>
          activeMerge renamed (renameScope (commitRenaming schedule start log (ordered log s)) scope) items) ∅ })
      apart (mem_multiInstanceList.mp held)
    rw [multiInstances_eq, mem_multiInstanceList, compact_slots ran, renameSlots_eq]
    simp only [MultiInstanceRun.asRecord] at moved ⊢
    exact moved
  intro entry inside unowned below
  obtain ⟨e, eIn, rfl⟩ := compact_scope_eq ran inside
  have eIn : e ∈ s.scopes := eIn
  have up : (renameScope (commitRenaming schedule start log (ordered log s)) e.id).parent? =
      e.id.parent?.map (renameScope (commitRenaming schedule start log (ordered log s))) :=
    renamed_parent fixes (ScopeIssued.layered (historic.issued eIn))
  simp only [ScopeOccurrence.parent_eq, up, Option.isSome_map] at below
  obtain ⟨run, held, body, linked, active⟩ := covered e eIn (Option.map_eq_none_iff.mp unowned)
    (by simpa only [ScopeOccurrence.parent_eq] using below)
  refine ⟨_, kept run held, Kernel.Proofs.Former.compact_standing ran body, ?_, ?_⟩
  · simp only [ScopeOccurrence.parent_eq] at linked ⊢
    rw [up, linked]; rfl
  · rw [renamedBody_instances]
    exact List.mem_map.mpr ⟨_, active, by simp⟩

end CommitCovered

/-! ## What a search reads -/

/-- **A real search keeps the place.** At a scope occurrence the search reads as ordinary, the element it was entered for
is on the level of the one around it, so its boundaries fire on their level. -/
theorem search_level (split : Split program s) (formed : WellFormed program s) (covered : Covered s)
    {entry holder : ScopeOccurrence} (inside : entry ∈ s.scopes) (held : holder ∈ s.scopes)
    (linked : entry.parent = some holder.id) (ordinary : scopeRole s entry.id = .ordinary) :
    ∃ element, entry.element = some element ∧ ilParent program element = level holder := by
  obtain ⟨element, named, at_⟩ := split entry inside holder held linked
  refine ⟨element, named, ?_⟩
  have found := scopeOf?_of_mem formed.distinct.scopesKeyed inside
  cases owned : entry.occurrence with
  | none =>
    have runs := covered.running formed inside owned (by rw [linked]; rfl)
    rw [Laws.Hooks.scopeRole_def] at ordinary
    simp only [runs, Bool.or_true, ite_true] at ordinary
    split at ordinary <;> cases ordinary
  | some owner =>
    rw [Laws.Hooks.scopeRole_def] at ordinary
    rw [owned] at at_
    obtain ⟨o, member, same, ⟨-, lies⟩ | ⟨body, -⟩⟩ := at_
    · exact lies
    · have looked : s.occurrence? owner = some o := same ▸ occurrence?_of_mem formed.distinct.occurrencesKeyed member
      simp only [found, Option.bind_some, owned, looked, Option.any_some, body, Bool.true_or, ite_true] at ordinary
      split at ordinary <;> cases ordinary

/-! ## A raise caught by its host

The host may be gone when the raise is popped, so the raise carries the place its origin had when it was queued. -/

/-- Where an origin with a host lies, in terms of the scope occurrences alone. -/
def OriginAt (program : Program) (s : State) (origin : Origin) : Prop :=
  origin.host.isSome = true → ∀ holder ∈ s.scopes, holder.id = origin.scope →
    ilParent program origin.element = level holder ∨ (Self holder origin.element ∧ holder.occurrence = none)

/-- Queuing a raise from begun work, naming that work's element and scope occurrence, records its place. -/
theorem OriginAt.queued (work : Work program s) {o : Occurrence} (member : o ∈ s.occurrences) (begun : o.begun = true)
    {origin : Origin} (element : origin.element = o.element) (scope : origin.scope = o.scope) :
    OriginAt program s origin := fun _ holder inside named => by
  rw [element]
  exact (work.begun o member begun holder inside (named.trans scope)).imp (·.2) (·.2)

/-- Whatever adds no scope occurrence under the origin's identifier keeps the place, the host's going included. -/
theorem OriginAt.kept {origin : Origin} (at_ : OriginAt program s origin)
    (scopes : ∀ holder ∈ t.scopes, holder.id = origin.scope → holder ∈ s.scopes) : OriginAt program t origin :=
  fun hosted holder inside named => at_ hosted holder (scopes holder inside named) named

/-- **A raise its host's boundary catches is on the host's level**, whether or not the host still stands. `rooted` is
`ScopePlaced`'s clause on the root. -/
theorem raise_level {hooks : Feature.Propagation.PropagationHooks} {ctx : Ctx} {raised : Raised} {origin : Origin}
    {after : State} {carried : Bool} (formed : WellFormed program s) (covered : Covered s)
    (uncompensated : ∀ scope, s.slots.compensation.held scope = false)
    (rooted : ∀ holder ∈ s.scopes, holder.id = State.root → holder.element = none)
    (at_ : OriginAt program s origin) (ran : Feature.Propagation.raise hooks ctx raised origin s = .ok (after, carried)) :
    (∃ host boundary, origin.host = some host ∧ boundary ∈ Feature.Propagation.boundariesOf ctx origin.element ∧
      ∀ holder ∈ s.scopes, holder.id = origin.scope → ilParent program origin.element = level holder) ∨
    Feature.Propagation.searchScopes hooks ctx raised origin s (s.scopeMap.size + 1) none
      (some ((Feature.Propagation.ownStart? ctx origin s).getD origin.scope)) = .ok (after, carried) := by
  rcases Laws.Propagation.raise_spec ran with ⟨boundary, writes, host, left, ⟨hosted, listed, ordinary⟩, -⟩ | searched
  · refine .inl ⟨host, boundary, hosted, listed, fun holder inside named => ?_⟩
    rcases at_ (by rw [hosted]; rfl) holder inside named with lies | ⟨⟨own, -⟩, unowned⟩
    · exact lies
    · exfalso
      have below : holder.parent.isSome = true := by
        cases linked : holder.parent with
        | some _ => rfl
        | none => rw [rooted holder inside ((formed.rooted.2.1 holder inside).mp linked)] at own; cases own
      have runs := covered.running formed inside unowned below
      have found := scopeOf?_of_mem formed.distinct.scopesKeyed inside
      rw [← named] at ordinary
      have role : scopeRole s holder.id = .multiInstanceInstance := by
        rw [Laws.Hooks.scopeRole_def]
        simp only [uncompensated, runs, Bool.or_true, ite_true, Bool.false_eq_true, ite_false]
      simp [runsAsInstance, found, own, role] at ordinary
  · exact .inr searched

end K5bSplit

#print axioms K5bSplit.enterScope_split
#print axioms K5bSplit.search_level
#print axioms K5bSplit.raise_level
#print axioms K5bSplit.shaped_covered
#print axioms K5bSplit.leftWith_covered
#print axioms K5bSplit.enterCalled_split
#print axioms K5bSplit.commit_split
#print axioms K5bSplit.commit_covered
