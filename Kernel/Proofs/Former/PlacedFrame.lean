module

public import Kernel.Proofs.Former.PlacedSources
public import Kernel.Laws.Population
public import Kernel.Laws.State.Begin
public import Kernel.Laws.Step.CompactedKeys

/-! # Proofs: the former lanes, the placement lane's frame

The frame records of `Kernel.Proofs.Frame.Alongside` for the placement lane under its model premise (`Placing`): every
state operation the hooks apply and every phase `Step` runs keeps it, from where the frame's provenance says the work
it adds comes (`Kernel.Proofs.Former.PlacedSources`), and a start's fresh instance holds it. `Kernel.Proofs.Step`
composes them with the registered records of `WellFormed` into what a committed start and a population run keep
(`PlacedAtStart`, `PlacedInPopulation`). Nothing executable imports this module.
-/

@[expose] public section

/-! ## Placement across compaction at commit (DC12)

`Placing` and `PlacedLane` across `Step.orderJournal`'s compaction (`Proofs.Frame.StepAlongside.runOrder`).

A commit renames every scope occurrence with its instance root (`Laws.Step.compact_instanceIn`), so an element placed
where a standing scope occurrence lies is placed where its renamed key lies; it keeps every element, flow, leave and
record kind, and leaves nothing queued, so every clause over queued work holds of nothing. The scope occurrences the
lane reads only while they stand were issued (`PlacedLane.issued`), and a renamed issued key stands only where it stood
(`Laws.Step.renameScope_apart`). Instance roots are kept apart only if they stand (`RootsStanding`), the premise the
lane does not carry.
-/

namespace Kernel.Proofs.Former

variable {schedule : BranchSchedule}

open Kernel Kernel.Step Kernel.Laws.State Kernel.Laws.Step
open Kernel.Laws.Compensation (recordElements)

section Compacts

variable {start : State} {log : RunLog} {s t : State}

/-- Issued instance roots the renaming keeps apart are covered by the scope occurrences the closure issued: the commit
renames the instances at them alone (`State.renameInstances`). -/
theorem instances_covers (issued : ∀ root ∈ s.slots.instances, ScopeIssued s root)
    (apart : ∀ a b, a ∈ s.slots.instances → b ∈ s.slots.instances →
      renameScope (commitRenaming schedule start log s) a = renameScope (commitRenaming schedule start log s) b → a = b) :
    Keyed.TouchedCovers (fun k v => (renameScope (commitRenaming schedule start log s) k, v)) ScopeOccurrenceId.fresh
      (touchedScopes s.issued) s.slots.instances :=
  ⟨fun k _ found committed => by
      rw [issued_fixed (schedule := schedule) (start := start) (log := log) (issued k (mem_of_found found)) committed],
    fun k _ found fresh => issued_listed (issued k (mem_of_found found)) fresh, touchedScopes_nodup _,
    fun k _ k' _ found found' same => apart k k' (mem_of_found found) (mem_of_found found') same⟩

/-- The instance entries a commit leaves: the settled state's, under their roots renamed, where the roots were issued
and the renaming keeps them apart (`instances_covers`). -/
theorem compact_instances (ran : compactSpec schedule start log s = .ok t)
    (issued : ∀ root ∈ s.slots.instances, ScopeIssued s root)
    (apart : ∀ a b, a ∈ s.slots.instances → b ∈ s.slots.instances →
      renameScope (commitRenaming schedule start log s) a = renameScope (commitRenaming schedule start log s) b → a = b) :
    t.slots.instances = s.slots.instances.foldl
      (fun renamed root data => renamed.insert (renameScope (commitRenaming schedule start log s) root) data) ∅ := by
  rcases compact_cases ran with ⟨empty, rfl⟩ | ⟨_, rfl⟩
  · simp only [renameScope_id (commitRenaming_empty empty)]
    exact (Keyed.rebuild_self _).symm
  have frame := advance_frame (commitRenaming schedule start log s) (assign schedule start log s).2 (renameState (commitRenaming schedule start log s) (commitPositioning schedule start log s) (commitRekey schedule start log s) s)
  unfold compacted
  rw [frame, renameState_eq]
  show renameInstances _ _ _ = _
  rw [renameInstances_eq, (instances_covers issued apart).movedAt.moveFound_eq rfl, Keyed.moveAll_def]

/-- An instance entry a commit leaves is a settled one under its root renamed. -/
theorem compact_instance_of (ran : compactSpec schedule start log s = .ok t)
    (issued : ∀ root ∈ s.slots.instances, ScopeIssued s root)
    (apart : ∀ a b, a ∈ s.slots.instances → b ∈ s.slots.instances →
      renameScope (commitRenaming schedule start log s) a = renameScope (commitRenaming schedule start log s) b → a = b)
    {root : ScopeOccurrenceId} {data : InstanceData} (found : t.slots.instances[root]? = some data) :
    ∃ old, s.slots.instances[old]? = some data ∧ renameScope (commitRenaming schedule start log s) old = root := by
  rw [compact_instances ran issued apart] at found
  obtain ⟨old, kept, was, rest⟩ := Keyed.rekey_getElem? (g := fun data => data) found
  obtain ⟨named, rfl⟩ := rest
  exact ⟨old, was, named⟩

/-- A settled instance entry stays under its root renamed, when the roots were issued and the renaming keeps them
apart. -/
theorem compact_instance (ran : compactSpec schedule start log s = .ok t)
    (issued : ∀ root ∈ s.slots.instances, ScopeIssued s root)
    (apart : ∀ a b, a ∈ s.slots.instances → b ∈ s.slots.instances →
      renameScope (commitRenaming schedule start log s) a = renameScope (commitRenaming schedule start log s) b → a = b)
    {root : ScopeOccurrenceId} {data : InstanceData} (found : s.slots.instances[root]? = some data) :
    t.slots.instances[renameScope (commitRenaming schedule start log s) root]? = some data := by
  rw [compact_instances ran issued apart]
  exact Keyed.rekey_getElem?_of (g := fun data => data)
    (fun a b _ _ aFound bFound same => apart a b (mem_of_found aFound) (mem_of_found bFound) same) found

/-- An issued key's parent was issued. -/
theorem issued_parent {x p : ScopeOccurrenceId} (issued : ScopeIssued s x) (link : x.parent? = some p) :
    ScopeIssued s p := by
  obtain ⟨segment, segments⟩ := ScopeOccurrenceId.parent?_eq_some.mp link
  have parent := (show ScopeIssued s (.ofSegments (segment :: p.segments)) by
    rw [← segments, ScopeOccurrenceId.ofSegments_eta]; exact issued).parent
  rwa [ScopeOccurrenceId.ofSegments_eta] at parent

/-- An issued key the commit renames onto a standing one stood. -/
theorem compact_present (ran : compactSpec schedule start log s = .ok t) (counted : CountersFrom start s) (rooted : Rooted s)
    {x : ScopeOccurrenceId} (issued : ScopeIssued s x) (present : renameScope (commitRenaming schedule start log s) x ∈ scopeIds t) :
    x ∈ scopeIds s := by
  rw [scopeIds, ← standingKeys, compact_scopes ran] at present
  obtain ⟨y, standing, same⟩ := List.mem_map.mp present
  rw [renameScope_apart counted rooted issued standing same.symm]
  exact standing

/-- A standing scope occurrence stands, renamed, after the commit. -/
theorem compact_standing (ran : compactSpec schedule start log s = .ok t) {x : ScopeOccurrenceId} (present : x ∈ scopeIds s) :
    renameScope (commitRenaming schedule start log s) x ∈ scopeIds t := by
  rw [scopeIds, ← standingKeys, compact_scopes ran]
  exact List.mem_map_of_mem present

end Compacts

/-- A commit's renaming keeps the root an instance chain ends at, renamed. -/
theorem chainRoot_renamed {start s : State} {log : RunLog} (rooted : Rooted s) (chain : List ScopeOccurrence) :
    chainRoot (chain.map (renamedScope (commitRenaming schedule start log s))) =
      renameScope (commitRenaming schedule start log s) (chainRoot chain) := by
  unfold chainRoot
  rw [List.getLast?_map]
  rcases chain.getLast? with _ | last
  · exact (renameScope_root rooted (renameBy_fixes _)).symm
  · by_cases called : last.calledInstance.isSome = true
    · simp [called]
    · simp [called, renameScope_root rooted (renameBy_fixes _)]

section Placing

variable {program : Program} {start state : State} {log : RunLog} {after : State}

/-- **A standing scope occurrence keeps its instance root across the commit**, renamed, and that root stands. -/
theorem orderJournal_instanceRoot (formed : WellFormed program state) (counted : CountersFrom start state)
    (batches : state.batchSignals = [] ∧ state.batchTokens = [] ∧ state.batchIntents = [])
    (made : orderJournal schedule start (.ok (state, log)) = .ok after) {x : ScopeOccurrenceId} (present : x ∈ scopeIds state) :
    after.instanceRoot (renameScope (commitRenaming schedule start log (ordered log state)) x) =
        renameScope (commitRenaming schedule start log (ordered log state)) (state.instanceRoot x) ∧
      state.instanceRoot x ∈ scopeIds state := by
  have ran := orderJournal_spec formed counted batches made
  have facts := ordered_facts log formed counted batches
  have counted' := facts.counted
  have issued := facts.issued
  have rooted := facts.rooted
  obtain ⟨name, chain, reading, -⟩ := instanceIn_exists formed present
  have reading' : InstanceIn (ordered log state) x name chain := reading.transport (fun entry inside => reading.mem entry inside) rfl
  have renamed := compact_instanceIn ran counted' issued rooted formed.distinct.scopes reading'
  have distinct := compact_scopesNodup ran formed.distinct.scopes
  have before := instanceRoot_chain reading formed.distinct.scopesKeyed reading.mem
  refine ⟨?_, ?_⟩
  · rw [instanceRoot_chain renamed (compact_scopesKeyed ran formed.distinct.scopesKeyed) renamed.mem, before, chainRoot_renamed rooted]
  · rw [before]
    unfold chainRoot
    rcases last : chain.getLast? with _ | last'
    · exact formed.rooted.1
    · by_cases called : last'.calledInstance.isSome = true
      · simp only [called, ↓reduceIte]
        exact List.mem_map_of_mem (reading.mem last' (List.mem_of_getLast? last))
      · simp only [called, Bool.false_eq_true, ↓reduceIte]
        exact formed.rooted.1

/-- **Placement where a standing scope occurrence lies moves to its renamed key across the commit.** -/
theorem orderJournal_placedIn (formed : WellFormed program state) (counted : CountersFrom start state)
    (batches : state.batchSignals = [] ∧ state.batchTokens = [] ∧ state.batchIntents = [])
    (rootsIssued : ∀ root ∈ state.slots.instances, ScopeIssued state root) (rootsStanding : RootsStanding state)
    (made : orderJournal schedule start (.ok (state, log)) = .ok after) {element : ElementId} {x : ScopeOccurrenceId}
    (placed : PlacedIn program state element x) (present : x ∈ scopeIds state) :
    PlacedIn program after element (renameScope (commitRenaming schedule start log (ordered log state)) x) := by
  have ran := orderJournal_spec formed counted batches made
  have facts := ordered_facts log formed counted batches
  have counted' := facts.counted
  have rooted := facts.rooted
  obtain ⟨root, standing⟩ := orderJournal_instanceRoot formed counted batches made present
  intro data found
  rw [root] at found
  obtain ⟨old, was, same⟩ := compact_instance_of ran rootsIssued
    (fun a b aIn bIn same => renameScope_apart counted' rooted (rootsIssued a aIn) (rootsStanding b bIn) same) found
  have apart := renameScope_apart counted' rooted (rootsIssued old (mem_of_found was)) standing same
  exact placed data (apart ▸ was)

/-- **`RootsStanding` across the commit.** -/
theorem orderJournal_rootsStanding (formed : WellFormed program state) (counted : CountersFrom start state)
    (batches : state.batchSignals = [] ∧ state.batchTokens = [] ∧ state.batchIntents = []) (standing : RootsStanding state)
    (made : orderJournal schedule start (.ok (state, log)) = .ok after) : RootsStanding after := by
  have ran := orderJournal_spec formed counted batches made
  have facts := ordered_facts log formed counted batches
  have issued : ∀ root ∈ state.slots.instances, ScopeIssued state root := fun root member => by
    obtain ⟨entry, inside, rfl⟩ := List.mem_map.mp (standing root member)
    exact formed.issued.scopes entry inside
  intro root member
  obtain ⟨data, found⟩ := found_of_mem member
  obtain ⟨old, was, rfl⟩ := compact_instance_of ran issued
    (fun a b aIn bIn same => renameScope_apart facts.counted facts.rooted (issued a aIn) (standing b bIn) same) found
  exact compact_standing ran (standing old (mem_of_found was))

/-- A renamed record names only elements the record named. -/
theorem renamed_recordElements {r : Issue → Issue} {record : Compensable} {element : ElementId}
    (named : element ∈ recordElements (renameCompensable r record)) : element ∈ recordElements record := by
  rw [renameCompensable_eq] at named
  refine Laws.Compensation.recordElements_rekey record _ _ _ _ (fun child member => ?_) named
  obtain ⟨k, found⟩ := Keyed.mem_values_iff.mp member
  obtain ⟨old, kept, was, rest⟩ := renameRecords_of found
  obtain ⟨-, rfl⟩ := rest
  exact ⟨kept, Keyed.mem_values_iff.mpr ⟨old, was⟩, by rw [renameChild_eq]; rfl⟩

/-- What a renamed run resumes is what the run resumes, renamed, so of the same kind. -/
theorem resume_renamed {r : Issue → Issue} {run : CompensationRun} {renamed : Resume}
    (same : (renamedRun r run).resume = some renamed) : ∃ old, run.resume = some old ∧ renameResume r old = renamed :=
  Option.map_eq_some_iff.mp (renamedRun_resume r run ▸ same)

/-- **`PlacedLane` across the commit** (`Placing`'s `runOrder`, every field of `PlacedCore` and `PlacedLane`): the
renaming keeps the instance entries' roots apart by `PlacedLane.rootsStanding`. -/
theorem orderJournal_placedLane (formed : WellFormed program state) (counted : CountersFrom start state)
    (batches : state.batchSignals = [] ∧ state.batchTokens = [] ∧ state.batchIntents = [])
    (keys : ∀ occurrence ∈ state.occurrences, occurrence.id.scope = occurrence.scope)
    (held : PlacedLane program state)
    (made : orderJournal schedule start (.ok (state, log)) = .ok after) : PlacedLane program after := by
  have ran := orderJournal_spec formed counted batches made
  have moved := ordered_moved (schedule := schedule) (log := log) formed counted batches
  have facts := ordered_facts log formed counted batches
  have counted' := facts.counted
  have issued := facts.issued
  have owned := facts.owned
  have rooted := facts.rooted
  have quietSignals := facts.quietSignals
  have quietTokens := facts.quietTokens
  have quiet := compact_quiet ran ⟨quietSignals, quietTokens⟩
  have fixes : Fixes (commitRenaming schedule start log (ordered log state)) := renameBy_fixes _
  have historic := historic_of issued rooted
  have place : ∀ {element x}, PlacedIn program state element x → x ∈ scopeIds state →
      PlacedIn program after element (renameScope (commitRenaming schedule start log (ordered log state)) x) :=
    fun placed present => orderJournal_placedIn formed counted batches held.rootsIssued held.rootsStanding made placed present
  have present : ∀ {x}, ScopeIssued state x →
      renameScope (commitRenaming schedule start log (ordered log state)) x ∈ scopeIds after → x ∈ scopeIds state :=
    fun issuedX inside => compact_present ran counted' rooted issuedX inside
  have resumes : Laws.Step.resumesOf (allSignals after) = [] := by rw [quiet.1]; rfl
  -- A renamed occurrence carrying a join wait's renamed number is the wait's.
  have waiting : ∀ w ∈ state.slots.parked, ∀ old ∈ state.occurrences,
      renameId (commitRenaming schedule start log (ordered log state)) old.id =
        renameId (commitRenaming schedule start log (ordered log state)) w.occurrence → old.id = w.occurrence :=
    fun w wIn old oldIn same =>
      (renamed_apart counted' issued owned rooted keys (formed.settled.parked w wIn).1 oldIn same.symm).symm
  have apart : ∀ a b, a ∈ state.slots.instances → b ∈ state.slots.instances →
      renameScope (commitRenaming schedule start log (ordered log state)) a =
        renameScope (commitRenaming schedule start log (ordered log state)) b → a = b :=
    fun a b aIn bIn same => renameScope_apart counted' rooted (held.rootsIssued a aIn) (held.rootsStanding b bIn) same
  refine {
    placed := ⟨?rooted, ?entered, ?occurrences⟩
    rootsIssued := ?rootsIssued, rootDefinition := ?rootDefinition, scopes := ?scopes
    incoming := ?incoming, parked := ?parked, resumes := ?resumes, tokens := ?tokens, begins := ?begins
    occurs := ?occurs, completes := ?completes, compensates := ?compensates
    records := ?records, pending := ?pending, calledApart := ?calledApart, rootBare := ?rootBare, runs := ?runs
    raises := ?raises, issued := ?issued, waits := ?waits
    rootsStanding := orderJournal_rootsStanding formed counted batches held.rootsStanding made }
  case rooted =>
    obtain ⟨data, found⟩ := held.placed.rooted
    refine ⟨data, ?_⟩
    have kept := compact_instance ran held.rootsIssued apart found
    rwa [renameScope_root rooted fixes] at kept
  case entered =>
    intro root member called
    obtain ⟨old, inside, rfl⟩ := compact_scope_eq ran member
    obtain ⟨data, found⟩ := held.placed.entered old inside (by simpa using called)
    exact ⟨data, by simpa using compact_instance ran held.rootsIssued apart found⟩
  case occurrences =>
    intro o member data found
    obtain ⟨old, oldIn, rfl⟩ := compact_occurrence_eq ran member
    exact place (held.placed.occurrences old oldIn) (formed.owned.occurrenceScopes old oldIn) data found
  case rootsIssued =>
    intro root member
    obtain ⟨data, found⟩ := found_of_mem member
    obtain ⟨old, was, rfl⟩ := compact_instance_of ran held.rootsIssued apart found
    exact compact_scopeIssued ran counted' rooted (held.rootsIssued old (mem_of_found was))
  case rootDefinition =>
    intro root data found
    obtain ⟨old, was, rfl⟩ := compact_instance_of ran held.rootsIssued apart found
    rw [← held.rootDefinition old data was]
    exact renamed_root rooted fixes (ScopeIssued.layered (held.rootsIssued old (mem_of_found was)))
  case scopes =>
    intro entry member element parent named link standing
    obtain ⟨old, inside, rfl⟩ := compact_scope_eq ran member
    simp only [ScopeOccurrence.parent_eq] at link
    rw [renamed_parent fixes (ScopeIssued.layered (historic.issued inside))] at link
    obtain ⟨p, oldLink, rfl⟩ := Option.map_eq_some_iff.mp link
    have pIssued := issued_parent (historic.issued inside) oldLink
    have pPresent := present pIssued standing
    exact place (held.scopes old inside element p named (by simpa using oldLink) pPresent) pPresent
  case incoming =>
    intro o member flow target incoming targeted
    obtain ⟨old, oldIn, rfl⟩ := compact_occurrence_eq ran member
    exact held.incoming old oldIn flow target incoming targeted
  case parked =>
    intro w member o oMember same target targeted
    obtain ⟨w, wIn, rfl⟩ := compact_parked_of ran member
    obtain ⟨old, oldIn, rfl⟩ := compact_occurrence_eq ran oMember
    have link := waiting w wIn old oldIn same
    exact place (held.parked w wIn old oldIn link target targeted) (formed.owned.occurrenceScopes old oldIn)
  case resumes =>
    intro run member id leave resumed
    obtain ⟨run, runIn, rfl⟩ := compact_runs_of ran moved member
    obtain ⟨old, was, renamed⟩ := resume_renamed resumed
    obtain ⟨i, rfl, -⟩ := renameResume_completes.mp renamed
    exact held.resumes run runIn i leave was
  case tokens => intro _ _ _ _ queued; rw [quiet.2] at queued; cases queued
  case begins => intro request queued; exact absurd queued (quiet_queued quiet)
  case occurs =>
    rintro element scope leave (⟨_, _, _, signal⟩ | resumed | ⟨run, member, resumed⟩)
    · rw [quiet.1] at signal; cases signal
    · rw [resumes] at resumed; cases resumed
    obtain ⟨run, runIn, rfl⟩ := compact_runs_of ran moved member
    obtain ⟨old, was, renamed⟩ := resume_renamed resumed
    obtain ⟨scope', rfl, rfl⟩ := renameResume_occurs.mp renamed
    have at' : OccurAt state element scope' leave := .inr (.inr ⟨run, runIn, was⟩)
    obtain ⟨placed, flows⟩ := held.occurs element scope' leave at'
    have scopeIssued := held.issued scope' (.inl ⟨element, leave, at'⟩)
    exact ⟨fun inside => place (placed (present scopeIssued inside)) (present scopeIssued inside), flows⟩
  case completes => intro _ _ _ _ signal; rw [quiet.1] at signal; cases signal
  case compensates => intro _ _ resumed; rw [resumes] at resumed; cases resumed
  case raises => intro _ _ signal; rw [quiet.1] at signal; cases signal
  case records =>
    intro record member standing element named
    obtain ⟨k, found⟩ := Keyed.mem_values_iff.mp member
    obtain ⟨old, y, yFound, rest⟩ := compact_retained_of ran moved found
    obtain ⟨-, rfl⟩ := rest
    have yIn := Keyed.mem_values_iff.mpr ⟨old, yFound⟩
    replace named := renamed_recordElements named
    rw [renameCompensable_eq] at standing ⊢
    have yPresent := present (held.issued y.scope (.inr (.inr (.inl ⟨y, yIn, rfl⟩)))) standing
    exact place (held.records y yIn yPresent element named) yPresent
  case pending =>
    intro run member standing record recordIn element named
    obtain ⟨run, runIn, rfl⟩ := compact_runs_of ran moved member
    obtain ⟨k, found⟩ := Keyed.mem_values_iff.mp recordIn
    obtain ⟨old, x, xFound, rest⟩ := renamedRun_pending found
    obtain ⟨-, rfl⟩ := rest
    have xIn := Keyed.mem_values_iff.mpr ⟨old, xFound⟩
    replace named := renamed_recordElements named
    have runPresent := present
      (held.issued run.scope (.inr (.inr (.inr (.inl ⟨run, runIn, rfl, nonempty_of_found xFound⟩))))) standing
    exact place (held.pending run runIn runPresent x xIn element named) runPresent
  case calledApart =>
    intro entry member called
    obtain ⟨old, inside, rfl⟩ := compact_scope_eq ran member
    obtain ⟨elements, owners⟩ := held.calledApart old inside (by simpa using called)
    refine ⟨elements, fun owner ownerIn link => ?_⟩
    obtain ⟨o, oIn, rfl⟩ := compact_occurrence_eq ran ownerIn
    obtain ⟨a, was, same⟩ := Option.map_eq_some_iff.mp link
    obtain ⟨holder, holderIn, named, -⟩ := formed.owned.scopeOwners old inside a was
    have apart := renamed_apart counted' issued owned rooted keys (named ▸ issued.occurrences holder holderIn) oIn same
    exact owners o oIn (by rw [was, apart])
  case rootBare =>
    intro entry member
    obtain ⟨old, inside, rfl⟩ := compact_scope_eq ran member
    have bare := held.rootBare old inside
    simp only [ScopeOccurrence.parent_eq] at bare ⊢
    rw [renamed_parent fixes (ScopeIssued.layered (historic.issued inside))]
    simpa using bare
  case runs =>
    intro run member standing
    obtain ⟨run, runIn, rfl⟩ := compact_bodies ran member
    have runPresent := present (held.issued run.scope (.inr (.inr (.inr (.inr ⟨run, runIn, rfl⟩))))) standing
    exact place (held.runs run runIn runPresent) runPresent
  case issued =>
    rintro x (⟨element, leave, at'⟩ | ⟨_, _, signal, -⟩ | ⟨record, member, rfl⟩ | ⟨run, member, rfl, pending⟩ |
      ⟨run, member, rfl⟩)
    · rcases at' with ⟨_, _, _, signal⟩ | resumed | ⟨run, member, resumed⟩
      · rw [quiet.1] at signal; cases signal
      · rw [resumes] at resumed; cases resumed
      obtain ⟨run, runIn, rfl⟩ := compact_runs_of ran moved member
      obtain ⟨old, was, renamed⟩ := resume_renamed resumed
      obtain ⟨scope', rfl, rfl⟩ := renameResume_occurs.mp renamed
      exact compact_scopeIssued ran counted' rooted (held.issued scope' (.inl ⟨_, _, .inr (.inr ⟨run, runIn, was⟩)⟩))
    · rw [quiet.1] at signal; cases signal
    · obtain ⟨k, found⟩ := Keyed.mem_values_iff.mp member
      obtain ⟨old, y, yFound, rest⟩ := compact_retained_of ran moved found
      obtain ⟨-, rfl⟩ := rest
      have yIn := Keyed.mem_values_iff.mpr ⟨old, yFound⟩
      rw [renameCompensable_eq]
      exact compact_scopeIssued ran counted' rooted (held.issued y.scope (.inr (.inr (.inl ⟨y, yIn, rfl⟩))))
    · obtain ⟨run, runIn, rfl⟩ := compact_runs_of ran moved member
      have nonempty : run.pending ≠ ∅ := fun empty => pending (Std.ExtTreeMap.ext_getElem? fun k => by
        cases found : (renamedRun (commitRenaming schedule start log (ordered log state)) run).pending[k]? with
        | none => simp
        | some record =>
          obtain ⟨old, kept, was, -⟩ := renamedRun_pending found
          rw [empty] at was
          simp at was)
      exact compact_scopeIssued ran counted' rooted
        (held.issued run.scope (.inr (.inr (.inr (.inl ⟨run, runIn, rfl, nonempty⟩)))))
    · obtain ⟨run, runIn, rfl⟩ := compact_bodies ran member
      exact compact_scopeIssued ran counted' rooted (held.issued run.scope (.inr (.inr (.inr (.inr ⟨run, runIn, rfl⟩)))))
  case waits =>
    intro w member o oMember same
    obtain ⟨w, wIn, rfl⟩ := compact_parked_of ran member
    obtain ⟨old, oldIn, rfl⟩ := compact_occurrence_eq ran oMember
    have link := waiting w wIn old oldIn same
    simp only [held.waits w wIn old oldIn link, renameId_eq]

/-- **`Placing` across the commit** (`Placing`'s `runOrder`). -/
theorem orderJournal_placing (formed : WellFormed program state) (counted : CountersFrom start state)
    (batches : state.batchSignals = [] ∧ state.batchTokens = [] ∧ state.batchIntents = [])
    (keys : ∀ occurrence ∈ state.occurrences, occurrence.id.scope = occurrence.scope)
    (held : Placing program state)
    (made : orderJournal schedule start (.ok (state, log)) = .ok after) : Placing program after := fun references =>
  orderJournal_placedLane formed counted batches keys (held references) made

end Placing

end Kernel.Proofs.Former

namespace Kernel.Proofs.Former

variable {le : Issue → Issue → Bool}

open Kernel
open Kernel.Laws.IL (ReferencesPlaced)
open Kernel.Laws.State (WellFormed Within StrictlyWithin scopeIds)
open Kernel.Proofs.Frame

section Operations

variable {program : Program} {s : State}

/-- Scope identifiers read only the scope occurrences. -/
theorem scopeIds_congr {t : State} (scopes : t.scopes = s.scopes) : scopeIds t = scopeIds s := by
  unfold scopeIds; rw [scopes]

/-- A standing scope occurrence is a scope identifier. -/
theorem stands_present {x : ScopeOccurrenceId} (stands : Laws.Step.ScopeStands s x) : x ∈ scopeIds s := by
  obtain ⟨entry, member, named⟩ := stands
  exact List.mem_map.mpr ⟨entry, member, named⟩

/-- A reservation still to be made in a lane state is placed as the lane reads one. -/
theorem occurAt_placed (lane : PlacedLane program s) {element : ElementId} {x : ScopeOccurrenceId} {leave : Leave}
    (pending : OccurAt s element x leave) : OccurPlaced program s element x leave :=
  ⟨lane.occurs element x leave pending, lane.issued x (.inl ⟨element, leave, pending⟩)⟩

/-- A placed reservation stays placed in a state with the same scope occurrences and instance entries that issued no
less. -/
theorem OccurPlaced.same {t : State} {element : ElementId} {x : ScopeOccurrenceId} {leave : Leave}
    (placed : OccurPlaced program s element x leave) (scopeMap : t.scopeMap = s.scopeMap)
    (instances : t.slots.instances = s.slots.instances) (ordinals : t.scopeOrdinals = s.scopeOrdinals)
    (table : Laws.State.TableGrows s t := by exact .of_eq rfl) :
    OccurPlaced program t element x leave :=
  have scopes := Laws.State.scopes_congr scopeMap
  ⟨⟨fun stands => (placed.1.1 (scopeIds_congr scopes ▸ stands)).same scopeMap fun _ _ found => instances ▸ found,
    placed.1.2⟩, (Laws.State.ScopeGrows.of_same (scopeIds_congr scopes) ordinals table).issued placed.2⟩

/-- A placed begin stays placed in a state with the same scope occurrences, instance entries and occurrences. -/
theorem BeginPlaced.same {t : State} {request : BeginRequest} (placed : BeginPlaced program s request)
    (scopes : t.scopeMap = s.scopeMap) (instances : t.slots.instances = s.slots.instances)
    (occurrences : t.occurrences = s.occurrences) : BeginPlaced program t request :=
  ⟨placed.element.same scopes fun _ _ found => instances ▸ found, fun o member named =>
    (placed.reserved o (occurrences ▸ member) named).same scopes fun _ _ found => instances ▸ found, placed.incoming⟩

/-- A change of the variable sets alone keeps the lane. -/
theorem PlacedLane.sameBut {t : State} (lane : PlacedLane program s) (same : Laws.State.SameButVariables s t) :
    PlacedLane program t :=
  lane.queue same.scopeMap (by rw [same.slots]) same.scopeOrdinals (.of_eq same.issued) (fun _ member => same.occurrences ▸ member)
    same.tokens same.slots fun _ member => .inl (same.signals ▸ member)

/-- Flow tokens queued where a continuation says keep the lane (`Laws.Flow.LeavesFrom`). -/
theorem PlacedLane.emitted (refs : ReferencesPlaced program) (formed : WellFormed program s) (lane : PlacedLane program s)
    {occurrence : Occurrence} {flows : List FlowId} {source : Option FlowSource}
    (stands : ∃ entry ∈ s.scopes, entry.id = occurrence.scope)
    (leaves : Laws.Flow.LeavesFrom (fun held => WellFormed program held ∧ Placing program held) program s occurrence
      (.flows flows)) : PlacedLane program (s.emit flows occurrence.scope source) := by
  have tokens := Laws.State.allQueuedTokens_emit s flows occurrence.scope source
  rw [Laws.State.emit_eq] at tokens ⊢
  refine lane.within formed rfl rfl rfl (.refl _) (fun _ member => .inl member) listKept
    (fun x inside => listExtended (list := Laws.State.allQueuedTokens s)
      (fun token member => ⟨fun flow scope _ same target ends => ?_, fun _ same => ?_⟩) x
      (by rwa [tokens] at inside)) listKept listKept listKept listKept
  · obtain ⟨named, inside, rfl⟩ := List.mem_map.mp member
    obtain ⟨rfl, rfl, rfl⟩ := Token.flow.inj same
    exact (leavesFrom_placed refs formed stands leaves _ inside target ends).same rfl (.refl _)
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp member
    exact Token.noConfusion same

/-- A join wait parked on the flow its begun occurrence arrived by, in its scope occurrence, keeps the lane. -/
theorem PlacedLane.parkedAt (formed : WellFormed program s) (lane : PlacedLane program s) {waiting : Parked}
    (found : ∃ occurrence ∈ s.occurrences, occurrence.id = waiting.occurrence ∧ occurrence.begun = true ∧
      occurrence.scope = waiting.occurrence.scope ∧ occurrence.incoming = some waiting.flow) :
    PlacedLane program (s.park waiting) := by
  rw [Laws.State.park_eq]
  obtain ⟨occurrence, member, rest⟩ := found
  obtain ⟨named, -, lies, arrived⟩ := rest
  refine lane.within formed rfl rfl rfl (.refl _) (fun _ member => .inl member) listKept listKept listKept listKept
    listKept (fun x parked => ?_)
  rcases Laws.State.mem_parkedList_insert.mp parked with rfl | ⟨old, -⟩
  rotate_left
  · exact .inl old
  refine .inr fun o inside same => ?_
  obtain rfl := Laws.State.nodup_map_eq formed.distinct.occurrences inside member (same.trans named.symm)
  exact ⟨lies, fun target ends => ((occurrence_placed lane inside).alike
    (lane.incoming o inside _ target arrived ends)).same rfl (.refl _)⟩

/-- A reservation taken off a queue that kept the lane is placed where it reserves (`Laws.State.Popped`). -/
theorem popped_placed (refs : ReferencesPlaced program) {element : ElementId} {scope : ScopeOccurrenceId}
    (popped : ∃ leave writes rule offers, Laws.State.Popped (fun t => WellFormed program t ∧ Placing program t)
      (.occur element scope leave writes rule offers) s) (stands : scope ∈ scopeIds s) : PlacedIn program s element scope := by
  obtain ⟨leave, writes, rule, popped⟩ := popped
  obtain ⟨offers, popped⟩ := popped
  obtain ⟨queue, _, held, rest₁⟩ := popped
  obtain ⟨found, same⟩ := rest₁
  have scopes : s.scopeMap = queue.scopeMap := by rw [same]
  have instances : s.slots.instances = queue.slots.instances := by rw [same]
  have queued : Signal.occur element scope leave writes rule offers ∈ (Laws.State.allSignals queue) :=
    Laws.State.mem_allSignals_of found
  exact (((held.2 refs).occurs element scope leave (.inl ⟨writes, rule, offers, queued⟩)).1
    (scopeIds_congr (Laws.State.scopes_congr scopes) ▸ stands)).same
    scopes fun _ _ found => instances ▸ found

/-- A reservation of an element placed where it reserves, in a standing scope occurrence, keeps the lane: its record
takes the identity issued next. -/
theorem PlacedLane.reserved (formed : WellFormed program s) (lane : PlacedLane program s) {element : ElementId}
    {scope : ScopeOccurrenceId} (stands : scope ∈ scopeIds s) (placed : PlacedIn program s element scope) (role : ActivationRole := .element) (continuation : Continuation := .flow) (released : Option FlowSource := none) :
    PlacedLane program (s.reserve element scope role continuation released).1 := by
  have reserves := Laws.State.reserve_reserves s element scope role continuation released
  have instances : (s.reserve element scope role continuation released).1.slots.instances = s.slots.instances := by rw [reserves.slots]
  refine lane.within formed reserves.scopeMap instances reserves.scopeOrdinals (reserves.table formed.issuer)
    (fun o member => ?_) (fun _ member => .inl (reserves.signals ▸ member)) (fun _ member => .inl (reserves.tokens ▸ member))
    (fun _ member => .inl (reserves.slots ▸ member)) (fun _ member => .inl (reserves.slots ▸ member))
    (fun _ member => .inl (reserves.slots ▸ member)) (fun _ member => .inl (reserves.slots ▸ member))
  rcases reserves.mem_occurrences member with old | new
  · exact .inl old
  subst new
  refine .inr ⟨?_, by rw [reserves.placed]; exact stands, fun _ _ named => ?_, .inr (.inr (reserves.fresh formed.issuer (by rw [reserves.placed]; exact stands)))⟩
  · rw [reserves.kind, reserves.placed]
    exact placed.same reserves.scopeMap fun _ _ found => instances ▸ found
  · rw [Laws.State.reserve_incoming s element scope role continuation released] at named
    cases named

/-- A clearing keeps the instance entries rooted outside the scope occurrence it clears, and only entries it held. -/
theorem clearInside_entries (formed : WellFormed program s) {scope : ScopeOccurrenceId} (present : scope ∈ scopeIds s)
    (keep : List OccurrenceId) : Laws.State.Keyed.Sub (s.clearInside le scope keep).slots.instances s.slots.instances ∧
      (∀ root data, s.slots.instances[root]? = some data → ¬ StrictlyWithin s root scope →
        (s.clearInside le scope keep).slots.instances[root]? = some data) ∧
      ∀ root ∈ (s.clearInside le scope keep).slots.instances, ¬ StrictlyWithin s root scope := by
  obtain ⟨draft, cleared⟩ := Laws.State.clearInside_eq (le := le) s scope keep
  rw [cleared]
  refine ⟨Laws.State.Keyed.Sub.filter _ _, fun root data found free => ?_, fun root member strictly => ?_⟩
  · have outside : ¬ root ∈ s.subtree le scope ∨ root = scope := by
      by_cases sub : root ∈ s.subtree le scope
      · exact .inr (Classical.byContradiction fun other => free ⟨(Laws.State.subtree_iff formed present _).mp sub, other⟩)
      · exact .inl sub
    rw [Std.ExtTreeMap.getElem?_filter', found, Option.filter_some, ite_eq_left]
    simpa using outside
  · have inside := (Laws.State.subtree_iff (le := le) formed present _).mpr strictly.1
    obtain ⟨data, found⟩ := found_of_mem member
    rw [Std.ExtTreeMap.getElem?_filter'] at found
    have kept := (Option.filter_eq_some_iff.mp found).2
    simp [inside, strictly.2] at kept

/-- A standing scope occurrence with a parent is not the root: the process root is the one without one (`Rooted`). -/
theorem notRoot_of_parent (formed : WellFormed program s) {scope : ScopeOccurrenceId} (present : scope ∈ scopeIds s)
    (parented : ∀ entry ∈ s.scopes, entry.id = scope → ∃ parent, entry.parent = some parent) : scope ≠ State.root :=
  fun same => by
    obtain ⟨entry, member, named⟩ := List.mem_map.mp present
    obtain ⟨parent, link⟩ := parented entry member named
    simp [(formed.rooted.2.1 entry member).mpr (named.trans same)] at link

/-- What a frame leaves is not the root: an owned scope occurrence lies below its owner's (`OwnedBelow`), and a running
compensation context below its run's (`RunPlaced`). -/
theorem LeavesOwned.notRoot (formed : WellFormed program s) {scope : ScopeOccurrenceId} (present : scope ∈ scopeIds s)
    (leaves : LeavesOwned s scope) : scope ≠ State.root := by
  refine notRoot_of_parent formed present fun entry member named => ?_
  rcases leaves with ⟨owned, inside, same, owning⟩ | ⟨run, running, context⟩
  · obtain ⟨owner, owns⟩ := owning
    obtain ⟨occurrence, found, id, _⟩ := formed.owned.scopeOwners owned inside owner owns
    have := formed.ownedBelow owned inside occurrence found (by rw [id]; exact owns)
    rw [Laws.State.nodup_map_eq formed.distinct.scopes member inside (named.trans same.symm)]
    exact ⟨_, this⟩
  · exact ⟨_, (formed.settled.runsPlaced run running scope context).2 entry member named⟩

/-- Leaving a standing scope occurrence other than the root keeps the lane. -/
theorem PlacedLane.left (formed : WellFormed program s) (lane : PlacedLane program s) {scope : ScopeOccurrenceId}
    (present : scope ∈ scopeIds s) (notRoot : scope ≠ State.root) : PlacedLane program (s.leaveScope le scope) := by
  have left := Laws.State.leaveScope_left (le := le) formed present
  have slots := Laws.State.leaveScope_slots_eq (le := le) s scope
  have entries := clearInside_entries (le := le) formed present []
  obtain ⟨draft, cleared⟩ := Laws.State.clearInside_eq (le := le) s scope []
  refine lane.shrink formed (Within s · scope) (fun _ _ _ within out => within.trans out)
    (fun within => notRoot (Laws.State.root_within formed within).symm) left.scopesSub left.scopes
    (by rw [slots]; exact Laws.State.Keyed.Sub.trans entries.1 (Laws.State.Keyed.Sub.erase _ _))
    (fun root data found free => by
      rw [slots]
      show ((s.clearInside le scope).slots.instances.erase scope)[root]? = some data
      rw [Std.ExtTreeMap.getElem?_erase, ite_eq_right fun (same : compare scope root = .eq) => free ((Std.LawfulEqCmp.eq_of_compare same : scope = root) ▸ .refl _)]
      exact entries.2.1 root data found fun within => free within.1)
    (fun root member within => by
      rw [slots] at member
      obtain ⟨other, inside⟩ := Std.ExtTreeMap.mem_erase.mp member
      exact entries.2.2 root inside ⟨within, fun same => other (same ▸ Std.ReflCmp.compare_self)⟩)
    (Laws.State.leaveScope_grows formed.distinct.scopesKeyed scope)
    (fun o member => (left.occurrences o).mp member) (fun token member => (left.tokens token).mp member)
    (fun _ member => left.signals ▸ member) left.slots.runs (fun record member => ?_) left.slots.bodies
    left.slots.parked
  obtain ⟨k, found⟩ := Laws.State.Keyed.mem_values_iff.mp member
  rw [Laws.State.leaveScope_retained formed.retainedIn scope] at found
  exact Laws.State.Keyed.mem_values_iff.mpr ⟨k, Laws.State.getElem?_of_filter (Laws.State.getElem?_of_filter found)⟩

/-- Clearing a standing scope occurrence, keeping only occurrences outside the scope occurrences strictly within it,
keeps the lane. -/
theorem PlacedLane.cleared (formed : WellFormed program s) (lane : PlacedLane program s) {scope : ScopeOccurrenceId}
    {keep : List OccurrenceId} (present : scope ∈ scopeIds s)
    (kept : ∀ o ∈ s.occurrences, o.id ∈ keep → ¬ StrictlyWithin s o.scope scope) :
    PlacedLane program (s.clearInside le scope keep) := by
  have cleared := Laws.State.clearInside_cleared (le := le) formed present keep
  have entries := clearInside_entries (le := le) formed present keep
  obtain ⟨draft, shape⟩ := Laws.State.clearInside_eq (le := le) s scope keep
  refine lane.shrink formed (StrictlyWithin s · scope) (fun _ _ stands within ⟨up, other⟩ =>
      ⟨within.trans up, fun same => other (Laws.State.Within.antisymm formed stands up (same ▸ within))⟩)
    (fun within => within.2 (Laws.State.root_within formed within.1)) cleared.scopesSub cleared.scopes entries.1
    entries.2.1 entries.2.2
    (Laws.State.clearInside_grows formed.distinct.scopesKeyed scope keep)
    (fun o member => ?_) (fun token member => ?_) (fun _ member => cleared.signals ▸ member) cleared.slots.runs
    (fun record member => ?_) cleared.slots.bodies cleared.slots.parked
  · obtain ⟨old, how⟩ := (cleared.occurrences o).mp member
    exact ⟨old, fun within => how.elim (fun outside => outside within.1) fun inside => kept o old inside within⟩
  · obtain ⟨old, outside⟩ := (cleared.tokens token).mp member
    exact ⟨old, fun within => outside within.1⟩
  · obtain ⟨k, found⟩ := Laws.State.Keyed.mem_values_iff.mp member
    rw [Laws.State.clearInside_retained formed.retainedIn] at found
    exact Laws.State.Keyed.mem_values_iff.mpr ⟨k, Laws.State.getElem?_of_filter found⟩

/-- Entering a scope occurrence of an element anchored where it is entered keeps the lane (`Laws.Flow.Anchored`). -/
theorem PlacedLane.entered (refs : ReferencesPlaced program) (formed : WellFormed program s) (lane : PlacedLane program s)
    {element : ElementId} {parent : ScopeOccurrenceId} {locals : List (String × Value)} {owner : Option OccurrenceId} {frame : Bool}
    (stands : parent ∈ scopeIds s)
    (anchored : Laws.Flow.Anchored (fun t => WellFormed program t ∧ Placing program t) program s element parent) :
    PlacedLane program (s.enterScope element parent locals owner frame).1 := by
  have fresh := Laws.State.enterScope_fresh (frame := frame) formed.historic formed.issuer element stands locals owner
  rw [Laws.State.enterScope_eq] at fresh ⊢
  exact lane.grown formed (added := none)
    (entry := { id := _, element := _, position := _, occurrence := _, calledInstance := _, frame := _ }) rfl fresh rfl (fun _ same => by cases same)
    (fun called => by cases called)
    (fun _ link => by simp only [Laws.State.ScopeOccurrence.parent_eq, Laws.State.ScopeOccurrenceId.parent?_child, Option.some.injEq] at link; exact link ▸ anchored_issued refs formed lane anchored)
    (fun _ _ named link stands => by
      simp only [Laws.State.ScopeOccurrence.parent_eq, Laws.State.ScopeOccurrenceId.parent?_child, Option.some.injEq] at link
      cases named; subst link
      exact anchored_placed refs formed lane (anchored.mono (placing_held refs)) stands)
    (fun called => by cases called) (by simp) rfl rfl rfl rfl rfl rfl

/-- A Call's entry of its called root keeps the lane: the root is entered below the Call's scope occurrence, with an
instance entry of the definition it binds, and an Activity is no Scope element. -/
theorem PlacedLane.calledEntered (formed : WellFormed program s) (lane : PlacedLane program s) {call : Occurrence}
    (member : call ∈ s.occurrences) (activity : ((program.element? call.element).bind (·.activity?)).isSome)
    (variables : List (String × Value)) (definition : DefinitionRef) (businessKey : Option String) :
    PlacedLane program (s.enterCalled program call variables definition businessKey).1 := by
  have notScope : ((program.element? call.element).bind (·.scope?)).isNone := by
    revert activity
    cases program.element? call.element with
    | none => intro _; rfl
    | some element =>
      intro activity
      show element.scope?.isNone = true
      rw [Laws.Step.activity?_scope? activity]
      rfl
  have fresh := Laws.State.enterCalled_fresh formed program (formed.owned.occurrenceScopes call member) variables definition businessKey
  rw [Laws.State.enterCalled_eq _ _ _ _ _] at fresh ⊢
  exact lane.grown formed (entry := { id := _, element := _, position := _, occurrence := _, calledInstance := _, frame := _ })
    (added := some { definition := some definition, businessKey := businessKey }) rfl fresh rfl
    (fun _ same => by cases same; rfl) (fun _ => rfl)
    (fun _ link => by simp only [Laws.State.ScopeOccurrence.parent_eq, Laws.State.ScopeOccurrenceId.parent?_child, Option.some.injEq] at link; exact link ▸ present_issued formed (formed.owned.occurrenceScopes call member))
    (fun _ _ named link _ => by simp only [Laws.State.ScopeOccurrence.parent_eq, Laws.State.ScopeOccurrenceId.parent?_child, Option.some.injEq] at link; cases named; subst link; exact occurrence_placed lane member)
    (fun _ => ⟨fun _ named => by cases named; exact notScope, fun owner inside owns => by
      obtain rfl := Laws.State.nodup_map_eq formed.distinct.occurrences inside member (Option.some.inj owns).symm
      exact notScope⟩) (by simp) rfl rfl rfl rfl rfl rfl

/-- Begins deferred from where `Laws.Flow.BeginAnchored` says keep the lane. -/
theorem PlacedLane.deferred (refs : ReferencesPlaced program) (formed : WellFormed program s)
    (lane : PlacedLane program s) {requests : List BeginRequest}
    (anchored : ∀ request ∈ requests,
      Laws.Flow.BeginAnchored (fun t => WellFormed program t ∧ Placing program t) program s request) :
    PlacedLane program (s.deferBegins requests) := by
  have tokens := Laws.State.allQueuedTokens_deferBegins s requests
  rw [Laws.State.deferBegins_eq] at tokens ⊢
  refine lane.within formed rfl rfl rfl (.refl _) (fun _ member => .inl member) listKept
    (fun x inside => listExtended (list := Laws.State.allQueuedTokens s)
      (fun token member => ⟨fun _ _ _ same => ?_, fun request same stands => ?_⟩) x
      (by rwa [tokens] at inside)) listKept listKept listKept listKept
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp member)
    exact Token.noConfusion same
  · obtain ⟨other, inside, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp member)
    obtain rfl := Token.begin.inj same
    exact (beginAnchored_placed refs formed lane (anchored _ inside) stands).same rfl rfl rfl

/-- Multi-Instance runs anchored at their scope occurrences keep the lane. -/
theorem PlacedLane.bodied (refs : ReferencesPlaced program) (formed : WellFormed program s) (lane : PlacedLane program s)
    {runs : MultiInstanceMap} {marks : TreeMap OccurrenceId Unit compare}
    (anchored : ∀ run ∈ multiInstanceList runs,
      Laws.Flow.Anchored (fun t => WellFormed program t ∧ Placing program t) program s run.element run.scope) :
    PlacedLane program { s with slots := { s.slots with multiInstanceMap := runs, touchedBodies := marks } } :=
  lane.within formed rfl rfl rfl (.refl _) (fun _ member => .inl member) listKept listKept listKept listKept
    (fun run member => .inr ⟨fun stands => (anchored_placed refs formed lane ((anchored run member).mono
      (placing_held refs)) stands).same rfl (.refl _), anchored_issued refs formed lane (anchored run member)⟩)
    listKept

/-- Compensation records and runs stored from where `Laws.Compensation.StoredFrom` says keep the lane. -/
theorem PlacedLane.stored (refs : ReferencesPlaced program) (formed : WellFormed program s) (lane : PlacedLane program s)
    {compensation : Compensations} {reporting : List ScopeOccurrenceId}
    (stored : Laws.Compensation.StoredFrom program s
      (Laws.Compensation.ResumeQueued (fun t => WellFormed program t ∧ Placing program t) s) compensation) :
    PlacedLane program { s with slots := { s.slots with compensation }, reporting } := by
  have move : ∀ {element x}, PlacedIn program s element x →
      PlacedIn program { s with slots := { s.slots with compensation }, reporting } element x :=
    fun placed => placed.same rfl (.refl _)
  have record : ∀ {record x}, Laws.Compensation.RecordFrom program s record x →
      (x ∈ scopeIds s → ∀ element ∈ Laws.Compensation.recordElements record,
        PlacedIn program { s with slots := { s.slots with compensation }, reporting } element x) ∧ Laws.State.ScopeIssued s x :=
    fun from_ => ⟨fun stands element inside => move (recordFrom_placed refs formed lane from_ stands element inside),
      recordFrom_issued formed lane from_⟩
  refine lane.within formed rfl rfl rfl (.refl _) (fun _ member => .inl member) listKept listKept
    (fun run member => .inr ?_) (fun record' member => .inr (record (stored.1 record' member))) listKept listKept
  obtain ⟨pending, resumes⟩ := stored.2 run member
  refine ⟨fun stands record' inside => (record (pending record' inside)).1 stands,
    ⟨fun _ _ _ resumed => ?_, fun _ _ resumed => ?_⟩, fun nonempty => ?_⟩
  · rcases resumes _ resumed with ⟨held, kept, same⟩ | ⟨queue, holds, issued, rest⟩
    · exact (occurAt_placed lane (.inr (.inr ⟨held, kept, same⟩))).same rfl rfl rfl
    · obtain ⟨queued, scopes, instances⟩ := rest
      obtain ⟨⟨there, listed⟩, below⟩ := occurAt_placed (holds.2 refs) (.inr (.inl queued))
      exact ⟨⟨fun stands => move ((there (scopeIds_congr scopes.symm ▸ stands)).same
        (Laws.State.scopeMap_of_scopes formed.distinct.scopesKeyed holds.1.distinct.scopesKeyed scopes.symm)
        fun _ _ found => instances ▸ found), listed⟩, issued.issued below⟩
  · rcases resumes _ resumed with ⟨held, kept, same⟩ | ⟨queue, holds, -, rest⟩
    · exact lane.resumes held kept _ _ same
    · exact (holds.2 refs).compensates _ _ rest.1
  · obtain ⟨record', inside⟩ := exists_of_nonempty nonempty
    exact (record (pending record' inside)).2

/-- The element a taken flow token ends at is placed where the token stood, in any state the take kept its scope
occurrences and slots in (`Laws.Step.TakenFlow`). -/
theorem takenFlow_placed (refs : ReferencesPlaced program) (formed : WellFormed program s) {flow : FlowId}
    {scope : ScopeOccurrenceId} {source : Option FlowSource} {target : ElementId}
    (taken : Laws.Step.TakenFlow (fun t => WellFormed program t ∧ Placing program t) program flow scope source s)
    (ends : program.target? flow = some target) : PlacedIn program s target scope := by
  obtain ⟨queue, popped, held, ⟨took, listed, slots⟩⟩ := taken
  obtain ⟨_, found, same⟩ := took.found
  have member : Token.flow flow scope source ∈ (Laws.State.allQueuedTokens queue) :=
    Laws.State.mem_allQueuedTokens_of found
  have placed := (held.2 refs).tokens flow scope source target member ends
  have scopes : s.scopeMap = queue.scopeMap := by
    refine Laws.State.scopeMap_of_scopes formed.distinct.scopesKeyed held.1.distinct.scopesKeyed ?_
    rw [listed, same, Laws.State.takeToken_eq]
  have instances : s.slots.instances = queue.slots.instances := by rw [slots, same, Laws.State.takeToken_eq]
  exact placed.same scopes fun _ _ found => instances ▸ found

/-- A begin `Step` runs is placed where it begins (`Laws.Step.BeginOrigin`): a token's arrival at the element its flow
ends at, a start in the process root of a root-process start Event, or a begin a queue that kept the lane held. -/
theorem beginOrigin_placed (refs : ReferencesPlaced program) (formed : WellFormed program s) (lane : PlacedLane program s)
    {request : BeginRequest} (stands : request.scope ∈ scopeIds s)
    (origin : Laws.Step.BeginOrigin .free (fun program' t => WellFormed program' t ∧ Placing program t) program s
      request) :
    BeginPlaced program s request := by
  rcases origin with ⟨-, fresh, source⟩ | ⟨queue, held, dequeued, -⟩
  · have unreserved : ∀ o ∈ s.occurrences, request.reserved = some o.id → PlacedIn program s o.element request.scope :=
      fun _ _ named => by rw [fresh] at named; cases named
    rcases source with ⟨flow, left, ⟨ends, arrived⟩, taken⟩ | ⟨root, unnamed, found⟩
    · refine ⟨takenFlow_placed refs formed taken ends, unreserved, fun _ _ named ends' => ?_⟩
      rw [arrived] at named
      cases named
      rw [ends] at ends'
      cases ends'
      rfl
    · obtain ⟨element, member, named⟩ := found
      refine ⟨fun data found => ?_, unreserved, fun _ _ named' => by rw [unnamed] at named'; cases named'⟩
      rw [root, instanceRoot_root formed] at found
      rw [← named, refs.rootChildren element member]
      exact ((lane.rootDefinition _ data found).mp rfl).symm
  · have taken : Laws.State.Queued queue request ∧ s.scopeMap = queue.scopeMap ∧ s.slots.instances = queue.slots.instances ∧
        s.occurrences = queue.occurrences := by
      rcases dequeued.queued with ⟨_, found, same⟩ | ⟨_, found, same⟩
      · subst same
        exact ⟨.inl (Laws.State.mem_allSignals_of found), rfl, rfl, rfl⟩
      · rw [Laws.State.takeToken_eq] at same
        subst same
        exact ⟨.inr (Laws.State.mem_allQueuedTokens_of found), rfl, rfl, rfl⟩
    obtain ⟨queued, scopes, instances, occurrences⟩ := taken
    exact ((held.2 refs).begins request queued (scopeIds_congr (Laws.State.scopes_congr scopes) ▸ stands)).same scopes
      instances occurrences

/-- A begin of an admitted request, from where `Laws.Step.BeginOrigin` says, keeps the lane: the begun record is placed
where it begins, arrives by a flow of its element's process, and takes a reservation's identity nothing claims or the
one issued next. -/
theorem PlacedLane.begun (refs : ReferencesPlaced program) (formed : WellFormed program s) (lane : PlacedLane program s)
    {request : BeginRequest} {role : ActivationRole} {sourceType : String}
    (stands : Laws.Step.ScopeStands s request.scope) (admitted : Laws.Step.Admitted s request)
    (origin : Laws.Step.BeginOrigin .free (fun program' t => WellFormed program' t ∧ Placing program t) program s
      request) :
    PlacedLane program (s.beginOccurrence request role sourceType).1 := by
  have begins := Laws.State.beginOccurrence_begins (state := s) request (fun _ => formed.distinct.occurrencesKeyed) role sourceType
  have present := stands_present stands
  have placed := beginOrigin_placed refs formed lane present origin
  have incoming := Laws.State.beginOccurrence_incoming s request role sourceType
  have instances : (s.beginOccurrence request role sourceType).1.slots.instances = s.slots.instances := by
    rw [begins.slots]
  have move : ∀ {element}, PlacedIn program s element request.scope →
      PlacedIn program (s.beginOccurrence request role sourceType).1 element request.scope :=
    fun placed => placed.same begins.scopeMap fun _ _ found => instances ▸ found
  have fits : OccurrenceFits program s (s.beginOccurrence request role sourceType).1
      (s.beginOccurrence request role sourceType).2 := by
    rcases begins.source with ⟨reserved, reservation⟩ | ⟨reserved, reservation⟩ | issued
    · have here := placed.reserved reserved reservation.member reservation.named
      have claim := admitted.2.1 reserved.id (by simp [Laws.State.names, reservation.named])
      refine ⟨by rw [begins.scope, reservation.element]; exact move here, begins.scope ▸ present,
        fun flow target named ends => ?_, .inr (.inl ⟨reservation.id ▸ claim.2, fun old member same =>
          (claim.1.2 old member (same.trans reservation.id)).1⟩)⟩
      rw [reservation.element, placed.incoming flow target (incoming.symm.trans named) ends]
      exact PlacedIn.unique formed lane present placed.element here
    · have here := placed.reserved reserved reservation.member reservation.named
      refine ⟨by rw [begins.scope, reservation.element]; exact move here, begins.scope ▸ present,
        fun flow target named ends => ?_, .inr (.inr (reservation.fresh formed.issuer present))⟩
      rw [reservation.element, placed.incoming flow target (incoming.symm.trans named) ends]
      exact PlacedIn.unique formed lane present placed.element here
    · refine ⟨by rw [begins.scope, issued.element]; exact move placed.element, begins.scope ▸ present,
        fun flow target named ends => ?_, .inr (.inr (issued.fresh formed.issuer present))⟩
      rw [issued.element]
      exact placed.incoming flow target (incoming.symm.trans named) ends
  refine lane.within formed begins.scopeMap instances ?_ (begins.table formed.issuer) (fun o member => ?_)
    (fun _ member => .inl (begins.signals ▸ member)) (fun _ member => .inl (begins.tokens ▸ member))
    (fun _ member => .inl (begins.slots ▸ member)) (fun _ member => .inl (begins.slots ▸ member))
    (fun _ member => .inl (begins.slots ▸ member)) (fun _ member => .inl (begins.slots ▸ member))
  · exact begins.scopeOrdinals
  · rcases begins.mem_occurrences member with old | new
    · exact .inl old
    · exact .inr (new ▸ fits)

/-- Starting a reservation's occurrence keeps the lane: its record keeps its identity, element, scope occurrence and
incoming flow. -/
theorem PlacedLane.started (formed : WellFormed program s) (lane : PlacedLane program s) {occurrence : Occurrence}
    (member : occurrence ∈ s.occurrences) (sourceType : String) :
    PlacedLane program (s.startReserved occurrence sourceType).1 := by
  cases begun : occurrence.begun with
  | true => rw [Laws.State.startReserved_begun s sourceType begun]; exact lane
  | false =>
    have starts := Laws.State.startReserved_starts s sourceType begun
    have instances : (s.startReserved occurrence sourceType).1.slots.instances = s.slots.instances := by
      rw [starts.slots]
    refine lane.within formed starts.scopeMap instances starts.scopeOrdinals (.of_eq starts.issued) (fun o inside => ?_)
      (fun _ member => .inl (starts.signals ▸ member)) (fun _ member => .inl (starts.tokens ▸ member))
      (fun _ member => .inl (starts.slots ▸ member)) (fun _ member => .inl (starts.slots ▸ member))
      (fun _ member => .inl (starts.slots ▸ member)) (fun _ member => .inl (starts.slots ▸ member))
    rcases starts.mem_occurrences inside with present | made
    · exact .inl present
    · subst made
      exact .inr ⟨(occurrence_placed lane member).same starts.scopeMap fun _ _ found => instances ▸ found,
        formed.owned.occurrenceScopes occurrence member, lane.incoming occurrence member,
        .inl ⟨occurrence, member, rfl, rfl, rfl⟩⟩

end Operations

/-! ## The frame records -/

/-- The state operations the hooks apply keep the placement lane under its premise. -/
theorem placedAlongside (program : Program) : Alongside program (Placing program) where
  frame _ _ moved held refs := (held refs).frame moved
  emit _ _ _ _ formed stands _ leaves held refs := (held refs).emitted refs formed stands leaves
  complete _ _ _ _ _ source held refs :=
    (held refs).signalled (.ofComplete (completesFrom_placed refs (held refs) source))
  park _ _ formed found held refs := (held refs).parkedAt formed found
  raise _ _ _ formed _ found held refs := (held refs).signalled (.ofRaise (by
    rcases found with ⟨o, member, element, scope⟩ | ⟨flow, record, _, ⟨found, named, stands, taken⟩⟩
    case inr =>
      refine ⟨fun _ data inRoot => ?_, present_issued formed (stands_present stands)⟩
      have ends : program.target? flow = some record.target := by rw [Laws.IL.target?_flow?, found]; rfl
      rw [← named, ← refs.flows record (Laws.IL.flow?_mem found)]
      exact takenFlow_placed refs formed taken ends data inRoot
    rw [← element, ← scope]
    exact ⟨fun _ => occurrence_placed (held refs) member, present_issued formed (formed.owned.occurrenceScopes o member)⟩))
  signalBegin _ _ formed _ anchored held refs :=
    (held refs).signalled (.ofBegin (beginAnchored_placed refs formed (held refs) anchored))
  enterScope _ _ _ _ _ formed stands anchored _ _ held refs := (held refs).entered refs formed stands anchored
  reserve _ _ _ formed stands _ popped held refs :=
    (held refs).reserved formed (stands_present stands) (popped_placed refs popped (stands_present stands))
  leaveScope le _ _ formed present leaves held refs :=
    (held refs).left formed present (LeavesOwned.notRoot formed present leaves)
  clearInside le _ _ _ formed present kept held refs := (held refs).cleared formed present kept
  disarm s host _ held refs := by
    have within := fun o (inside : o ∈ (s.disarm host).occurrences) => (Laws.State.disarm_occurrences s host).subset inside
    rw [Laws.State.disarm_def] at within ⊢
    exact (held refs).queue rfl rfl rfl (.refl _) within rfl rfl listKept
  setVariable s target name value _ held refs := (held refs).sameBut (Laws.State.setVariable_same s target name value)
  removeVariable s target name _ held refs := (held refs).sameBut (Laws.State.removeVariable_same s target name)
  instanceBegin _ _ formed _ anchored held refs :=
    (held refs).signalled (.ofBegin (beginAnchored_placed refs formed (held refs) anchored))
  defer _ _ formed _ anchored held refs := (held refs).deferred refs formed anchored
  leaveInstance le _ run scope formed member active present held refs := (held refs).left formed present
    (notRoot_of_parent formed present fun entry inside named =>
      ⟨_, ((formed.settled.placed run member scope active).2 entry inside named).1⟩)
  runs _ _ _ formed anchored held refs := (held refs).bodied refs formed anchored

/-- Storing compensation records and runs keeps the placement lane under its premise. -/
theorem placedStores (program : Program) : StoresAlongside program (Placing program) :=
  { (placedAlongside program).toFrameAlongside with
    storeRuns := fun _ _ formed _ stored held _ _ refs => (held refs).stored refs formed stored }

/-- The features' reservations, queued triggers and a Call's entry of its called root keep the placement lane under
its premise. -/
theorem placedOccursAlongside (program : Program) : OccursAlongside program (Placing program) where
  reserve _ _ _ role continuation released formed stands _ anchored held refs := (held refs).reserved formed (stands_present stands)
    (anchored_placed refs formed (held refs) (anchored.mono (placing_held refs)) (stands_present stands)) role continuation released
  occur _ _ _ _ _ _ _ formed _ anchored held refs :=
    (held refs).signalled (.ofOccur (occurAnchored_placed refs formed (held refs) anchored))
  compensate s _ _ _ _ _ _ _ _ cleared anchored held refs := by
    obtain ⟨before, le, same, rest⟩ := cleared
    have formed : WellFormed program s := same ▸ Laws.State.clearAll_wellFormed rest.1 rest.2.1
    exact (held refs).signalled (.ofCompensate ⟨fun _ _ _ resumed => by
      obtain ⟨rfl, rfl, rfl⟩ := Resume.occur.inj (Option.some.inj resumed)
      exact occurAnchored_placed refs formed (held refs) anchored,
      fun _ _ same => Resume.noConfusion (Option.some.inj same)⟩)
  throwCompensate _ _ _ _ _ _ _ _ _ unnamed held refs := (held refs).signalled (.ofCompensate
    ⟨fun _ _ _ same => Resume.noConfusion (Option.some.inj same), fun _ _ same => by
      obtain ⟨rfl, rfl⟩ := Resume.complete.inj (Option.some.inj same)
      exact unnamed⟩)
  errorCompensate _ _ _ _ _ _ _ _ held refs := (held refs).signalled (.ofCompensate
    ⟨fun _ _ _ same => Resume.noConfusion (Option.some.inj same),
      fun _ _ same => Resume.noConfusion (Option.some.inj same)⟩)
  raise s _ occurrence formed raises held refs := (held refs).signalled (.ofRaise (by
    obtain ⟨⟨base, begun, how⟩, -⟩ := raises
    obtain ⟨_, -, -, made⟩ := begun
    have member : occurrence ∈ s.occurrences := by
      rcases how with rfl | ⟨_, rfl⟩
      · exact made
      · rw [Laws.State.signal_eq]; exact made
    exact ⟨fun _ => occurrence_placed (held refs) member,
      present_issued formed (formed.owned.occurrenceScopes _ member)⟩))
  enterCalled _ _ variables definition businessKey formed member _ _ binds _ held refs :=
    (held refs).calledEntered formed member binds.activity variables definition businessKey

/-- `Step`'s own phases keep the placement lane under its premise; cancelling is
`Proofs.Frame.FrameAlongside.cancelOccurrence`. -/
theorem placedStepAlongside (program : Program) : StepAlongside program (Placing program) where
  toFrameAlongside := (placedAlongside program).toFrameAlongside
  journal _ _ _ _ held _ _ _ refs := (held refs).queue rfl rfl rfl (.refl _) (fun _ member => member) rfl rfl listKept
  unreport _ held refs := (held refs).queue rfl rfl rfl (.refl _) (fun _ member => member) rfl rfl listKept
  queueBatch s unit grouped _ formed held refs := by
    have tokens := Laws.State.allQueuedTokens_queueBatch s unit grouped
    have signals := Laws.State.allSignals_queueBatch s unit grouped
    rw [Laws.State.queueBatch_grouped_eq] at tokens signals ⊢
    exact (held refs).within formed rfl rfl rfl (.refl _) (fun _ member => .inl member)
      (fun _ member => .inl (signals.subset member)) (fun _ member => .inl (tokens.subset member)) listKept listKept
      listKept listKept
  dequeue _ _ _ fewer held refs := (held refs).queue rfl rfl rfl (.refl _) (fun _ member => member) rfl rfl
    fun _ member => .inl (Laws.State.allSignals_batch fewer _ member)
  unqueue _ _ _ held refs := (held refs).queue rfl rfl rfl (.refl _) (fun _ member => member) rfl rfl
    fun _ member => .inl (Laws.State.allSignals_unqueue _ member)
  untoken s unit _ formed held refs := by
    have untoken := Laws.State.allQueuedTokens_untoken (s := s) (unit := unit)
    rw [Laws.State.takeToken_eq] at untoken ⊢
    exact (held refs).within formed rfl rfl rfl (.refl _) (fun _ member => .inl member)
      listKept (fun _ member => .inl (untoken _ member)) listKept listKept listKept listKept
  begin _ _ _ _ formed stands admitted _ origin held refs := (held refs).begun refs formed stands admitted origin
  cancel le _ _ formed held := (placedAlongside program).toFrameAlongside.cancelOccurrence le
    (fun _ id _ _ kept refs => (kept refs).withoutRecord id)
    (fun _ _ _ kept refs => (kept refs).queue rfl rfl rfl (.refl _) (fun _ member => member) rfl rfl listKept) formed held
  runOrder _ _ _ formed held counted batches keys _ made :=
    orderJournal_placing formed counted batches keys held made

/-! ## The lane beside `WellFormed` -/

/-- `WellFormed` and the placement lane under its premise. -/
def PlacedForm (program : Program) (s : State) : Prop :=
  WellFormed program s ∧ Placing program s

/-- An input starts from an empty journal, intents, draft and write log (`Step.onRunning`), which keeps `PlacedForm`. -/
theorem placed_reset {program : Program} {s : State} (holds : PlacedForm program s) (committed : Laws.State.Committed s) :
    PlacedForm program { s with journal := [], intents := [], transitions := ∅, offerRounds := ∅, outboxes := ∅, draft := {}, writes := [], completionBase := s.nextOrder } :=
  ⟨Laws.State.reset_wellFormed holds.1 committed, fun refs => (holds.2 refs).queue rfl rfl rfl (.refl _) (fun _ member => member)
    rfl rfl listKept⟩

/-- Moving the issuer keeps the placement lane. -/
theorem placing_reissue (program : Program) (s : State) (unit : UnitKey) (held : Placing program s) :
    Placing program { s with issuing := unit, issueNext := 0 } :=
  fun refs => (held refs).queue rfl rfl rfl (.refl _) (fun _ member => member) rfl rfl listKept

/-- The completion pipeline's own phases keep the placement lane where they keep `WellFormed`. -/
theorem placed_pipelinePhases (pipeline : Laws.Step.PipelinePhases WellFormed) : Laws.Step.PipelinePhases PlacedForm where
  startReserved _ _ occurrence sourceType holds member unnamed origin :=
    ⟨pipeline.startReserved _ _ occurrence sourceType holds.1 member unnamed (origin.mono fun _ held => held.1), fun refs => by
      rw [Laws.State.closeOwnItems_def]
      exact ((holds.2 refs).started holds.1 member sourceType).queue rfl rfl rfl (.refl _) (fun _ inside => inside)
        rfl rfl listKept⟩
  removeOccurrence program le _ occurrence holds member free :=
    have removed := pipeline.removeOccurrence _ le _ occurrence holds.1 member free
    ⟨⟨removed.1, (placedAlongside program).toFrameAlongside.removeOccurrence le
      (fun _ id _ _ kept refs => (kept refs).withoutRecord id) holds.1 holds.2⟩, removed.2⟩
  recordEnd _ _ key terminal holds :=
    ⟨pipeline.recordEnd _ _ key terminal holds.1, fun refs => by
      rw [Laws.State.recordEnd_eq]
      exact (holds.2 refs).queue rfl rfl rfl (.refl _) (fun _ inside => inside) rfl rfl listKept⟩

/-- A start's fresh instance holds the placement lane: it holds the process root alone, rooted at an entry of the root
process, and queues nothing. -/
theorem placedLane_initial (program : Program) (instanceId : String) (variables : List (String × Value))
    (businessKey : Option String) :
    PlacedLane program (State.initial instanceId variables businessKey) := by
  have lane : PlacedLane program (State.initial instanceId variables businessKey) := by
    rw [Laws.State.initial_eq]
    refine ⟨⟨⟨⟨_, Std.ExtTreeMap.getElem?_insert_self⟩, ?_, ?_⟩, ?_, fun root data found => ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun root member => by
        simp at member; subst member; simp [Laws.State.scopeIds, Laws.State.scopes_eq]⟩ <;>
      simp [OccurAt, CalledApart, Laws.State.Queued, Laws.State.allSignals, Laws.State.allQueuedTokens,
        Laws.Step.mem_resumesOf, Laws.State.root_eq, Laws.State.scopes_eq, Laws.State.occurrences_eq,
        Laws.State.occurrenceList_empty, Laws.State.Keyed.mem_values_iff]
    · exact Laws.State.Historic.issued_key (Laws.State.historic_of_standing (by simp [Laws.State.scopes_eq])
        (by simp [Laws.State.scopes_eq]) (by simp [Laws.State.scopes_eq]) (by simp [Laws.State.Layered, Laws.State.scopes_eq]))
        (by simp [Laws.State.scopes_eq])
    · rcases getElem?_insert_cases found with ⟨rfl, rfl⟩ | old
      · simp [Laws.State.root_eq]
      · simp at old
  exact lane

/-- A committed start keeps the placement lane of a program whose references stay in one process. -/
def PlacedAtStart (hooks : Hooks) : Prop :=
  ∀ (program : Program) (input : Input) (after : State), ReferencesPlaced program →
    Step.step hooks program none input = .ok after → PlacedLane program after

/-- Every instance a committed population run holds keeps the placement lane under its deployment's program, when that
program's references stay in one process. -/
def PlacedInPopulation (hooks : Hooks) : Prop :=
  ∀ (admission : Program → Option String) (stimuli : List Population.Stimulus) (result : Population.Result),
    Population.runStimuli hooks admission stimuli = .ok result →
    ∀ instance_ ∈ result.instances, ReferencesPlaced instance_.deployment.program →
      PlacedLane instance_.deployment.program instance_.state

end Kernel.Proofs.Former
