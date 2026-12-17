module

public import Kernel.Laws.Admission.Flow.Covered
import all Kernel.Admission.Flow.Check
import all Kernel.Admission.Flow.Concurrency

/-! # Laws of concurrent units: two that `conflict` frees are apart

A mechanism's check compares two closures by `conflict` and, where the units leave Signal subscriptions open, the two
closures a later broadcast starts. `conflict_free` reads the first as the law's `¬ Races` and `¬ Interferes`, both ways,
of any two accounts the closures cover, and `startedBy_covers` the second, where the broadcast took no more than the law
says. `branches_apart` applies them to the branches of a split. -/

public section

namespace Kernel.Laws.Admission.Flow

open Kernel Kernel.Laws.IL
open Kernel.Admission.Flow (Reading Closure ancestors awaitsStimulus checkedWalk closureWalk opened runsThrough callers callersOf
  originsOf chainOf routing)
open Kernel.Admission.Flow.Concurrency (conflict startedBy takenBy surelyHeard sharedBy enclosingAcross arrivesTwice runsTwice
  levelOnce heldBeside branchesAgainst concurrentBranches)

/-! ## What may be open twice -/

theorem reaches_arrives {program : Program} (resolve : TargetsResolve program) {source : Element} {target : ElementId}
    (arrives : Laws.Flow.Arrives program source target) :
    (source.header.id == target || Kernel.Admission.Flow.reaches program
      (source.header.id :: ((source.envelope?.map (·.boundaries)).getD []).map (·.id)) target) = true := by
  refine Bool.or_eq_true_iff.mpr ?_
  rcases arrives with same | goes | ⟨envelope, boundary, ⟨has, inside, goes⟩⟩
  · exact .inl (beq_iff_eq.mpr same)
  · exact .inr (reaches_of resolve List.mem_cons_self goes)
  · refine .inr (reaches_of resolve (List.mem_cons_of_mem _ ?_) goes)
    simp only [has, Option.map_some, Option.getD_some]
    exact List.mem_map.mpr ⟨boundary, inside, rfl⟩

/-- Two tokens the law lets arrive at `element` in one occurrence of its level, `arrivesTwice` finds. -/
theorem arrivesTwice_of {program : Program} (resolve : TargetsResolve program) {element : Element}
    (twice : Laws.Flow.ArrivesTwice program (fun _ => False) element) : arrivesTwice program element = true := by
  have leads {flow : FlowId} (leads : Laws.Flow.LeadsTo program flow element.header.id) :
      ((program.target? flow).bind program.element?).any (fun source => source.header.id == element.header.id ||
        Kernel.Admission.Flow.reaches program (source.header.id :: ((source.envelope?.map (·.boundaries)).getD []).map (·.id))
          element.header.id) = true := by
    obtain ⟨target, ⟨next, located, found⟩, arrives⟩ := leads
    simp only [located, Option.bind_some, found, Option.any_some, reaches_arrives resolve arrives]
  unfold Kernel.Admission.Flow.Concurrency.arrivesTwice
  simp only [Bool.false_and, Bool.not_false, Bool.and_true, Bool.or_eq_true, decide_eq_true_eq]
  rcases twice with ⟨_, first, inFirst, ⟨second, inSecond, distinct, ⟨begunFirst, begunSecond, arrivesFirst, arrivesSecond⟩⟩⟩ |
    ⟨other, inOther, ⟨forks, _, flowA, inA, ⟨flowB, inB, apart, ⟨leadsA, leadsB⟩⟩⟩ |
      ⟨envelope, boundary, ⟨has, inside, ⟨continues, flow, inFlow, leadsTo⟩ |
        ⟨_, flowA, inA, ⟨flowB, inB, apart, ⟨leadsA, leadsB⟩⟩⟩⟩⟩⟩
  · have begins : ∀ {child : Element}, child ∈ program.siblings element.header →
        child.start?.isSome = true ∨ ((program.siblings element.header).any (·.start?.isSome) = false ∧
          child.beginsImplicitly = true) →
        child ∈ if (program.siblings element.header).any (·.start?.isSome) = true then
            (program.siblings element.header).filter (·.start?.isSome)
          else (program.siblings element.header).filter (·.beginsImplicitly) := by
      intro child inside begun
      rcases begun with started | ⟨none, implicit⟩
      · rw [ite_eq_left (List.any_eq_true.mpr ⟨child, inside, started⟩)]
        exact List.mem_filter.mpr ⟨inside, started⟩
      · rw [ite_eq_right (by simp only [none, Bool.false_eq_true, not_false_eq_true])]
        exact List.mem_filter.mpr ⟨inside, implicit⟩
    exact .inl (two_le_length (List.mem_filter.mpr ⟨begins inFirst begunFirst, reaches_arrives resolve arrivesFirst⟩)
      (List.mem_filter.mpr ⟨begins inSecond begunSecond, reaches_arrives resolve arrivesSecond⟩)
      (fun same => distinct (same ▸ rfl)))
  · refine .inr (List.any_eq_true.mpr ⟨other, inOther, Bool.or_eq_true_iff.mpr (.inl ?_)⟩)
    have concurrent : (other.gateway?.all fun (_, payload) => (routing payload).concurrent) = true := by
      cases gateway : other.gateway? with
      | none => rfl
      | some found =>
        obtain ⟨header, payload⟩ := found
        simpa only [Option.all_some] using concurrent_of_forking (forks header payload gateway)
    simp only [concurrent, Bool.true_and, decide_eq_true_eq]
    exact two_le_length (List.mem_filter.mpr ⟨inA, leads leadsA⟩) (List.mem_filter.mpr ⟨inB, leads leadsB⟩) apart
  · refine .inr (List.any_eq_true.mpr ⟨other, inOther, Bool.or_eq_true_iff.mpr (.inr ?_)⟩)
    simp only [has, Option.map_some, Option.getD_some]
    refine List.any_eq_true.mpr ⟨boundary, inside, Bool.or_eq_true_iff.mpr (.inl ?_)⟩
    simp only [continues, Bool.not_false, Bool.true_and]
    exact List.any_eq_true.mpr ⟨flow, inFlow, leads leadsTo⟩
  · refine .inr (List.any_eq_true.mpr ⟨other, inOther, Bool.or_eq_true_iff.mpr (.inr ?_)⟩)
    simp only [has, Option.map_some, Option.getD_some]
    refine List.any_eq_true.mpr ⟨boundary, inside, Bool.or_eq_true_iff.mpr (.inr ?_)⟩
    simp only [decide_eq_true_eq]
    exact two_le_length (List.mem_filter.mpr ⟨inA, leads leadsA⟩) (List.mem_filter.mpr ⟨inB, leads leadsB⟩) apart

/-- What the law says may be open twice at once, `runsTwice` finds at any fuel. -/
theorem runsTwice_of {reading : Reading} {program : Program} (resolve : TargetsResolve program)
    (faithful : Faithful reading program) (errors : Exact reading program) {element : Element}
    (twice : Laws.Flow.RunsTwice program element) : ∀ fuel, runsTwice reading program fuel element = true := by
  induction twice with
  | loop looped notNext =>
    rintro (_ | fuel)
    · rfl
    · have quiet := Bool.eq_false_iff.mpr fun next => notNext (errors.next _ next)
      simp only [Kernel.Admission.Flow.Concurrency.runsTwice, show (_ : Option _).bind _ = some _ from looped, Option.isSome_some, quiet,
        Bool.not_false, Bool.and_self, Bool.true_or]
  | handler handles =>
    rintro (_ | fuel)
    · rfl
    · simp only [Kernel.Admission.Flow.Concurrency.runsTwice, handler_of faithful handles, Bool.true_or, Bool.or_true]
  | started starts notInterrupts =>
    rintro (_ | fuel)
    · rfl
    · have quiet := Bool.eq_false_iff.mpr fun interrupting => notInterrupts (errors.interrupts _ interrupting)
      obtain ⟨subscription, header, payload, ⟨has, starts⟩⟩ := starts
      simp only [Kernel.Admission.Flow.Concurrency.runsTwice, has, Option.bind_some, starts, Option.isSome_some, quiet,
        Bool.not_false, Bool.and_self, Bool.true_or, Bool.or_true]
  | arrives arriving =>
    rintro (_ | fuel)
    · rfl
    · simp only [Kernel.Admission.Flow.Concurrency.runsTwice, arrivesTwice_of resolve arriving, Bool.true_or, Bool.or_true]
  | within named found _ ih =>
    rintro (_ | fuel)
    · rfl
    · simp only [Kernel.Admission.Flow.Concurrency.runsTwice, named, found, Option.any_some, ih fuel, Bool.or_true]
  | caller top located seated calls _ ih =>
    rintro (_ | fuel)
    · rfl
    · refine Bool.or_eq_true_iff.mpr (.inr ?_)
      simp only [top, located, Option.map_some, Option.getD_some]
      exact Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr ⟨_, calls_callers seated calls, ih fuel⟩))
  | callers top located seated seated' distinct calls calls' =>
    rintro (_ | fuel)
    · rfl
    · refine Bool.or_eq_true_iff.mpr (.inr ?_)
      simp only [top, located, Option.map_some, Option.getD_some]
      refine Bool.or_eq_true_iff.mpr (.inl (decide_eq_true ?_))
      exact two_le_length (calls_callers seated calls) (calls_callers seated' calls') fun same => distinct (same ▸ rfl)

/-- A level the law says may be open twice at once, `levelOnce` refuses. -/
theorem levelOnce_of {reading : Reading} {program : Program} (resolve : TargetsResolve program)
    (faithful : Faithful reading program) (errors : Exact reading program) {element : Element}
    (twice : Laws.Flow.LevelTwice program element) : levelOnce reading program element = false := by
  unfold Kernel.Admission.Flow.Concurrency.levelOnce
  rcases twice with ⟨parent, scope, named, ⟨found, twice⟩⟩ |
    ⟨top, process, located, ⟨call, seated, calls, twice⟩ | ⟨first, seated, second, ⟨seated', distinct, calls, calls'⟩⟩⟩
  · simp only [named, found, Option.any_some, runsTwice_of resolve faithful errors twice, Bool.not_true]
  · simp only [top, located, Option.map_some, Option.getD_some, Bool.and_eq_false_iff]
    exact .inr (List.all_eq_false.mpr ⟨call, calls_callers seated calls, by
      simp only [runsTwice_of resolve faithful errors twice, Bool.not_true, Bool.false_eq_true, not_false_eq_true]⟩)
  · simp only [top, located, Option.map_some, Option.getD_some, Bool.and_eq_false_iff, decide_eq_false_iff_not, Nat.not_lt]
    exact .inl (two_le_length (calls_callers seated calls) (calls_callers seated' calls') fun same => distinct (same ▸ rfl))

/-! ## What two units share -/

/-- An element's process is that of the top of its parent chain. -/
theorem top_process {program : Program} (canonical : Canonical program) (ended : ChainsEnd program) {element : Element}
    (seated : element ∈ program.elements) {process : CalledProcess} (located : program.processOf element.header = some process) :
    ∃ top, Laws.Flow.Top program element top ∧ program.processOf top.header = some process := by
  suffices climbs : ∀ {fuel : Nat} {parent : Option ElementId}, Laws.Flow.ChainEnds program fuel parent →
      ∀ {element : Element}, element ∈ program.elements → element.header.parent = parent →
        ∃ top ∈ program.elements, Laws.Flow.Top program element top ∧
          processAt program element.header.id = processAt program top.header.id by
    obtain ⟨top, inside, above, same⟩ := climbs (ended element seated) seated rfl
    rw [processAt_element (canonical.element element seated), processAt_element (canonical.element top inside)] at same
    exact ⟨top, above, same ▸ located⟩
  intro fuel parent ends
  induction ends with
  | top => exact fun {element} seated top => ⟨element, seated, .inl ⟨top, rfl⟩, rfl⟩
  | @up _ id scope found _ ih =>
    intro element seated named
    have inner : Laws.Flow.Within program element.header.id id := .parent (canonical.element element seated) named
    obtain ⟨top, inside, above, same⟩ := ih (element?_mem found) rfl
    refine ⟨top, inside, .inr ?_, (processAt_child canonical ended seated named).trans (element?_header found ▸ same)⟩
    rcases above with ⟨parentless, rfl⟩ | ⟨⟨within, located⟩, parentless⟩
    · exact ⟨⟨(element?_header found).symm ▸ inner, canonical.element _ inside⟩, parentless⟩
    · exact ⟨⟨.trans inner ((element?_header found) ▸ within), located⟩, parentless⟩

/-- What `enclosingAcross` lists, the law says encloses the element. -/
theorem enclosingAcross_encloses {program : Program} (canonical : Canonical program) (ended : ChainsEnd program)
    {element : Element} (seated : element ∈ program.elements) {found : List ElementId}
    (checked : enclosingAcross program element = some found) {id : ElementId} (inside : id ∈ found) :
    Laws.Flow.Encloses program element.header.id id := by
  unfold Kernel.Admission.Flow.Concurrency.enclosingAcross at checked
  obtain ⟨origins, made, checked⟩ := Option.bind_eq_some_iff.mp checked
  split at checked
  · rename_i chained
    cases checked
    obtain ⟨origin, held, inside⟩ := List.mem_flatMap.mp inside
    have around := originsOf_encloses canonical (fun member inside _ => top_process canonical ended inside) seated made origin held
    have inElements := (originsOf_sound seated made).2.1 origin held
    have outward : Laws.Flow.Encloses program origin.header.id id := by
      rcases List.mem_append.mp inside with above | called
      · obtain ⟨chain, has⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp chained origin held)
        rw [has, Option.getD_some] at above
        obtain ⟨member, listed, rfl⟩ := List.mem_map.mp above
        exact .within (chain_ancestor canonical inElements has listed).1
      · obtain ⟨call, listed, rfl⟩ := List.mem_map.mp called
        cases located : program.processOf origin.header with
        | none => rw [callersOf_root located] at listed; cases listed
        | some process =>
          rw [callersOf_of located] at listed
          obtain ⟨top, above, same⟩ := top_process canonical ended inElements located
          obtain ⟨inside, calls⟩ := callers_calls listed
          exact .call (canonical.element origin inElements) above same inside calls
    rcases around with rfl | around
    · exact outward
    · exact .trans around outward
  · cases checked

theorem sharedBy_encloses {program : Program} (canonical : Canonical program) (ended : ChainsEnd program)
    {left right : Option Element} {id : ElementId} (inside : id ∈ sharedBy program left right) :
    (∃ element, left = some element ∧ (element ∈ program.elements → Laws.Flow.Encloses program element.header.id id)) ∧
      ∃ element, right = some element ∧ (element ∈ program.elements → Laws.Flow.Encloses program element.header.id id) := by
  have one : ∀ {element : Option Element}, id ∈ (element.bind (enclosingAcross program)).getD [] →
      ∃ found, element = some found ∧ (found ∈ program.elements → Laws.Flow.Encloses program found.header.id id) := by
    intro element held
    cases element with
    | none => cases held
    | some element =>
      cases checked : enclosingAcross program element with
      | none => simp only [Option.bind_some, checked, Option.getD_none, List.not_mem_nil] at held
      | some found =>
        simp only [Option.bind_some, checked, Option.getD_some] at held
        exact ⟨element, rfl, fun seated => enclosingAcross_encloses canonical ended seated checked held⟩
  unfold Kernel.Admission.Flow.Concurrency.sharedBy at inside
  obtain ⟨first, second⟩ := List.mem_filter.mp inside
  exact ⟨one first, one (List.contains_iff_mem.mp second)⟩

/-! ## Two closures `conflict` frees -/

/-- Neither of two units races with the other or acts on its work: what `Laws.Flow.Apart` says of each pair. -/
@[expose] def Freed (program : Program) (left right : Laws.Flow.Account) : Prop :=
  ¬ Laws.Flow.Races left right ∧ ¬ Laws.Flow.Interferes program left right ∧ ¬ Laws.Flow.Interferes program right left

/-- **Two units whose closures `conflict` frees are apart.** -/
theorem conflict_free {program : Program} (canonical : Canonical program) {own other : Laws.Flow.Account} {ours theirs : Closure}
    (free : conflict program ours theirs = none) (covered : ours.checked = true → Covers program own ours)
    (covers : theirs.checked = true → Covers program other theirs) : Freed program own other := by
  unfold Kernel.Admission.Flow.Concurrency.conflict at free
  split at free
  · cases free
  · rename_i checked
    simp only [Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, not_or, Bool.not_eq_false] at checked
    split at free
    · cases free
    · rename_i quiet
      split at free
      · cases free
      · rename_i apart
        simp only [Bool.or_eq_true, not_or] at apart
        exact ⟨fun races => quiet (races_sound (covered checked.1) (covers checked.2) races),
          fun acts => apart.1 (interferes_sound canonical (covered checked.1) (covers checked.2) acts),
          fun acts => apart.2 (interferes_sound canonical (covers checked.2) (covered checked.1) acts)⟩

/-- A unit that starts nowhere does nothing, so the empty closure covers it. -/
theorem idle_covers {program : Program} {unit : Laws.Flow.WorkUnit} (idle : ∀ visit, ¬ unit.start visit)
    {taken : Laws.Flow.Thing → Prop} : Covers program ((unit.account program).startedBy taken) {} := by
  have still : ∀ {visit chain}, ¬ Laws.Flow.Walked program unit visit chain := by
    intro visit chain walked
    induction walked with
    | start begins => exact idle _ begins
    | _ => assumption
  have quiet : ∀ element, ¬ Laws.Flow.Acts program unit element := by
    rintro element (⟨_, reached⟩ | ⟨⟨_, reached⟩, _⟩) <;> exact still reached
  have unused : ∀ used, ¬ unit.uses program used := by
    intro used uses
    cases uses with
    | signals acts => exact quiet _ acts
    | writes written =>
      obtain ⟨_, _, _, ⟨reached, _⟩⟩ := written
      exact still reached
    | compensates acts => exact quiet _ acts
  exact {
    footprint := fun _ ⟨_, _, reached, _⟩ => absurd reached still
    withdraws := fun _ ⟨_, _, reached, _⟩ => absurd reached still
    exposed := by
      rintro id (⟨_, _, reached⟩ | ⟨used, uses, _⟩)
      · exact absurd reached still
      · exact absurd uses (unused used)
    uses := fun _ ⟨was, uses, _⟩ => absurd uses (unused was)
    opened := fun _ ⟨_, _, ⟨_, reached⟩⟩ => absurd reached still
    recorded := fun _ ⟨_, acts, _⟩ => absurd acts (quiet _)
    ended := fun _ ⟨_, _, ⟨_, acts⟩⟩ => absurd acts (quiet _)
    kept := fun _ ended => ended }

/-- What the empty closure covers is apart from everything. -/
theorem freed_of_idle {program : Program} {own other : Laws.Flow.Account} (idle : Covers program own {}) :
    Freed program own other ∧ Freed program other own := by
  have races : ¬ Laws.Flow.Races own other := by
    rintro ⟨found, with_, mine, ⟨_, races⟩⟩
    obtain ⟨reads, writes⟩ := idle.footprint found mine
    have clash := NamesWithin.races reads writes (.refl _) (.refl _) races
    rw [empty_races] at clash
    cases clash
  have acts : ¬ Laws.Flow.Interferes program own other := by
    rintro (⟨region, _, withdraws, _⟩ | ⟨used, uses, _⟩)
    · obtain ⟨_, inside, _⟩ := idle.withdraws region withdraws; cases inside
    · obtain ⟨_, inside, _⟩ := idle.uses used uses; cases inside
  have others : ¬ Laws.Flow.Interferes program other own := by
    rintro (⟨_, id, _, ⟨exposed, _⟩⟩ | ⟨⟨thing, _, _⟩, _, ⟨found, uses, _⟩ | ⟨_, acted⟩⟩)
    · rcases idle.exposed id exposed with inside | ⟨_, inside, _⟩ <;> cases inside
    · obtain ⟨_, inside, _⟩ := idle.uses found uses; cases inside
    · cases thing with
      | subscriptions id =>
        rcases acted with opens | ends
        · cases idle.opened id opens
        · cases (idle.ended id ends).1
      | records id =>
        rcases acted with opens | ends
        · obtain ⟨_, inside, _⟩ := idle.recorded id opens; cases inside
        · exact idle.kept id ends
  exact ⟨⟨races, acts, others⟩, ⟨fun ⟨one, two, mine, ⟨yours, clash⟩⟩ => races ⟨two, one, yours, mine, races_symm clash⟩,
    others, acts⟩⟩

/-! ## What a broadcast took -/

/-- What admission says a broadcast took, the law's broadcast of any Signal it is one with took. -/
theorem takenBy_taken {reading : Reading} {program : Program} {thrown signal : SignalTrigger}
    (same : Laws.Flow.SameSignal program thrown signal) {id : ElementId} (inside : id ∈ takenBy reading program (some thrown)) :
    Laws.Flow.Taken program signal (.subscriptions id) := by
  unfold Kernel.Admission.Flow.Concurrency.takenBy at inside
  obtain ⟨visit, held, anchored⟩ := List.mem_flatMap.mp inside
  obtain ⟨caught, takes⟩ := List.mem_filter.mp held
  obtain ⟨element, member, caught⟩ := List.mem_flatMap.mp caught
  obtain ⟨own, rfl, catching⟩ := catching_of caught
  simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at takes
  have hears : ∀ subscription : Subscription, (triggerView subscription.trigger).signal.any (surelyHeard program thrown) = true →
      Laws.Flow.SurelyHears program signal subscription := by
    intro subscription heard
    obtain ⟨caught, has, heard⟩ := (Option.any_eq_true _ _).mp heard
    unfold Kernel.Admission.Flow.Concurrency.surelyHeard at heard
    split at heard
    · rename_i named
      simp only [Bool.and_eq_true, beq_iff_eq] at heard
      obtain ⟨reference, named'⟩ := Option.isSome_iff_exists.mp heard.1
      exact ⟨named, caught, reference, has, (same named) ▸ named', heard.2 ▸ named'⟩
    · cases heard
  refine ⟨own, id, ⟨element, member, ?_⟩, fun started same => ?_, ?_, ⟨anchors_of anchored, rfl⟩⟩
  · cases catching with
    | caught has listens picked => exact .caught has listens (hears _ picked)
    | attached has inside picked => exact .attached has inside (hears _ picked)
    | started starting picked => exact .started starting (hears _ picked)
  · rw [same] at takes
    exact absurd takes.1 (by simp [ofLaw])
  · cases own with
    | completes _ => trivial
    | fires boundary => exact takesSubscription_fires.symm.trans takes.2
    | enters _ => exact absurd takes.1 (by simp [ofLaw])
    | passes _ => cases catching
    | released _ => cases catching

/-- A closure that covers a unit covers it as a broadcast starts it, where admission's broadcast took no more. -/
theorem startedBy_covers {program : Program} {account : Laws.Flow.Account} {closure : Closure} {held : List ElementId}
    {taken : Laws.Flow.Thing → Prop} (took : ∀ id ∈ held, taken (.subscriptions id)) (covers : Covers program account closure) :
    Covers program (account.startedBy taken) (startedBy held closure) := by
  have uses : ∀ used, (account.startedBy taken).uses used → ∃ use ∈ (startedBy held closure).uses,
      (useOf use).thing = used.thing ∧ (useOf use).named = used.named ∧ (used.takes = true → use.takes = true) := by
    rintro used ⟨was, inside, thing, ⟨named, takes⟩⟩
    obtain ⟨use, listed, thing', ⟨named', takes'⟩⟩ := covers.uses was inside
    refine ⟨_, List.mem_map.mpr ⟨use, listed, rfl⟩, ?_⟩
    split
    · rename_i cleared
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.contains_iff_mem] at cleared
      obtain ⟨tag, id, taking⟩ := use
      refine ⟨?_, ?_, fun takes'' => absurd ?_ (takes.mp takes'').2⟩
      · rw [thing, ← thing']; cases tag <;> rfl
      · rw [named, ← named']; cases tag <;> rfl
      · rw [← thing']
        have same : (useOf { tag, id, takes := taking }).thing = .subscriptions id := by
          cases tag
          · rfl
          · rfl
          · exact absurd rfl cleared.1
        rw [same]
        exact took id cleared.2
    · exact ⟨thing'.trans thing.symm, named'.trans named.symm, fun takes'' => takes' (takes.mp takes'').1⟩
  exact {
    footprint := covers.footprint
    withdraws := covers.withdraws
    exposed := fun id exposed => (covers.exposed id exposed).imp (fun begun => begun) fun ⟨use, listed, same⟩ =>
      ⟨_, List.mem_map.mpr ⟨use, listed, rfl⟩, by split <;> exact same⟩
    uses
    opened := covers.opened
    recorded := covers.recorded
    ended := covers.ended
    kept := covers.kept }

/-! ## Two paths one closure begins together -/

theorem conflict_checked {program : Program} {ours theirs : Closure} (free : conflict program ours theirs = none) :
    ours.checked = true ∧ theirs.checked = true := by
  unfold Kernel.Admission.Flow.Concurrency.conflict at free
  split at free
  · cases free
  · rename_i checked
    simpa only [Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, not_or, Bool.not_eq_false] using checked

/-- Where the law's walk stops at an element, admission's does too, but where the law knows a closing join admission
missed: nothing a broadcast resumes hangs on a Gateway. -/
@[expose] def HaltsWith (reading : Reading) (program : Program) (law : Laws.Flow.Walk) (walk : Kernel.Admission.Flow.Walk) : Prop :=
  ∀ element ∈ program.elements, Laws.Flow.Stops law element →
    stopsAt reading walk element = true ∨ (element.event? = none ∧ element.envelope? = none)

/-- Every resumption the law says a unit leaves open, its checked closure lists. -/
theorem wakes_listed {reading : Reading} {program : Program} (ground : Grounded reading program) {unit : Laws.Flow.WorkUnit}
    {walk : Kernel.Admission.Flow.Walk} {begun : List Kernel.Admission.Flow.Visit} (follows : Follows program unit walk begun)
    (checked : (checkedWalk reading program walk begun).checked = true) (halts : HaltsWith reading program unit.walk walk)
    {visit : Laws.Flow.Visit} (woken : Laws.Flow.Wakes program unit visit) :
    Seated program visit ∧ ofLaw visit ∈ (checkedWalk reading program walk begun).wakes := by
  obtain ⟨element, ⟨_, reached⟩, opens⟩ := woken
  obtain ⟨seated, _, counted⟩ := walked_counted ground follows checked reached
  have listed := opened_mem (halts element seated) opens
  refine ⟨?_, (counted.begun element rfl).2 _ listed⟩
  obtain ⟨own, same, held⟩ := opened_own seated _ listed
  cases own <;> cases visit <;> cases same <;> exact held

/-- **Two paths `branchesAgainst` frees are apart**, in the closure that begins them and in each one a later broadcast
starts. -/
theorem branchesAgainst_free {reading : Reading} {program : Program} (ground : Grounded reading program)
    {own other : Laws.Flow.WorkUnit} {walk beside : Kernel.Admission.Flow.Walk} {begun begun' : List Kernel.Admission.Flow.Visit}
    {others : List Closure}
    (free : branchesAgainst reading program walk (checkedWalk reading program beside begun) others = none)
    (listed : checkedWalk reading program beside begun' ∈ others)
    (follows : Follows program own beside begun) (follows' : Follows program other beside begun')
    (within : WalkWithin own.walk walk ∧ WalkWithin other.walk walk) (waits : ∀ element, walk.mayWait element = true)
    (halts : HaltsWith reading program own.walk beside ∧ HaltsWith reading program other.walk beside)
    {left right : Laws.Flow.Account} (pair : Laws.Flow.PathPair program own other left right) : Freed program left right := by
  unfold Kernel.Admission.Flow.Concurrency.branchesAgainst at free
  simp only [Option.orElse_eq_orElse, Option.orElse_eq_or, Option.or_eq_none_iff] at free
  obtain ⟨together, later⟩ := free
  have first := List.findSome?_eq_none_iff.mp together _ listed
  cases pair with
  | paths => exact conflict_free ground.canonical first (checkedWalk_covers ground follows) (checkedWalk_covers ground follows')
  | wakes signal =>
    obtain ⟨checked, checked'⟩ := conflict_checked first
    by_cases idle : ∀ visit, ¬ (Laws.Flow.wake program own signal).start visit
    · exact (freed_of_idle (idle_covers idle)).1
    by_cases idle' : ∀ visit, ¬ (Laws.Flow.wake program other signal).start visit
    · exact (freed_of_idle (idle_covers idle')).2
    obtain ⟨one, woken, subscription, ⟨has, caught, signals, same⟩⟩ := Classical.not_forall_not.mp idle
    obtain ⟨two, woken'⟩ := Classical.not_forall_not.mp idle'
    have listed' := (wakes_listed ground follows checked halts.1 woken).2
    obtain ⟨batch, made, inside, batched⟩ := broadcasts_covers (program := program)
      (List.mem_append_left (checkedWalk reading program beside begun').wakes listed') ⟨subscription, has, signals⟩
    have equal := Laws.Flow.sameSignal_equivalence program
    have joins : ∀ visit, ofLaw visit ∈ (checkedWalk reading program beside begun).wakes ++
        (checkedWalk reading program beside begun').wakes → Laws.Flow.Broadcast program signal visit →
          batch.2.any (Kernel.Admission.Flow.visitKey · == Kernel.Admission.Flow.visitKey (ofLaw visit)) = true := by
      rintro visit member ⟨subscription', has', caught', signals', same'⟩
      exact List.any_eq_true.mpr ⟨_, broadcasts_closed made inside ⟨subscription, has, signals⟩ member
        ⟨subscription', has', signals'⟩ (equal.trans (equal.symm same) same'), beq_self_eq_true _⟩
    have starts : ∀ {unit : Laws.Flow.WorkUnit} {begins : List Kernel.Admission.Flow.Visit}, Follows program unit beside begins →
        WalkWithin unit.walk walk → HaltsWith reading program unit.walk beside →
        (checkedWalk reading program beside begins).checked = true →
        (∀ visit ∈ (checkedWalk reading program beside begins).wakes, visit ∈ (checkedWalk reading program beside begun).wakes ++
          (checkedWalk reading program beside begun').wakes) →
        Follows program (Laws.Flow.wake program unit signal) walk ((checkedWalk reading program beside begins).wakes.filter
          fun visit => batch.2.any (Kernel.Admission.Flow.visitKey · == Kernel.Admission.Flow.visitKey visit)) := by
      intro unit begins follows within halts checked among
      refine ⟨within, fun element _ _ => waits element, fun visit begins => ?_, fun visit held => ?_⟩
      · obtain ⟨seated, member⟩ := wakes_listed ground follows checked halts begins.1
        exact ⟨seated, List.mem_filter.mpr ⟨member, joins visit (among _ member) begins.2⟩⟩
      · exact (closureWalk_owns follows.owned).2 visit (List.mem_filter.mp held).1
    have ours := starts follows within.1 halts.1 checked fun _ => List.mem_append_left _
    have theirs := starts follows' within.2 halts.2 checked' fun _ => List.mem_append_right _
    have quiet := List.findSome?_eq_none_iff.mp (List.findSome?_eq_none_iff.mp later _ listed) batch made
    split at quiet
    · rename_i empty
      rcases Bool.or_eq_true_iff.mp empty with empty | empty
      · exact absurd (ours.started one ⟨woken, _, has, ⟨caught, signals, same⟩⟩).2 (by rw [List.isEmpty_iff.mp empty]; exact List.not_mem_nil)
      · exact absurd (theirs.started two woken').2 (by rw [List.isEmpty_iff.mp empty]; exact List.not_mem_nil)
    · have took : ∀ id ∈ takenBy reading program (some batch.1), Laws.Flow.Taken program signal (.subscriptions id) :=
        fun _ => takenBy_taken (equal.trans batched (equal.symm same))
      exact conflict_free ground.canonical quiet
        (fun checked => startedBy_covers took (checkedWalk_covers ground ours checked))
        (fun checked => startedBy_covers took (checkedWalk_covers ground theirs checked))

/-! ## The walks of two units beside each other -/

/-- What a unit beside another stops at and ascends into, admission's walk does where `joined` names the join both
stop at and it shares no Scope the law says they do not. -/
theorem stoppingAt_within {join joined : Option ElementId} {shared : List ElementId} {apart : ElementId → Prop}
    {mayWait : Element → Bool} (joins : ∀ id, joined = some id → join = some id) (shares : ∀ id ∈ shared, apart id) :
    WalkWithin (Laws.Flow.stoppingAt join apart) (Kernel.Admission.Flow.Concurrency.stoppingAt joined shared mayWait) where
  stop element stopped := by
    simp only [Kernel.Admission.Flow.Concurrency.stoppingAt, Bool.or_eq_true] at stopped
    refine stopped.imp awaitsStimulus_iff.mp fun held => ?_
    obtain ⟨id, named, same⟩ := (Option.any_eq_true _ _).mp held
    exact beq_iff_eq.mp same ▸ joins id named
  ascends := rfl
  into id into := by
    simp only [Kernel.Admission.Flow.Concurrency.stoppingAt, Bool.not_eq_eq_eq_not, Bool.not_true]
    exact Bool.eq_false_iff.mpr fun held => into (shares id (List.contains_iff_mem.mp held))

/-- The join the law stops a unit at is a Gateway, so only a resumption it lacks is missed where admission names none. -/
theorem stoppingAt_halts {reading : Reading} {program : Program} (canonical : Canonical program) (errors : Exact reading program)
    {join joined : Option ElementId} {shared : List ElementId} {apart : ElementId → Prop} {mayWait : Element → Bool}
    (joins : ∀ id, join = some id → joined = some id ∨
      ∃ gate ∈ program.elements, gate.header.id = id ∧ gate.gateway?.isSome = true) :
    HaltsWith reading program (Laws.Flow.stoppingAt join apart)
      (Kernel.Admission.Flow.Concurrency.stoppingAt joined shared mayWait) := by
  rintro element seated ⟨stopped, waits⟩
  have runs : runsThrough reading element = false := Bool.eq_false_iff.mpr fun through => waits ?_
  rotate_left
  · exact of_runsThrough (errors.mayRunNone element) through
  have halts (held : (awaitsStimulus element || joined.any (· == element.header.id)) = true) :
      stopsAt reading (Kernel.Admission.Flow.Concurrency.stoppingAt joined shared mayWait) element = true := by
    simp only [stopsAt, Kernel.Admission.Flow.Concurrency.stoppingAt, held, runs, Bool.not_false, Bool.and_self]
  rcases stopped with waiting | closes
  · exact .inl (halts (by simp only [awaitsStimulus_iff.mpr waiting, Bool.true_or]))
  · rcases joins _ closes with named | ⟨gate, inside, same, gateway⟩
    · exact .inl (halts (by simp only [named, Option.any_some, beq_self_eq_true, Bool.or_true]))
    · cases unique canonical inside seated same
      exact .inr (bare_of_gateway gateway)

/-! ## The split -/

/-- **The branches of a split `concurrentBranches` frees are apart**, up to the join closing their block and in the closure
a later broadcast starts (BPMN 2.0.2 §13.3.1, Table 13.1). -/
theorem branches_apart {reading : Reading} {program : Program} (ground : Grounded reading program)
    (admitted : Kernel.Admission.Flow.references program = []) (scheduled : program.options.branchSchedule = .orderInvariant)
    {flow : Flow} (free : concurrentBranches reading program flow = none) {other : FlowId} {join : Option ElementId}
    {left right : Laws.Flow.Account} (forks : Laws.Flow.Forks program flow.source)
    (leaves : Laws.Flow.Leaving program flow.source other) (distinct : other ≠ flow.id)
    (closing : Laws.Flow.SplitClosing program flow.source join)
    (pair : Laws.Flow.PathPair program (Laws.Flow.branch program flow.source join flow.id)
      (Laws.Flow.branch program flow.source join other) left right) : Freed program left right := by
  have resolve := references_resolve admitted
  have canonical := ground.canonical
  unfold Kernel.Admission.Flow.Concurrency.concurrentBranches at free
  simp only [scheduled] at free
  have concurrent : (((program.element? flow.source).bind (·.gateway?)).all fun (_, payload) => (routing payload).concurrent) = true := by
    rcases forks with none | ⟨element, found, none | ⟨header, payload, gateway, forking⟩⟩
    · simp only [none, Option.bind_none, Option.all_none]
    · simp only [found, Option.bind_some, none, Option.all_none]
    · simp only [found, Option.bind_some, gateway, Option.all_some, concurrent_of_forking forking]
  simp only [concurrent, Bool.not_true, Bool.false_eq_true, ite_false] at free
  have joins : ∀ id, (Kernel.Admission.Flow.Level.sourceBlock program flow.source).map (·.1) = some id → join = some id := by
    intro id named
    obtain ⟨⟨_, regions⟩, found, rfl⟩ := Option.map_eq_some_iff.mp named
    cases join with
    | none => exact absurd (sourceBlock_sound found) (closing _ _)
    | some closes =>
      obtain ⟨_, closes⟩ := closing
      exact congrArg some (sourceBlock_unique admitted found closes)
  have missed : ∀ id, join = some id → (Kernel.Admission.Flow.Level.sourceBlock program flow.source).map (·.1) = some id ∨
      ∃ gate ∈ program.elements, gate.header.id = id ∧ gate.gateway?.isSome = true := by
    rintro id rfl
    obtain ⟨regions, closes⟩ := closing
    obtain ⟨gate, inside, same, gateway⟩ := splitCloses_gateway closes
    exact .inr ⟨gate, inside, same, gateway⟩
  have origin : ∀ id ∈ sharedBy program (program.element? flow.source <|> (program.boundary? flow.source).map (·.1))
      (program.element? flow.source <|> (program.boundary? flow.source).map (·.1)),
      ∃ origin, Laws.Flow.OriginOf program flow.source origin ∧ Laws.Flow.Encloses program origin.header.id id := by
    intro id inside
    obtain ⟨element, named, encloses⟩ := (sharedBy_encloses canonical ground.ended inside).1
    cases found : program.element? flow.source with
    | some first =>
      rw [found] at named
      obtain rfl : first = element := Option.some.inj named
      exact ⟨first, .inl found, encloses (element?_mem found)⟩
    | none =>
      rw [found] at named
      obtain ⟨⟨host, boundary⟩, held, rfl⟩ := Option.map_eq_some_iff.mp named
      exact ⟨host, .inr ⟨found, boundary, held⟩, encloses (boundary?_declared held).1⟩
  have follows : ∀ start, Follows program (Laws.Flow.branch program flow.source join start) _
      ((Kernel.Admission.Flow.flowTargets program [start]).map Kernel.Admission.Flow.Visit.enters) := fun start =>
    { within := stoppingAt_within (mayWait := heldBeside reading program flow.source) joins origin
      waits := fun element seated waits => heldBeside_sound canonical
        (fun _ _ => levelOnce_of resolve ground.faithful ground.errors) seated waits
      started := by
        rintro visit ⟨target, leads, rfl⟩
        exact ⟨targets_seated leads, List.mem_map.mpr ⟨target, targets_mem List.mem_cons_self leads, rfl⟩⟩
      owned := by
        rintro visit inside
        obtain ⟨target, held, rfl⟩ := List.mem_map.mp inside
        exact .enters (flowTargets_own target held) }
  refine branchesAgainst_free ground free (List.mem_map.mpr ⟨other, List.mem_filter.mpr ⟨leaving_iff.mpr leaves, ?_⟩, rfl⟩)
    (follows flow.id) (follows other) ⟨stoppingAt_within joins origin, stoppingAt_within joins origin⟩ (fun _ => rfl)
    ⟨stoppingAt_halts canonical ground.errors missed, stoppingAt_halts canonical ground.errors missed⟩ pair
  simpa only [bne_iff_ne, ne_eq] using distinct

end Kernel.Laws.Admission.Flow
