module

public import Kernel.Laws.Admission.Flow.Covered
public import Kernel.Laws.Admission.Flow.Crossing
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
  originsOf chainOf routing handler reaches mayRemove onwardVisits)
open Kernel.Admission.Flow.Concurrency (conflict startedBy takenBy surelyHeard sharedBy enclosingAcross arrivesTwice runsTwice
  levelOnce heldBeside branchesAgainst concurrentBranches concurrentLevel solitary runsOnce heldTwice openTwice meetsSibling
  againstHolders encompasses anchorOf continuation holders closedAt firstWithdrawals preempts withdrawsHostBoundary
  againstItself pairConflict joinBetween placeOf contested holdsAlone pendingApart atOrAround holdsWriter recordsOnce)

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

/-- Two tokens the law lets arrive at `element` in one occurrence of its level but for the blocks `closed` begins,
`arrivesTwice` finds, where the blocks it passes over are among them. -/
theorem arrivesTwice_joined {program : Program} (resolve : TargetsResolve program) {element : Element} {joined : Bool}
    {closed : ElementId → Prop} (twice : Laws.Flow.ArrivesTwice program closed element)
    (splits : joined = true → ∀ source, (Kernel.Admission.Flow.Level.sourceBlock program source).isSome = true → closed source)
    (entries : joined = true → ∀ source scope, program.element? source = some scope →
      (Kernel.Admission.Flow.Level.entryBlock program scope).isSome = true → closed source) :
    arrivesTwice program element joined = true := by
  have parted : ∀ {source : ElementId}, ¬ closed source →
      (!(joined && (Kernel.Admission.Flow.Level.sourceBlock program source).isSome)) = true := by
    intro source open_
    refine Bool.not_eq_true' _ ▸ Bool.eq_false_iff.mpr fun both => ?_
    obtain ⟨on, found⟩ := Bool.and_eq_true_iff.mp both
    exact open_ (splits on source found)
  have leads {flow : FlowId} (leads : Laws.Flow.LeadsTo program flow element.header.id) :
      ((program.target? flow).bind program.element?).any (fun source => source.header.id == element.header.id ||
        Kernel.Admission.Flow.reaches program (source.header.id :: ((source.envelope?.map (·.boundaries)).getD []).map (·.id))
          element.header.id) = true := by
    obtain ⟨target, ⟨next, located, found⟩, arrives⟩ := leads
    simp only [located, Option.bind_some, found, Option.any_some, reaches_arrives resolve arrives]
  unfold Kernel.Admission.Flow.Concurrency.arrivesTwice
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  rcases twice with ⟨open_, first, inFirst, ⟨second, inSecond, distinct, ⟨begunFirst, begunSecond, arrivesFirst, arrivesSecond⟩⟩⟩ |
    ⟨other, inOther, ⟨forks, open_, flowA, inA, ⟨flowB, inB, apart, ⟨leadsA, leadsB⟩⟩⟩ |
      ⟨envelope, boundary, ⟨has, inside, ⟨continues, flow, inFlow, leadsTo⟩ |
        ⟨open_, flowA, inA, ⟨flowB, inB, apart, ⟨leadsA, leadsB⟩⟩⟩⟩⟩⟩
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
    refine .inl ⟨two_le_length (List.mem_filter.mpr ⟨begins inFirst begunFirst, reaches_arrives resolve arrivesFirst⟩)
      (List.mem_filter.mpr ⟨begins inSecond begunSecond, reaches_arrives resolve arrivesSecond⟩)
      (fun same => distinct (same ▸ rfl)), Bool.not_eq_true' _ ▸ Bool.eq_false_iff.mpr fun both => ?_⟩
    obtain ⟨on, found⟩ := Bool.and_eq_true_iff.mp both
    obtain ⟨block, found⟩ := Option.isSome_iff_exists.mp found
    obtain ⟨scope, named, found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨parent, above, located⟩ := Option.bind_eq_some_iff.mp named
    exact open_ parent above (entries on parent scope located (Option.isSome_iff_exists.mpr ⟨block, found⟩))
  · refine .inr (List.any_eq_true.mpr ⟨other, inOther, Bool.or_eq_true_iff.mpr (.inl ?_)⟩)
    have concurrent : (other.gateway?.all fun (_, payload) => (routing payload).concurrent) = true := by
      cases gateway : other.gateway? with
      | none => rfl
      | some found =>
        obtain ⟨header, payload⟩ := found
        simpa only [Option.all_some] using concurrent_of_forking (forks header payload gateway)
    simp only [concurrent, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨two_le_length (List.mem_filter.mpr ⟨inA, leads leadsA⟩) (List.mem_filter.mpr ⟨inB, leads leadsB⟩) apart, parted open_⟩
  · refine .inr (List.any_eq_true.mpr ⟨other, inOther, Bool.or_eq_true_iff.mpr (.inr ?_)⟩)
    simp only [has, Option.map_some, Option.getD_some]
    refine List.any_eq_true.mpr ⟨boundary, inside, Bool.or_eq_true_iff.mpr (.inl ?_)⟩
    simp only [continues, Bool.not_false, Bool.true_and]
    exact List.any_eq_true.mpr ⟨flow, inFlow, leads leadsTo⟩
  · refine .inr (List.any_eq_true.mpr ⟨other, inOther, Bool.or_eq_true_iff.mpr (.inr ?_)⟩)
    simp only [has, Option.map_some, Option.getD_some]
    refine List.any_eq_true.mpr ⟨boundary, inside, Bool.or_eq_true_iff.mpr (.inr ?_)⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨two_le_length (List.mem_filter.mpr ⟨inA, leads leadsA⟩) (List.mem_filter.mpr ⟨inB, leads leadsB⟩) apart, parted open_⟩

/-- Two tokens the law lets arrive at `element` in one occurrence of its level, `arrivesTwice` finds. -/
theorem arrivesTwice_of {program : Program} (resolve : TargetsResolve program) {element : Element}
    (twice : Laws.Flow.ArrivesTwice program (fun _ => False) element) : arrivesTwice program element = true :=
  arrivesTwice_joined resolve twice (fun off => nomatch off) (fun off => nomatch off)

/-- Two tokens the law lets wait at `element` at once, `arrivesTwice` finds past the blocks admission recognizes, each of
which is a block of the law's. -/
theorem waitsTwice_of {program : Program} (resolve : TargetsResolve program) {element : Element}
    (twice : Laws.Flow.WaitsTwice program element) : arrivesTwice program element true = true := by
  refine arrivesTwice_joined resolve twice (fun _ source found => ?_) (fun _ source scope located found => ?_)
  · obtain ⟨⟨join, regions⟩, found⟩ := Option.isSome_iff_exists.mp found
    exact .inl ⟨join, regions, sourceBlock_sound found⟩
  · obtain ⟨⟨join, regions⟩, found⟩ := Option.isSome_iff_exists.mp found
    exact .inr ⟨scope, join, regions, located, entryBlock_sound found⟩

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

theorem idle_still {program : Program} {unit : Laws.Flow.WorkUnit} (idle : ∀ visit, ¬ unit.start visit)
    {visit : Laws.Flow.Visit} {chain : List ElementId} : ¬ Laws.Flow.Walked program unit visit chain := by
  intro walked
  induction walked with
  | start begins => exact idle _ begins
  | _ => assumption

/-- A unit that starts nowhere does nothing, so the empty closure covers it. -/
theorem idle_covers {program : Program} {unit : Laws.Flow.WorkUnit} (idle : ∀ visit, ¬ unit.start visit)
    {taken : Laws.Flow.Thing → Prop} : Covers program ((unit.account program).startedBy taken) { checked := true } := by
  have still : ∀ {visit chain}, ¬ Laws.Flow.Walked program unit visit chain := idle_still idle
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
theorem freed_of_idle {program : Program} {own other : Laws.Flow.Account} (idle : Covers program own { checked := true }) :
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

/-- A write's wakes hold nothing a broadcast took. -/
theorem startedBy_nothing (account : Laws.Flow.Account) : account.startedBy (fun _ => False) = account := by
  have same : (account.startedBy (fun _ => False)).uses = account.uses := by
    funext used
    refine propext ⟨?_, fun uses => ⟨used, uses, rfl, rfl, by simp only [not_false_eq_true, and_true]⟩⟩
    rintro ⟨was, uses, thing, ⟨named, takes⟩⟩
    simp only [not_false_eq_true, and_true] at takes
    have equal : used = was := by
      obtain ⟨_, _, _⟩ := used
      obtain ⟨_, _, _⟩ := was
      cases thing; cases named
      cases (Bool.eq_iff_iff.mpr takes : _ = _)
      rfl
    exact equal ▸ uses
  cases account
  simp only [Laws.Flow.Account.startedBy] at same ⊢
  rw [same]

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

/-! ## Levels that hold one token at a time -/

/-- A level the law says may hold two tokens at once, `concurrentLevel` finds. -/
theorem concurrentLevel_of {reading : Reading} {program : Program} (faithful : Faithful reading program)
    (errors : Exact reading program) {alongFlows : Bool} {level : List Element}
    (concurrent : Laws.Flow.ConcurrentLevel alongFlows level) : concurrentLevel reading alongFlows level = true := by
  unfold Kernel.Admission.Flow.Concurrency.concurrentLevel
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true']
  rcases concurrent with starts | ⟨none, implicit⟩ | ⟨element, inside, holds⟩
  · exact .inl (.inl starts)
  · exact .inl (.inr ⟨none, implicit⟩)
  · refine .inr (List.any_eq_true.mpr ⟨element, inside, ?_⟩)
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    rcases holds with compensated | ⟨header, payload, gateway, ⟨forks, many⟩⟩ | ⟨none, many⟩ |
      ⟨envelope, boundary, has, ⟨listed, leaves⟩⟩ | ⟨⟨subscription, header, payload, ⟨has, starts⟩⟩, notInterrupts, flows⟩
    · exact .inl (.inl (.inl (.inl compensated)))
    · refine .inl (.inl (.inl (.inr ?_)))
      simp only [gateway, Option.any_some, concurrent_of_forking forks, decide_eq_true many, Bool.and_self]
    · exact .inl (.inl (.inr ⟨by rw [none]; rfl, many⟩))
    · refine .inl (.inr ?_)
      simp only [has, Option.map_some, Option.getD_some]
      refine List.any_eq_true.mpr ⟨boundary, listed, ?_⟩
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
      refine leaves.imp (fun ⟨quiet, flows⟩ => ⟨quiet, Bool.eq_false_iff.mpr fun both => ?_⟩) id
      obtain ⟨along, empty⟩ := Bool.and_eq_true_iff.mp both
      exact flows ⟨along, List.isEmpty_iff.mp empty⟩
    · refine .inr ⟨⟨?_, Bool.eq_false_iff.mpr fun interrupting => notInterrupts (errors.interrupts _ interrupting)⟩,
        Bool.eq_false_iff.mpr fun both => ?_⟩
      · simp only [has, Option.bind_some, starts, Option.isSome_some]
      · obtain ⟨along, handles⟩ := Bool.and_eq_true_iff.mp both
        exact flows ⟨along, handler_sound faithful handles⟩

/-- An element's Scopes, as the searches of the excuses walk them. -/
theorem ancestors_of {program : Program} (canonical : Canonical program) (ended : ChainsEnd program) {element scope : Element}
    (seated : element ∈ program.elements) (around : Laws.Flow.Ancestor program element scope) :
    scope ∈ ancestors program program.elements.length element.header.parent := by
  obtain ⟨chain, chained⟩ := Option.isSome_iff_exists.mp (chainOf_settled ended seated)
  exact (chainOf_eq chained).1 ▸ ancestor_chain canonical seated chained around

/-- **Where admission finds a level solitary, the law does.** -/
theorem solitary_sound {reading : Reading} {program : Program} (ground : Grounded reading program) {element : Element}
    (seated : element ∈ program.elements) (alone : solitary reading program element = true) :
    Laws.Flow.Solitary program element := by
  unfold Kernel.Admission.Flow.Concurrency.solitary at alone
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at alone
  obtain ⟨⟨root, level⟩, scopes⟩ := alone
  refine ⟨_, ancestors_top ground.canonical ground.ended seated, root, fun concurrent => ?_, fun scope around => ?_⟩
  · rw [concurrentLevel_of ground.faithful ground.errors concurrent] at level
    cases level
  · have holds := List.all_eq_true.mp scopes scope (ancestors_of ground.canonical ground.ended seated around)
    simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at holds
    refine ⟨holds.1, fun concurrent => ?_⟩
    rw [concurrentLevel_of ground.faithful ground.errors concurrent] at holds
    cases holds.2

/-- **Where admission finds an element runs once along one token's path, the law does.** -/
theorem runsOnce_sound {reading : Reading} {program : Program} (resolve : TargetsResolve program)
    (ground : Grounded reading program) {element : Element} (seated : element ∈ program.elements)
    (once : runsOnce reading program element = true) : Laws.Flow.RunsOnce program element := by
  unfold Kernel.Admission.Flow.Concurrency.runsOnce at once
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at once
  obtain ⟨⟨root, level⟩, scopes⟩ := once
  refine ⟨_, ancestors_top ground.canonical ground.ended seated, root, fun concurrent => ?_, fun scope around => ?_⟩
  · rw [concurrentLevel_of ground.faithful ground.errors concurrent] at level
    cases level
  · have holds := List.all_eq_true.mp scopes scope (ancestors_of ground.canonical ground.ended seated around)
    simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at holds
    obtain ⟨⟨⟨loopless, notHandler⟩, left⟩, quiet⟩ := holds
    refine ⟨loopless, fun handles => ?_, ⟨fun goes => ?_, fun envelope boundary has listed goes => ?_, fun concurrent => ?_⟩⟩
    · rw [handler_of ground.faithful handles] at notHandler; cases notHandler
    · rw [reaches_of resolve List.mem_cons_self goes] at left; cases left
    · rw [reaches_of resolve (List.mem_cons_of_mem _ (by
        simp only [has, Option.map_some, Option.getD_some]
        exact List.mem_map.mpr ⟨boundary, listed, rfl⟩)) goes] at left
      cases left
    · rw [concurrentLevel_of ground.faithful ground.errors concurrent] at quiet; cases quiet

/-! ## What may be open twice, and a path against a second occurrence of itself -/

/-- A Scope or Call the law says may be open twice, `openTwice` finds. -/
theorem openTwice_of {reading : Reading} {program : Program} (resolve : TargetsResolve program)
    (ground : Grounded reading program) {id : ElementId} (twice : Laws.Flow.HeldTwice program id) :
    openTwice reading program id = true := by
  obtain ⟨holder, located, either⟩ := twice
  unfold Kernel.Admission.Flow.Concurrency.openTwice Kernel.Admission.Flow.Concurrency.heldTwice
  rw [located, Option.any_some]
  refine Bool.or_eq_true_iff.mpr (either.imp (fun twice => runsTwice_of resolve ground.faithful ground.errors twice _) ?_)
  rintro ⟨process, calls, first, ⟨seated, second, seated', ⟨distinct, one, two⟩⟩⟩
  obtain ⟨header, payload, work, ⟨has, isCall, bound, ⟨boundIn, same⟩⟩⟩ := calls
  simp only [has, Option.bind_some, isCall, Option.map_some, Option.getD_some]
  refine List.any_eq_true.mpr ⟨bound, boundIn, decide_eq_true ?_⟩
  have alike : ∀ {call : Element}, Laws.Flow.Calls program call process → Laws.Flow.Calls program call bound :=
    fun ⟨header, payload, work, ⟨has, isCall, other, ⟨otherIn, equal⟩⟩⟩ =>
      ⟨header, payload, work, ⟨has, isCall, other, ⟨otherIn, equal.trans same.symm⟩⟩⟩
  exact two_le_length (calls_callers seated (alike one)) (calls_callers seated' (alike two)) fun same => distinct (same ▸ rfl)

/-- **A path and a second occurrence of it are apart** where no write of it races itself, it removes no holder, and at a
holder open twice it meets no sibling. -/
theorem twin_free {reading : Reading} {program : Program} (ground : Grounded reading program) {account : Laws.Flow.Account}
    {closure : Closure} (covers : Covers program account closure) {held apart : ElementId → Prop}
    (quiet : closure.footprint.races closure.footprint = false)
    (stays : ∀ holder, held holder → closure.withdraws.any (mayRemove program · holder) = false)
    (meets : ∀ holder, held holder → apart holder → meetsSibling program holder closure = false) :
    Freed program (account.twin program held apart) (account.twin program held apart) := by
  have keeps : ¬ Laws.Flow.Interferes program (account.twin program held apart) (account.twin program held apart) := by
    rintro (⟨region, id, withdraws, ⟨holds, removes⟩⟩ | ⟨used, ⟨uses, holder, holds, ⟨twice, outside⟩⟩, contends⟩)
    · obtain ⟨withdrawal, inside, rfl⟩ := covers.withdraws region withdraws
      have removed : closure.withdraws.any (mayRemove program · id) = true :=
        List.any_eq_true.mpr ⟨withdrawal, inside, mayRemove_of_removes ground.canonical removes⟩
      rw [stays id holds] at removed
      cases removed
    · obtain ⟨use, inside, thing, ⟨named, takes⟩⟩ := covers.uses used uses
      have conflicts := contends_sound ground.canonical covers thing named takes
        (contends.mono (own := (account.twin program held apart).toHandling) (other := account.toHandling) rfl rfl id
          (fun _ => id) (fun _ => id) fun found twin => ⟨found, twin.1, rfl, id⟩)
      have clear := meets holder holds twice
      unfold Kernel.Admission.Flow.Concurrency.meetsSibling at clear
      refine absurd (List.any_eq_true.mpr ⟨use, inside, Bool.and_eq_true_iff.mpr ⟨?_, conflicts⟩⟩)
        (Bool.eq_false_iff.mp (Bool.or_eq_false_iff.mp clear).2)
      refine Bool.not_eq_true' _ ▸ Bool.eq_false_iff.mpr fun own => ?_
      obtain ⟨compensates, within⟩ := Bool.and_eq_true_iff.mp own
      refine outside use.id ?_ (removes_of_may ground.canonical ground.ended within)
      rw [← thing]
      simp only [useOf, beq_iff_eq.mp compensates, ite_true]
  refine ⟨fun races => ?_, keeps, keeps⟩
  have clash := races_sound covers covers races
  rw [quiet] at clash
  cases clash

/-- `twin_free` from the check `againstHolders`, whose holders hold the law's. -/
theorem againstHolders_free {reading : Reading} {program : Program} (resolve : TargetsResolve program)
    (ground : Grounded reading program) {account : Laws.Flow.Account} {closure : Closure} {holders : List ElementId}
    (free : againstHolders program holders (openTwice reading program) closure = none)
    (covers : closure.checked = true → Covers program account closure) {held : ElementId → Prop}
    (listed : ∀ holder, held holder → holder ∈ holders) (some_ : ∃ holder, held holder) :
    Freed program (account.twin program held (Laws.Flow.HeldTwice program))
      (account.twin program held (Laws.Flow.HeldTwice program)) := by
  unfold Kernel.Admission.Flow.Concurrency.againstHolders at free
  split at free
  · rename_i empty
    obtain ⟨holder, holds⟩ := some_
    rw [List.isEmpty_iff.mp empty] at listed
    cases listed holder holds
  · split at free
    · cases free
    · rename_i checked
      split at free
      · cases free
      · rename_i quiet
        split at free
        · cases free
        · rename_i apart
          simp only [Bool.or_eq_true, not_or] at apart
          refine twin_free ground (covers (by simpa only [Bool.not_eq_true', Bool.not_eq_false] using checked))
            (Bool.eq_false_iff.mpr quiet) (fun holder holds => Bool.eq_false_iff.mpr fun removed => apart.1 ?_)
            (fun holder holds twice => Bool.eq_false_iff.mpr fun meets => apart.2 ?_)
          · obtain ⟨withdrawal, inside, may⟩ := List.any_eq_true.mp removed
            exact List.any_eq_true.mpr ⟨withdrawal, inside, List.any_eq_true.mpr ⟨holder, listed holder holds, may⟩⟩
          · exact List.any_eq_true.mpr ⟨holder, listed holder holds,
              Bool.and_eq_true_iff.mpr ⟨openTwice_of resolve ground twice, meets⟩⟩

/-! ## Two units either way round -/

theorem Freed.symm {program : Program} {left right : Laws.Flow.Account} (freed : Freed program left right) :
    Freed program right left :=
  ⟨fun ⟨own, other, printed, ⟨printed', races⟩⟩ => freed.1 ⟨other, own, printed', printed, races_symm races⟩,
    freed.2.2, freed.2.1⟩

/-- Two distinct members of a list whose earlier members stand in a relation to its later ones stand in it one way. -/
theorem either_of_pairwise {α : Type} {related : α → α → Prop} :
    ∀ {list : List α}, list.Pairwise related → ∀ {first second : α}, first ∈ list → second ∈ list → first ≠ second →
      related first second ∨ related second first
  | [], _, _, _, inside, _, _ => absurd inside List.not_mem_nil
  | _ :: _, ordered, _, _, one, two, distinct => by
    obtain ⟨before, later⟩ := List.pairwise_cons.mp ordered
    rcases List.mem_cons.mp one with rfl | first <;> rcases List.mem_cons.mp two with rfl | second
    · exact absurd rfl distinct
    · exact .inl (before _ second)
    · exact .inr (before _ first)
    · exact either_of_pairwise later first second distinct

/-! ## What follows an element, and the path of one visit -/

/-- What a token leaving an element runs next, `continuation` covers. -/
theorem continuation_covers {reading : Reading} {program : Program} (ground : Grounded reading program) {element : Element}
    (checked : (continuation reading program element).checked = true) :
    Covers program ((Laws.Flow.continuationOf program element).account program) (continuation reading program element) := by
  refine checkedWalk_covers ground ?_ checked
  refine ⟨⟨fun _ stopped => awaitsStimulus_iff.mp stopped, rfl, fun _ _ => rfl⟩, fun _ _ _ => rfl, fun visit begins => ?_,
    fun visit inside => ?_⟩
  · refine ⟨onwardAlong_seated (.blind begins), onward_sound ground.faithful ?_⟩
    cases begins with
    | next continues => exact .next continues
    | parent ascends ends quiet named into found => exact .parent ascends ends quiet named rfl found
    | caller ascends ends quiet top located seated calls into => exact .caller ascends ends quiet top located seated calls rfl
  · exact onwardVisits_own visit inside

/-- What `anchorOf` finds, the law says the visit hangs on. -/
theorem anchorOf_anchor {program : Program} {visit : Laws.Flow.Visit} (seated : Seated program visit) {anchor : Element}
    (found : anchorOf program (ofLaw visit) = some anchor) :
    Laws.Flow.AnchorOf program visit anchor ∧ anchor ∈ program.elements := by
  cases visit with
  | completes caught => cases found; exact ⟨rfl, seated⟩
  | fires boundary =>
    obtain ⟨⟨host, record⟩, located, rfl⟩ := Option.map_eq_some_iff.mp found
    exact ⟨⟨record, located⟩, (boundary?_declared located).1⟩
  | enters started => cases found; exact ⟨rfl, seated⟩
  | passes _ => cases found
  | released held => cases found; exact ⟨rfl, seated⟩

/-- The path of one resumption beside a unit the elements `other` enclose, `pathOf` covers. -/
theorem pathOf_covers {reading : Reading} {program : Program} (ground : Grounded reading program) {visit : Laws.Flow.Visit}
    (seated : Seated program visit) {beside : Option Element} {other : ElementId → Prop} {join joined : Option ElementId}
    (joins : ∀ id, joined = some id → join = some id)
    (others : ∀ id element, beside = some element → (element ∈ program.elements → Laws.Flow.Encloses program element.header.id id) →
      other id)
    (checked : (Kernel.Admission.Flow.Concurrency.pathOf reading program (ofLaw visit) beside joined).checked = true) :
    Covers program ((Laws.Flow.pathOf program visit other join).account program)
      (Kernel.Admission.Flow.Concurrency.pathOf reading program (ofLaw visit) beside joined) := by
  refine checkedWalk_covers ground ⟨stoppingAt_within (mayWait := fun _ => true) joins fun id inside => ?_, fun _ _ _ => rfl, ?_, ?_⟩
    checked
  · obtain ⟨⟨anchor, found, encloses⟩, element, named, around⟩ := sharedBy_encloses ground.canonical ground.ended inside
    obtain ⟨anchored, held⟩ := anchorOf_anchor seated found
    exact ⟨⟨anchor, anchored, encloses held⟩, others id element named around⟩
  · rintro _ rfl
    exact ⟨seated, List.mem_cons_self⟩
  · exact fun _ inside => List.mem_singleton.mp inside ▸ ⟨visit, rfl, seated⟩

/-! ## A resumption beside its thrower, a rival and itself -/

theorem ofLaw_injective {visit other : Laws.Flow.Visit} (same : ofLaw visit = ofLaw other) : visit = other := by
  cases visit <;> cases other <;> cases same <;> rfl

theorem anchor_of {program : Program} {visit : Laws.Flow.Visit} {anchor : Element}
    (anchors : Laws.Flow.AnchorOf program visit anchor) : anchorOf program (ofLaw visit) = some anchor := by
  cases visit with
  | completes _ => exact congrArg some anchors.symm
  | fires boundary =>
    obtain ⟨record, located⟩ := anchors
    simp only [ofLaw, anchorOf, located, Option.map_some]
  | enters _ => exact congrArg some anchors.symm
  | passes _ => exact anchors.elim
  | released _ => exact congrArg some anchors.symm

/-- **Where admission finds a subscription closed while `thrower` runs, the law does.** -/
theorem closedAt_sound {reading : Reading} {program : Program} (ground : Grounded reading program) {thrower : Element}
    (seated : thrower ∈ program.elements) {visit : Laws.Flow.Visit} (seated' : Seated program visit)
    (closed : closedAt reading program thrower (ofLaw visit) = true) : Laws.Flow.ClosedAt program thrower visit := by
  unfold Kernel.Admission.Flow.Concurrency.closedAt at closed
  obtain ⟨held, found, holds⟩ := (Option.any_eq_true _ _).mp closed
  have kept : (∀ element, visit ≠ .enters element) ∧ anchorOf program (ofLaw visit) = some held := by
    split at found
    · cases found
    · rename_i entered
      exact ⟨fun element same => entered element (congrArg ofLaw same), found⟩
  obtain ⟨alone, along⟩ := Bool.and_eq_true_iff.mp holds
  obtain ⟨holder, inside, apart⟩ := List.any_eq_true.mp along
  simp only [Bool.and_eq_true, beq_iff_eq, Prod.mk.injEq, bne_iff_ne, ne_eq] at apart
  obtain ⟨anchored, held'⟩ := anchorOf_anchor seated' kept.2
  refine ⟨kept.1, held, anchored, solitary_sound ground held' alone, holder, ?_, apart.1.1, ⟨apart.1.2, apart.2⟩⟩
  exact (List.mem_cons.mp inside).imp id fun around => ancestors_ancestor ground.canonical seated around

/-- What admission says a resumption's first visit removes, the law does. -/
theorem firstWithdrawals_sound {reading : Reading} {program : Program} (ground : Grounded reading program)
    {visit : Laws.Flow.Visit} {withdrawal : Kernel.Admission.Flow.Withdrawal}
    (listed : withdrawal ∈ firstWithdrawals reading program (ofLaw visit)) :
    Laws.Flow.FirstWithdrawal program visit (regionOf withdrawal) := by
  cases visit with
  | fires boundary => exact interruption_sound listed
  | enters started => exact removal_sound (ground.errors.interrupts _) listed
  | completes _ => cases listed
  | passes _ => cases listed
  | released _ => cases listed

/-- A first visit admission says surely removes an element, the law says removes it. -/
theorem firstRemoves_sound {reading : Reading} {program : Program} (ground : Grounded reading program)
    {visit : Laws.Flow.Visit} {withdrawal : Kernel.Admission.Flow.Withdrawal} {id : ElementId}
    (listed : withdrawal ∈ firstWithdrawals reading program (ofLaw visit))
    (removes : Kernel.Admission.Flow.surelyRemoves program withdrawal id = true) :
    Laws.Flow.FirstWithdrawal program visit (regionOf withdrawal) ∧ Laws.Flow.Removes program (regionOf withdrawal) id :=
  ⟨firstWithdrawals_sound ground listed, removes_of_may ground.canonical ground.ended (mayRemove_of_surely removes)⟩

theorem preempts_sound {reading : Reading} {program : Program} (ground : Grounded reading program) {visit : Laws.Flow.Visit}
    {element : Element} (preempted : preempts reading program (ofLaw visit) element = true) :
    Laws.Flow.Preempts program visit element := by
  obtain ⟨withdrawal, listed, removes⟩ := List.any_eq_true.mp preempted
  obtain ⟨elsewhere, removes⟩ := Bool.and_eq_true_iff.mp removes
  obtain ⟨first, removed⟩ := firstRemoves_sound ground listed removes
  have other : withdrawal.root ≠ some element.header.id := by simpa only [bne_iff_ne, ne_eq] using elsewhere
  exact ⟨regionOf withdrawal, first, other, removed⟩

/-- A boundary the law says a resumption withdraws, `withdrawsHostBoundary` finds. -/
theorem withdrawsHostBoundary_of {reading : Reading} {program : Program} (ground : Grounded reading program)
    {visit other : Laws.Flow.Visit} (withdraws : Laws.Flow.WithdrawsBoundary program visit other) :
    withdrawsHostBoundary reading program (ofLaw visit) (ofLaw other) = true := by
  cases visit <;> cases other <;> first | exact withdraws.elim | skip
  obtain ⟨takes, host, record, ⟨located, inside, single⟩⟩ := withdraws
  have entered := ground.faithful.interrupts _ takes
  simp only [ofLaw, withdrawsHostBoundary, entered, located, Option.any_some, inside,
    BEq.rfl, single, Option.isNone_none, Bool.and_self]

/-- A boundary `withdrawsHostBoundary` says a resumption withdraws, the law does. -/
theorem withdrawsHostBoundary_sound {reading : Reading} {program : Program} (ground : Grounded reading program)
    {visit other : Laws.Flow.Visit} (found : withdrawsHostBoundary reading program (ofLaw visit) (ofLaw other) = true) :
    Laws.Flow.WithdrawsBoundary program visit other := by
  cases visit <;> cases other <;> first | (cases found; done) | skip
  simp only [ofLaw, withdrawsHostBoundary, Bool.and_eq_true] at found
  obtain ⟨takes, hosted⟩ := found
  obtain ⟨⟨host, record⟩, located, holds⟩ := (Option.any_eq_true _ _).mp hosted
  obtain ⟨inside, single⟩ := Bool.and_eq_true_iff.mp holds
  exact ⟨ground.errors.interrupts _ takes, host, record, located, beq_iff_eq.mp inside, Option.isNone_iff_eq_none.mp single⟩

/-- The places admission compares, the law does. -/
theorem placeOf_place {program : Program} (canonical : Canonical program) {visit : Laws.Flow.Visit}
    (seated : Seated program visit) : ∀ id ∈ placeOf program (ofLaw visit), Laws.Flow.Place program visit id := by
  intro id inside
  unfold Kernel.Admission.Flow.Concurrency.placeOf at inside
  cases found : anchorOf program (ofLaw visit) with
  | none => simp only [found, Option.map_none, Option.getD_none, List.not_mem_nil] at inside
  | some anchor =>
    obtain ⟨anchored, held⟩ := anchorOf_anchor seated found
    simp only [found, Option.map_some, Option.getD_some] at inside
    rcases List.mem_cons.mp inside with rfl | above
    · exact ⟨anchor, anchored, .inl rfl⟩
    · obtain ⟨scope, listed, rfl⟩ := List.mem_map.mp above
      exact ⟨anchor, anchored, .inr (ancestors_ancestor canonical held listed).1⟩

theorem parted_symm {program : Program} {visit other : Laws.Flow.Visit} {join : Option ElementId}
    (parted : Laws.Flow.Parted program visit other join) : Laws.Flow.Parted program other visit join := by
  have turn : ∀ {visit other : Laws.Flow.Visit} {join : ElementId}, Laws.Flow.CrossRegion program visit other join →
      Laws.Flow.CrossRegion program other visit join :=
    fun ⟨regions, closes, first, ⟨second, distinct, one, two⟩⟩ => ⟨regions, closes, second, first, distinct.symm, two, one⟩
  cases join with
  | none => exact fun join crosses => parted join (turn crosses)
  | some join => exact turn parted

/-- What a pair of resumptions needs of the program besides `Grounded`: its references resolve and its levels name one
parent, on which the uniqueness of their join rests (`crossRegion_unique`). -/
structure Placed (program : Program) : Prop where
  admitted : Kernel.Admission.Flow.references program = []
  levelled : Levelled program

/-- **Two resumptions `pairConflict` frees are apart**, up to the join closing a block that parts them. -/
theorem rivals_free {reading : Reading} {program : Program} (ground : Grounded reading program) (placed : Placed program)
    {visit other : Laws.Flow.Visit} (seated : Seated program visit) (seated' : Seated program other)
    {held : List ElementId} {taken : Laws.Flow.Thing → Prop} (took : ∀ id ∈ held, taken (.subscriptions id))
    (free : pairConflict reading program (ofLaw visit) (ofLaw other) held = none) {join : Option ElementId}
    (parted : Laws.Flow.Parted program visit other join) :
    Freed program (((Laws.Flow.pathOf program visit (Laws.Flow.Around program other) join).account program).startedBy taken)
      (((Laws.Flow.pathOf program other (Laws.Flow.Around program visit) join).account program).startedBy taken) := by
  have joins : ∀ id, joinBetween program (ofLaw visit) (ofLaw other) = some id → join = some id := fun id found =>
    parted_join placed.admitted ground.ended placed.levelled parted found (placeOf_place ground.canonical seated)
      (placeOf_place ground.canonical seated')
  have around : ∀ {visit : Laws.Flow.Visit}, Seated program visit → ∀ id element, anchorOf program (ofLaw visit) = some element →
      (element ∈ program.elements → Laws.Flow.Encloses program element.header.id id) → Laws.Flow.Around program visit id :=
    fun seated id element found encloses =>
      let ⟨anchored, held⟩ := anchorOf_anchor seated found
      ⟨element, anchored, encloses held⟩
  exact conflict_free ground.canonical free
    (fun checked => startedBy_covers took (pathOf_covers ground seated joins (around seated') checked))
    (fun checked => startedBy_covers took (pathOf_covers ground seated' joins (around seated) checked))

/-- An element the law says holds two occurrences of a subscription apart, `holders` lists. -/
theorem holders_mem {reading : Reading} {program : Program} (ground : Grounded reading program) {visit : Laws.Flow.Visit}
    (seated : Seated program visit) {holder : ElementId} (holds : Laws.Flow.Holder program visit holder) :
    holder ∈ holders reading program (ofLaw visit) := by
  obtain ⟨anchor, anchored, open_, apart⟩ := holds
  have found := anchor_of anchored
  have quiet : solitary reading program anchor = false :=
    Bool.eq_false_iff.mpr fun alone => open_ (solitary_sound ground (anchorOf_anchor seated found).2 alone)
  unfold Kernel.Admission.Flow.Concurrency.holders
  simp only [found, Option.filter_some, quiet, Bool.not_false, ite_true, Option.map_some, Option.getD_some]
  rcases apart with named | ⟨parentless, process, call, ⟨called, inside, calls, rfl⟩⟩
  · simp only [named, List.mem_singleton]
  · simp only [parentless, called, Option.map_some, Option.getD_some]
    exact List.mem_map.mpr ⟨call, calls_callers inside calls, rfl⟩

/-- **A resumption `againstItself` frees is apart from a second open occurrence of itself**, in another occurrence of a
holder and at one anchor two tokens wait at. -/
theorem itself_free {reading : Reading} {program : Program} (ground : Grounded reading program) (placed : Placed program)
    {visit : Laws.Flow.Visit} (seated : Seated program visit) {held : List ElementId} {taken : Laws.Flow.Thing → Prop}
    (took : ∀ id ∈ held, taken (.subscriptions id)) (free : againstItself reading program (ofLaw visit) held = none) :
    (∀ holder, Laws.Flow.Holder program visit holder →
      Freed program (Laws.Flow.itselfAt program taken visit) (Laws.Flow.itselfAt program taken visit)) ∧
    (Laws.Flow.TwiceThere program visit →
      Freed program (Laws.Flow.itselfPath program taken visit) (Laws.Flow.itselfPath program taken visit)) := by
  have resolve := references_resolve placed.admitted
  unfold Kernel.Admission.Flow.Concurrency.againstItself at free
  simp only [Option.orElse_eq_orElse, Option.orElse_eq_or, Option.or_eq_none_iff] at free
  have covers : ∀ checked, Covers program (Laws.Flow.itselfPath program taken visit) _ := fun checked =>
    startedBy_covers took (checkedWalk_covers ground (walk := Kernel.Admission.Flow.Concurrency.stoppingAt none
      ((sharedBy program (anchorOf program (ofLaw visit)) (anchorOf program (ofLaw visit))).filter (!openTwice reading program ·)))
      (begun := [ofLaw visit]) ⟨stoppingAt_within (mayWait := fun _ => true) (fun _ none => none) fun id inside => ?_,
        fun _ _ _ => rfl, ?_, ?_⟩ checked)
  · refine ⟨fun holder holds => againstHolders_free resolve ground free.2 covers (fun _ => holders_mem ground seated) ⟨holder, holds⟩,
      fun ⟨waits, anchor, anchored, twice⟩ => ?_⟩
    have free := free.1
    split at free
    · rename_i entered
      cases visit <;> first | exact absurd rfl (waits _) | cases entered
    · split at free
      · exact conflict_free (ours := startedBy held _) (theirs := startedBy held _) ground.canonical free covers covers
      · rename_i single
        refine absurd ?_ single
        rw [anchor_of anchored, Option.any_some, waitsTwice_of resolve twice]
        rfl
  · obtain ⟨shared, once⟩ := List.mem_filter.mp inside
    obtain ⟨⟨anchor, found, encloses⟩, _⟩ := sharedBy_encloses ground.canonical ground.ended shared
    obtain ⟨anchored, held⟩ := anchorOf_anchor seated found
    refine ⟨⟨anchor, anchored, encloses held⟩, fun twice => ?_⟩
    rw [openTwice_of resolve ground twice] at once
    cases once
  · rintro _ rfl
    exact ⟨seated, List.mem_cons_self⟩
  · exact fun _ inside => List.mem_singleton.mp inside ▸ ⟨visit, rfl, seated⟩

/-! ## Two wakes pending together -/

theorem contested_sound {reading : Reading} {program : Program} (ground : Grounded reading program)
    {visit other : Laws.Flow.Visit} (seated : Seated program visit) (seated' : Seated program other)
    (contest : contested reading program (ofLaw visit) (ofLaw other) = true) : Laws.Flow.Contested program visit other := by
  have removes : ∀ {first second : Laws.Flow.Visit}, Seated program second →
      ((firstWithdrawals reading program (ofLaw first)).any fun withdrawal => (anchorOf program (ofLaw second)).any
        (Kernel.Admission.Flow.surelyRemoves program withdrawal ·.header.id)) = true →
      ∃ region anchor, Laws.Flow.FirstWithdrawal program first region ∧ Laws.Flow.AnchorOf program second anchor ∧
        Laws.Flow.Removes program region anchor.header.id := by
    intro first second seated taken
    obtain ⟨withdrawal, listed, holds⟩ := List.any_eq_true.mp taken
    obtain ⟨anchor, found, holds⟩ := (Option.any_eq_true _ _).mp holds
    obtain ⟨withdraws, removed⟩ := firstRemoves_sound ground listed holds
    exact ⟨_, anchor, withdraws, (anchorOf_anchor seated found).1, removed⟩
  unfold Kernel.Admission.Flow.Concurrency.contested at contest
  simp only [Bool.or_eq_true] at contest
  rcases contest with (((first | second) | third) | fourth) | gateway
  · exact .inl (removes seated' first)
  · exact .inr (.inl (removes seated second))
  · exact .inr (.inr (.inl (withdrawsHostBoundary_sound ground third)))
  · exact .inr (.inr (.inr (.inl (withdrawsHostBoundary_sound ground fourth))))
  · obtain ⟨id, one, holds⟩ := List.any_eq_true.mp gateway
    obtain ⟨two, waits⟩ := Bool.and_eq_true_iff.mp holds
    obtain ⟨element, located, waits⟩ := (Option.any_eq_true _ _).mp waits
    exact .inr (.inr (.inr (.inr ⟨id, element, anchors_of one, anchors_of (List.contains_iff_mem.mp two), located,
      waits_of_routing waits⟩)))

theorem loopless_sound {program : Program} (canonical : Canonical program) {element : Element}
    (seated : element ∈ program.elements)
    (loopless : (!(((element.envelope?).bind (·.multiInstance)).isSome && Kernel.Admission.Flow.holdsInput program element)) = true) :
    ¬ ((element.envelope?).bind (·.multiInstance) ≠ none ∧ Laws.Flow.Associated program element) := by
  rintro ⟨loops, associated⟩
  rw [holdsInput_of canonical seated associated, Option.isSome_iff_ne_none.mpr loops] at loopless
  cases loopless

theorem holdsAlone_sound {reading : Reading} {program : Program} (resolve : TargetsResolve program)
    (ground : Grounded reading program) {element : Element} (seated : element ∈ program.elements)
    (alone : holdsAlone reading program element = true) : Laws.Flow.HoldsAlone program element := by
  unfold Kernel.Admission.Flow.Concurrency.holdsAlone at alone
  obtain ⟨once, loopless⟩ := Bool.and_eq_true_iff.mp alone
  refine ⟨fun twice => ?_, loopless_sound ground.canonical seated loopless⟩
  rw [runsTwice_of resolve ground.faithful ground.errors twice] at once
  cases once

theorem around_sound {reading : Reading} {program : Program} (ground : Grounded reading program) {element scope : Element}
    (seated : element ∈ program.elements) (seated' : scope ∈ program.elements)
    (inside : (ancestors program program.elements.length element.header.parent).any (·.header.id == scope.header.id) = true) :
    Laws.Flow.Ancestor program element scope := by
  obtain ⟨found, listed, same⟩ := List.any_eq_true.mp inside
  have around := ancestors_ancestor ground.canonical seated listed
  exact unique ground.canonical (element?_mem around.2) seated' (beq_iff_eq.mp same) ▸ around

/-- **Two wakes admission says can never be pending together, the law does.** -/
theorem pendingApart_sound {reading : Reading} {program : Program} (resolve : TargetsResolve program)
    (ground : Grounded reading program) {visit other : Laws.Flow.Visit} (seated : Seated program visit)
    (seated' : Seated program other) (apart : pendingApart reading program (ofLaw visit) (ofLaw other) = true) :
    Laws.Flow.PendingApart program visit other := by
  have closes : ∀ {visit other : Laws.Flow.Visit}, Seated program visit → Seated program other →
      (!(ofLaw visit matches .enters _) && (anchorOf program (ofLaw visit)).any fun anchor =>
        closedAt reading program anchor (ofLaw other)) = true →
      ∃ anchor, (∀ element, visit ≠ .enters element) ∧ Laws.Flow.AnchorOf program visit anchor ∧
        Laws.Flow.ClosedAt program anchor other := by
    intro visit other seated seated' holds
    obtain ⟨waits, holds⟩ := Bool.and_eq_true_iff.mp holds
    obtain ⟨anchor, found, holds⟩ := (Option.any_eq_true _ _).mp holds
    obtain ⟨anchored, inside⟩ := anchorOf_anchor seated found
    have rests : ∀ element, visit ≠ .enters element := fun _ same => by rw [same] at waits; cases waits
    exact ⟨anchor, rests, anchored, closedAt_sound ground inside seated' holds⟩
  have within : ∀ {visit other : Laws.Flow.Visit}, Seated program visit → Seated program other →
      (match ofLaw visit with
        | .released held => holdsAlone reading program held && (anchorOf program (ofLaw other)).any (atOrAround program held)
        | _ => false) = true → Laws.Flow.ReleasedAround program visit other := by
    intro visit other seated seated' holds
    cases visit with
    | released held =>
      obtain ⟨alone, holds⟩ := Bool.and_eq_true_iff.mp holds
      obtain ⟨anchor, found, holds⟩ := (Option.any_eq_true _ _).mp holds
      obtain ⟨anchored, inside⟩ := anchorOf_anchor seated' found
      exact ⟨held, anchor, rfl, holdsAlone_sound resolve ground seated alone, anchored,
        (Bool.or_eq_true_iff.mp holds).imp beq_iff_eq.mp (around_sound ground inside seated)⟩
    | enters _ => cases holds
    | completes _ => cases holds
    | fires _ => cases holds
    | passes _ => cases holds
  unfold Kernel.Admission.Flow.Concurrency.pendingApart at apart
  simp only [Bool.or_eq_true] at apart
  rcases apart with ((first | second) | third) | fourth
  · exact .inl (closes seated seated' first)
  · exact .inr (.inl (closes seated' seated second))
  · exact .inr (.inr (.inl (within seated seated' third)))
  · exact .inr (.inr (.inr (within seated' seated fourth)))

/-- A release admission drops while `writer` runs, the law says is closed there. -/
theorem closedRelease_sound {reading : Reading} {program : Program} (ground : Grounded reading program) {writer held : Element}
    (seated : writer ∈ program.elements) (seated' : held ∈ program.elements)
    (closed : (closedAt reading program writer (.released held) || holdsWriter reading program writer held) = true) :
    Laws.Flow.ClosedRelease program writer (.released held) := by
  refine ⟨held, rfl, (Bool.or_eq_true_iff.mp closed).imp
    (closedAt_sound ground seated (visit := .released held) seated') fun holds => ?_⟩
  unfold Kernel.Admission.Flow.Concurrency.holdsWriter at holds
  simp only [Bool.and_eq_true] at holds
  exact ⟨solitary_sound ground seated' holds.1.1, loopless_sound ground.canonical seated' holds.1.2,
    around_sound ground seated seated' holds.2⟩

/-- A handler admission takes to run once per trigger, the law does. -/
theorem handlesOnce_sound {reading : Reading} {program : Program} (resolve : TargetsResolve program)
    (ground : Grounded reading program) {element : Element}
    (once : (let subjects := if handler reading element then (Kernel.Admission.Flow.subjectsOf program element).eraseDups else []
      subjects.length == 1 && subjects.all fun subject => (program.element? subject).any (recordsOnce reading program)) = true) :
    Laws.Flow.HandlesOnce program element := by
  dsimp only at once
  split at once
  · rename_i handles
    obtain ⟨single, records⟩ := Bool.and_eq_true_iff.mp once
    obtain ⟨id, listed⟩ := List.length_eq_one_iff.mp (beq_iff_eq.mp single)
    rw [listed, List.all_cons, List.all_nil, Bool.and_true] at records
    obtain ⟨subject, located, records⟩ := (Option.any_eq_true _ _).mp records
    have named := element?_header located
    have seated := element?_mem located
    have subjects : ∀ {other : ElementId}, Laws.Flow.SubjectOf program element other → other = id := fun holds =>
      List.mem_singleton.mp (listed ▸ List.mem_eraseDups.mpr (subjectsOf_mem holds))
    refine ⟨handler_sound ground.faithful handles, subject, ?_, named.symm ▸ located, ⟨?_, fun other holds => (subjects holds).trans named.symm⟩⟩
    · rw [named]
      exact subjectsOf_subject (List.mem_eraseDups.mp (listed ▸ List.mem_cons_self))
    · unfold Kernel.Admission.Flow.Concurrency.recordsOnce at records
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at records
      obtain ⟨⟨alone, root⟩, scopes⟩ := records
      refine ⟨fun twice => ?_, ⟨_, ancestors_top ground.canonical ground.ended seated, root⟩, fun scope around => ?_⟩
      · rw [runsTwice_of resolve ground.faithful ground.errors twice] at alone
        cases alone
      · have holds := List.all_eq_true.mp scopes scope (around.elim (fun same => same ▸ List.mem_cons_self) fun above =>
          List.mem_cons_of_mem _ (ancestors_of ground.canonical ground.ended seated above))
        simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at holds
        refine ⟨holds.1, fun goes => ?_, fun envelope boundary has inside goes => ?_⟩
        · rw [reaches_of resolve List.mem_cons_self goes] at holds; cases holds.2
        · rw [reaches_of resolve (List.mem_cons_of_mem _ (by
            simp only [has, Option.map_some, Option.getD_some]
            exact List.mem_map.mpr ⟨boundary, inside, rfl⟩)) goes] at holds
          cases holds.2
  · cases once

theorem contested_symm {program : Program} {visit other : Laws.Flow.Visit} (contest : Laws.Flow.Contested program visit other) :
    Laws.Flow.Contested program other visit := by
  rcases contest with one | two | three | four | ⟨id, gateway, left, ⟨right, rest⟩⟩
  · exact .inr (.inl one)
  · exact .inl two
  · exact .inr (.inr (.inr (.inl three)))
  · exact .inr (.inr (.inl four))
  · exact .inr (.inr (.inr (.inr ⟨id, gateway, right, left, rest⟩)))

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
