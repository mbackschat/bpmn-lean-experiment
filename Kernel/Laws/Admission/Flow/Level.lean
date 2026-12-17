module

public import Kernel.Admission.Flow.Level
public import Kernel.Laws.Admission.Flow
public import Kernel.Laws.Flow.Concurrent
import all Kernel.Admission.Flow.Level

/-! # Laws of one level's tokens: the blocks and the concurrency admission finds are the law's

`Kernel.Admission.Flow.Level.closingJoin` searches each region of a block and accepts the answer only by checks of KD4's
clauses; `closingJoin_sound` proves an accepted answer is a block the law states (`Kernel.Laws.Flow.Closes`, #163), by
induction on the nesting fuel, with no termination argument for the searches: a region set is used only once `closedIn`
accepts it, and a reach is refuted only by a closed set lacking its target (`mayReach_sound`), so a search cut short
answers no block or a reach, never a wrong block. `sourceBlock_sound`, `entryBlock_sound` and `crossJoin_sound` carry it
to the split, Scope-entry and cross-region pairs of `Kernel.Laws.Flow.Concurrent`. Completeness, that admission finds
every block the law states, is not claimed: a block admission misses keeps the walk that passes its join, which compares
more.

`besidePairs` searches and `closedPairs` accepts its answer only once the level's first pairs, the converse and every move
of each pair lie in it, so `closedPairs_sound` is an induction over the law's rules (`Kernel.Laws.Flow.Beside`), and
`besideIn_sound` gives admission's use of it: what `besideIn` denies, no token game allows. -/

public section

namespace Kernel.Laws.Admission.Flow

open Kernel Kernel.Laws.IL
open Kernel.Admission.Flow (routing leavingOn around)
open Kernel.Admission.Flow.Level (spread closedIn mayReach mayArrive arrivesTwiceChecked emitsTwo parallelJoin disjoint
  closingJoin sourceBlock entryBlock blocks crossJoin begunOnEntry Pair beginsAside pairsOf placesOf firstPairs awaited moved
  holds closedPairs besideIn)

/-! ## Lists -/

theorem two_le_length {α : Type} :
    ∀ {list : List α} {first second : α}, first ∈ list → second ∈ list → first ≠ second → 2 ≤ list.length
  | [], _, _, inFirst, _, _ => absurd inFirst List.not_mem_nil
  | [_], _, _, inFirst, inSecond, distinct => by
    rw [List.mem_singleton] at inFirst inSecond
    exact absurd (inFirst.trans inSecond.symm) distinct
  | _ :: _ :: _, _, _, _, _, _ => by simp

theorem disjoint_sound : ∀ {sets : List (List ElementId)}, disjoint sets = true →
    sets.Pairwise fun first second => ∀ id ∈ first, id ∉ second
  | [], _ => List.Pairwise.nil
  | first :: rest, checked => by
    simp only [Kernel.Admission.Flow.Level.disjoint, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_eq_eq_not,
      Bool.not_true] at checked
    refine List.Pairwise.cons (fun other inside id held member => ?_) (disjoint_sound checked.2)
    have := checked.1 other inside id held
    rw [List.contains_iff_mem.mpr member] at this
    cases this

/-! ## Steps and closed sets -/

theorem stepsOn_mem {program : Program} {id : ElementId} {flow : FlowId}
    (steps : Laws.Flow.StepsOn program id flow) : flow ∈ leavingOn program id := by
  rcases steps with ⟨element, found, onward⟩ | ⟨none, host, ⟨boundary, found, outgoing⟩⟩
  · rw [leavingOn_eq found]
    exact mem_onward_iff.mpr onward
  · rw [leavingOn_boundary none found]
    exact outgoing

theorem stepsAround_mem {program : Program} {id : ElementId} {flow : FlowId}
    (steps : Laws.Flow.StepsAround program id flow) : flow ∈ around program id := by
  rw [around_eq]
  rcases steps with steps | ⟨element, envelope, boundary, ⟨found, has, inside, outgoing⟩⟩
  · exact List.mem_append_left _ (stepsOn_mem steps)
  · simp only [found, has, Option.bind_some, Option.map_some, Option.getD_some]
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨boundary, inside, outgoing⟩)

/-- A step around from a member of a set `closedIn` accepts targets a member or one of `stops`. -/
theorem closedIn_sound {program : Program} {stops set : List ElementId} (closed : closedIn program stops set = true)
    {id : ElementId} (member : id ∈ set) {flow : FlowId} {target : ElementId}
    (steps : Laws.Flow.StepsAround program id flow) (leads : program.target? flow = some target) :
    target ∈ stops ∨ target ∈ set := by
  have atFlow := List.all_eq_true.mp (List.all_eq_true.mp closed id member) flow (stepsAround_mem steps)
  rw [leads, Option.all_some] at atFlow
  rcases Bool.or_eq_true_iff.mp atFlow with stopped | kept
  · exact .inl (List.contains_iff_mem.mp stopped)
  · exact .inr (List.contains_iff_mem.mp kept)

/-- A set `closedIn` accepts holds everything a token at a member reaches without entering `stops`. -/
theorem spread_closed {program : Program} {stops set : List ElementId} {blocked : ElementId → Prop}
    (closed : closedIn program stops set = true) (avoids : ∀ id ∈ stops, blocked id) {first : ElementId}
    (holds : first ∈ set) {id : ElementId} (spread : Laws.Flow.Spread program blocked first id) : id ∈ set := by
  induction spread with
  | first _ => exact holds
  | step _ steps leads unblocked inside =>
    rcases closedIn_sound closed inside steps leads with stopped | kept
    · exact absurd (avoids _ stopped) unblocked
    · exact kept

/-- `spread` never holds one of its `stops`. -/
theorem spread_avoids {program : Program} {stops starts : List ElementId} {id : ElementId}
    (member : id ∈ spread program stops starts) : id ∉ stops := by
  unfold Kernel.Admission.Flow.Level.spread at member
  suffices go : ∀ {fuel : Nat} {found next : List ElementId}, (∀ id ∈ found, id ∉ stops) →
      ∀ id ∈ Kernel.Admission.Flow.Level.spread.go program stops fuel found next, id ∉ stops from
    go (fun _ held => absurd held List.not_mem_nil) id member
  intro fuel
  induction fuel with
  | zero => intro found next avoided id held; exact avoided id (by simpa [Kernel.Admission.Flow.Level.spread.go] using held)
  | succ smaller ih =>
    intro found next avoided id held
    simp only [Kernel.Admission.Flow.Level.spread.go] at held
    split at held
    · exact avoided id held
    · refine ih (fun other inside => ?_) id held
      rcases List.mem_append.mp inside with old | fresh
      · exact avoided other old
      · have kept := (List.mem_filter.mp (List.mem_eraseDups.mp fresh)).2
        simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at kept
        exact fun stopped => by rw [List.contains_iff_mem.mpr stopped] at kept; cases kept.1

/-- Where `mayReach` answers no, no start reaches the target. -/
theorem mayReach_sound {program : Program} {starts : List ElementId} {target : ElementId}
    (unreached : mayReach program starts target = false) {first : ElementId} (start : first ∈ starts) :
    ¬ Laws.Flow.Spread program (fun _ => False) first target := by
  unfold Kernel.Admission.Flow.Level.mayReach at unreached
  simp only [Bool.or_eq_false_iff, Bool.not_eq_eq_eq_not, Bool.not_false, Bool.and_eq_true,
    List.all_eq_true] at unreached
  obtain ⟨⟨closed, holds⟩, lacks⟩ := unreached
  intro spread
  have := spread_closed closed (fun _ held => absurd held List.not_mem_nil) (List.contains_iff_mem.mp (holds first start))
    spread
  rw [List.contains_iff_mem.mpr this] at lacks
  cases lacks

/-- A token leaving `source` along its first step reaches a start of `mayArrive`'s search. -/
theorem goes_spread {program : Program} {source target : ElementId} (goes : Laws.Flow.Goes program source target) :
    ∃ first ∈ (leavingOn program source).filterMap program.target?, Laws.Flow.Spread program (fun _ => False) first target := by
  induction goes with
  | @first flow next steps leads =>
    exact ⟨next, List.mem_filterMap.mpr ⟨flow, stepsOn_mem steps, leads⟩, .first id⟩
  | next _ steps leads ih =>
    obtain ⟨first, member, spread⟩ := ih
    exact ⟨first, member, .step spread steps leads id⟩

/-- Where `mayArrive` answers no, no token leaving `source` or its boundary Events arrives. -/
theorem mayArrive_sound {program : Program} {source : Element} {target : ElementId}
    (unreached : mayArrive program source target = false) : ¬ Laws.Flow.Arrives program source target := by
  unfold Kernel.Admission.Flow.Level.mayArrive at unreached
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at unreached
  obtain ⟨other, unreached⟩ := unreached
  have refute : ∀ {from_ : ElementId}, from_ ∈ source.header.id ::
      ((source.envelope?.map (·.boundaries)).getD []).map (·.id) → ¬ Laws.Flow.Goes program from_ target := by
    intro from_ listed goes
    obtain ⟨first, member, spread⟩ := goes_spread goes
    refine mayReach_sound unreached ?_ spread
    obtain ⟨flow, inside, leads⟩ := List.mem_filterMap.mp member
    exact List.mem_filterMap.mpr ⟨flow, List.mem_flatMap.mpr ⟨from_, listed, inside⟩, leads⟩
  rintro (same | goes | ⟨envelope, boundary, ⟨has, inside, goes⟩⟩)
  · exact other same
  · exact refute List.mem_cons_self goes
  · refine refute (List.mem_cons_of_mem _ ?_) goes
    simp only [has, Option.map_some, Option.getD_some]
    exact List.mem_map.mpr ⟨boundary, inside, rfl⟩

theorem mayArrive_of {program : Program} {source : Element} {target : ElementId}
    (arrives : Laws.Flow.Arrives program source target) : mayArrive program source target = true := by
  cases unreached : mayArrive program source target
  · exact absurd arrives (mayArrive_sound unreached)
  · rfl

theorem leads_of {program : Program} {flow : FlowId} {id : ElementId} (leads : Laws.Flow.LeadsTo program flow id) :
    ((program.target? flow).any fun next => (program.element? next).all fun found => mayArrive program found id) = true := by
  obtain ⟨target, ⟨next, located, found⟩, arrives⟩ := leads
  simp only [located, Option.any_some, found, Option.all_some, mayArrive_of arrives]

/-- Where `arrivesTwiceChecked` answers no, two tokens do not arrive at `element` in one occurrence of its level. -/
theorem arrivesTwiceChecked_sound {program : Program} {element : Element}
    (once : arrivesTwiceChecked program element = false) : ¬ Laws.Flow.ArrivesTwice program (fun _ => False) element := by
  unfold Kernel.Admission.Flow.Level.arrivesTwiceChecked at once
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, List.any_eq_false] at once
  obtain ⟨begunOnce, levelOnce⟩ := once
  rintro (⟨_, first, inFirst, second, ⟨inSecond, distinct, begunFirst, ⟨begunSecond, arrivesFirst, arrivesSecond⟩⟩⟩ |
    ⟨other, inOther, ⟨forks, _, flowA, inA, ⟨flowB, inB, apart, ⟨leadsA, leadsB⟩⟩⟩ |
      ⟨envelope, boundary, ⟨has, inside, ⟨continues, flow, inFlow, leads⟩ |
        ⟨_, flowA, inA, ⟨flowB, inB, apart, ⟨leadsA, leadsB⟩⟩⟩⟩⟩⟩)
  · refine begunOnce (two_le_length (List.mem_filter.mpr ⟨inFirst, ?_⟩) (List.mem_filter.mpr ⟨inSecond, ?_⟩)
      (fun same => distinct (same ▸ rfl)))
    · rcases begunFirst with started | ⟨none, implicit⟩
      · simp only [started, Bool.true_or, mayArrive_of arrivesFirst, Bool.and_self]
      · simp only [none, implicit, Bool.not_false, Bool.and_self, Bool.or_true, mayArrive_of arrivesFirst]
    · rcases begunSecond with started | ⟨none, implicit⟩
      · simp only [started, Bool.true_or, mayArrive_of arrivesSecond, Bool.and_self]
      · simp only [none, implicit, Bool.not_false, Bool.and_self, Bool.or_true, mayArrive_of arrivesSecond]
  · refine levelOnce other inOther (Bool.or_eq_true_iff.mpr (.inl ?_))
    have concurrent : (other.gateway?.all fun (_, payload) => (routing payload).concurrent) = true := by
      cases gateway : other.gateway? with
      | none => rfl
      | some found =>
        obtain ⟨header, payload⟩ := found
        simpa only [Option.all_some] using concurrent_of_forking (forks header payload gateway)
    simp only [concurrent, Bool.true_and, decide_eq_true_eq]
    exact two_le_length (List.mem_filter.mpr ⟨inA, leads_of leadsA⟩) (List.mem_filter.mpr ⟨inB, leads_of leadsB⟩) apart
  · refine levelOnce other inOther (Bool.or_eq_true_iff.mpr (.inr ?_))
    simp only [has, Option.map_some, Option.getD_some]
    refine List.any_eq_true.mpr ⟨boundary, inside, Bool.or_eq_true_iff.mpr (.inl ?_)⟩
    simp only [continues, Bool.not_false, Bool.true_and]
    exact List.any_eq_true.mpr ⟨flow, inFlow, leads_of leads⟩
  · refine levelOnce other inOther (Bool.or_eq_true_iff.mpr (.inr ?_))
    simp only [has, Option.map_some, Option.getD_some]
    refine List.any_eq_true.mpr ⟨boundary, inside, Bool.or_eq_true_iff.mpr (.inr ?_)⟩
    simp only [decide_eq_true_eq]
    exact two_le_length (List.mem_filter.mpr ⟨inA, leads_of leadsA⟩) (List.mem_filter.mpr ⟨inB, leads_of leadsB⟩) apart

/-- An element the law says may send two tokens, `emitsTwo` does. -/
theorem emitsTwo_of {program : Program} {element : Element}
    (located : program.element? element.header.id = some element) (emits : Laws.Flow.EmitsTwo program element) :
    emitsTwo program element = true := by
  unfold Kernel.Admission.Flow.Level.emitsTwo
  rcases emits with ⟨header, payload, ⟨gateway, forking, many⟩⟩ | ⟨none, many⟩ |
      ⟨envelope, boundary, ⟨has, inside, extra⟩⟩
  · simp [gateway, concurrent_of_forking forking, many]
  · simp [none, leavingOn_eq located, many]
  · refine Bool.or_eq_true_iff.mpr (.inr ?_)
    simp only [has, Option.map_some, Option.getD_some]
    refine List.any_eq_true.mpr ⟨boundary, inside, ?_⟩
    rcases extra with ⟨continues, flows⟩ | many
    · simp only [continues, Bool.not_false, Bool.true_and, List.isEmpty_eq_false_iff.mpr flows, Bool.not_false,
        Bool.true_or]
    · simp [many]

/-- An element the law says begins with its level, `begunOnEntry` does. -/
theorem begunOnEntry_of {program : Program} {element : Element} (begun : Laws.Flow.BegunOnEntry program element) :
    begunOnEntry program element = true := by
  unfold Kernel.Admission.Flow.Level.begunOnEntry
  rcases begun with started | ⟨none, implicit⟩
  · simp only [started, Bool.true_or]
  · simp only [none, implicit, Bool.not_false, Bool.and_self, Bool.or_true]

theorem reachesJoin_of {program : Program} {join : ElementId} {flow : FlowId}
    (reaches : Laws.Flow.ReachesJoin program join flow) :
    ((program.target? flow).any fun next => next == join || mayReach program [next] join) = true := by
  obtain ⟨next, leads, same | spread⟩ := reaches
  · simp only [leads, Option.any_some, same, beq_self_eq_true, Bool.true_or]
  · cases unreached : mayReach program [next] join
    · exact absurd spread (mayReach_sound unreached List.mem_cons_self)
    · simp only [leads, Option.any_some, unreached, Bool.or_true]

/-! ## Blocks -/

/-- **A block admission recognizes is one the law states.** An answer of `closingJoin` at a fuel is a block nested at
most that deep, by induction on the fuel: each clause is a check the answer passed, read through the lemmas above. -/
theorem closingJoin_sound {program : Program} : ∀ {fuel : Nat} {anchor : Element} {outs : List FlowId} {entry : Bool}
    {firsts : List ElementId} {join : ElementId} {regions : List (List ElementId)},
    closingJoin program fuel anchor outs entry firsts = some (join, regions) →
    Laws.Flow.ClosesAt program fuel anchor outs entry firsts join regions := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ found; simp [Kernel.Admission.Flow.Level.closingJoin] at found
  | succ fuel ih =>
    intro anchor outs entry firsts join regions found
    unfold Kernel.Admission.Flow.Level.closingJoin at found
    simp only at found
    split at found
    · cases found
    · rename_i enough
      obtain ⟨candidate, picked, made⟩ := List.exists_of_findSome?_eq_some found
      obtain ⟨member, parallel⟩ := List.mem_filter.mp picked
      split at made
      · rename_i accepted
        simp only [Option.some.injEq, Prod.mk.injEq] at made
        obtain ⟨rfl, rfl⟩ := made
        unfold Kernel.Admission.Flow.Level.parallelJoin at parallel
        obtain ⟨⟨header, payload⟩, gateway, routed⟩ := Option.any_eq_true _ _ |>.mp parallel
        simp only [Bool.and_eq_true, beq_iff_eq] at routed
        obtain ⟨⟨concurrent, unconditioned⟩, count⟩ := routed
        simp only [gateway, Option.map_some, Option.getD_some, Bool.and_eq_true] at accepted
        obtain ⟨⟨⟨⟨⟨⟨zipped, closed⟩, disjointed⟩, ⟨fedOnce, feedsOnce⟩⟩, entering⟩, tokens⟩, once⟩ := accepted
        have avoids : ∀ region ∈ firsts.map (fun first => spread program [anchor.header.id, candidate.header.id] [first]),
            ∀ id ∈ region, id ≠ anchor.header.id ∧ id ≠ candidate.header.id := by
          intro region inside id held
          obtain ⟨first, _, rfl⟩ := List.mem_map.mp inside
          have outside := spread_avoids held
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at outside
          exact outside
        refine ⟨candidate, header, payload, member, rfl, gateway, parallel_of_routing concurrent unconditioned, count,
          by omega, by simp, ?_, ?_, ?_, disjoint_sound disjointed, ?_, ?_, ?_, ?_, ?_⟩
        · intro pair inside
          obtain ⟨first, region⟩ := pair
          have checked := List.all_eq_true.mp zipped _ inside
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.contains_iff_mem] at checked
          exact ⟨checked.1.1, checked.1.2, checked.2⟩
        · intro region inside
          exact ⟨fun held => (avoids region inside _ held).1 rfl, fun held => (avoids region inside _ held).2 rfl⟩
        · intro region inside id held flow target steps leads
          rcases closedIn_sound (List.all_eq_true.mp closed region inside) held steps leads with stopped | kept
          · exact .inl (List.mem_singleton.mp stopped)
          · exact .inr kept
        · intro source listed
          have checked := List.all_eq_true.mp fedOnce source listed
          obtain ⟨id, same, count⟩ := Option.any_eq_true _ _ |>.mp checked
          exact ⟨id, same, beq_iff_eq.mp count⟩
        · intro region inside
          exact beq_iff_eq.mp (List.all_eq_true.mp feedsOnce region inside)
        · intro element seated outside flow target steps leads into
          have checked := List.all_eq_true.mp entering element seated
          have notInside : (firsts.map (fun first => spread program [anchor.header.id, candidate.header.id] [first])).any
              (·.contains element.header.id) = false :=
            List.any_eq_false.mpr fun region inside held => outside region inside (List.contains_iff_mem.mp held)
          rw [notInside, Bool.false_or] at checked
          have atFlow := List.all_eq_true.mp checked flow (stepsAround_mem steps)
          rw [leads, Option.all_some] at atFlow
          have entered : ((firsts.map (fun first => spread program [anchor.header.id, candidate.header.id] [first])).any
              (·.contains target) || target == candidate.header.id) = true := by
            rcases into with same | ⟨region, inside, held⟩
            · simp only [same, beq_self_eq_true, Bool.or_true]
            · exact Bool.or_eq_true_iff.mpr (.inl (List.any_eq_true.mpr ⟨region, inside, List.contains_iff_mem.mpr held⟩))
          rw [entered, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at atFlow
          exact atFlow
        · intro region inside id held element located
          have named := element?_header located
          have checked := List.all_eq_true.mp (List.all_eq_true.mp tokens region inside) id held
          rw [located, Option.all_some, Bool.and_eq_true] at checked
          obtain ⟨fresh, oneToken⟩ := checked
          refine ⟨?_, fun emits => ?_⟩
          · rcases Bool.or_eq_true_iff.mp fresh with exempt | fresh
            · simp only [Bool.and_eq_true, List.contains_iff_mem] at exempt
              exact .inl exempt
            · exact .inr fun begun => by simp [begunOnEntry_of begun] at fresh
          rw [emitsTwo_of (named ▸ located) emits, Bool.not_true, Bool.false_or, named] at oneToken
          rcases Bool.or_eq_true_iff.mp oneToken with few | nested
          · refine .inl fun first second steps steps' reaches reaches' => Classical.byContradiction fun apart => ?_
            have two := two_le_length
              ((List.mem_filter (p := fun flow => (program.target? flow).any fun next =>
                next == candidate.header.id || mayReach program [next] candidate.header.id)).mpr
                ⟨stepsAround_mem steps, reachesJoin_of reaches⟩)
              ((List.mem_filter (p := fun flow => (program.target? flow).any fun next =>
                next == candidate.header.id || mayReach program [next] candidate.header.id)).mpr
                ⟨stepsAround_mem steps', reachesJoin_of reaches'⟩) apart
            simp only [decide_eq_true_eq] at few
            omega
          · split at nested
            · rename_i forks
              obtain ⟨⟨inner, inside'⟩, found, checks⟩ := Option.any_eq_true _ _ |>.mp nested
              simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at checks
              obtain ⟨⟨holds, within⟩, others⟩ := checks
              refine .inr ⟨fun header payload gateway => ?_, inner, inside', ih found, holds, within, ?_⟩
              · have := forks
                rw [gateway, Option.all_some] at this
                exact forking_of_concurrent this
              · intro flow steps outgoing reaches
                have := others flow (List.mem_filter.mpr ⟨stepsAround_mem steps, by simp [outgoing]⟩)
                rw [reachesJoin_of reaches] at this
                cases this
            · cases nested
        · intro first
          cases entry
          · simp only [Bool.false_or, Bool.not_eq_eq_eq_not, Bool.not_true] at once
            exact arrivesTwiceChecked_sound once
          · cases first
      · cases made

/-- A block `sourceBlock` finds is one a split from that source begins. -/
theorem sourceBlock_sound {program : Program} {source join : ElementId} {regions : List (List ElementId)}
    (found : sourceBlock program source = some (join, regions)) :
    Laws.Flow.SplitCloses program source join regions := by
  unfold Kernel.Admission.Flow.Level.sourceBlock at found
  split at found
  · rename_i element located
    split at found
    · rename_i concurrent
      refine .inl ⟨element, located, fun header payload gateway => ?_, ⟨_, closingJoin_sound found⟩⟩
      rw [gateway, Option.all_some] at concurrent
      exact forking_of_concurrent concurrent
    · cases found
  · rename_i absent
    obtain ⟨⟨host, boundary⟩, attached, rest⟩ := Option.bind_eq_some_iff.mp found
    simp only at rest
    split at rest
    · rename_i interrupting
      exact .inr ⟨absent, host, boundary, attached, interrupting, ⟨_, closingJoin_sound rest⟩⟩
    · cases rest

/-- A block `entryBlock` finds is one the Scope's entry begins. -/
theorem entryBlock_sound {program : Program} {scope : Element} {join : ElementId} {regions : List (List ElementId)}
    (found : entryBlock program scope = some (join, regions)) : Laws.Flow.EntryCloses program scope join regions := by
  unfold Kernel.Admission.Flow.Level.entryBlock at found
  have same : (program.children (some scope.header.id)).filter (begunOnEntry program) =
      program.enteredChildren scope.header.id := by
    rw [enteredChildren_eq]
    refine List.filter_congr fun child inside => ?_
    unfold Kernel.Admission.Flow.Level.begunOnEntry
    rfl
  rw [same] at found
  exact ⟨_, closingJoin_sound found⟩

/-- Every block `blocks` lists is one a split or a Scope's entry begins. -/
theorem blocks_sound {program : Program} {join : ElementId} {regions : List (List ElementId)}
    (listed : (join, regions) ∈ blocks program) :
    (∃ source, Laws.Flow.SplitCloses program source join regions) ∨
      ∃ scope ∈ program.elements, Laws.Flow.EntryCloses program scope join regions := by
  unfold Kernel.Admission.Flow.Level.blocks at listed
  obtain ⟨element, member, held⟩ := List.mem_flatMap.mp listed
  rcases List.mem_append.mp held with held | held
  · rcases List.mem_append.mp held with held | held
    · exact .inl ⟨_, sourceBlock_sound (Option.mem_toList.mp held)⟩
    · split at held
      · exact .inr ⟨element, member, entryBlock_sound (Option.mem_toList.mp held)⟩
      · cases held
  · obtain ⟨boundary, _, found⟩ := List.mem_filterMap.mp held
    exact .inl ⟨_, sourceBlock_sound found⟩

/-- **A join `crossJoin` answers closes a block holding the two places in distinct regions**: each place, a list of
ids, has one in the region its index names. -/
theorem crossJoin_sound {program : Program} {left right : List ElementId} {join : ElementId}
    (found : crossJoin program left right = some join) :
    ∃ regions, ((∃ source, Laws.Flow.SplitCloses program source join regions) ∨
        ∃ scope ∈ program.elements, Laws.Flow.EntryCloses program scope join regions) ∧
      ∃ first second : Nat, first ≠ second ∧
        (∃ region, regions[first]? = some region ∧ ∃ id ∈ region, id ∈ left) ∧
        (∃ region, regions[second]? = some region ∧ ∃ id ∈ region, id ∈ right) := by
  unfold Kernel.Admission.Flow.Level.crossJoin at found
  obtain ⟨⟨join', regions⟩, listed, answered⟩ := List.exists_of_findSome?_eq_some found
  simp only at answered
  split at answered
  · rename_i first second indexLeft indexRight
    split at answered
    · rename_i distinct
      cases answered
      have place {index : Nat} {place : List ElementId}
          (indexed : regions.findIdx? (fun region => place.any region.contains) = some index) :
          ∃ region, regions[index]? = some region ∧ ∃ id ∈ region, id ∈ place := by
        obtain ⟨bound, holds, _⟩ := List.findIdx?_eq_some_iff_getElem.mp indexed
        obtain ⟨id, member, contained⟩ := List.any_eq_true.mp holds
        exact ⟨_, List.getElem?_eq_getElem bound, id, List.contains_iff_mem.mp contained, member⟩
      exact ⟨regions, blocks_sound listed, first, second, by simpa using distinct, place indexLeft, place indexRight⟩
    · cases answered
  · cases answered

/-- A cross-region answer over places the law reads as the visits' anchors and their enclosing elements is a
`CrossRegion`. -/
theorem crossRegion_of {program : Program} {left right : List ElementId} {join : ElementId}
    {leftVisit rightVisit : Laws.Flow.Visit} (found : crossJoin program left right = some join)
    (leftPlace : ∀ id ∈ left, Laws.Flow.Place program leftVisit id)
    (rightPlace : ∀ id ∈ right, Laws.Flow.Place program rightVisit id) :
    Laws.Flow.CrossRegion program leftVisit rightVisit join := by
  obtain ⟨regions, begun, first, ⟨second, distinct, leftHeld, rightHeld⟩⟩ := crossJoin_sound found
  obtain ⟨region, at1, id, ⟨held, member⟩⟩ := leftHeld
  obtain ⟨region', at2, id', ⟨held', member'⟩⟩ := rightHeld
  exact ⟨regions, begun, first, second, distinct, ⟨region, at1, id, held, leftPlace id member⟩,
    ⟨region', at2, id', held', rightPlace id' member'⟩⟩

/-! ## The concurrency relation -/

theorem holds_iff {found : List Pair} {pair : Pair} : holds found pair = true ↔ pair ∈ found := by
  simp only [Kernel.Admission.Flow.Level.holds, List.any_eq_true, decide_eq_true_eq, exists_eq_right]

/-- Two distinct members of a list are a pair of it, one way or the other. -/
theorem pairsOf_mem : ∀ {places : List (ElementId ⊕ FlowId)} {first second : ElementId ⊕ FlowId}, first ∈ places →
    second ∈ places → first ≠ second → (first, second) ∈ pairsOf places ∨ (second, first) ∈ pairsOf places
  | [], _, _, inFirst, _, _ => absurd inFirst List.not_mem_nil
  | head :: rest, first, second, inFirst, inSecond, apart => by
    simp only [Kernel.Admission.Flow.Level.pairsOf, List.mem_append, List.mem_map, Prod.mk.injEq]
    rcases List.mem_cons.mp inFirst with rfl | laterFirst <;> rcases List.mem_cons.mp inSecond with rfl | laterSecond
    · exact absurd rfl apart
    · exact .inl (.inl ⟨second, laterSecond, rfl, rfl⟩)
    · exact .inr (.inl ⟨first, laterFirst, rfl, rfl⟩)
    · exact (pairsOf_mem laterFirst laterSecond apart).imp .inr .inr

theorem placesOf_mem {level : List Element} {place : ElementId ⊕ FlowId} (holds : Laws.Flow.PlaceOf level place) :
    place ∈ placesOf level := by
  simp only [Kernel.Admission.Flow.Level.placesOf, List.mem_flatMap]
  cases place with
  | inl id =>
    obtain ⟨element, member, rfl⟩ := holds
    exact ⟨element, member, List.mem_cons_self⟩
  | inr flow =>
    obtain ⟨element, member, leaves⟩ := holds
    refine ⟨element, member, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨flow, List.mem_append.mpr ?_, rfl⟩)⟩
    rcases leaves with outgoing | ⟨envelope, boundary, ⟨has, inside, outgoing⟩⟩
    · exact .inl outgoing
    · simp only [has, Option.map_some, Option.getD_some]
      exact .inr (List.mem_flatMap.mpr ⟨boundary, inside, outgoing⟩)

theorem beginsAside_of {element : Element} (aside : Laws.Flow.BeginsAside element) : beginsAside element = true := by
  unfold Kernel.Admission.Flow.Level.beginsAside
  rcases aside with handler | started
  · simp only [handler, Bool.true_or]
  · simp only [eventSubProcess_iff.mp started, Bool.or_true]

/-- An element that waits for its flows' tokens together is a Parallel join over those flows. -/
theorem awaited_parallel {element : Element} {flow : FlowId} (waits : flow ∈ awaited element) :
    ∃ header payload, element.gateway? = some (header, payload) ∧ payload.kind = .parallel ∧ flow ∈ payload.incoming := by
  unfold Kernel.Admission.Flow.Level.awaited at waits
  cases gateway : element.gateway? with
  | none => simp [gateway] at waits
  | some found =>
    obtain ⟨header, payload⟩ := found
    simp only [gateway, Option.map_some, Option.getD_some] at waits
    split at waits
    · rename_i joins
      simp only [Bool.and_eq_true] at joins
      exact ⟨header, payload, rfl, parallel_of_routing joins.1.1 joins.1.2, waits⟩
    · cases waits

/-- **What `closedPairs` accepts holds the law's whole relation.** -/
theorem closedPairs_sound {program : Program} {level : List Element} {found : List Pair}
    (seated : ∀ element ∈ level, program.element? element.header.id = some element)
    (closed : closedPairs program level found = true) {first second : ElementId ⊕ FlowId}
    (beside : Laws.Flow.Beside program level first second) : (first, second) ∈ found := by
  simp only [Kernel.Admission.Flow.Level.closedPairs, Bool.and_eq_true, List.all_eq_true, holds_iff] at closed
  obtain ⟨starts, steps⟩ := closed
  have flip : ∀ {first second}, (first, second) ∈ found → (second, first) ∈ found := fun held => (steps _ held).1
  have either : ∀ {first second}, (first, second) ∈ firstPairs program level ∨ (second, first) ∈ firstPairs program level →
      (first, second) ∈ found := fun held => held.elim (starts _) fun other => flip (starts _ other)
  have atBoundary : ∀ {element : Element} {envelope : Envelope} {boundary : Boundary} {pair : Pair}, element ∈ level →
      element.envelope? = some envelope → boundary ∈ envelope.boundaries →
        (pair ∈ pairsOf (boundary.outgoing.map .inr) ∨ (boundary.interrupting = false ∧ ∃ flow ∈ boundary.outgoing,
          pair = (.inl element.header.id, .inr flow) ∨ pair = (.inr flow, .inr flow))) → pair ∈ firstPairs program level := by
    intro element envelope boundary pair member has inside held
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨element, member, List.mem_append_right _ ?_⟩)
    simp only [has, Option.map_some, Option.getD_some]
    refine List.mem_flatMap.mpr ⟨boundary, inside, List.mem_append.mpr ?_⟩
    rcases held with twice | ⟨continues, flow, outgoing, made⟩
    · exact .inl twice
    · refine .inr ?_
      simp only [continues, Bool.false_eq_true, ite_false]
      refine List.mem_flatMap.mpr ⟨flow, outgoing, ?_⟩
      rcases made with rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self
  induction beside with
  | @begun one two inOne inTwo begunOne begunTwo apart =>
    have listed : ∀ {element : Element}, element ∈ level → Laws.Flow.BegunOnEntry program element →
        (.inl element.header.id : ElementId ⊕ FlowId) ∈ (level.filter (begunOnEntry program)).map (.inl ·.header.id) :=
      fun member begun => List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨member, begunOnEntry_of begun⟩, rfl⟩
    exact either ((pairsOf_mem (listed inOne begunOne) (listed inTwo begunTwo) (fun same => apart (Sum.inl.inj same))).imp
      (fun held => List.mem_append_left _ (List.mem_append_left _ held))
      (fun held => List.mem_append_left _ (List.mem_append_left _ held)))
  | @aside element place member aside held =>
    exact starts _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨element, List.mem_filter.mpr ⟨member, beginsAside_of aside⟩, List.mem_map.mpr ⟨place, placesOf_mem held, rfl⟩⟩)))
  | @forked element one two member forks inOne inTwo apart =>
    have concurrent : (element.gateway?.all fun (_, payload) => (routing payload).concurrent) = true := by
      cases gateway : element.gateway? with
      | none => rfl
      | some found => exact concurrent_of_forking (forks found.1 found.2 gateway)
    rw [← leavingOn_eq (seated element member)] at inOne inTwo
    have flows := pairsOf_mem (List.mem_map.mpr ⟨one, inOne, rfl⟩) (List.mem_map.mpr ⟨two, inTwo, rfl⟩)
      (fun same => apart (Sum.inr.inj same) : (.inr one : ElementId ⊕ FlowId) ≠ .inr two)
    have lift : ∀ {pair : Pair}, pair ∈ pairsOf ((leavingOn program element.header.id).map .inr) → pair ∈ firstPairs program level := by
      intro pair held
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨element, member, List.mem_append_left _ ?_⟩)
      simp only [concurrent, ite_true]
      exact held
    exact either (flows.imp lift lift)
  | @fired element envelope boundary one two member has inside inOne inTwo apart =>
    have flows := pairsOf_mem (List.mem_map.mpr ⟨one, inOne, rfl⟩) (List.mem_map.mpr ⟨two, inTwo, rfl⟩)
      (fun same => apart (Sum.inr.inj same) : (.inr one : ElementId ⊕ FlowId) ≠ .inr two)
    exact either (flows.imp (fun held => atBoundary member has inside (.inl held))
      (fun held => atBoundary member has inside (.inl held)))
  | hosted member has inside continues outgoing =>
    exact starts _ (atBoundary member has inside (.inr ⟨continues, _, outgoing, .inl rfl⟩))
  | again member has inside continues outgoing =>
    exact starts _ (atBoundary member has inside (.inr ⟨continues, _, outgoing, .inr rfl⟩))
  | symm _ held => exact flip held
  | leaves _ step held =>
    exact (steps _ held).2 _ (List.mem_map.mpr ⟨_, stepsAround_mem step, rfl⟩)
  | @enters flow target other _ targets single held =>
    obtain ⟨id, leads, located⟩ := targets
    refine (steps _ held).2 _ ?_
    have together : ((awaited target).all fun incoming => holds found (.inr incoming, other)) = true :=
      List.all_eq_true.mpr fun incoming waits => by
        obtain ⟨header, payload, ⟨gateway, parallel, _⟩⟩ := awaited_parallel waits
        exact absurd parallel (single header payload gateway)
    simp only [Kernel.Admission.Flow.Level.moved, leads, Option.bind_some, located, Option.map_some, Option.getD_some,
      together, ite_true, List.mem_singleton]
  | @joins flow target header payload other _ targets gateway _ _ held every =>
    obtain ⟨id, leads, located⟩ := targets
    refine (steps _ held).2 _ ?_
    have together : ((awaited target).all fun incoming => holds found (.inr incoming, other)) = true :=
      List.all_eq_true.mpr fun incoming waits => by
        obtain ⟨_, _, ⟨located, _, inside⟩⟩ := awaited_parallel waits
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj (gateway.symm.trans located))
        exact holds_iff.mpr (every incoming inside)
    simp only [Kernel.Admission.Flow.Level.moved, leads, Option.bind_some, located, Option.map_some, Option.getD_some,
      together, ite_true, List.mem_singleton]

/-- What `besideIn` denies, the law does: no two tokens of one occurrence of `level` rest on `other` and `element`. -/
theorem besideIn_sound {program : Program} {level : List Element} {element other : Element}
    (seated : ∀ element ∈ level, program.element? element.header.id = some element)
    (apart : besideIn program level element other = false) :
    ¬ Laws.Flow.Beside program level (.inl other.header.id) (.inl element.header.id) := by
  simp only [Kernel.Admission.Flow.Level.besideIn, Bool.or_eq_false_iff, Bool.not_eq_eq_eq_not, Bool.not_false] at apart
  exact fun beside => Bool.eq_false_iff.mp apart.2 (holds_iff.mpr (closedPairs_sound seated apart.1 beside))

end Kernel.Laws.Admission.Flow
