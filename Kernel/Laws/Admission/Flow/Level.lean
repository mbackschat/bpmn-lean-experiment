module

public import Kernel.Admission.Flow.Level
public import Kernel.Laws.Admission.Flow.Closure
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
open Kernel.Admission.Flow (routing leavingOn around reaches)
open Kernel.Admission.Flow.Level (spread closedIn mayReach mayArrive arrivesTwiceChecked emitsTwo parallelJoin disjoint
  closingJoin sourceBlock entryBlock blocks crossJoin begunOnEntry Pair beginsAside pairsOf placesOf firstPairs awaited moved
  Pairs holds closedPairs besideAmong restAt besideIn inclusiveJoin unblocks)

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

/-! ## What a search reaches -/

theorem stepsAround_of {program : Program} {id : ElementId} {flow : FlowId} (leaves : flow ∈ around program id) :
    Laws.Flow.StepsAround program id flow := by
  rw [around_eq] at leaves
  rcases List.mem_append.mp leaves with own | attached
  · refine .inl ?_
    cases found : program.element? id with
    | some element =>
      rw [leavingOn_eq found] at own
      exact .inl ⟨element, found, mem_onward_iff.mp own⟩
    | none =>
      cases held : program.boundary? id with
      | some pair =>
        rw [leavingOn_boundary found held] at own
        exact .inr ⟨found, pair.1, pair.2, held, own⟩
      | none =>
        rw [leavingOn_absent found held] at own
        cases own
  · obtain ⟨boundary, inside, outgoing⟩ := List.mem_flatMap.mp attached
    cases found : program.element? id with
    | none => simp only [found, Option.bind_none, Option.map_none, Option.getD_none, List.not_mem_nil] at inside
    | some element =>
      cases has : element.envelope? with
      | none => simp only [found, Option.bind_some, has, Option.map_none, Option.getD_none, List.not_mem_nil] at inside
      | some envelope =>
        simp only [found, Option.bind_some, has, Option.map_some, Option.getD_some] at inside
        exact .inr ⟨element, envelope, boundary, found, has, inside, outgoing⟩

/-- A token at the start of a search reaches all it finds, without entering its `stops`. -/
theorem spread_reached {program : Program} {stops : List ElementId} {first id : ElementId}
    (found : id ∈ spread program stops [first]) : Laws.Flow.Spread program (· ∈ stops) first id := by
  unfold Kernel.Admission.Flow.Level.spread at found
  suffices go : ∀ {fuel : Nat} {old next : List ElementId},
      (∀ id ∈ old, Laws.Flow.Spread program (· ∈ stops) first id) →
      (∀ id ∈ next, id ∉ stops → Laws.Flow.Spread program (· ∈ stops) first id) →
      ∀ id ∈ Kernel.Admission.Flow.Level.spread.go program stops fuel old next, Laws.Flow.Spread program (· ∈ stops) first id from
    go (fun _ held => absurd held List.not_mem_nil)
      (fun id held outside => by rw [List.mem_singleton.mp held] at outside ⊢; exact .first outside) id found
  intro fuel
  induction fuel with
  | zero => intro old next reached _ id held; exact reached id (by simpa [Kernel.Admission.Flow.Level.spread.go] using held)
  | succ smaller ih =>
    intro old next reached starts id held
    simp only [Kernel.Admission.Flow.Level.spread.go] at held
    split at held
    · exact reached id held
    · have fresh : ∀ id ∈ (next.filter fun id => !stops.contains id && !old.contains id).eraseDups,
          Laws.Flow.Spread program (· ∈ stops) first id := by
        intro id inside
        obtain ⟨listed, kept⟩ := List.mem_filter.mp (List.mem_eraseDups.mp inside)
        simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at kept
        exact starts id listed fun stopped => by rw [List.contains_iff_mem.mpr stopped] at kept; cases kept.1
      refine ih (fun id inside => (List.mem_append.mp inside).elim (reached id) (fresh id)) (fun id inside outside => ?_) id held
      obtain ⟨flow, leaves, leads⟩ := List.mem_filterMap.mp inside
      obtain ⟨middle, listed, leaves⟩ := List.mem_flatMap.mp leaves
      exact .step (fresh middle listed) (stepsAround_of leaves) leads outside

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
          refine ⟨checked.1.1, checked.1.2, checked.2, fun id held => spread_reached ?_⟩
          obtain ⟨index, bound, same⟩ := List.mem_iff_getElem.mp inside
          rw [List.getElem_zip, List.getElem_map] at same
          cases same
          exact held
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

/-! ## One join closes a block

The law lets a split's block close at any join its clauses accept, and admission answers one. Were there two, a pair of
branches the law compares up to one join would be compared up to the other. A region is what a token from its branch's
first element reaches, so a token genuinely reaches the join through every one of them, and that leaves no room
for a second join: two ways to the one either both avoid the second join, and then end in two of its disjoint
regions, or one meets it, and then goes on from there into a region that only the split's own flows enter. -/

/-- A region that holds its first element and that only a flow into `join` leaves holds all a token from there reaches
before it meets `join`. -/
theorem region_holds {program : Program} {blocked : ElementId → Prop} {join first : ElementId} {region : List ElementId}
    (holds : first ∈ region) (closed : ∀ id ∈ region, ∀ flow target, Laws.Flow.StepsAround program id flow →
      program.target? flow = some target → target = join ∨ target ∈ region) {id : ElementId}
    (reached : Laws.Flow.Spread program blocked first id) :
    id ∈ region ∨ (Laws.Flow.Spread program blocked first join ∧ Laws.Flow.Spread program blocked join id) := by
  induction reached with
  | first _ => exact .inl holds
  | @step middle target flow before steps leads free ih =>
    rcases ih with inside | ⟨meets, after⟩
    · rcases closed middle inside flow target steps leads with rfl | kept
      · exact .inr ⟨.step before steps leads free, .first free⟩
      · exact .inl kept
    · exact .inr ⟨meets, .step after steps leads free⟩

/-- The join closing a block is a Gateway of the program. -/
theorem closesAt_gateway {program : Program} {depth : Nat} {anchor : Element} {outs : List FlowId} {entry : Bool}
    {firsts : List ElementId} {join : ElementId} {regions : List (List ElementId)}
    (closes : Laws.Flow.ClosesAt program depth anchor outs entry firsts join regions) :
    ∃ gate ∈ program.elements, gate.header.id = join ∧ gate.gateway?.isSome = true := by
  cases depth with
  | zero => exact closes.elim
  | succ depth =>
    obtain ⟨gate, header, payload, ⟨seated, same, gateway, _⟩⟩ := closes
    exact ⟨gate, seated, same, Option.isSome_iff_exists.mpr ⟨_, gateway⟩⟩

theorem splitCloses_gateway {program : Program} {source join : ElementId} {regions : List (List ElementId)}
    (closes : Laws.Flow.SplitCloses program source join regions) :
    ∃ gate ∈ program.elements, gate.header.id = join ∧ gate.gateway?.isSome = true := by
  rcases closes with ⟨_, _, _, ⟨_, closes⟩⟩ | ⟨_, _, _, ⟨_, _, _, closes⟩⟩ <;> exact closesAt_gateway closes

/-- The source of a flow a join lists as incoming steps along it into the join. -/
theorem feeds {program : Program} (admitted : Kernel.Admission.Flow.references program = []) {join : Element}
    {header : Header} {payload : GatewayPayload} (seated : join ∈ program.elements)
    (gateway : join.gateway? = some (header, payload)) {flow : FlowId} (enters : flow ∈ payload.incoming) {id : ElementId}
    (from_ : (program.flows.find? (·.id == flow)).map (·.source) = some id) :
    Laws.Flow.StepsAround program id flow ∧ program.target? flow = some join.header.id := by
  have canonical := canonical_of_references admitted
  refine ⟨?_, incoming_of_references admitted (canonical.element join seated) ?_⟩
  · obtain ⟨declared, located, rfl⟩ := Option.map_eq_some_iff.mp from_
    have same := List.find?_some located
    obtain rfl := beq_iff_eq.mp same
    refine stepsAround_of ?_
    rw [around_eq]
    refine List.mem_append_left _ ?_
    rcases leaving_iff.mp (leaving_of_references admitted (List.mem_of_find?_eq_some located)) with
      ⟨element, found, leaves⟩ | ⟨found, host, ⟨boundary, held, leaves⟩⟩
    · rw [leavingOn_eq found]
      exact mem_onward_iff.mpr (.inl leaves)
    · rw [leavingOn_boundary found held]
      exact leaves
  · rw [Laws.Step.gateway?_incoming gateway]
    exact enters

theorem spread_free {program : Program} {blocked : ElementId → Prop} {first id : ElementId}
    (reached : Laws.Flow.Spread program blocked first id) : ¬ blocked id := by
  cases reached <;> assumption

/-- A token past the join of a block enters none of its regions again, but through the block's anchor. -/
private theorem never_enters {program : Program} (resolve : TargetsResolve program) {anchor join : Element} {outs : List FlowId}
    {regions : List (List ElementId)} {blocked : ElementId → Prop} (seated : join ∈ program.elements)
    (avoids : ∀ region ∈ regions, join.header.id ∉ region) (stopped : blocked anchor.header.id)
    (entering : ∀ element ∈ program.elements, (∀ region ∈ regions, element.header.id ∉ region) → ∀ flow target,
      Laws.Flow.StepsAround program element.header.id flow → program.target? flow = some target →
      (target = join.header.id ∨ ∃ region ∈ regions, target ∈ region) → element.header.id = anchor.header.id ∧ flow ∈ outs)
    {id : ElementId} (reached : Laws.Flow.Spread program blocked join.header.id id) :
    ∃ element ∈ program.elements, element.header.id = id ∧ ∀ region ∈ regions, id ∉ region := by
  induction reached with
  | first _ => exact ⟨join, seated, rfl, avoids⟩
  | step before steps leads _ ih =>
    obtain ⟨middle, inside, rfl, outside⟩ := ih
    obtain ⟨target, found, named⟩ := target?_resolves resolve leads
    refine ⟨target, found, named, fun region listed enters => spread_free before ?_⟩
    rw [(entering middle inside outside _ _ steps leads (.inr ⟨region, listed, enters⟩)).1]
    exact stopped

/-- **A block closes at one join.** -/
theorem closesAt_unique {program : Program} (admitted : Kernel.Admission.Flow.references program = []) {deep depth : Nat}
    {anchor : Element} {outs : List FlowId} {entry : Bool} {firsts : List ElementId} {join other : ElementId}
    {regions others : List (List ElementId)}
    (ours : Laws.Flow.ClosesAt program deep anchor outs entry firsts join regions)
    (closes : Laws.Flow.ClosesAt program depth anchor outs entry firsts other others) : other = join := by
  refine Decidable.byContradiction fun distinct => ?_
  cases deep with
  | zero => exact ours
  | succ deep =>
  cases depth with
  | zero => exact closes
  | succ depth =>
  obtain ⟨gate, header, payload, ⟨seated, rfl, gateway, ⟨_, _, two, ⟨count, starts, _, ⟨closed, apart, fedOnce, ⟨feedOnce, _⟩⟩⟩⟩⟩⟩ := ours
  obtain ⟨last, _, _, ⟨seated', rfl, _, ⟨_, _, _, ⟨count', starts', avoids', ⟨closed', apart', _, ⟨_, entering, _⟩⟩⟩⟩⟩⟩ := closes
  have way : ∀ (index : Nat) (inside : index < firsts.length), ∃ (fewer : index < regions.length) (source : ElementId) (flow : FlowId),
      source ∈ regions[index] ∧
      Laws.Flow.Spread program (· ∈ [anchor.header.id, gate.header.id]) firsts[index] source ∧
      Laws.Flow.StepsAround program source flow ∧ program.target? flow = some gate.header.id := by
    intro index inside
    have fewer : index < regions.length := by omega
    have one := feedOnce regions[index] (List.getElem_mem fewer)
    obtain ⟨source, held⟩ := List.exists_mem_of_length_pos (Nat.lt_of_lt_of_eq Nat.zero_lt_one one.symm)
    obtain ⟨listed, within⟩ := List.mem_filter.mp held
    obtain ⟨id, rfl, within⟩ := (Option.any_eq_true _ _).mp within
    obtain ⟨flow, enters, from_⟩ := List.mem_map.mp listed
    obtain ⟨steps, leads⟩ := feeds admitted seated gateway enters from_
    have within := List.contains_iff_mem.mp within
    have reaches := (starts (firsts[index], regions[index]) (by
      exact List.mem_iff_getElem.mpr ⟨index, by simp only [List.length_zip]; omega, List.getElem_zip⟩)).2.2.2
    exact ⟨fewer, id, flow, within, reaches id within, steps, leads⟩
  have either : ∀ (index : Nat) (inside : index < firsts.length), ∃ (fewer : index < regions.length) (fewer' : index < others.length),
      gate.header.id ∈ others[index] ∨ (last.header.id ∈ regions[index] ∧ ∀ region ∈ others, gate.header.id ∉ region) := by
    intro index inside
    obtain ⟨fewer, source, flow, ⟨within, reached, steps, leads⟩⟩ := way index inside
    have fewer' : index < others.length := by omega
    have held := (starts' (firsts[index], others[index]) (by
      exact List.mem_iff_getElem.mpr ⟨index, by simp only [List.length_zip]; omega, List.getElem_zip⟩)).2.2.1
    refine ⟨fewer, fewer', ?_⟩
    rcases region_holds held (closed' _ (List.getElem_mem fewer')) reached with kept | ⟨meets, after⟩
    · exact .inl ((closed' _ (List.getElem_mem fewer') source kept flow _ steps leads).resolve_left fun same => distinct same.symm)
    · refine .inr ⟨?_, fun region listed enters => ?_⟩
      · have held := (starts (firsts[index], regions[index]) (by
          exact List.mem_iff_getElem.mpr ⟨index, by simp only [List.length_zip]; omega, List.getElem_zip⟩)).2.2.1
        refine (region_holds held (closed _ (List.getElem_mem fewer)) meets).resolve_right fun bad => ?_
        exact spread_free bad.1 (by simp only [List.mem_cons, true_or, or_true])
      · obtain ⟨element, inElements, rfl, outside⟩ := never_enters (references_resolve admitted) seated'
          (fun region listed => (avoids' region listed).2) (by simp only [List.mem_cons, true_or]) entering after
        refine spread_free reached ?_
        rw [(entering element inElements outside flow _ steps leads (.inr ⟨region, listed, enters⟩)).1]
        exact List.mem_cons_self
  obtain ⟨one, one', first⟩ := either 0 (by omega)
  obtain ⟨second, second', next⟩ := either 1 (by omega)
  rcases first with mine | ⟨met, never⟩ <;> rcases next with yours | ⟨met', never'⟩
  · exact List.pairwise_iff_getElem.mp apart' 0 1 one' second' (by omega) _ mine yours
  · exact never' _ (List.getElem_mem one') mine
  · exact never _ (List.getElem_mem second') yours
  · exact List.pairwise_iff_getElem.mp apart 0 1 one second (by omega) _ met met'

private theorem entered_begun {program : Program} {scope : ElementId} :
    (program.children (some scope)).filter (begunOnEntry program) = program.enteredChildren scope := by
  rw [enteredChildren_eq]
  refine List.filter_congr fun child inside => ?_
  unfold Kernel.Admission.Flow.Level.begunOnEntry
  rfl

/-- **The join admission stops a split's branches at is the one the law does.** -/
theorem sourceBlock_unique {program : Program} (admitted : Kernel.Admission.Flow.references program = [])
    {source join other : ElementId} {regions others : List (List ElementId)}
    (found : sourceBlock program source = some (join, regions)) (closes : Laws.Flow.SplitCloses program source other others) :
    other = join := by
  unfold Kernel.Admission.Flow.Level.sourceBlock at found
  split at found
  · rename_i element located
    split at found
    · rcases closes with ⟨element', located', _, ⟨_, closes⟩⟩ | ⟨absent, _⟩
      · cases located.symm.trans located'
        exact closesAt_unique admitted (closingJoin_sound found) closes
      · rw [located] at absent; cases absent
    · cases found
  · rename_i absent
    obtain ⟨⟨host, boundary⟩, attached, rest⟩ := Option.bind_eq_some_iff.mp found
    simp only at rest
    split at rest
    · rcases closes with ⟨_, located, _⟩ | ⟨_, host', boundary', ⟨attached', _, _, closes⟩⟩
      · rw [located] at absent; cases absent
      · cases attached.symm.trans attached'
        exact closesAt_unique admitted (closingJoin_sound rest) closes
    · cases rest

/-- The join closing an entry's block is unique as a split's is. -/
theorem entryBlock_unique {program : Program} (admitted : Kernel.Admission.Flow.references program = [])
    {scope : Element} {join other : ElementId} {regions others : List (List ElementId)}
    (found : entryBlock program scope = some (join, regions)) (closes : Laws.Flow.EntryCloses program scope other others) :
    other = join := by
  unfold Kernel.Admission.Flow.Level.entryBlock at found
  obtain ⟨_, closes⟩ := closes
  rw [← entered_begun] at closes
  exact closesAt_unique admitted (closingJoin_sound found) closes

/-- A block `entryBlock` finds is one the Scope's entry begins. -/
theorem entryBlock_sound {program : Program} {scope : Element} {join : ElementId} {regions : List (List ElementId)}
    (found : entryBlock program scope = some (join, regions)) : Laws.Flow.EntryCloses program scope join regions := by
  unfold Kernel.Admission.Flow.Level.entryBlock at found
  rw [entered_begun] at found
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

theorem mem_of_holds {found : Pairs} {pair : Pair} (held : holds found pair = true) : pair ∈ found.toList.flatten := by
  unfold Kernel.Admission.Flow.Level.holds at held
  obtain ⟨other, inside, same⟩ := List.any_eq_true.mp held
  cases at_ : found[Kernel.Admission.Flow.Level.bucketOf found pair]? with
  | none => rw [at_] at inside; cases inside
  | some bucket =>
    rw [at_] at inside
    exact of_decide_eq_true same ▸ List.mem_flatten.mpr ⟨bucket, Array.mem_toList_iff.mpr (Array.mem_of_getElem? at_), inside⟩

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

/-- **What `closedPairs` accepts holds the law's whole relation**, for each of its levels. -/
theorem closedPairs_sound {program : Program} {levels : List (List Element)} {level : List Element} (among : level ∈ levels) {found : Pairs}
    (seated : ∀ element ∈ level, program.element? element.header.id = some element)
    (closed : closedPairs program (fun element _ => awaited element) levels found = true) {first second : ElementId ⊕ FlowId}
    (beside : Laws.Flow.Beside program level first second) : holds found (first, second) = true := by
  simp only [Kernel.Admission.Flow.Level.closedPairs, Bool.and_eq_true, List.all_eq_true] at closed
  obtain ⟨starts, listed⟩ := closed
  replace starts := starts level among
  have steps := fun (pair : Pair) (held : holds found pair = true) => listed pair (mem_of_holds held)
  have flip : ∀ {first second}, holds found (first, second) = true → holds found (second, first) = true := fun held => (steps _ held).1
  have either : ∀ {first second}, (first, second) ∈ firstPairs program level ∨ (second, first) ∈ firstPairs program level →
      holds found (first, second) = true := fun held => held.elim (starts _) fun other => flip (starts _ other)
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
        exact every incoming inside
    simp only [Kernel.Admission.Flow.Level.moved, leads, Option.bind_some, located, Option.map_some, Option.getD_some,
      together, ite_true, List.mem_singleton]

/-- What `restAt` denies of the pairs found for `levels`, the law does in each of them. -/
theorem restAt_sound {program : Program} {levels : List (List Element)} {level : List Element} (among : level ∈ levels) {first second : ElementId}
    (seated : ∀ element ∈ level, program.element? element.header.id = some element)
    (apart : restAt (besideAmong program (fun element _ => awaited element) levels) first second = false) :
    ¬ Laws.Flow.Beside program level (.inl first) (.inl second) := by
  unfold Kernel.Admission.Flow.Level.restAt Kernel.Admission.Flow.Level.besideAmong at apart
  dsimp only at apart
  split at apart
  · rename_i closed
    exact fun beside => Bool.eq_false_iff.mp apart (closedPairs_sound among seated closed beside)
  · cases apart

/-- What `besideIn` denies, the law does: no two tokens of one occurrence of `level` rest on `other` and `element`. -/
theorem besideIn_sound {program : Program} {level : List Element} {element other : Element}
    (seated : ∀ element ∈ level, program.element? element.header.id = some element)
    (apart : besideIn program level element other = false) :
    ¬ Laws.Flow.Beside program level (.inl other.header.id) (.inl element.header.id) :=
  restAt_sound List.mem_cons_self seated apart

theorem inclusiveJoin_of {element : Element} (joins : Laws.Flow.InclusiveJoin element) : inclusiveJoin element = true := by
  obtain ⟨header, payload, candidates, ⟨default, gateway, kind, many⟩⟩ := joins
  simp only [Kernel.Admission.Flow.Level.inclusiveJoin, gateway, Option.any_some, routing_inclusive kind,
    decide_eq_true many, Bool.and_self]

/-- A join the law says a token leaving `element` may release, `unblocks` lists beside the element. -/
theorem unblocks_of {program : Program} (resolve : TargetsResolve program) (canonical : Canonical program) {join element : Element}
    (frees : Laws.Flow.Unblocks program join element) : (element.header.id, [join.header.id]) ∈ unblocks program := by
  unfold Kernel.Admission.Flow.Level.unblocks Kernel.Admission.Flow.Level.releasedBeside
  refine List.mem_flatMap.mpr ⟨join, List.mem_filter.mpr ⟨frees.seated, inclusiveJoin_of frees.inclusive⟩,
    List.mem_map.mpr ⟨element, List.mem_filter.mpr ⟨frees.level, Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩⟩, rfl⟩⟩
  · refine Bool.not_eq_false _ ▸ fun apart => ?_
    refine restAt_sound (List.mem_map.mpr ⟨join, List.mem_filter.mpr ⟨frees.seated, inclusiveJoin_of frees.inclusive⟩, rfl⟩)
      (fun other inside => canonical.element other (mem_siblings inside)) apart frees.beside
  · unfold Kernel.Admission.Flow.Level.mayGo
    cases frees.goes with
    | on goes => exact reaches_of resolve List.mem_cons_self goes
    | @aside envelope boundary has inside goes =>
      refine reaches_of resolve (List.mem_cons_of_mem _ (List.mem_append_left _ ?_)) goes
      simp only [has, Option.map_some, Option.getD_some]
      exact List.mem_map.mpr ⟨boundary, inside, rfl⟩
    | @arm gateway seated waits continues goes =>
      refine reaches_of resolve (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.mpr ⟨gateway, ?_, rfl⟩))) goes
      exact List.mem_filter.mpr ⟨seated, Bool.and_eq_true_iff.mpr
        ⟨routing_waits waits, List.any_eq_true.mpr ⟨element, continuing_mem continues, beq_self_eq_true _⟩⟩⟩

end Kernel.Laws.Admission.Flow
