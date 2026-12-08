module

public import Kernel.Admission.Flow.Concurrency
public import Kernel.Laws.Admission.Flow
public import Kernel.Laws.Flow.Concurrent
import all Kernel.Admission.Flow.Concurrency

/-! # Laws of block recognition: a block admission recognizes is one `Kernel.Laws.Flow.Closes` states (#163)

`Kernel.Admission.Flow.Concurrency.closingJoin` searches each region of a block and accepts the answer only by checks of KD4's
clauses; `closingJoin_sound` proves an accepted answer is a block the law states, by induction on the nesting fuel, with
no termination argument for the searches: a region set is used only once `closedIn` accepts it, and a reach is refuted
only by a closed set lacking its target (`mayReach_sound`), so a search cut short answers no block or a reach, never a
wrong block. `sourceBlock_sound`, `entryBlock_sound` and `crossJoin_sound` carry it to the split, Scope-entry and
cross-region pairs of `Kernel.Laws.Flow.Concurrent`. Completeness, that admission finds every block the law states, is not
claimed: a block admission misses keeps the walk that passes its join, which compares more.
-/

public section

namespace Kernel.Laws.Admission.Flow

open Kernel Kernel.Laws.IL
open Kernel.Admission.Flow (routing)
open Kernel.Admission.Flow.Concurrency (around spread closedIn mayReach leavingOn mayArrive arrivesTwiceChecked emitsTwo
  begunOnEntry parallelJoin disjoint closingJoin sourceBlock entryBlock blocks crossJoin)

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
    simp only [Kernel.Admission.Flow.Concurrency.disjoint, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_eq_eq_not,
      Bool.not_true] at checked
    refine List.Pairwise.cons (fun other inside id held member => ?_) (disjoint_sound checked.2)
    have := checked.1 other inside id held
    rw [List.contains_iff_mem.mpr member] at this
    cases this

/-! ## Steps and closed sets -/

theorem stepsAround_mem {program : Program} {id : ElementId} {flow : FlowId}
    (steps : Laws.Flow.StepsAround program id flow) : flow ∈ around program id := by
  unfold Kernel.Admission.Flow.Concurrency.around
  rcases steps with (⟨element, found, onward⟩ | ⟨none, host, ⟨boundary, found, outgoing⟩⟩) |
      ⟨element, envelope, boundary, ⟨found, has, inside, outgoing⟩⟩
  · rw [found]
    exact List.mem_append_left _ (mem_onward_iff.mpr onward)
  · rw [none, found]
    exact outgoing
  · simp only [found, has, Option.map_some, Option.getD_some]
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨boundary, inside, outgoing⟩)

theorem stepsOn_mem {program : Program} {id : ElementId} {flow : FlowId}
    (steps : Laws.Flow.StepsOn program id flow) : flow ∈ leavingOn program id := by
  unfold Kernel.Admission.Flow.Concurrency.leavingOn
  rcases steps with ⟨element, found, onward⟩ | ⟨none, host, ⟨boundary, found, outgoing⟩⟩
  · rw [found]
    exact mem_onward_iff.mpr onward
  · rw [none, found]
    exact outgoing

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
  unfold Kernel.Admission.Flow.Concurrency.spread at member
  suffices go : ∀ {fuel : Nat} {found next : List ElementId}, (∀ id ∈ found, id ∉ stops) →
      ∀ id ∈ Kernel.Admission.Flow.Concurrency.spread.go program stops fuel found next, id ∉ stops from
    go (fun _ held => absurd held List.not_mem_nil) id member
  intro fuel
  induction fuel with
  | zero => intro found next avoided id held; exact avoided id (by simpa [Kernel.Admission.Flow.Concurrency.spread.go] using held)
  | succ smaller ih =>
    intro found next avoided id held
    simp only [Kernel.Admission.Flow.Concurrency.spread.go] at held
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
  unfold Kernel.Admission.Flow.Concurrency.mayReach at unreached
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
  unfold Kernel.Admission.Flow.Concurrency.mayArrive at unreached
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
    (once : arrivesTwiceChecked program element = false) : ¬ Laws.Flow.ArrivesTwice program element := by
  unfold Kernel.Admission.Flow.Concurrency.arrivesTwiceChecked at once
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, List.any_eq_false] at once
  obtain ⟨begunOnce, levelOnce⟩ := once
  rintro (⟨first, inFirst, second, ⟨inSecond, distinct, begunFirst, ⟨begunSecond, arrivesFirst, arrivesSecond⟩⟩⟩ |
    ⟨other, inOther, ⟨forks, flowA, inA, ⟨flowB, inB, apart, ⟨leadsA, leadsB⟩⟩⟩ |
      ⟨envelope, boundary, ⟨has, inside, ⟨continues, flow, inFlow, leads⟩ |
        ⟨flowA, inA, flowB, ⟨inB, apart, leadsA, leadsB⟩⟩⟩⟩⟩)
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
theorem emitsTwo_of {program : Program} {element : Element} (emits : Laws.Flow.EmitsTwo program element) :
    emitsTwo program element = true := by
  unfold Kernel.Admission.Flow.Concurrency.emitsTwo
  rcases emits with ⟨header, payload, ⟨gateway, forking, many⟩⟩ | ⟨none, many⟩ |
      ⟨envelope, boundary, ⟨has, inside, extra⟩⟩
  · simp [gateway, concurrent_of_forking forking, many]
  · simp [none, many]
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
  unfold Kernel.Admission.Flow.Concurrency.begunOnEntry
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
  | zero => intro _ _ _ _ _ _ found; simp [Kernel.Admission.Flow.Concurrency.closingJoin] at found
  | succ fuel ih =>
    intro anchor outs entry firsts join regions found
    unfold Kernel.Admission.Flow.Concurrency.closingJoin at found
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
        unfold Kernel.Admission.Flow.Concurrency.parallelJoin at parallel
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
          rw [emitsTwo_of emits, Bool.not_true, Bool.false_or, named] at oneToken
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
  unfold Kernel.Admission.Flow.Concurrency.sourceBlock at found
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
    (found : entryBlock program scope = some (join, regions)) : Laws.Flow.EntryCloses program scope join regions :=
  ⟨_, closingJoin_sound found⟩

/-- Every block `blocks` lists is one a split or a Scope's entry begins. -/
theorem blocks_sound {program : Program} {join : ElementId} {regions : List (List ElementId)}
    (listed : (join, regions) ∈ blocks program) :
    (∃ source, Laws.Flow.SplitCloses program source join regions) ∨
      ∃ scope ∈ program.elements, Laws.Flow.EntryCloses program scope join regions := by
  unfold Kernel.Admission.Flow.Concurrency.blocks at listed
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
  unfold Kernel.Admission.Flow.Concurrency.crossJoin at found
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

end Kernel.Laws.Admission.Flow
