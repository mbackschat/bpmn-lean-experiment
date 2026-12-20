module

public import Kernel.IL.Footprint
public import Kernel.IL.Paths
public import Kernel.Laws.IL.Reads
import all Kernel.IL.Footprint
import all Kernel.IL.Paths

/-! # Laws of the IL's derived readings: paths, the structural order and footprints

What `Kernel.IL.Paths` (where a token goes on, the structural order) and `Kernel.IL.Footprint` (what an element reads
and writes) return, for the proofs that need a reading's value rather than its name. This module sees those two bodies
and reads `Kernel.IL.Types`' queries and `Kernel.IL.Reads`' name sets through `Kernel.Laws.IL.Reads`, which it re-exports, so an edit here rebuilds only
the proofs that read paths or footprints. Nothing executable imports this module.
-/

public section

namespace Kernel.Laws.IL

open Kernel

/-- The flows a token leaving `element` continues on (`Kernel.onward`): its outgoing flows, and for a throwing Link the
outgoing flows of a catching Link of its name among its siblings. -/
theorem mem_onward_iff {program : Program} {element : Element} {flow : FlowId} :
    flow ∈ onward program element ↔ flow ∈ element.outgoing ∨
      ∃ header payload name other, element.event? = some (header, payload) ∧ payload.linkThrow? = some name ∧
        other ∈ program.siblings header ∧ other.event?.bind (·.2.linkCatch?) = some name ∧ flow ∈ other.outgoing := by
  unfold onward
  cases event : element.event? with
  | none => simp
  | some found =>
    obtain ⟨header, payload⟩ := found
    cases link : payload.linkThrow? with
    | none => simp [link]
    | some name =>
      simp only [Option.bind_some, link, Option.map_some, Option.getD_some, List.mem_append, List.mem_flatMap]
      constructor
      · rintro (outgoing | ⟨other, sibling, inside⟩)
        · exact .inl outgoing
        · by_cases caught : (other.event?.bind (·.2.linkCatch?)) = some name
          · exact .inr ⟨header, payload, name, other, rfl, link, sibling, caught, by simpa [caught] using inside⟩
          · simp [caught] at inside
      · rintro (outgoing | ⟨thrower, thrown, linkName, ⟨other, same, named, ⟨sibling, caught, inside⟩⟩⟩)
        · exact .inl outgoing
        · simp only [Option.some.injEq, Prod.mk.injEq] at same
          obtain ⟨rfl, rfl⟩ := same
          rw [link, Option.some.injEq] at named
          subst named
          exact .inr ⟨other, sibling, by simpa [caught] using inside⟩

/-- The children a Scope's entry begins, each told by itself and its level: a start Event, or without one on the level an
element that begins implicitly. -/
theorem enteredChildren_eq {program : Program} {id : ElementId} :
    program.enteredChildren id = (program.children (some id)).filter fun child =>
      child.start?.isSome || (!(program.siblings child.header).any (·.start?.isSome) && child.beginsImplicitly) := by
  unfold Program.enteredChildren
  dsimp only
  split
  · rename_i starts
    refine List.filter_congr fun child inside => ?_
    rw [siblings_child inside, starts, Bool.not_true, Bool.false_and, Bool.or_false]
  · rename_i none
    refine List.filter_congr fun child inside => ?_
    rw [siblings_child inside, Bool.eq_false_iff.mpr none, Bool.not_false, Bool.true_and]
    cases started : child.start?.isSome with
    | false => rw [Bool.false_or]
    | true => exact absurd (List.any_eq_true.mpr ⟨child, inside, started⟩) none

/-- A child an occurrence of the Scope `id` begins on entry (`Program.enteredChildren`): a start Event, or without one a
child that begins implicitly. -/
theorem mem_enteredChildren {program : Program} {id : ElementId} {child : Element}
    (member : child ∈ program.children (some id))
    (begins : child.start?.isSome = true ∨
      ((program.children (some id)).any (·.start?.isSome) = false ∧ child.beginsImplicitly = true)) :
    child ∈ program.enteredChildren id := by
  unfold Program.enteredChildren
  rcases begins with start | ⟨none, implicit⟩
  · have some : (program.children (some id)).any (·.start?.isSome) = true := List.any_eq_true.mpr ⟨child, member, start⟩
    simp only [some, ite_true]
    exact List.mem_filter.mpr ⟨member, start⟩
  · simp only [none, Bool.false_eq_true, ite_false]
    exact List.mem_filter.mpr ⟨member, implicit⟩

/-! ## Footprints -/

/-- **`script_il_reads_all`** (probe P14's witness, restated as the account's law): a Script Task's run reads every name
in the IL's one account, as its effect opens with every visible variable (`Kernel.Feature.Work.scriptSnapshot`); P14's
`script_il_reads_nothing` showed the account reading none. -/
theorem script_il_reads_all (program : Program) (header : Header) (work : ScriptWork) (envelope : Envelope) :
    (footprint program (.activity header { work := .script work, envelope })).reads.all = true := by
  unfold footprint
  exact NameSet.union_every (NameSet.union_every (NameSet.union_every (beginReads_script program header work envelope)))

/-- **`rule_il_reads_inputs`** (probe P14's witness, restated): a Business Rule Task whose literal key names a decision
table reads, in the IL's one account, each variable input of that table, as its decision does
(`Kernel.Feature.Decision.readInput`); P14's `rule_il_reads_nothing` showed the account reading none. -/
theorem rule_il_reads_inputs (program : Program) (header : Header) (work : RuleWork) (envelope : Envelope)
    {resource : DecisionResource} {decision : Decision} {table : DecisionTable}
    (found : program.decisionSelected? (program.caller header) work = some (resource, decision))
    (logic : decision.logic = .table table) {input : DecisionInput}
    {name : String} (listed : input ∈ table.inputs) (reads : input.expression = .variable name) :
    (footprint program (.activity header { work := .rule work, envelope })).reads.all = true ∨
      name ∈ (footprint program (.activity header { work := .rule work, envelope })).reads.names := by
  unfold footprint
  exact NameSet.union_holds (.inl (NameSet.union_holds (.inl (NameSet.union_holds
    (.inl (beginReads_rule program header work envelope found logic listed reads))))))

/-- A subject the program does not declare reads and writes nothing. -/
theorem subjectData_missing {program : Program} {subject : ElementId} (missing : program.element? subject = none) :
    subjectData program subject = {} := by simp only [subjectData, missing]

/-! ## The structural order (DC15 (c), candidate (iii))

`structuralSearch` answers exactly whether a path of `structuralNext` steps leads from a frontier node to the target
(`structuralSearch_sound`, `structuralSearch_complete`), so `structurallyFollows` is transitive and `structurallyBefore`
a strict partial order: compensation records of one closure ordered by it can form no dependency cycle among
themselves, and a later causal order can refine it where it leaves records unordered. -/

/-- A path of the structural walk's steps from `node` to `target`. -/
inductive StructuralReach (program : Program) : StructuralNode → StructuralNode → Prop where
  | here (node : StructuralNode) : StructuralReach program node node
  | step {node after target : StructuralNode} :
      after ∈ structuralNext program node → StructuralReach program after target → StructuralReach program node target

theorem StructuralReach.trans {program : Program} {first middle last : StructuralNode}
    (left : StructuralReach program first middle) (right : StructuralReach program middle last) :
    StructuralReach program first last := by
  induction left with
  | here => exact right
  | step after _ ih => exact .step after (ih right)

/-- A node of an element the program declares is one of `Program.structuralNodes`. -/
theorem structuralNode_declared {program : Program} {id : ElementId} {element : Element}
    (found : program.element? id = some element) :
    StructuralNode.enters id ∈ program.structuralNodes ∧ StructuralNode.completes id ∈ program.structuralNodes := by
  have member := element?_mem found
  have named := element?_header found
  constructor <;> exact List.mem_flatMap.mpr ⟨element, member, by simp [named]⟩

/-- A node outside `Program.structuralNodes` leads nowhere. -/
theorem structuralNext_undeclared {program : Program} {node : StructuralNode}
    (undeclared : ¬program.structuralNodes.contains node = true) : structuralNext program node = [] := by
  cases node with
  | enters id =>
    cases found : program.element? id with
    | none => simp only [structuralNext, found]
    | some element => exact absurd (by simpa only [List.contains_eq_mem, decide_eq_true_eq] using (structuralNode_declared found).1) undeclared
  | completes id =>
    cases found : program.element? id with
    | none => simp only [structuralNext, found]
    | some element => exact absurd (by simpa only [List.contains_eq_mem, decide_eq_true_eq] using (structuralNode_declared found).2) undeclared

/-- What the search answers "follows" for is reachable from a frontier node. -/
theorem structuralSearch_sound {program : Program} {target : StructuralNode} {seen frontier : List StructuralNode}
    (found : structuralSearch program target seen frontier = true) :
    ∃ start ∈ frontier, StructuralReach program start target := by
  fun_induction structuralSearch program target seen frontier with
  | case1 => simp only [Bool.false_eq_true] at found
  | case2 _ node rest hit => exact ⟨node, by simp only [List.mem_cons, true_or], by simp only [beq_iff_eq] at hit; exact hit ▸ .here node⟩
  | case3 _ node rest _ _ ih =>
    obtain ⟨start, mem, path⟩ := ih found
    exact ⟨start, List.mem_cons_of_mem _ mem, path⟩
  | case4 _ node rest _ _ _ ih =>
    obtain ⟨start, mem, path⟩ := ih found
    rcases List.mem_append.mp mem with inRest | after
    · exact ⟨start, List.mem_cons_of_mem _ inRest, path⟩
    · exact ⟨node, by simp only [List.mem_cons, true_or], .step after path⟩
  | case5 _ node rest _ _ _ ih =>
    obtain ⟨start, mem, path⟩ := ih found
    exact ⟨start, List.mem_cons_of_mem _ mem, path⟩

/-- What the search answers "does not follow" for is unreachable from every seen or frontier node, given that no seen
node is the target and every step out of a seen node lands on a seen node, a frontier node or a non-target node that
leads nowhere. -/
theorem structuralSearch_complete {program : Program} {target : StructuralNode} {seen frontier : List StructuralNode}
    (missed : structuralSearch program target seen frontier = false)
    (seenFree : ∀ node ∈ seen, node ≠ target)
    (closed : ∀ node ∈ seen, ∀ after ∈ structuralNext program node,
      after ∈ seen ∨ after ∈ frontier ∨ (structuralNext program after = [] ∧ after ≠ target)) :
    ∀ start, (start ∈ seen ∨ start ∈ frontier) → ∀ last, StructuralReach program start last → last ≠ target := by
  fun_induction structuralSearch program target seen frontier with
  | case1 seen =>
    have safe : ∀ start last, StructuralReach program start last →
        start ∈ seen ∨ (structuralNext program start = [] ∧ start ≠ target) → last ≠ target := by
      intro start last path
      induction path with
      | here node =>
        rintro (mem | ⟨_, free⟩)
        · exact seenFree node mem
        · exact free
      | step after _ ih =>
        rintro (mem | ⟨dead, _⟩)
        · rcases closed _ mem _ after with seenAfter | none | dead
          · exact ih (.inl seenAfter)
          · simp only [List.not_mem_nil] at none
          · exact ih (.inr dead)
        · simp only [dead, List.not_mem_nil] at after
    intro start inSome last path
    exact safe start last path (.inl (by simpa only [List.not_mem_nil, or_false] using inSome))
  | case2 => simp only [Bool.true_eq_false] at missed
  | case3 seen node rest _ old ih =>
    have inSeen : node ∈ seen := by simpa only [List.contains_eq_mem, decide_eq_true_eq] using old
    intro start inSome
    refine ih missed seenFree (fun x mem after step => ?_) start ?_
    · rcases closed x mem after step with s | f | d
      · exact .inl s
      · rcases List.mem_cons.mp f with same | r
        · exact .inl (same ▸ inSeen)
        · exact .inr (.inl r)
      · exact .inr (.inr d)
    · rcases inSome with s | f
      · exact .inl s
      · rcases List.mem_cons.mp f with same | r
        · exact .inl (same ▸ inSeen)
        · exact .inr r
  | case4 seen node rest hit _ _ ih =>
    have free : node ≠ target := by simpa only [ne_eq, beq_iff_eq] using hit
    intro start inSome
    refine ih missed ?_ (fun x mem after step => ?_) start ?_
    · intro x mem
      rcases List.mem_cons.mp mem with same | s
      · exact same ▸ free
      · exact seenFree x s
    · rcases List.mem_cons.mp mem with same | s
      · subst same
        exact .inr (.inl (List.mem_append_right _ step))
      · rcases closed x s after step with s' | f | d
        · exact .inl (List.mem_cons_of_mem _ s')
        · rcases List.mem_cons.mp f with same | r
          · exact .inl (same ▸ List.mem_cons_self)
          · exact .inr (.inl (List.mem_append_left _ r))
        · exact .inr (.inr d)
    · rcases inSome with s | f
      · exact .inl (List.mem_cons_of_mem _ s)
      · rcases List.mem_cons.mp f with same | r
        · exact .inl (same ▸ List.mem_cons_self)
        · exact .inr (List.mem_append_left _ r)
  | case5 seen node rest hit _ undeclared ih =>
    have free : node ≠ target := by simpa only [ne_eq, beq_iff_eq] using hit
    have dead : structuralNext program node = [] := structuralNext_undeclared undeclared
    intro start inSome last path
    have fromDead : start = node → last ≠ target := by
      rintro rfl
      cases path with
      | here => exact free
      | step after _ => simp only [dead, List.not_mem_nil] at after
    refine (Classical.em (start = node)).elim fromDead fun other => ?_
    refine ih missed seenFree (fun x mem after step => ?_) start ?_ last path
    · rcases closed x mem after step with s | f | d
      · exact .inl s
      · rcases List.mem_cons.mp f with same | r
        · exact .inr (.inr (same ▸ ⟨dead, free⟩))
        · exact .inr (.inl r)
      · exact .inr (.inr d)
    · rcases inSome with s | f
      · exact .inl s
      · rcases List.mem_cons.mp f with same | r
        · exact absurd same other
        · exact .inr r

/-- `structurallyFollows` answers exactly whether a path of at least one step leads from `earlier`'s completion to
`later`'s. -/
theorem structurallyFollows_iff {program : Program} {earlier later : ElementId} :
    structurallyFollows program earlier later = true ↔
      ∃ next ∈ structuralNext program (.completes earlier), StructuralReach program next (.completes later) := by
  constructor
  · exact structuralSearch_sound
  · rintro ⟨next, mem, path⟩
    cases answer : structurallyFollows program earlier later with
    | true => rfl
    | false =>
      exact absurd rfl (structuralSearch_complete answer (by simp only [List.not_mem_nil, ne_eq, false_implies,
          implies_true]) (by simp only [List.not_mem_nil, ne_eq, false_or, false_implies, implies_true]) next (.inr mem) _ path)

theorem structurallyFollows_trans {program : Program} {first middle last : ElementId}
    (left : structurallyFollows program first middle = true) (right : structurallyFollows program middle last = true) :
    structurallyFollows program first last = true := by
  obtain ⟨next, mem, path⟩ := structurallyFollows_iff.mp left
  obtain ⟨next', mem', path'⟩ := structurallyFollows_iff.mp right
  exact structurallyFollows_iff.mpr ⟨next, mem, path.trans (.step mem' path')⟩

/-- **The structural order is a strict partial order**: irreflexive, … -/
theorem structurallyBefore_irrefl (program : Program) (subject : ElementId) :
    structurallyBefore program subject subject = false := by
  simp only [structurallyBefore, Bool.and_not_self]

/-- … asymmetric, … -/
theorem structurallyBefore_asymm {program : Program} {earlier later : ElementId}
    (before : structurallyBefore program earlier later = true) : structurallyBefore program later earlier = false := by
  simp_all only [structurallyBefore, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, Bool.and_self]

/-- … and transitive. -/
theorem structurallyBefore_trans {program : Program} {first middle last : ElementId}
    (left : structurallyBefore program first middle = true) (right : structurallyBefore program middle last = true) :
    structurallyBefore program first last = true := by
  simp only [structurallyBefore, Bool.and_eq_true, Bool.not_eq_true'] at left right ⊢
  refine ⟨structurallyFollows_trans left.1 right.1, ?_⟩
  cases back : structurallyFollows program last first with
  | false => rfl
  | true =>
    have := structurallyFollows_trans back left.1
    simp only [this, Bool.true_eq_false, and_false] at right

/-- What an element reads as it begins, its run reads. -/
theorem beginReads_within {program : Program} {element : Element} :
    NamesWithin (beginReads program element) (footprint program element).reads := by
  unfold footprint
  exact (NamesWithin.refl _).left.left.left

/-- The flows `flowReaches` follows from an element or a boundary Event. -/
@[expose] def flowsFrom (program : Program) (id : ElementId) : List FlowId :=
  match program.element? id with
  | some element => onward program element
  | none => ((program.boundary? id).map (·.2.outgoing)).getD []

/-- What `flowReaches` finds, a step leads to from a point `reached` holds of, where `reached` holds of its sources and goes
on along every step to an element that transits only. -/
theorem flowReaches_from {program : Program} {sources : List ElementId} {target : ElementId} {reached : ElementId → Prop}
    (starts : ∀ source ∈ sources, reached source)
    (goes : ∀ source flow next, reached source → flow ∈ flowsFrom program source → program.target? flow = some next →
      transits program next = true → reached next)
    (found : flowReaches program sources target = true) :
    ∃ source flow, reached source ∧ flow ∈ flowsFrom program source ∧ program.target? flow = some target := by
  unfold flowReaches at found
  suffices search : ∀ (fuel : Nat) (seen frontier : List ElementId), (∀ source ∈ frontier, reached source) →
      flowReaches.go program target (flowsFrom program) fuel seen frontier = true →
        ∃ source flow, reached source ∧ flow ∈ flowsFrom program source ∧ program.target? flow = some target from
    search _ _ _ starts found
  intro fuel
  induction fuel with
  | zero => intro _ _ _ found; simp only [flowReaches.go, Bool.false_eq_true] at found
  | succ fuel ih =>
    intro seen frontier held found
    simp only [flowReaches.go, Bool.or_eq_true, Bool.and_eq_true] at found
    rcases found with here | ⟨_, further⟩
    · obtain ⟨flow, leaves, leads⟩ := List.mem_filterMap.mp (List.contains_iff_mem.mp here)
      obtain ⟨source, inside, leaves⟩ := List.mem_flatMap.mp leaves
      exact ⟨source, flow, held source inside, leaves, leads⟩
    · refine ih _ _ (fun next fresh => ?_) further
      obtain ⟨stepped, kept⟩ := List.mem_filter.mp (List.mem_eraseDups.mp fresh)
      obtain ⟨flow, leaves, leads⟩ := List.mem_filterMap.mp stepped
      obtain ⟨source, inside, leaves⟩ := List.mem_flatMap.mp leaves
      exact goes source flow next (held source inside) leaves leads (Bool.and_eq_true_iff.mp kept).1

/-- What `transits` reads of an element. -/
theorem transits_element {program : Program} {id : ElementId} (crosses : transits program id = true) :
    ∃ element, program.element? id = some element ∧ (element.gateway?.isSome = true ∨
      ∃ header payload, element.event? = some (header, payload) ∧ payload.placement = .intermediate) := by
  unfold transits at crosses
  obtain ⟨element, located, either⟩ := (Option.any_eq_true _ _).mp crosses
  refine ⟨element, located, (Bool.or_eq_true_iff.mp either).imp (fun gate => gate) fun event => ?_⟩
  obtain ⟨⟨header, payload⟩, has, placed⟩ := (Option.any_eq_true _ _).mp event
  exact ⟨header, payload, has, by simpa using placed⟩

/-- What an element's outputs read, its footprint reads. -/
theorem footprint_outputs {program : Program} {element : Element} {envelope : Envelope} {name : String}
    (found : element.envelope? = some envelope) (held : Holds (mappingReads envelope.outputs) name) :
    Holds (footprint program element).reads name := by
  simp only [footprint, found, Option.map_some, Option.getD_some]
  exact holds_iff.mpr (NameSet.union_holds_iff.mpr (.inl (NameSet.union_holds_iff.mpr (.inl (NameSet.union_holds_iff.mpr (.inr (holds_iff.mp held)))))))

end Kernel.Laws.IL
