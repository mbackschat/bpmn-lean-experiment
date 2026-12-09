module

public import Kernel.IL.Footprint
public import Kernel.IL.Paths
public import Kernel.Laws.IL.Types
import Kernel.Laws.IL.Types.Work
import all Kernel.IL.Footprint
import all Kernel.IL.Reads
import all Kernel.IL.Paths

/-! # Laws of the IL's derived readings: paths, the structural order and footprints

What `Kernel.IL.Paths` (where a token goes on, the structural order) and `Kernel.IL.Footprint` (what an element reads
and writes) return, for the proofs that need a reading's value rather than its name. This module sees those two bodies
and reads `Kernel.IL.Types`' queries through `Kernel.Laws.IL.Types`, which it re-exports, so an edit here rebuilds only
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

/-! ## Footprints

A footprint's name set read as a list of names, for laws that compare name lists and have no "every name": `every`
lists the names a set may name, and a set of every name lists all of them (`listed`). -/

/-- The names `names` lists: all of `every` for a set of every name, else its own. -/
def listed (every : List String) (names : NameSet) : List String := if names.all then every else names.names

/-- Two name sets that each hold `name`, by naming it or naming every name, meet. -/
theorem NameSet.meets_of_holds {left right : NameSet} {name : String} (held : left.all = true ∨ name ∈ left.names)
    (held' : right.all = true ∨ name ∈ right.names) : left.meets right = true := by
  unfold NameSet.meets
  rcases held with all | named <;> rcases held' with all' | named'
  · simp [all, all']
  · simp [all, List.ne_nil_of_mem named']
  · simp [all', List.ne_nil_of_mem named]
  · simp only [Bool.or_eq_true, List.any_eq_true, List.contains_iff_mem]
    exact .inr ⟨name, named, named'⟩

/-- A union holds a name either side holds. -/
theorem NameSet.union_holds {left right : NameSet} {name : String}
    (held : (left.all = true ∨ name ∈ left.names) ∨ (right.all = true ∨ name ∈ right.names)) :
    (left.union right).all = true ∨ name ∈ (left.union right).names := by
  simp only [NameSet.union, Bool.or_eq_true, List.mem_append]
  rcases held with (all | named) | (all | named)
  · exact .inl (.inl all)
  · exact .inr (.inl named)
  · exact .inl (.inr all)
  · exact .inr (.inr named)

/-- A union holds exactly the names either side holds. -/
theorem NameSet.union_holds_iff {left right : NameSet} {name : String} :
    ((left.union right).all = true ∨ name ∈ (left.union right).names) ↔
      ((left.all = true ∨ name ∈ left.names) ∨ (right.all = true ∨ name ∈ right.names)) := by
  simp only [NameSet.union, Bool.or_eq_true, List.mem_append]
  constructor
  · rintro ((all | all) | (named | named))
    · exact .inl (.inl all)
    · exact .inr (.inl all)
    · exact .inl (.inr named)
    · exact .inr (.inr named)
  · rintro ((all | named) | (all | named))
    · exact .inl (.inl all)
    · exact .inr (.inl named)
    · exact .inl (.inr all)
    · exact .inr (.inr named)

/-- A set meets the one-name set of `name` exactly when it holds `name`. -/
theorem NameSet.meets_single_iff {names : NameSet} {name : String} :
    names.meets { names := [name] } = true ↔ names.all = true ∨ name ∈ names.names := by
  unfold NameSet.meets
  simp only [Bool.or_eq_true, Bool.and_eq_true, List.isEmpty_cons, Bool.not_false, Bool.or_true, Bool.false_and,
    List.any_eq_true, List.contains_cons, List.contains_nil, Bool.or_false, beq_iff_eq, and_true]
  constructor
  · rintro (all | ⟨other, named, same⟩)
    · exact .inl all
    · exact .inr (same ▸ named)
  · rintro (all | named)
    · exact .inl all
    · exact .inr ⟨name, named, rfl⟩

/-- What a mapping list reads holds exactly the names some mapping's source reads (`mappingReads`). -/
theorem mappingReads_holds_iff {mappings : List Mapping} {name : String} :
    ((mappingReads mappings).all = true ∨ name ∈ (mappingReads mappings).names) ↔
      ∃ mapping ∈ mappings, (sourceReads mapping.source).all = true ∨ name ∈ (sourceReads mapping.source).names := by
  have general : ∀ (rest : List Mapping) (init : NameSet),
      ((rest.foldl (fun found mapping => found.union (sourceReads mapping.source)) init).all = true ∨
        name ∈ (rest.foldl (fun found mapping => found.union (sourceReads mapping.source)) init).names) ↔
      ((init.all = true ∨ name ∈ init.names) ∨
        ∃ mapping ∈ rest, (sourceReads mapping.source).all = true ∨ name ∈ (sourceReads mapping.source).names) := by
    intro rest
    induction rest with
    | nil => intro init; simp
    | cons head tail ih =>
      intro init
      rw [List.foldl_cons, ih, NameSet.union_holds_iff]
      simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left, or_assoc]
  unfold mappingReads
  rw [general]
  simp

/-- **What a release reads is exactly what the InputSet's availability reads** (`releaseReads`): a name the source of a
Data Association among an element's input mappings and a Call's copies (`callInputs`) reads, or a held Multi-Instance
body's count or collection (`heldLoopReads`); no input parameter, no work's own read and no completion condition. -/
theorem releaseReads_holds_iff {program : Program} {element : Element} {name : String} :
    ((releaseReads program element).all = true ∨ name ∈ (releaseReads program element).names) ↔
      (∃ mapping ∈ ((element.envelope?.map (·.inputs)).getD []) ++ callInputs element,
          mapping.dialect = .dataAssociation ∧
            ((sourceReads mapping.source).all = true ∨ name ∈ (sourceReads mapping.source).names)) ∨
        ((heldLoopReads program element).all = true ∨ name ∈ (heldLoopReads program element).names) := by
  unfold releaseReads associationReads
  rw [NameSet.union_holds_iff, mappingReads_holds_iff]
  simp only [List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro (⟨mapping, ⟨member, association⟩, reads⟩ | loop)
    · exact .inl ⟨mapping, member, association, reads⟩
    · exact .inr loop
  · rintro (⟨mapping, member, association, reads⟩ | loop)
    · exact .inl ⟨mapping, ⟨member, association⟩, reads⟩
    · exact .inr loop

/-- A name none of a loop's item locals carries is not its item local under either binding (`MultiInstance.itemUnder`). -/
theorem itemUnder_ne {loop : MultiInstance} {binding : MultiInstanceBinding} {name : String}
    (data : loop.inputDataItem ≠ some name) (named : loop.inputDataItemName ≠ some name)
    (element : loop.elementVariable ≠ some name) : loop.itemUnder binding ≠ some name := by
  unfold MultiInstance.itemUnder
  split
  · exact data
  · intro same
    cases found : loop.inputDataItemName with
    | none => rw [found] at same; exact element same
    | some other => rw [found] at same; exact named (found.trans same)

/-- One footprint writing a name the other reads or writes races it (`Footprint.races`, read by names). -/
theorem races_of_writes (own other : Footprint) (name : String) (writes : own.writes.all = true ∨ name ∈ own.writes.names)
    (touched : (other.reads.all = true ∨ name ∈ other.reads.names) ∨
      (other.writes.all = true ∨ name ∈ other.writes.names)) :
    own.races other = true := by
  unfold Footprint.races
  rw [NameSet.meets_of_holds writes (NameSet.union_holds touched), Bool.true_or]

/-- A footprint reading a name the other writes races it. -/
theorem races_of_reads (own other : Footprint) (name : String) (writes : other.writes.all = true ∨ name ∈ other.writes.names)
    (reads : own.reads.all = true ∨ name ∈ own.reads.names) : own.races other = true := by
  unfold Footprint.races
  rw [NameSet.meets_of_holds writes reads, Bool.or_true]

/-- Two name sets meet (`NameSet.meets`) exactly when their lists (`listed`) share a name, once `every` holds both
sets' names and at least one more, `sentinel`. By the six cases: two sets of every name share `sentinel`; a set of every
name meets another set exactly when that set names one name, from either side; and two lists meet exactly when they
share one. Without `sentinel`, two sets of every name over an empty `every` would meet with no name shared. -/
theorem NameSet.meets_iff_listed {every : List String} {sentinel : String} (inhabited : sentinel ∈ every)
    {reads writes : NameSet} (readsListed : ∀ name ∈ reads.names, name ∈ every)
    (writesListed : ∀ name ∈ writes.names, name ∈ every) :
    reads.meets writes = true ↔ ∃ name ∈ listed every reads, name ∈ listed every writes := by
  unfold NameSet.meets listed
  cases readsAll : reads.all <;> cases writesAll : writes.all
  · simp only [Bool.false_and, Bool.false_or, List.any_eq_true, List.contains_iff_mem, Bool.false_eq_true, ite_false]
  · simp only [Bool.false_and, Bool.true_and, Bool.false_or, Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
      List.any_eq_true, List.contains_iff_mem, Bool.false_eq_true, ite_false, ite_true]
    constructor
    · rintro (named | ⟨name, inside, _⟩)
      · obtain ⟨name, inside⟩ := List.exists_mem_of_ne_nil _ named
        exact ⟨name, inside, readsListed name inside⟩
      · exact ⟨name, inside, readsListed name inside⟩
    · exact fun ⟨name, inside, _⟩ => .inl (List.ne_nil_of_mem inside)
  · simp only [Bool.true_and, Bool.false_and, Bool.false_or, Bool.or_false, Bool.or_eq_true, Bool.not_eq_true',
      List.isEmpty_eq_false_iff, List.any_eq_true, List.contains_iff_mem, Bool.false_eq_true, ite_false, ite_true]
    constructor
    · rintro (named | ⟨_, _, inside⟩)
      · obtain ⟨name, inside⟩ := List.exists_mem_of_ne_nil _ named
        exact ⟨name, writesListed name inside, inside⟩
      · exact ⟨_, writesListed _ inside, inside⟩
    · exact fun ⟨_, _, inside⟩ => .inl (List.ne_nil_of_mem inside)
  · simp only [Bool.true_and, Bool.true_or, ite_true, true_iff]
    exact ⟨sentinel, inhabited, inhabited⟩

/-- **`script_il_reads_all`** (probe P14's witness, restated as the account's law): a Script Task's run reads every name
in the IL's one account, as its effect opens with every visible variable (`Kernel.Feature.Work.scriptSnapshot`); P14's
`script_il_reads_nothing` showed the account reading none. -/
theorem script_il_reads_all (program : Program) (header : Header) (work : ScriptWork) (envelope : Envelope) :
    (footprint program (.activity header { work := .script work, envelope })).reads.all = true := by
  simp only [footprint, NameSet.union, beginReads, List.append_nil, envelope?_activity, Option.map_some,
      Option.getD_some, workReads, activity?_activity, reader?_script, Option.bind_some, Bool.or_true, Bool.true_or,
      List.append_assoc]

/-- **`rule_il_reads_inputs`** (probe P14's witness, restated): a Business Rule Task whose literal key names a decision
table reads, in the IL's one account, each variable input of that table, as its decision does
(`Kernel.Feature.Decision.readInput`); P14's `rule_il_reads_nothing` showed the account reading none. -/
theorem rule_il_reads_inputs (program : Program) (header : Header) (work : RuleWork) (envelope : Envelope)
    {key : String} {decision : Decision} {table : DecisionTable} (keyed : work.decision.literal? = some key)
    (found : program.decision? key = some decision) (logic : decision.logic = .table table) {input : DecisionInput}
    {name : String} (listed : input ∈ table.inputs) (reads : input.expression = .variable name) :
    (footprint program (.activity header { work := .rule work, envelope })).reads.all = true ∨
      name ∈ (footprint program (.activity header { work := .rule work, envelope })).reads.names := by
  have named : name ∈ table.inputs.filterMap fun input => match input.expression with
      | .variable name => some name
      | .foreign _ => none :=
    List.mem_filterMap.mpr ⟨input, listed, by simp only [reads]⟩
  rcases inputs : decisionInputs program work with _ | names
  · left
    simp only [footprint, NameSet.union, beginReads, List.append_nil, envelope?_activity, Option.map_some,
        Option.getD_some, workReads, activity?_activity, reader?_rule, Option.bind_some, inputs, Option.map_none,
        Option.getD_none, Bool.or_true, Bool.true_or, List.append_assoc]
  · right
    have mem : name ∈ names := by
      simp only [decisionInputs, keyed, found, logic, Option.bind_eq_bind, Option.bind_some] at inputs
      split at inputs
      · cases inputs; exact named
      · cases inputs
    simp only [footprint, NameSet.union, beginReads, List.append_nil, envelope?_activity, Option.map_some,
        Option.getD_some, workReads, activity?_activity, reader?_rule, Option.bind_some, inputs, Bool.or_false,
        List.append_assoc, List.mem_append, mem, true_or, or_true]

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

end Kernel.Laws.IL
