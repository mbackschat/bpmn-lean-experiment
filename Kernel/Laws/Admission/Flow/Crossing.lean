module

public import Kernel.Laws.Admission.Flow.Covered
public import Kernel.Laws.Admission.Flow.Level

/-! # Two blocks that part one pair of places close at one join

A pair of resumptions stops at the join of a block that holds their anchors in distinct regions
(`Kernel.Laws.Flow.Parted`), and admission answers the first such block it finds (`crossJoin`). `crossRegion_unique`:
every other such block closes at the same join, so the law compares the pair admission did.

The places of one resumption lie on one chain of Scopes, and a block's regions on one level, so two blocks that part the
pair hold the same two places (`places_meet`). Going back from a place to the start of its region then finds, for two
distinct anchors, each inside a region of the other's block. One token there passes the second join and returns to the
second anchor, so both its branches lead back to it, which its own block's clause on arriving once forbids. For one anchor
the two blocks are one split's or one entry's, which closes at one join (`closesAt_unique`). -/

public section

namespace Kernel.Laws.Admission.Flow

open Kernel Kernel.Laws.IL

/-! ## Chains of Scopes -/

/-- The parent the element `id` names. -/
@[expose] def parentAt (program : Program) (id : ElementId) : Option ElementId :=
  (program.element? id).bind (·.header.parent)

/-- An element's siblings name the parent it names. -/
@[expose] def Levelled (program : Program) : Prop :=
  ∀ element ∈ program.elements, ∀ sibling ∈ program.siblings element.header, sibling.header.parent = element.header.parent

theorem within_parent {program : Program} {inner outer : ElementId} (within : Laws.Flow.Within program inner outer) :
    ∃ above, parentAt program inner = some above ∧ (outer = above ∨ Laws.Flow.Within program above outer) := by
  induction within with
  | parent located named => exact ⟨_, by simp only [parentAt, located, Option.bind_some, named], .inl rfl⟩
  | trans _ further ih _ =>
    obtain ⟨above, named, rfl | beyond⟩ := ih
    · exact ⟨_, named, .inr further⟩
    · exact ⟨above, named, .inr (.trans beyond further)⟩

theorem parent_within {program : Program} {inner above : ElementId} (named : parentAt program inner = some above) :
    Laws.Flow.Within program inner above := by
  obtain ⟨element, located, named⟩ := Option.bind_eq_some_iff.mp named
  exact .parent located named

theorem ends_above {program : Program} {inner outer : ElementId} (within : Laws.Flow.Within program inner outer) :
    ∀ {fuel : Nat}, Laws.Flow.ChainEnds program fuel (some inner) →
      ∃ fewer < fuel, Laws.Flow.ChainEnds program fewer (some outer) := by
  induction within with
  | parent located named =>
    intro fuel ends
    cases ends with
    | up found rest =>
      cases located.symm.trans found
      exact ⟨_, Nat.lt_succ_self _, named ▸ rest⟩
  | trans _ _ ih ih' =>
    intro fuel ends
    obtain ⟨fewer, less, ends⟩ := ih ends
    obtain ⟨least, less', ends⟩ := ih' ends
    exact ⟨least, Nat.lt_trans less' less, ends⟩

theorem never_within {program : Program} {id : ElementId} {fuel : Nat} (ends : Laws.Flow.ChainEnds program fuel (some id)) :
    ¬ Laws.Flow.Within program id id := by
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro within
    obtain ⟨fewer, less, ends⟩ := ends_above within ends
    exact ih fewer less ends within

/-- Two elements around one are one, or one is around the other. -/
theorem within_compare {program : Program} {inner left right : ElementId} (one : Laws.Flow.Within program inner left)
    (two : Laws.Flow.Within program inner right) :
    left = right ∨ Laws.Flow.Within program left right ∨ Laws.Flow.Within program right left := by
  induction one generalizing right with
  | parent located named =>
    obtain ⟨above, named', further⟩ := within_parent two
    simp only [parentAt, located, Option.bind_some, named, Option.some.injEq] at named'
    subst named'
    exact further.imp Eq.symm .inl
  | trans _ further ih ih' =>
    rcases ih two with rfl | up | down
    · exact .inr (.inr further)
    · exact ih' up
    · exact .inr (.inr (.trans down further))

/-- `outer` is `inner` or around it. -/
@[expose] def Reaches (program : Program) (inner outer : ElementId) : Prop :=
  outer = inner ∨ Laws.Flow.Within program inner outer

theorem reaches_compare {program : Program} {inner left right : ElementId} (one : Reaches program inner left)
    (two : Reaches program inner right) :
    left = right ∨ Laws.Flow.Within program left right ∨ Laws.Flow.Within program right left := by
  rcases one with rfl | one <;> rcases two with rfl | two
  · exact .inl rfl
  · exact .inr (.inl two)
  · exact .inr (.inr one)
  · exact within_compare one two

/-- An element around another names another parent than it does. -/
theorem parent_differs {program : Program} (chained : ChainsEnd program) {inner outer : ElementId}
    (within : Laws.Flow.Within program inner outer) : parentAt program inner ≠ parentAt program outer := by
  intro same
  obtain ⟨above, named, further⟩ := within_parent within
  obtain ⟨element, located, parent⟩ := Option.bind_eq_some_iff.mp named
  have ends := parent ▸ chained element (element?_mem located)
  have up := parent_within (same ▸ named)
  rcases further with rfl | further
  · exact never_within ends up
  · exact never_within ends (.trans further up)

/-- **Two pairs of places on two chains, each pair on one level and apart, are one pair.** -/
theorem places_meet {program : Program} (chained : ChainsEnd program) {left right : ElementId} {one other one' other' : ElementId}
    (atOne : Reaches program left one) (atOther : Reaches program right other) (atOne' : Reaches program left one')
    (atOther' : Reaches program right other') (level : parentAt program one = parentAt program other)
    (level' : parentAt program one' = parentAt program other') (apart : one ≠ other) (apart' : one' ≠ other') :
    one = one' ∧ other = other' := by
  have lift : ∀ {left right one other one' other' : ElementId}, Reaches program left one → Reaches program right other →
      Reaches program right other' → parentAt program one = parentAt program other →
      parentAt program one' = parentAt program other' → Laws.Flow.Within program one one' → one' = other' := by
    intro left right one other one' other' _ atOther atOther' level level' up
    obtain ⟨above, named, further⟩ := within_parent up
    have step := parent_within (level ▸ named)
    have around : Laws.Flow.Within program other one' := by
      rcases further with rfl | further
      · exact step
      · exact .trans step further
    have reached : Reaches program right one' := .inr (by
      rcases atOther with rfl | within
      · exact around
      · exact .trans within around)
    rcases reaches_compare reached atOther' with same | up | down
    · exact same
    · exact absurd level' (parent_differs chained up)
    · exact absurd level'.symm (parent_differs chained down)
  rcases reaches_compare atOne atOne' with same | up | down
  · refine ⟨same, ?_⟩
    rcases reaches_compare atOther atOther' with same' | up | down
    · exact same'
    · exact absurd (level.symm.trans ((congrArg _ same).trans level')) (parent_differs chained up)
    · exact absurd (level.symm.trans ((congrArg _ same).trans level')).symm (parent_differs chained down)
  · exact absurd (lift atOne atOther atOther' level level' up) apart'
  · exact absurd (lift atOne' atOther' atOther level' level down) apart

/-! ## One level's steps -/

theorem event_header {element : Element} {header : Header} {payload : EventPayload}
    (has : element.event? = some (header, payload)) : header = element.header := by
  cases element with
  | event own carried => rw [event?_event] at has; cases has; rw [header_event]
  | activity _ _ => rw [event?_activity] at has; cases has
  | scope _ _ => rw [event?_scope] at has; cases has
  | gateway _ _ => rw [event?_gateway] at has; cases has
  | start _ _ => rw [event?_start] at has; cases has

/-- A boundary Event an element declares is the one its identifier finds, on that element, and names no element. -/
theorem boundary_at {program : Program} (admitted : Kernel.Admission.Flow.references program = []) {host : Element}
    (seated : host ∈ program.elements) {envelope : Envelope} (has : host.envelope? = some envelope) {boundary : Boundary}
    (inside : boundary ∈ envelope.boundaries) :
    program.element? boundary.id = none ∧ program.boundary? boundary.id = some (host, boundary) := by
  refine ⟨(ids_of_references admitted).2.2 host seated envelope has boundary inside, ?_⟩
  obtain ⟨found, located⟩ := (canonical_of_references admitted).boundary host seated envelope has boundary inside
  obtain ⟨seated', envelope', has', ⟨inside', _⟩⟩ := boundary?_declared located
  rw [located, (boundaryIds_of_references admitted found seated' host seated envelope' envelope has' has boundary inside'
    boundary inside rfl).1]

/-- A step around an element stays on its level. -/
theorem parent_step {program : Program} (admitted : Kernel.Admission.Flow.references program = [])
    (levelled : Levelled program) {id target : ElementId} {element : Element} {flow : FlowId}
    (located : program.element? id = some element) (steps : Laws.Flow.StepsAround program id flow)
    (leads : program.target? flow = some target) : parentAt program target = element.header.parent := by
  obtain ⟨next, seated, rfl⟩ := target?_resolves (references_resolve admitted) leads
  have canonical := canonical_of_references admitted
  have here := element?_mem located
  simp only [parentAt, canonical.element next seated, Option.bind_some]
  have along : ∀ {source : Element} {origin : ElementId}, program.source? flow = some origin →
      (program.element? origin = some source ∨
        (program.element? origin = none ∧ ∃ boundary, program.boundary? origin = some (source, boundary))) →
      next.header.parent = source.header.parent := by
    intro source origin from_ leaves
    rw [source?_flow?] at from_
    rw [target?_flow?] at leads
    obtain ⟨declared, found, rfl⟩ := Option.map_eq_some_iff.mp from_
    rw [found, Option.map_some, Option.some.injEq] at leads
    exact flowParents_of_references admitted (flow?_mem found) leaves
      (leads ▸ canonical.element next seated)
  rcases steps with (⟨own, located', onward⟩ | ⟨absent, _⟩) | ⟨own, envelope, boundary, ⟨located', has, inside, leaves⟩⟩
  · cases located.symm.trans located'
    rcases onward with leaves | ⟨_, _, _, ⟨other, has, _, ⟨sibling, _, leaves⟩⟩⟩
    · exact along (outgoing_of_references admitted located leaves) (.inl located)
    · rw [event_header has] at sibling
      have found := canonical.element other (mem_siblings sibling)
      exact (along (outgoing_of_references admitted found leaves) (.inl found)).trans (levelled element here other sibling)
  · rw [located] at absent; cases absent
  · cases located.symm.trans located'
    obtain ⟨absent, found⟩ := boundary_at admitted here has inside
    exact along (boundaryOutgoing_of_references admitted found leaves) (.inr ⟨absent, boundary, found⟩)

theorem parent_spread {program : Program} (admitted : Kernel.Admission.Flow.references program = [])
    (levelled : Levelled program) {stops : ElementId → Prop} {first id : ElementId}
    (seated : ∃ element ∈ program.elements, element.header.id = first) (reached : Laws.Flow.Spread program stops first id) :
    (∃ element ∈ program.elements, element.header.id = id) ∧ parentAt program id = parentAt program first := by
  induction reached with
  | first _ => exact ⟨seated, rfl⟩
  | step _ steps leads _ ih =>
    obtain ⟨⟨middle, inside, rfl⟩, level⟩ := ih
    have located := (canonical_of_references admitted).element middle inside
    refine ⟨target?_resolves (references_resolve admitted) leads, ?_⟩
    rw [parent_step admitted levelled located steps leads, ← level, parentAt, located, Option.bind_some]

/-! ## Arrivals -/

theorem arrives_step {program : Program} (admitted : Kernel.Admission.Flow.references program = []) {source : Element}
    (seated : source ∈ program.elements) {middle target : ElementId} {flow : FlowId}
    (arrives : Laws.Flow.Arrives program source middle) (steps : Laws.Flow.StepsAround program middle flow)
    (leads : program.target? flow = some target) : Laws.Flow.Arrives program source target := by
  rcases arrives with rfl | goes | ⟨envelope, boundary, has, ⟨inside, goes⟩⟩
  · rcases steps with on | ⟨own, envelope, boundary, ⟨located, has, inside, leaves⟩⟩
    · exact .inr (.inl (.first on leads))
    · cases ((canonical_of_references admitted).element source seated).symm.trans located
      obtain ⟨absent, found⟩ := boundary_at admitted seated has inside
      exact .inr (.inr ⟨envelope, boundary, has, inside, .first (.inr ⟨absent, _, boundary, found, leaves⟩) leads⟩)
  · exact .inr (.inl (.next goes steps leads))
  · exact .inr (.inr ⟨envelope, boundary, has, inside, .next goes steps leads⟩)

theorem arrives_spread {program : Program} (admitted : Kernel.Admission.Flow.references program = []) {source : Element}
    (seated : source ∈ program.elements) {stops : ElementId → Prop} {middle target : ElementId}
    (arrives : Laws.Flow.Arrives program source middle) (reached : Laws.Flow.Spread program stops middle target) :
    Laws.Flow.Arrives program source target := by
  induction reached with
  | first _ => exact arrives
  | step _ steps leads _ ih => exact arrives_step admitted seated ih steps leads

/-! ## Blocks, read region by region -/

/-- What `Laws.Flow.ClosesAt` says of each region of a block. -/
structure Block (program : Program) (anchor : ElementId) (outs : List FlowId) (entry : Bool) (firsts : List ElementId)
    (join : ElementId) (regions : List (List ElementId)) : Prop where
  starts : ∀ region ∈ regions, ∃ first ∈ firsts, first ∈ region ∧
    ∀ id ∈ region, Laws.Flow.Spread program (· ∈ [anchor, join]) first id
  outside : ∀ region ∈ regions, anchor ∉ region ∧ join ∉ region
  closed : ∀ region ∈ regions, ∀ id ∈ region, ∀ flow target, Laws.Flow.StepsAround program id flow →
    program.target? flow = some target → target = join ∨ target ∈ region
  feeds : ∀ region ∈ regions, ∃ source ∈ region, ∃ flow, Laws.Flow.StepsAround program source flow ∧
    program.target? flow = some join
  apart : ∀ one ∈ regions, ∀ other ∈ regions, ∀ id ∈ one, id ∈ other → one = other
  entering : ∀ element ∈ program.elements, (∀ region ∈ regions, element.header.id ∉ region) → ∀ flow target,
    Laws.Flow.StepsAround program element.header.id flow → program.target? flow = some target →
    (target = join ∨ ∃ region ∈ regions, target ∈ region) → element.header.id = anchor ∧ flow ∈ outs
  fresh : ∀ region ∈ regions, ∀ id ∈ region, ∀ element, program.element? id = some element →
    (entry = true ∧ id ∈ firsts) ∨ ¬ Laws.Flow.BegunOnEntry program element

theorem block_of {program : Program} (admitted : Kernel.Admission.Flow.references program = []) {depth : Nat}
    {anchor : Element} {outs : List FlowId} {entry : Bool} {firsts : List ElementId} {join : ElementId}
    {regions : List (List ElementId)} (closes : Laws.Flow.ClosesAt program depth anchor outs entry firsts join regions) :
    Block program anchor.header.id outs entry firsts join regions := by
  cases depth with
  | zero => exact closes.elim
  | succ depth =>
    obtain ⟨gate, header, payload, ⟨seated, rfl, gateway, ⟨_, _, _, ⟨count, starts, outside, ⟨closed, apart, _,
      ⟨feedOnce, entering, tokens, _⟩⟩⟩⟩⟩⟩ := closes
    refine ⟨fun region inside => ?_, outside, closed, fun region inside => ?_, fun one inOne other inOther id held held' => ?_,
      entering, fun region inside id held element located => (tokens region inside id held element located).1⟩
    · obtain ⟨index, bound, rfl⟩ := List.mem_iff_getElem.mp inside
      have bound' : index < firsts.length := by omega
      have start := starts (firsts[index], regions[index]) (List.mem_iff_getElem.mpr
        ⟨index, by simp only [List.length_zip]; omega, List.getElem_zip⟩)
      exact ⟨_, List.getElem_mem bound', start.2.2.1, start.2.2.2⟩
    · obtain ⟨source, held⟩ := List.exists_mem_of_length_pos (Nat.lt_of_lt_of_eq Nat.zero_lt_one (feedOnce region inside).symm)
      obtain ⟨listed, within⟩ := List.mem_filter.mp held
      obtain ⟨id, rfl, within⟩ := (Option.any_eq_true _ _).mp within
      obtain ⟨flow, enters, from_⟩ := List.mem_map.mp listed
      exact ⟨id, List.contains_iff_mem.mp within, flow, feeds admitted seated gateway enters from_⟩
    · obtain ⟨index, bound, rfl⟩ := List.mem_iff_getElem.mp inOne
      obtain ⟨index', bound', rfl⟩ := List.mem_iff_getElem.mp inOther
      rcases Nat.lt_trichotomy index index' with less | rfl | less
      · exact absurd held' (List.pairwise_iff_getElem.mp apart _ _ bound bound' less _ held)
      · rfl
      · exact absurd held (List.pairwise_iff_getElem.mp apart _ _ bound' bound less _ held')

/-- Going back from a place in a region to its start, the other block's region holding the place holds the start too, or
the way passes the other block's anchor. -/
theorem Block.back {program : Program} (admitted : Kernel.Admission.Flow.references program = []) {anchor anchor' : ElementId}
    {outs outs' : List FlowId} {entry entry' : Bool} {firsts firsts' : List ElementId} {join join' : ElementId}
    {regions regions' : List (List ElementId)} (ours : Block program anchor outs entry firsts join regions)
    (theirs : Block program anchor' outs' entry' firsts' join' regions') {region region' : List ElementId}
    (inside : region ∈ regions) (inside' : region' ∈ regions') {first : ElementId} (starts : first ∈ region)
    (seated : ∃ element ∈ program.elements, element.header.id = first) {id : ElementId}
    (reached : Laws.Flow.Spread program (· ∈ [anchor, join]) first id) (held : id ∈ region') :
    first ∈ region' ∨ (anchor' ∈ region ∧ outs' ≠ []) := by
  induction reached with
  | first _ => exact .inl held
  | @step middle target flow before steps leads free ih =>
    have within : middle ∈ region := (region_holds starts (ours.closed region inside) before).resolve_right fun passed =>
      spread_free passed.1 (by simp only [List.mem_cons, true_or, or_true])
    by_cases other : ∃ region ∈ regions', middle ∈ region
    · obtain ⟨other, listed, contained⟩ := other
      rcases theirs.closed other listed middle contained flow target steps leads with rfl | kept
      · exact absurd held (theirs.outside region' inside').2
      · cases theirs.apart other listed region' inside' target kept held
        exact ih contained
    · obtain ⟨element, member, rfl⟩ : ∃ element ∈ program.elements, element.header.id = middle := by
        cases before with
        | first _ => exact seated
        | step _ _ leads _ => exact target?_resolves (references_resolve admitted) leads
      obtain ⟨rfl, out⟩ := theirs.entering element member (fun region listed contained => other ⟨region, listed, contained⟩)
        flow target steps leads (.inr ⟨region', inside', held⟩)
      exact .inr ⟨within, List.ne_nil_of_mem out⟩

/-- What a split's block has besides its regions: `source` sends the flows `outs`, each to a region's first element, and a
token arrives at `anchor` along one of them at most. -/
structure Split (program : Program) (source : ElementId) (anchor : Element) (outs : List FlowId) (firsts : List ElementId) :
    Prop where
  seated : anchor ∈ program.elements
  leads : ∀ first ∈ firsts, ∃ flow ∈ outs, program.target? flow = some first
  steps : ∀ flow ∈ outs, Laws.Flow.StepsAround program anchor.header.id flow
  sourced : ∀ flow ∈ outs, program.source? flow = some source
  once : ∀ flow ∈ outs, ∀ other ∈ outs, flow ≠ other → Laws.Flow.LeadsTo program flow anchor.header.id →
    ¬ Laws.Flow.LeadsTo program other anchor.header.id

theorem Split.resolved {program : Program} (admitted : Kernel.Admission.Flow.references program = []) {source : ElementId}
    {anchor : Element} {outs : List FlowId} {firsts : List ElementId} (split : Split program source anchor outs firsts)
    {first : ElementId} (listed : first ∈ firsts) : ∃ element ∈ program.elements, element.header.id = first :=
  let ⟨_, _, leads⟩ := split.leads first listed
  target?_resolves (references_resolve admitted) leads

/-- Two splits whose blocks' regions share a place: one's anchor lies in the other's region, or they are one split. -/
theorem Split.meets {program : Program} (admitted : Kernel.Admission.Flow.references program = [])
    {source source' : ElementId} {anchor anchor' : Element} {outs outs' : List FlowId} {firsts firsts' : List ElementId}
    {join join' : ElementId} {regions regions' : List (List ElementId)} (split : Split program source anchor outs firsts)
    (split' : Split program source' anchor' outs' firsts') (ours : Block program anchor.header.id outs false firsts join regions)
    (theirs : Block program anchor'.header.id outs' false firsts' join' regions') {region region' : List ElementId}
    (inside : region ∈ regions) (inside' : region' ∈ regions') {id : ElementId} (held : id ∈ region) (held' : id ∈ region') :
    anchor'.header.id ∈ region ∨ anchor.header.id ∈ region' ∨ source = source' := by
  obtain ⟨first, listed, starts, spreads⟩ := ours.starts region inside
  rcases ours.back admitted theirs inside inside' starts (split.resolved admitted listed) (spreads id held) held' with
    start | ⟨within, _⟩
  · obtain ⟨flow, out, leads⟩ := split.leads first listed
    have steps := split.steps flow out
    by_cases other : ∃ region ∈ regions', anchor.header.id ∈ region
    · obtain ⟨other, listed', contained⟩ := other
      rcases theirs.closed other listed' _ contained flow first steps leads with rfl | kept
      · exact absurd start (theirs.outside region' inside').2
      · exact .inr (.inl (theirs.apart other listed' region' inside' first kept start ▸ contained))
    · have shared := (theirs.entering anchor split.seated (fun region listed contained => other ⟨region, listed, contained⟩)
        flow first steps leads (.inr ⟨region', inside', start⟩)).2
      exact .inr (.inr (Option.some.inj ((split.sourced flow out).symm.trans (split'.sourced flow shared))))
  · exact .inl within

/-- **No two anchors lie each in a region of the other's block, beside distinct regions.** A token from the first anchor
passes the second join to reach the second anchor, so both branches of the second lead back to it. -/
theorem Split.loops {program : Program} (admitted : Kernel.Admission.Flow.references program = [])
    {source source' : ElementId} {anchor anchor' : Element} {outs outs' : List FlowId} {firsts firsts' : List ElementId}
    {join join' : ElementId} {regions regions' : List (List ElementId)} (split : Split program source anchor outs firsts)
    (split' : Split program source' anchor' outs' firsts') (ours : Block program anchor.header.id outs false firsts join regions)
    (theirs : Block program anchor'.header.id outs' false firsts' join' regions') {region one two : List ElementId}
    (inside : region ∈ regions) (inOne : one ∈ regions') (inTwo : two ∈ regions') (distinct : one ≠ two)
    (held : anchor'.header.id ∈ region) (held' : anchor.header.id ∈ two) : False := by
  obtain ⟨first, listed, _, spreads⟩ := ours.starts region inside
  obtain ⟨flow, out, leads⟩ := split.leads first listed
  have ring : Laws.Flow.Spread program (· ∈ [anchor.header.id, join]) join' anchor'.header.id := by
    rcases theirs.closed two inTwo _ held' flow first (split.steps flow out) leads with rfl | start
    · exact spreads _ held
    · exact ((region_holds start (theirs.closed two inTwo) (spreads _ held)).resolve_left (theirs.outside two inTwo).1).2
  have back : ∀ region ∈ regions', ∃ flow ∈ outs', ∃ first ∈ region, program.target? flow = some first ∧
      Laws.Flow.LeadsTo program flow anchor'.header.id := by
    intro region listed
    obtain ⟨first, starts, inRegion, spreads⟩ := theirs.starts region listed
    obtain ⟨flow, out, leads⟩ := split'.leads first starts
    obtain ⟨element, seated, rfl⟩ := split'.resolved admitted starts
    obtain ⟨feeder, inFeeder, last, ⟨steps, enters⟩⟩ := theirs.feeds region listed
    exact ⟨flow, out, _, inRegion, leads, element, ⟨_, leads, (canonical_of_references admitted).element element seated⟩,
      arrives_spread admitted seated (arrives_step admitted seated
        (arrives_spread admitted seated (.inl rfl) (spreads feeder inFeeder)) steps enters) ring⟩
  obtain ⟨flow, out, first, ⟨inFirst, leads, returns⟩⟩ := back one inOne
  obtain ⟨flow', out', first', ⟨inFirst', leads', returns'⟩⟩ := back two inTwo
  refine split'.once flow out flow' out' (fun same => distinct ?_) returns returns'
  subst same
  cases leads.symm.trans leads'
  exact theirs.apart one inOne two inTwo first inFirst inFirst'

/-! ## The join of a crossing pair -/

/-- A split's block lies on one level and is a `Block` from a `Split`. -/
theorem splitCloses_block {program : Program} (admitted : Kernel.Admission.Flow.references program = [])
    (levelled : Levelled program) {source join : ElementId} {regions : List (List ElementId)}
    (closes : Laws.Flow.SplitCloses program source join regions) :
    ∃ anchor outs firsts, Split program source anchor outs firsts ∧
      Block program anchor.header.id outs false firsts join regions ∧
      ∀ first ∈ firsts, parentAt program first = anchor.header.parent := by
  have firstOf : ∀ {outs : List FlowId} {first : ElementId}, first ∈ outs.filterMap program.target? →
      ∃ flow ∈ outs, program.target? flow = some first := fun inside => List.mem_filterMap.mp inside
  have once : ∀ {anchor : Element} {outs : List FlowId} {firsts : List ElementId} {depth : Nat},
      Laws.Flow.ClosesAt program depth anchor outs false firsts join regions →
        ¬ Laws.Flow.ArrivesTwice program (fun _ => False) anchor := by
    intro anchor outs firsts depth closes
    cases depth with
    | zero => exact closes.elim
    | succ depth =>
      obtain ⟨_, _, _, ⟨_, _, _, ⟨_, _, _, ⟨_, _, _, ⟨_, _, _, ⟨_, _, _, once⟩⟩⟩⟩⟩⟩ := closes
      exact once rfl
  rcases closes with ⟨element, located, forks, ⟨_, closes⟩⟩ | ⟨absent, host, boundary, ⟨attached, _, ⟨_, closes⟩⟩⟩
  · have seated := element?_mem located
    have named := element?_header located
    have steps : ∀ flow ∈ element.outgoing, Laws.Flow.StepsAround program element.header.id flow := fun flow out =>
      .inl (.inl ⟨element, named.symm ▸ located, .inl out⟩)
    refine ⟨element, _, _, ⟨seated, fun first inside => firstOf inside, steps,
      fun flow out => outgoing_of_references admitted located out, fun flow out other out' apart leads leads' => ?_⟩,
      block_of admitted closes, fun first inside => ?_⟩
    · exact once closes (.inr ⟨element, siblings_self ((canonical_of_references admitted).element _ seated),
        .inl ⟨forks, id, flow, out, other, ⟨out', apart, leads, leads'⟩⟩⟩)
    · obtain ⟨flow, out, leads⟩ := firstOf inside
      exact parent_step admitted levelled (named.symm ▸ located) (steps flow out) leads
  · obtain ⟨seated, envelope, has, ⟨inside, named⟩⟩ := boundary?_declared attached
    have located := (canonical_of_references admitted).element host seated
    have steps : ∀ flow ∈ boundary.outgoing, Laws.Flow.StepsAround program host.header.id flow := fun flow out =>
      .inr ⟨host, envelope, boundary, located, has, inside, out⟩
    refine ⟨host, _, _, ⟨seated, fun first inside => firstOf inside, steps,
      fun flow out => boundaryOutgoing_of_references admitted attached out, fun flow out other out' apart leads leads' => ?_⟩,
      block_of admitted closes, fun first inside => ?_⟩
    · exact once closes (.inr ⟨host, siblings_self ((canonical_of_references admitted).element _ seated),
        .inr ⟨envelope, boundary, has, inside, .inr ⟨id, flow, out, other, ⟨out', apart, leads, leads'⟩⟩⟩⟩)
    · obtain ⟨flow, out, leads⟩ := firstOf inside
      exact parent_step admitted levelled located (steps flow out) leads

/-- An entry's block is a `Block` whose first elements are the Scope's entered children. -/
theorem entryCloses_block {program : Program} (admitted : Kernel.Admission.Flow.references program = []) {scope : Element}
    {join : ElementId} {regions : List (List ElementId)} (closes : Laws.Flow.EntryCloses program scope join regions) :
    Block program scope.header.id [] true ((program.enteredChildren scope.header.id).map (·.header.id)) join regions ∧
      ∀ first ∈ (program.enteredChildren scope.header.id).map (·.header.id), ∃ element ∈ program.elements,
        element.header.id = first ∧ element.header.parent = some scope.header.id ∧ Laws.Flow.BegunOnEntry program element := by
  obtain ⟨_, closes⟩ := closes
  refine ⟨block_of admitted closes, fun first inside => ?_⟩
  obtain ⟨child, entered, rfl⟩ := List.mem_map.mp inside
  obtain ⟨child', begun⟩ := enteredChildren_iff.mp entered
  refine ⟨child, mem_children child', rfl, children_parent child', ?_⟩
  unfold Laws.Flow.BegunOnEntry
  rwa [siblings_child child']

/-- A split's block closes at one join. -/
theorem splitCloses_unique {program : Program} (admitted : Kernel.Admission.Flow.references program = [])
    {source join other : ElementId} {regions others : List (List ElementId)}
    (ours : Laws.Flow.SplitCloses program source join regions) (theirs : Laws.Flow.SplitCloses program source other others) :
    other = join := by
  rcases ours with ⟨_, located, _, ⟨_, ours⟩⟩ | ⟨absent, _, _, ⟨attached, _, ⟨_, ours⟩⟩⟩ <;>
    rcases theirs with ⟨_, located', _, ⟨_, theirs⟩⟩ | ⟨absent', _, _, ⟨attached', _, ⟨_, theirs⟩⟩⟩
  · cases located.symm.trans located'
    exact closesAt_unique admitted ours theirs
  · rw [located] at absent'; cases absent'
  · rw [located'] at absent; cases absent
  · cases attached.symm.trans attached'
    exact closesAt_unique admitted ours theirs

/-- **Two blocks that hold two places in distinct regions each close at one join.** -/
theorem shared_unique {program : Program} (admitted : Kernel.Admission.Flow.references program = [])
    (levelled : Levelled program) {join other : ElementId} {regions others : List (List ElementId)}
    (ours : (∃ source, Laws.Flow.SplitCloses program source join regions) ∨
      ∃ scope ∈ program.elements, Laws.Flow.EntryCloses program scope join regions)
    (theirs : (∃ source, Laws.Flow.SplitCloses program source other others) ∨
      ∃ scope ∈ program.elements, Laws.Flow.EntryCloses program scope other others)
    {one two one' two' : List ElementId} (inOne : one ∈ regions) (inTwo : two ∈ regions) (distinct : one ≠ two)
    (inOne' : one' ∈ others) (inTwo' : two' ∈ others) (distinct' : one' ≠ two') {left right : ElementId}
    (atOne : left ∈ one) (atTwo : right ∈ two) (atOne' : left ∈ one') (atTwo' : right ∈ two') : other = join := by
  have mixed : ∀ {source join other : ElementId} {scope : Element} {regions others : List (List ElementId)},
      Laws.Flow.SplitCloses program source join regions → Laws.Flow.EntryCloses program scope other others →
      ∀ {one two one' two' : List ElementId}, one ∈ regions → two ∈ regions → one' ∈ others → two' ∈ others →
      one' ≠ two' → left ∈ one → right ∈ two → left ∈ one' → right ∈ two' → False := by
    intro source join other scope regions others ours theirs one two one' two' inOne inTwo inOne' inTwo' distinct' atOne
      atTwo atOne' atTwo'
    obtain ⟨anchor, outs, firsts, ⟨split, block, _⟩⟩ := splitCloses_block admitted levelled ours
    obtain ⟨entry, entered⟩ := entryCloses_block admitted theirs
    have within : ∀ {region region' : List ElementId} {id : ElementId}, region ∈ regions → region' ∈ others → id ∈ region →
        id ∈ region' → anchor.header.id ∈ region' := by
      intro region region' id inside inside' held held'
      obtain ⟨first, listed, starts, spreads⟩ := entry.starts region' inside'
      obtain ⟨element, seated, rfl, ⟨_, begun⟩⟩ := entered first listed
      rcases entry.back admitted block inside' inside starts ⟨element, seated, rfl⟩ (spreads id held') held with
        start | ⟨found, _⟩
      · rcases block.fresh region inside _ start element ((canonical_of_references admitted).element element seated) with
          ⟨never, _⟩ | never
        · cases never
        · exact absurd begun never
      · exact found
    exact distinct' (entry.apart one' inOne' two' inTwo' _ (within inOne inOne' atOne atOne') (within inTwo inTwo' atTwo atTwo'))
  rcases ours with ⟨source, ours⟩ | ⟨scope, seated, ours⟩ <;> rcases theirs with ⟨source', theirs⟩ | ⟨scope', seated', theirs⟩
  · obtain ⟨anchor, outs, firsts, ⟨split, block, _⟩⟩ := splitCloses_block admitted levelled ours
    obtain ⟨anchor', outs', firsts', ⟨split', block', _⟩⟩ := splitCloses_block admitted levelled theirs
    have same : source = source' → other = join := by rintro rfl; exact splitCloses_unique admitted ours theirs
    rcases split.meets admitted split' block block' inOne inOne' atOne atOne' with first | first | alike
    · rcases split.meets admitted split' block block' inTwo inTwo' atTwo atTwo' with second | second | alike
      · exact absurd (block.apart one inOne two inTwo _ first second) distinct
      · exact (split.loops admitted split' block block' inOne inOne' inTwo' distinct' first second).elim
      · exact same alike
    · rcases split.meets admitted split' block block' inTwo inTwo' atTwo atTwo' with second | second | alike
      · exact (split.loops admitted split' block block' inTwo inTwo' inOne' (Ne.symm distinct') second first).elim
      · exact absurd (block'.apart one' inOne' two' inTwo' _ first second) distinct'
      · exact same alike
    · exact same alike
  · exact (mixed ours theirs inOne inTwo inOne' inTwo' distinct' atOne atTwo atOne' atTwo').elim
  · exact (mixed theirs ours inOne' inTwo' inOne inTwo distinct atOne' atTwo' atOne atTwo).elim
  · obtain ⟨entry, entered⟩ := entryCloses_block admitted ours
    obtain ⟨entry', entered'⟩ := entryCloses_block admitted theirs
    obtain ⟨first, listed, starts, spreads⟩ := entry.starts one inOne
    obtain ⟨first', listed', starts', spreads'⟩ := entry'.starts one' inOne'
    obtain ⟨element, inside, rfl, ⟨parent, _⟩⟩ := entered first listed
    obtain ⟨element', inside', rfl, ⟨parent', _⟩⟩ := entered' first' listed'
    have level := (parent_spread admitted levelled ⟨element, inside, rfl⟩ (spreads _ atOne)).2
    have level' := (parent_spread admitted levelled ⟨element', inside', rfl⟩ (spreads' _ atOne')).2
    have canonical := canonical_of_references admitted
    simp only [parentAt, canonical.element element inside, Option.bind_some, parent] at level
    simp only [parentAt, canonical.element element' inside', Option.bind_some, parent'] at level'
    have same := unique canonical seated' seated (Option.some.inj (level'.symm.trans level))
    subst same
    obtain ⟨_, ours⟩ := ours
    obtain ⟨_, theirs⟩ := theirs
    exact closesAt_unique admitted ours theirs

/-- The elements of a block's regions lie on one level. -/
theorem region_level {program : Program} (admitted : Kernel.Admission.Flow.references program = [])
    (levelled : Levelled program) {join : ElementId} {regions : List (List ElementId)}
    (closes : (∃ source, Laws.Flow.SplitCloses program source join regions) ∨
      ∃ scope ∈ program.elements, Laws.Flow.EntryCloses program scope join regions) :
    ∃ level, ∀ region ∈ regions, ∀ id ∈ region, parentAt program id = level := by
  rcases closes with ⟨source, closes⟩ | ⟨scope, _, closes⟩
  · obtain ⟨anchor, outs, firsts, ⟨split, block, level⟩⟩ := splitCloses_block admitted levelled closes
    refine ⟨anchor.header.parent, fun region inside id held => ?_⟩
    obtain ⟨first, listed, _, spreads⟩ := block.starts region inside
    exact (parent_spread admitted levelled (split.resolved admitted listed) (spreads id held)).2.trans (level first listed)
  · obtain ⟨block, entered⟩ := entryCloses_block admitted closes
    refine ⟨some scope.header.id, fun region inside id held => ?_⟩
    obtain ⟨first, listed, _, spreads⟩ := block.starts region inside
    obtain ⟨element, seated, rfl, ⟨parent, _⟩⟩ := entered first listed
    refine (parent_spread admitted levelled ⟨element, seated, rfl⟩ (spreads id held)).2.trans ?_
    rw [parentAt, (canonical_of_references admitted).element element seated, Option.bind_some, parent]

theorem anchorOf_unique {program : Program} {visit : Laws.Flow.Visit} {anchor other : Element}
    (one : Laws.Flow.AnchorOf program visit anchor) (two : Laws.Flow.AnchorOf program visit other) : anchor = other := by
  cases visit with
  | completes _ => exact one.trans two.symm
  | fires _ =>
    obtain ⟨_, one⟩ := one
    obtain ⟨_, two⟩ := two
    cases one.symm.trans two
    rfl
  | enters _ => exact one.trans two.symm
  | passes _ => exact one.elim
  | released _ => exact one.trans two.symm

/-- **A pair of resumptions crosses the regions of blocks that close at one join.** -/
theorem crossRegion_unique {program : Program} (admitted : Kernel.Admission.Flow.references program = [])
    (chained : ChainsEnd program) (levelled : Levelled program) {left right : Laws.Flow.Visit} {join other : ElementId}
    (ours : Laws.Flow.CrossRegion program left right join) (theirs : Laws.Flow.CrossRegion program left right other) :
    other = join := by
  obtain ⟨regions, ours, i, ⟨j, apart, ⟨one, atOne, x, ⟨heldOne, ⟨anchor, anchors, xAt⟩⟩⟩,
    ⟨two, atTwo, y, ⟨heldTwo, ⟨anchor', anchors', yAt⟩⟩⟩⟩⟩ := ours
  obtain ⟨others, theirs, i', ⟨j', apart', ⟨one', atOne', x', ⟨heldOne', ⟨anchor1, anchors1, xAt'⟩⟩⟩,
    ⟨two', atTwo', y', ⟨heldTwo', ⟨anchor2, anchors2, yAt'⟩⟩⟩⟩⟩ := theirs
  cases anchorOf_unique anchors anchors1
  cases anchorOf_unique anchors' anchors2
  obtain ⟨level, levels⟩ := region_level admitted levelled ours
  obtain ⟨level', levels'⟩ := region_level admitted levelled theirs
  have inOne := List.mem_of_getElem? atOne
  have inTwo := List.mem_of_getElem? atTwo
  have inOne' := List.mem_of_getElem? atOne'
  have inTwo' := List.mem_of_getElem? atTwo'
  have disjoint : ∀ {join : ElementId} {regions : List (List ElementId)},
      ((∃ source, Laws.Flow.SplitCloses program source join regions) ∨
        ∃ scope ∈ program.elements, Laws.Flow.EntryCloses program scope join regions) →
      ∀ {i j : Nat} {one two : List ElementId}, i ≠ j → regions[i]? = some one → regions[j]? = some two →
        ∀ id ∈ one, id ∉ two := by
    intro join regions closes i j one two apart atOne atTwo id held held'
    have pairwise : regions.Pairwise (fun first second => ∀ id ∈ first, id ∉ second) := by
      have of : ∀ {depth : Nat} {anchor : Element} {outs : List FlowId} {entry : Bool} {firsts : List ElementId},
          Laws.Flow.ClosesAt program depth anchor outs entry firsts join regions →
            regions.Pairwise (fun first second => ∀ id ∈ first, id ∉ second) := by
        intro depth anchor outs entry firsts closes
        cases depth with
        | zero => exact closes.elim
        | succ _ =>
          obtain ⟨_, _, _, ⟨_, _, _, ⟨_, _, _, ⟨_, _, _, ⟨_, pairwise, _⟩⟩⟩⟩⟩ := closes
          exact pairwise
      rcases closes with ⟨_, ⟨_, _, _, ⟨_, closes⟩⟩ | ⟨_, _, _, ⟨_, _, ⟨_, closes⟩⟩⟩⟩ | ⟨_, _, ⟨_, closes⟩⟩
      · exact of closes
      · exact of closes
      · exact of closes
    obtain ⟨bound, rfl⟩ := List.getElem?_eq_some_iff.mp atOne
    obtain ⟨bound', rfl⟩ := List.getElem?_eq_some_iff.mp atTwo
    rcases Nat.lt_or_gt_of_ne apart with less | less
    · exact List.pairwise_iff_getElem.mp pairwise _ _ bound bound' less _ held held'
    · exact List.pairwise_iff_getElem.mp pairwise _ _ bound' bound less _ held' held
  have free := disjoint ours apart atOne atTwo
  have free' := disjoint theirs apart' atOne' atTwo'
  obtain ⟨rfl, rfl⟩ := places_meet chained xAt yAt xAt' yAt'
    ((levels one inOne x heldOne).trans (levels two inTwo y heldTwo).symm)
    ((levels' one' inOne' x' heldOne').trans (levels' two' inTwo' y' heldTwo').symm)
    (fun same => free x heldOne (same ▸ heldTwo)) (fun same => free' x' heldOne' (same ▸ heldTwo'))
  exact shared_unique admitted levelled ours theirs inOne inTwo (fun same => free x heldOne (same ▸ heldOne)) inOne' inTwo'
    (fun same => free' x heldOne' (same ▸ heldOne')) heldOne heldTwo heldOne' heldTwo'

/-- **The join admission compares a pair up to is the law's.** -/
theorem parted_join {program : Program} (admitted : Kernel.Admission.Flow.references program = [])
    (chained : ChainsEnd program) (levelled : Levelled program) {left right : Laws.Flow.Visit} {join : Option ElementId}
    {lefts rights : List ElementId} {id : ElementId} (parted : Laws.Flow.Parted program left right join)
    (found : Kernel.Admission.Flow.Level.crossJoin program lefts rights = some id)
    (atLeft : ∀ id ∈ lefts, Laws.Flow.Place program left id) (atRight : ∀ id ∈ rights, Laws.Flow.Place program right id) :
    join = some id := by
  have ours := crossRegion_of found atLeft atRight
  cases join with
  | none => exact absurd ours (parted _)
  | some join => exact congrArg some (crossRegion_unique admitted chained levelled ours parted)

/-! ## A branch that leads nowhere keeps its split open -/

/-- **Every branch of a block leads to its join.** A region larger than what its branch reaches could hold another source
of the join in the branch's place: a split into a Signal catch before the join and an End Event would close there by a
region of unreachable elements, and part a pair of catches that another block's join orders. -/
theorem closesAt_leads {program : Program} (admitted : Kernel.Admission.Flow.references program = []) {depth : Nat}
    {anchor : Element} {outs : List FlowId} {entry : Bool} {firsts : List ElementId} {join : ElementId} {regions : List (List ElementId)}
    (closes : Laws.Flow.ClosesAt program depth anchor outs entry firsts join regions) {first : ElementId}
    (listed : first ∈ firsts) : ∃ source flow, Laws.Flow.Spread program (· ∈ [anchor.header.id, join]) first source ∧
      Laws.Flow.StepsAround program source flow ∧ program.target? flow = some join := by
  cases depth with
  | zero => exact closes.elim
  | succ depth =>
    obtain ⟨_, _, _, ⟨seated, rfl, gateway, ⟨_, _, _, ⟨count, starts, _, ⟨_, _, _, ⟨feedOnce, _⟩⟩⟩⟩⟩⟩ := closes
    obtain ⟨index, bound, rfl⟩ := List.mem_iff_getElem.mp listed
    have inside : index < regions.length := by omega
    have start := (starts (firsts[index], regions[index]) (List.mem_iff_getElem.mpr
      ⟨index, by simp only [List.length_zip]; omega, List.getElem_zip⟩)).2.2.2
    obtain ⟨source, held⟩ := List.exists_mem_of_length_pos
      (Nat.lt_of_lt_of_eq Nat.zero_lt_one (feedOnce _ (List.getElem_mem inside)).symm)
    obtain ⟨fed, within⟩ := List.mem_filter.mp held
    obtain ⟨id, rfl, within⟩ := (Option.any_eq_true _ _).mp within
    obtain ⟨flow, enters, from_⟩ := List.mem_map.mp fed
    exact ⟨id, flow, start id (List.contains_iff_mem.mp within), feeds admitted seated gateway enters from_⟩

/-- A split with a branch into an element that sends no token on begins no block (the second split of
`admission-refusals-flow-joins.test.ts`'s fork behind an unreachable block). -/
theorem deadEnd_open {program : Program} (admitted : Kernel.Admission.Flow.references program = []) {depth : Nat}
    {anchor : Element} {outs : List FlowId} {entry : Bool} {firsts : List ElementId} {join : ElementId} {regions : List (List ElementId)} {first : ElementId} (listed : first ∈ firsts)
    (ends : ∀ flow, ¬ Laws.Flow.StepsAround program first flow) :
    ¬ Laws.Flow.ClosesAt program depth anchor outs entry firsts join regions := by
  intro closes
  obtain ⟨source, flow, reached, ⟨steps, _⟩⟩ := closesAt_leads admitted closes listed
  have only : source = first := by
    clear steps
    induction reached with
    | first _ => rfl
    | step _ steps _ _ ih => exact absurd (ih ▸ steps) (ends _)
  exact ends flow (only ▸ steps)

end Kernel.Laws.Admission.Flow
