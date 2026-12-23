module

public import Kernel.Proofs.Concurrency.Removal

/-! Trial 3: can the removal bridge carry a compensation context that stands at another level than its handler, with
ordinary work's own cases unchanged? `ExposedApart`, the bridge's one use, asks for `MayRemove`, not `Removes`. -/

public section
namespace K5bEdge
open Kernel Kernel.Laws.State Kernel.Laws.Flow Kernel.Proofs.Concurrency.Removal
open Kernel.Laws.IL (ILNested)
open Kernel.Proofs.Concurrency.Bridge (Place)

variable {program : Program}

/-- `thrower` begins compensation and lies in `holder`, or at any depth inside the element `holder` was entered for (a
Cancel End its Transaction's run outlives). -/
structure ThrowsIn (program : Program) (holder : ScopeOccurrence) (thrower : Element) : Prop where
  known : program.element? thrower.header.id = some thrower
  compensates : Compensates program thrower
  unscoped : thrower.scope? = none
  inactive : thrower.activity? = none
  lies : PlacedIn program holder thrower.header.id ∨
    ∃ x, holder.element = some x ∧ Kernel.Laws.Flow.Within program thrower.header.id x

/-- How a scope occurrence came to stand below another. `taker` is evidence the proof carries, not state: the throw whose
run a group's context belongs to, one for the group and every group in it, which outlives the run. `ordinary` is
`EnteredUnder` as it is: it asks that the entered key carries no throw, which a fresh one does not, and nothing of
`holder`. -/
inductive Edge (program : Program) (taker : ScopeOccurrenceId → Option Element) (holder child : ScopeOccurrence) : Prop where
  | ordinary : taker child.id = none → EnteredUnder program holder child → Edge program taker holder child
  | handler {thrower handler : Element} : taker child.id = none → ThrowsIn program holder thrower → child.element = some handler.header.id →
      (program.element? handler.header.id).isSome = true → HandlersOf program thrower handler → Edge program taker holder child
  | taken {thrower : Element} : ThrowsIn program holder thrower → taker child.id = some thrower → Edge program taker holder child
  | member {thrower handler : Element} : taker child.id = none → taker holder.id = some thrower → child.element = some handler.header.id →
      (program.element? handler.header.id).isSome = true → HandlersOf program thrower handler → Edge program taker holder child
  | nested {thrower : Element} : taker holder.id = some thrower → taker child.id = some thrower → Edge program taker holder child

/-- `region` may remove `id`, or `id` is the anchor's own element in a region that leaves the anchor's occurrence. -/
def May (program : Program) (region : Region) (anchor : ScopeOccurrence) (id : ElementId) : Prop :=
  MayRemove program region id ∨ (region.inclusive = false ∧ anchor.element = some id)

/-- `holder` is a group's context whose throw `region` may remove. -/
def Grouped (program : Program) (taker : ScopeOccurrenceId → Option Element) (region : Region) (holder : ScopeOccurrence) : Prop :=
  ∃ thrower, taker holder.id = some thrower ∧ program.element? thrower.header.id = some thrower ∧
    Compensates program thrower ∧ MayRemove program region thrower.header.id

/-- `holder` stands `depth` below a group's context whose throw `region` may remove. -/
def InGroupAt (program : Program) (taker : ScopeOccurrenceId → Option Element) (region : Region) : Nat → ScopeOccurrence → Prop
  | 0, holder => Grouped program taker region holder
  | depth + 1, holder => ∃ up, holder.parent = some up.id ∧ InGroupAt program taker region depth up

/-- `holder` is a group's context whose throw `region` may remove, or was entered below one otherwise than for a member of the
group: where only work the kernel never places there would lie. -/
def InGroup (program : Program) (taker : ScopeOccurrenceId → Option Element) (region : Region) (holder : ScopeOccurrence) : Prop :=
  ∃ depth, InGroupAt program taker region depth holder

theorem InGroup.here {taker : ScopeOccurrenceId → Option Element} {region : Region} {holder : ScopeOccurrence}
    (grouped : Grouped program taker region holder) : InGroup program taker region holder := ⟨0, grouped⟩

theorem InGroup.below {taker : ScopeOccurrenceId → Option Element} {region : Region} {holder child : ScopeOccurrence}
    (inside : InGroup program taker region holder) (linked : child.parent = some holder.id) :
    InGroup program taker region child :=
  let ⟨depth, at_⟩ := inside; ⟨depth + 1, holder, linked, at_⟩

/-- What a removal below `anchor` may reach in `holder`: any work that may lie there, or `holder` lies in a group whose
throw the region may remove. -/
def Reached (program : Program) (taker : ScopeOccurrenceId → Option Element) (region : Region)
    (anchor holder : ScopeOccurrence) : Prop :=
  (taker holder.id = none ∧ ∀ id, LiesIn program holder id → (program.element? id).isSome = true → May program region anchor id) ∨
    Grouped program taker region holder ∨ InGroup program taker region holder

theorem may_child (il : ILNested program) {region : Region} {x id : ElementId} {element : Element}
    (found : program.element? id = some element) (parent : element.header.parent = some x)
    (may : MayRemove program region x) : MayRemove program region id := by
  cases may with
  | removes removes => exact .removes (removes_child il found parent removes)
  | begun member compensates handles thrower _ at_ =>
    refine .begun member compensates handles thrower found (.inr ?_)
    rcases at_ with same | within
    · exact same ▸ .parent found parent
    · exact .trans (.parent found parent) within
  | called here process member calls call =>
    exact .called found (by rw [il.processes id element x _ found parent here]; exact process) member calls call

/-- What lies one level inside work the region may remove, or inside the anchor's own element, the region may remove. -/
theorem may_inside (il : ILNested program) {region : Region} {anchor : ScopeOccurrence}
    (anchors : Anchors program region anchor) {x id : ElementId} {element : Element}
    (found : program.element? id = some element) (parent : element.header.parent = some x)
    (may : May program region anchor x) : MayRemove program region id := by
  rcases may with may | ⟨_, named⟩
  · exact may_child il found parent may
  · cases anchors with
    | root rooted namedRoot rootFound _ =>
      rw [named] at namedRoot; cases namedRoot
      exact .removes (.inside rooted found rootFound (.parent found parent))
    | level _ _ _ _ calls =>
      cases calls _ named with
      | intro call activity _ _ =>
        obtain ⟨scope, scopeFound, scopeOk⟩ := il.parentsScoped element (Laws.IL.element?_mem found) _ parent
        exact (not_scope_of_activity il call activity scopeFound scopeOk).elim

theorem may_placed (il : ILNested program) {region : Region} {anchor holder : ScopeOccurrence}
    (anchors : Anchors program region anchor)
    (covers : ∀ id, LiesIn program holder id → (program.element? id).isSome = true → May program region anchor id)
    {id : ElementId} (placed : PlacedIn program holder id) (known : (program.element? id).isSome = true) :
    May program region anchor id := by
  cases placed with
  | lies lies => exact covers id lies known
  | below parent lies =>
    obtain ⟨element, here⟩ := Option.isSome_iff_exists.mp known
    rw [ilParent_of_element here] at parent
    obtain ⟨scope, scopeFound, _⟩ := il.parentsScoped element (Laws.IL.element?_mem here) _ parent
    exact .inl (may_inside il anchors here parent (covers _ lies (by rw [scopeFound]; rfl)))

/-- A region that may remove what a scope occurrence was entered for may remove all work that may lie in it. -/
theorem may_entered (il : ILNested program) {region : Region} {anchor child : ScopeOccurrence}
    (anchors : Anchors program region anchor) {x : ElementId} (named : child.element = some x)
    (outer : May program region anchor x) :
    ∀ id, LiesIn program child id → (program.element? id).isSome = true → May program region anchor id := by
  intro id lies known
  obtain ⟨element, here⟩ := Option.isSome_iff_exists.mp known
  cases lies with
  | root none_ _ _ => rw [named] at none_; cases none_
  | top none_ _ => rw [named] at none_; cases none_
  | inside named' parent =>
    rw [named] at named'; cases named'
    rw [ilParent_of_element here] at parent
    exact .inl (may_inside il anchors here parent outer)
  | self self _ => rw [named] at self; cases self; exact outer
  | called _ named' found activity works bound_mem at_ =>
    obtain ⟨_, processOf, same⟩ := process_at here at_
    rw [named] at named'; cases named'
    rcases outer with may | ⟨inclusive, anchored⟩
    · exact .inl (.called here processOf (Laws.IL.element?_mem found) (calls_of activity works bound_mem same)
        (by rw [Laws.IL.element?_header found]; exact may))
    · cases anchors with
      | root _ namedRoot rootFound scopeOk =>
        rw [anchored] at namedRoot; cases namedRoot
        exact (not_scope_of_activity il found activity rootFound (scopeOk inclusive)).elim
      | level rooted _ sourced _ calls =>
        exact .inl (.removes (levelOf_call rooted sourced (calls _ anchored) found activity works bound_mem same here processOf))

/-- Work at any depth inside `x` is reached where every direct child of `x` is. -/
theorem may_deep (il : ILNested program) {region : Region} {anchor : ScopeOccurrence}
    (anchors : Anchors program region anchor) {inner x : ElementId} (within : Kernel.Laws.Flow.Within program inner x) :
    (∀ id element, program.element? id = some element → element.header.parent = some x → May program region anchor id) →
      May program region anchor inner := by
  induction within with
  | parent found parent => exact fun children => children _ _ found parent
  | trans _ _ below above =>
    intro children
    exact below (fun id element found parent => Or.inl (may_inside il anchors found parent (above children)))

/-- The region may remove a throw that lies in work it reaches: a throw is no Scope and no Call, so never the anchor's own
element. -/
theorem may_thrower (il : ILNested program) {region : Region} {anchor holder : ScopeOccurrence}
    (anchors : Anchors program region anchor)
    (covers : ∀ id, LiesIn program holder id → (program.element? id).isSome = true → May program region anchor id)
    {thrower : Element} (throws : ThrowsIn program holder thrower) : MayRemove program region thrower.header.id := by
  have may : May program region anchor thrower.header.id := by
    rcases throws.lies with placed | ⟨x, named, within⟩
    · exact may_placed il anchors covers placed (by rw [throws.known]; rfl)
    · exact may_deep il anchors within fun id element found parent =>
        covers id (.inside named (by rw [ilParent_of_element found]; exact parent)) (by rw [found]; rfl)
  rcases may with may | ⟨inclusive, named⟩
  · exact may
  · cases anchors with
    | root _ namedRoot rootFound scopeOk =>
      rw [named] at namedRoot; cases namedRoot
      rw [throws.known] at rootFound; cases rootFound
      have scope := scopeOk inclusive
      rw [throws.unscoped] at scope; cases scope
    | level _ _ _ _ calls =>
      cases calls _ named with
      | intro call activity _ _ =>
        rw [throws.known] at call; cases call
        rw [throws.inactive] at activity; cases activity

theorem reached_child (il : ILNested program) {taker : ScopeOccurrenceId → Option Element} {region : Region}
    {anchor holder child : ScopeOccurrence} (anchors : Anchors program region anchor)
    (linked : child.parent = some holder.id) (reached : Reached program taker region anchor holder)
    (edge : Edge program taker holder child) : Reached program taker region anchor child := by
  have begun : ∀ {thrower handler : Element}, program.element? thrower.header.id = some thrower → Compensates program thrower →
      MayRemove program region thrower.header.id → HandlersOf program thrower handler → taker child.id = none →
      child.element = some handler.header.id → (program.element? handler.header.id).isSome = true →
      Reached program taker region anchor child := by
    intro thrower handler known compensates may handles none_ named isKnown
    obtain ⟨element, found⟩ := Option.isSome_iff_exists.mp isKnown
    exact .inl ⟨none_, may_entered il anchors named
      (.inl (.begun (Laws.IL.element?_mem known) compensates handles may found (.inl rfl)))⟩
  rcases reached with ⟨plain, covers⟩ | grouped | inside
  · cases edge with
    | ordinary none_ enters =>
      cases enters with
      | intro namedChild placed =>
        exact .inl ⟨none_, fun id lies known => may_entered il anchors namedChild
          (may_placed il anchors covers placed (entered_known il namedChild lies known)) id lies known⟩
    | handler none_ throws namedChild knownChild handles =>
      exact begun throws.known throws.compensates (may_thrower il anchors covers throws) handles none_ namedChild knownChild
    | taken throws named =>
      exact .inr (.inl ⟨_, named, throws.known, throws.compensates, may_thrower il anchors covers throws⟩)
    | member _ named => rw [plain] at named; cases named
    | nested named => rw [plain] at named; cases named
  · have below : Reached program taker region anchor child := .inr (.inr (.below (.here grouped) linked))
    obtain ⟨thrower, label, known, compensates, may⟩ := grouped
    cases edge with
    | ordinary => exact below
    | handler => exact below
    | taken => exact below
    | member none_ named namedChild knownChild handles =>
      rw [label] at named; cases named
      exact begun known compensates may handles none_ namedChild knownChild
    | nested named namedChild => rw [label] at named; cases named; exact .inr (.inl ⟨_, namedChild, known, compensates, may⟩)
  · exact .inr (.inr (.below inside linked))

/-- Every scope occurrence below another came to stand there by an `Edge`. -/
def Edged (program : Program) (taker : ScopeOccurrenceId → Option Element) (s : State) : Prop :=
  ∀ child ∈ s.scopes, ∀ holder ∈ s.scopes, child.parent = some holder.id → Edge program taker holder child

theorem reached_within (il : ILNested program) {s : State} {taker : ScopeOccurrenceId → Option Element}
    (edged : Edged program taker s) (distinct : Distinct s) {region : Region} {anchor : ScopeOccurrence}
    (member : anchor ∈ s.scopes) (anchors : Anchors program region anchor) (plain : taker anchor.id = none)
    {inner outer : ScopeOccurrenceId} (within : Laws.State.Within s inner outer) (at_ : outer = anchor.id) :
    ∀ holder ∈ s.scopes, holder.id = inner → Reached program taker region anchor holder := by
  induction within with
  | refl scope =>
    intro holder held same
    have := scope_unique distinct held member (same.trans at_)
    subst this
    exact .inl ⟨plain, fun id lies known => (covered_anchor il anchors id lies known).imp .removes (fun own => own)⟩
  | parent child parent outer _ link upWithin ih =>
    intro holder held same
    obtain ⟨up, upHeld, upId⟩ := within_held upWithin member at_
    have linked : holder.parent = some up.id := by
      simp only [ScopeOccurrence.parent] at link ⊢
      rw [same, upId]; exact link
    exact reached_child il anchors linked (ih at_ up upHeld upId) (edged holder held up upHeld linked)

/-- `RunRemoves` with the anchor it names no group's context, a fact of that one anchor and not of every scope occurrence
that looks like it. -/
def PlainRemoves (program : Program) (taker : ScopeOccurrenceId → Option Element) (s : State) (region : Region)
    (removed : Place → Prop) : Prop :=
  region.everything = true ∨ ∀ place, removed place → (region.inclusive = true ∧ region.root = some place.element) ∨
    ∃ anchor, AnchoredAt program s region place anchor ∧ taker anchor.id = none

/-- **The bridge over compensation contexts**: a removal a region bounds at run time reaches work only of an element the
region may remove, or work below a group's context whose throw the region may remove. It does not ask that a group's
context holds no work. -/
theorem mayRemove_of_run (il : ILNested program) {s : State} {taker : ScopeOccurrenceId → Option Element}
    (edged : Edged program taker s) (distinct : Distinct s) {region : Region} {removed : Place → Prop}
    (bounded : PlainRemoves program taker s region removed) {place : Place} {holder : ScopeOccurrence}
    (held : holder ∈ s.scopes) (at_ : holder.id = place.scope) (placed : PlacedIn program holder place.element)
    (known : (program.element? place.element).isSome = true) (reached : removed place) :
    MayRemove program region place.element ∨ InGroup program taker region holder := by
  rcases bounded with everything | within
  · exact .inl (.removes (.everything everything))
  obtain ⟨element, here⟩ := Option.isSome_iff_exists.mp known
  rcases within place reached with ⟨inclusive, rooted⟩ | ⟨anchor, anchored, plain⟩
  · exact .inl (.removes (.host rooted inclusive here))
  rcases reached_within il edged distinct anchored.member anchored.anchors plain anchored.within rfl holder held at_ with
    ⟨_, covers⟩ | grouped | inside
  · rcases may_placed il anchored.anchors covers placed known with may | ⟨inclusive, named⟩
    · exact .inl may
    · rw [anchored.own named] at inclusive; cases inclusive
  · exact .inr (.here grouped)
  · exact .inr inside

/-- The second case names one element the region may remove: the group's throw. -/
theorem InGroup.thrower {taker : ScopeOccurrenceId → Option Element} {region : Region} {holder : ScopeOccurrence}
    (inside : InGroup program taker region holder) :
    ∃ thrower ∈ program.elements, Compensates program thrower ∧ MayRemove program region thrower.header.id := by
  obtain ⟨depth, at_⟩ := inside
  induction depth generalizing holder with
  | zero => obtain ⟨_, _, known, compensates, may⟩ := at_; exact ⟨_, Laws.IL.element?_mem known, compensates, may⟩
  | succ depth ih => obtain ⟨_, _, up⟩ := at_; exact ih up

/-- No program without a compensating element has the second case. -/
theorem not_inGroup {taker : ScopeOccurrenceId → Option Element} {region : Region} {holder : ScopeOccurrence}
    (none_ : ∀ element ∈ program.elements, ¬ Compensates program element) : ¬ InGroup program taker region holder :=
  fun inside => let ⟨_, member, compensates, _⟩ := inside.thrower; none_ _ member compensates

/-- A state whose scope occurrences nest as they do today, no group standing, needs nothing new. -/
theorem edged_of_nested {s : State} (nested : NestedKey program s) : Edged program (fun _ => none) s :=
  fun child inside holder held link => .ordinary rfl (nested child inside holder held link)

end K5bEdge

#print axioms K5bEdge.mayRemove_of_run
#print axioms K5bEdge.InGroup.thrower
