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

/-- A run of `thrower` may take a record of the subject `id`: `HandlersOf`'s reach, of the subject alone. -/
def Carries (program : Program) (thrower : Element) (id : ElementId) : Prop :=
  ∃ subject, program.element? id = some subject ∧
    ((∃ level held seen, HandlerLevel program thrower level held ∧ TakenFrom program thrower level seen ∧
        HandedUp program seen subject.header.parent) ∨
      (ExitCompensates program thrower ∧ ∃ scope, Ancestor program thrower scope ∧
        HandedUp program (some scope.header.id) subject.header.parent))

/-- `thrower` begins compensation and lies in `holder`, or at any depth inside the element `holder` was entered for (a
Cancel End its Transaction's run outlives). -/
structure ThrowsIn (program : Program) (holder : ScopeOccurrence) (thrower : Element) : Prop where
  known : program.element? thrower.header.id = some thrower
  compensates : Compensates program thrower
  unscoped : thrower.scope? = none
  inactive : thrower.activity? = none
  lies : PlacedIn program holder thrower.header.id ∨
    ∃ x, holder.element = some x ∧ Kernel.Laws.Flow.Within program thrower.header.id x

/-- How a scope occurrence came to stand below another; `group` marks the context of a group, which holds its members'
contexts and no work. `ordinary` is `EnteredUnder` as it is. -/
inductive Edge (program : Program) (group : ScopeOccurrenceId → Prop) (holder child : ScopeOccurrence) : Prop where
  | ordinary : ¬ group holder.id → ¬ group child.id → EnteredUnder program holder child → Edge program group holder child
  | handler {thrower handler : Element} : ¬ group holder.id → ¬ group child.id → ThrowsIn program holder thrower →
      child.element = some handler.header.id → (program.element? handler.header.id).isSome = true →
      HandlersOf program thrower handler → Edge program group holder child
  | taken {thrower : Element} {subject : ElementId} : ¬ group holder.id → group child.id → ThrowsIn program holder thrower →
      child.element = some subject → Carries program thrower subject → Edge program group holder child
  | member {subject : ElementId} {handler : Element} : group holder.id → ¬ group child.id → holder.element = some subject →
      child.element = some handler.header.id → (program.element? handler.header.id).isSome = true →
      (∀ thrower, Carries program thrower subject → HandlersOf program thrower handler) → Edge program group holder child
  | nested {subject inner : ElementId} : group holder.id → group child.id → holder.element = some subject →
      child.element = some inner → (∀ thrower, Carries program thrower subject → Carries program thrower inner) →
      Edge program group holder child

/-- `region` may remove `id`, or `id` is the anchor's own element in a region that leaves the anchor's occurrence. -/
def May (program : Program) (region : Region) (anchor : ScopeOccurrence) (id : ElementId) : Prop :=
  MayRemove program region id ∨ (region.inclusive = false ∧ anchor.element = some id)

/-- What a removal below `anchor` may reach in `holder`: any work that may lie there; in a group's context, nothing but
members of a run whose throw the region may remove. -/
def Reached (program : Program) (group : ScopeOccurrenceId → Prop) (region : Region) (anchor holder : ScopeOccurrence) : Prop :=
  (¬ group holder.id ∧ ∀ id, LiesIn program holder id → (program.element? id).isSome = true → May program region anchor id) ∨
    (group holder.id ∧ ∃ thrower subject, holder.element = some subject ∧ program.element? thrower.header.id = some thrower ∧
      Compensates program thrower ∧ Carries program thrower subject ∧ MayRemove program region thrower.header.id)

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
        obtain ⟨scope, scopeFound, scopeOk⟩ := il.parentsScoped id element _ found parent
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
    obtain ⟨scope, scopeFound, _⟩ := il.parentsScoped _ element _ here parent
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
  | self self => rw [named] at self; cases self; exact outer
  | called _ named' found activity works here' processOf bound_mem same =>
    rw [named] at named'; cases named'
    rcases outer with may | ⟨inclusive, anchored⟩
    · exact .inl (.called here' processOf (Laws.IL.element?_mem found) (calls_of activity works bound_mem same)
        (by rw [Laws.IL.element?_header found]; exact may))
    · cases anchors with
      | root _ namedRoot rootFound scopeOk =>
        rw [anchored] at namedRoot; cases namedRoot
        exact (not_scope_of_activity il found activity rootFound (scopeOk inclusive)).elim
      | level rooted _ sourced _ calls =>
        exact .inl (.removes (levelOf_call rooted sourced (calls _ anchored) found activity works bound_mem same here' processOf))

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

theorem reached_child (il : ILNested program) {group : ScopeOccurrenceId → Prop} {region : Region}
    {anchor holder child : ScopeOccurrence} (anchors : Anchors program region anchor)
    (reached : Reached program group region anchor holder) (edge : Edge program group holder child) :
    Reached program group region anchor child := by
  have begins : ∀ {thrower handler : Element}, program.element? thrower.header.id = some thrower →
      Compensates program thrower → HandlersOf program thrower handler → MayRemove program region thrower.header.id →
      (program.element? handler.header.id).isSome = true → May program region anchor handler.header.id := by
    intro thrower handler known compensates handles may isKnown
    obtain ⟨element, found⟩ := Option.isSome_iff_exists.mp isKnown
    exact .inl (.begun (Laws.IL.element?_mem known) compensates handles may found (.inl rfl))
  rcases reached with ⟨bare, covers⟩ | ⟨isGroup, thrower, subject, named, known, compensates, carries, may⟩
  · cases edge with
    | ordinary _ plain enters =>
      cases enters with
      | intro namedChild knownChild placed =>
        exact .inl ⟨plain, may_entered il anchors namedChild (may_placed il anchors covers placed knownChild)⟩
    | handler _ plain throws namedChild knownChild handles =>
      exact .inl ⟨plain, may_entered il anchors namedChild
        (begins throws.known throws.compensates handles (may_thrower il anchors covers throws) knownChild)⟩
    | taken _ isGroup throws namedChild carries =>
      exact .inr ⟨isGroup, _, _, namedChild, throws.known, throws.compensates, carries, may_thrower il anchors covers throws⟩
    | member isGroup => exact (bare isGroup).elim
    | nested isGroup => exact (bare isGroup).elim
  · cases edge with
    | ordinary bare => exact (bare isGroup).elim
    | handler bare => exact (bare isGroup).elim
    | taken bare => exact (bare isGroup).elim
    | member _ plain named' namedChild knownChild all =>
      rw [named] at named'; cases named'
      exact .inl ⟨plain, may_entered il anchors namedChild (begins known compensates (all _ carries) may knownChild)⟩
    | nested _ inner named' namedChild all =>
      rw [named] at named'; cases named'
      exact .inr ⟨inner, _, _, namedChild, known, compensates, all _ carries, may⟩

/-- Every scope occurrence below another came to stand there by an `Edge`. -/
def Edged (program : Program) (group : ScopeOccurrenceId → Prop) (s : State) : Prop :=
  ∀ child ∈ s.scopes, ∀ holder ∈ s.scopes, child.parent = some holder.id → Edge program group holder child

theorem reached_within (il : ILNested program) {s : State} {group : ScopeOccurrenceId → Prop} (edged : Edged program group s)
    (distinct : Distinct s) {region : Region} {anchor : ScopeOccurrence} (member : anchor ∈ s.scopes)
    (anchors : Anchors program region anchor) (plain : ¬ group anchor.id) {inner outer : ScopeOccurrenceId}
    (within : Laws.State.Within s inner outer) (at_ : outer = anchor.id) :
    ∀ holder ∈ s.scopes, holder.id = inner → Reached program group region anchor holder := by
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
    exact reached_child il anchors (ih at_ up upHeld upId) (edged holder held up upHeld linked)

/-- **The bridge `ExposedApart` needs, compensation contexts included**: a removal a region bounds at run time reaches work
only of an element the region may remove. Three facts are asked beyond `removes_of_run`: the edges, that no work lies in a
group's context, and that no removal is anchored at one. -/
theorem mayRemove_of_run (il : ILNested program) {s : State} {group : ScopeOccurrenceId → Prop} (edged : Edged program group s)
    (distinct : Distinct s) {region : Region} {removed : Place → Prop} (bounded : RunRemoves program s region removed)
    (apart : ∀ place anchor, AnchoredAt program s region place anchor → ¬ group anchor.id)
    {place : Place} {holder : ScopeOccurrence} (held : holder ∈ s.scopes) (at_ : holder.id = place.scope)
    (idle : ¬ group holder.id) (placed : PlacedIn program holder place.element)
    (known : (program.element? place.element).isSome = true) (reached : removed place) :
    MayRemove program region place.element := by
  rcases bounded with everything | within
  · exact .removes (.everything everything)
  obtain ⟨element, here⟩ := Option.isSome_iff_exists.mp known
  rcases within place reached with ⟨inclusive, rooted⟩ | ⟨anchor, anchored⟩
  · exact .removes (.host rooted inclusive here)
  rcases reached_within il edged distinct anchored.member anchored.anchors (apart place anchor anchored) anchored.within rfl
    holder held at_ with ⟨_, covers⟩ | ⟨isGroup, _⟩
  · rcases may_placed il anchored.anchors covers placed known with may | ⟨inclusive, named⟩
    · exact may
    · rw [anchored.own named] at inclusive; cases inclusive
  · exact (idle isGroup).elim

/-- A state whose scope occurrences nest as they do today, no group standing, needs nothing new. -/
theorem edged_of_nested {s : State} (nested : NestedKey program s) : Edged program (fun _ => False) s :=
  fun child inside holder held link => .ordinary id id (nested child inside holder held link)

end K5bEdge

#print axioms K5bEdge.mayRemove_of_run
