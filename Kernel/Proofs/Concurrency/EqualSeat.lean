module

public import Kernel.Proofs.Concurrency.Removal
public import Kernel.Laws.Step.Kinds

/-! # Spike: where work lies, a compensation handler's below its throw included

`Laws.State.NestedKey` is false of a reached state: a compensation handler's context stands below the scope occurrence its
throw lies in, which the handler's own element need not lie in (a throw in an Event Sub-Process). Here every scope
occurrence carries how it was entered (`Chain`): for an element whose work lies in its parent's, for a handler a throw
below its parent may begin (`Laws.Flow.HandlersOf`), or as the context of a group that throw begins, which holds nothing but
further contexts of it. What a removal reaches is then what `Laws.Flow.MayRemove` says, whose `begun` is the same throw. -/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Seat

open Kernel Kernel.Laws.Flow Kernel.Laws.State Kernel.Proofs.Concurrency.Bridge
open Kernel.Laws.IL (ILNested)
open Kernel.Proofs.Concurrency.Removal (Anchors)

/-- The element `id` names, or the host of the boundary it names: what `ilParent` reads the parent of. -/
def Owner (program : Program) (id : ElementId) (element : Element) : Prop :=
  program.element? id = some element ∨ (program.element? id = none ∧ ∃ boundary, program.boundary? id = some (element, boundary))

theorem Owner.of_element {program : Program} {id : ElementId} {owner element : Element} (owns : Owner program id owner)
    (found : program.element? id = some element) : owner = element := by
  rcases owns with own | ⟨none_, _⟩
  · rw [found] at own; exact (Option.some.inj own).symm
  · rw [found] at none_; cases none_

/-- Work of `id` lies at the level `holder` opens: the root process's, its element's interior, or the level of the process
its Call binds. -/
inductive Interior (program : Program) (holder : ScopeOccurrence) (id : ElementId) : Prop where
  | root : holder.element = none → ilParent program id = none →
      (∀ element, Owner program id element → program.processOf element.header = none) → Interior program holder id
  | top : holder.element = none → (∃ element ∈ program.children none, element.header.id = id) → Interior program holder id
  | inside {x : ElementId} : holder.element = some x → ilParent program id = some x → Interior program holder id
  | called {call : ElementId} {callElement element : Element} {header : Header} {payload : ActivityPayload}
      {work : CallWork} {process bound : CalledProcess} : holder.calledInstance.isSome = true →
      holder.element = some call → program.element? call = some callElement →
      callElement.activity? = some (header, payload) → payload.work.call? = some work →
      Owner program id element → program.processOf element.header = some process →
      bound ∈ program.calledProcessFor program.options.calledElementResolution
        (program.callerDeployment callElement.header) work →
      bound.definition = process.definition → ilParent program id = none → Interior program holder id

/-- Where work of `id` lies in `holder`: at the level it opens; of the holder's own element, a Multi-Instance instance or a
compensation handler; or the start of an Event Sub-Process of that level, reserved there until it fires (DC26). -/
inductive Seat (program : Program) (holder : ScopeOccurrence) (id : ElementId) : Prop where
  | interior : Interior program holder id → Seat program holder id
  | own : holder.element = some id → Seat program holder id
  | below {sub : ElementId} {scope : Element} : ilParent program id = some sub → program.element? sub = some scope →
      EventSubProcess scope → Interior program holder sub → Seat program holder id

/-- `thrower`, a Compensation throw or Cancel End, has thrown in `holder`, entered as `under` says: it lies there, directly or
in the Scope `holder` runs, or `holder` is the context of a group it began. -/
inductive Throwing (program : Program) (holder : ScopeOccurrence) : Option ElementId → Element → Prop where
  | here {thrower : Element} : program.element? thrower.header.id = some thrower → Compensates thrower →
      (Seat program holder thrower.header.id ∨ ∃ x, holder.element = some x ∧ Within program thrower.header.id x) →
      Throwing program holder none thrower
  | group {thrower : Element} : program.element? thrower.header.id = some thrower → Compensates thrower →
      Throwing program holder (some thrower.header.id) thrower

theorem Throwing.known {program : Program} {holder : ScopeOccurrence} {under : Option ElementId} {thrower : Element}
    (throws : Throwing program holder under thrower) : program.element? thrower.header.id = some thrower ∧ Compensates thrower := by
  cases throws with
  | here found compensates => exact ⟨found, compensates⟩
  | group found compensates => exact ⟨found, compensates⟩

/-- How the scope occurrence was entered: `none` for one that runs work of its element, `some thrower` for the context of a
group the Compensation throw `thrower` began, in which no work lies. -/
inductive Chain (program : Program) (s : State) : ScopeOccurrence → Option ElementId → Prop where
  | root {x : ScopeOccurrence} : x.parent = none → x.element = none → Chain program s x none
  | entered {up x : ScopeOccurrence} {id : ElementId} : up ∈ s.scopes → x.parent = some up.id → x.element = some id →
      (program.element? id).isSome = true → Chain program s up none → Seat program up id →
      (x.occurrence.isSome = true ∨ up.element = some id) → Chain program s x none
  | handler {up x : ScopeOccurrence} {under : Option ElementId} {thrower handler : Element} : up ∈ s.scopes →
      x.parent = some up.id → x.element = some handler.header.id → program.element? handler.header.id = some handler →
      x.occurrence = none → Chain program s up under → Throwing program up under thrower → HandlersOf program thrower handler → Chain program s x none
  | group {up x : ScopeOccurrence} {under : Option ElementId} {thrower subject : Element} : up ∈ s.scopes →
      x.parent = some up.id → x.element = some subject.header.id → program.element? subject.header.id = some subject →
      ¬ Handler subject → x.occurrence = none → (under = none → up.element ≠ some subject.header.id) →
      Chain program s up under → Throwing program up under thrower → Chain program s x (some thrower.header.id)

/-- A scope occurrence that runs its element's work is the context of no group. -/
theorem Chain.exclusive {program : Program} {s : State} (distinct : Distinct s) {x : ScopeOccurrence} {under : Option ElementId}
    (one : Chain program s x under) : ∀ {thrower}, Chain program s x (some thrower) → under ≠ none := by
  induction one with
  | root top _ =>
    intro _ two
    cases two with
    | group _ link => rw [top] at link; cases link
  | @entered up x id inside link named _ _ _ owned ih =>
    intro thrower two _
    cases two with
    | @group up' _ under _ subject inside' link' named' _ _ bare apart chained _ =>
      have same : up' = up := scope_unique distinct inside' inside (Option.some.inj (link'.symm.trans link))
      subst same
      have ids : id = subject.header.id := Option.some.inj (named.symm.trans named')
      rcases owned with standing | self
      · rw [bare] at standing; cases standing
      · cases under with
        | none => exact apart rfl (ids ▸ self)
        | some other => exact ih chained rfl
  | handler _ _ named found _ _ _ begins _ =>
    intro _ two _
    cases two with
    | group _ _ named' found' plain =>
      have ids := Option.some.inj (named.symm.trans named')
      rw [ids, found'] at found
      cases found
      exact plain begins.1
  | group => intro _ _ none_; cases none_

/-- A chain reads only the scope occurrences above: it stands in every state that keeps them. -/
theorem Chain.sub {program : Program} {s t : State} (distinct : Distinct s) (fewer : ∀ x ∈ t.scopes, x ∈ s.scopes) (rooted : Rooted t)
    {x : ScopeOccurrence} {under : Option ElementId} (chain : Chain program s x under) : x ∈ t.scopes → Chain program t x under := by
  have above : ∀ {up x : ScopeOccurrence}, up ∈ s.scopes → x.parent = some up.id → x ∈ t.scopes → up ∈ t.scopes :=
    fun inside link member => by
      obtain ⟨up', inside', same⟩ := List.mem_map.mp (parent_mem rooted member link)
      exact scope_unique distinct (fewer _ inside') inside same ▸ inside'
  induction chain with
  | root top bare => exact fun _ => .root top bare
  | entered inside link named known _ seat owned ih =>
    exact fun member => .entered (above inside link member) link named known (ih (above inside link member)) seat owned
  | handler inside link named found bare _ throws begins ih =>
    exact fun member => .handler (above inside link member) link named found bare (ih (above inside link member)) throws begins
  | group inside link named found plain bare apart _ throws ih =>
    exact fun member => .group (above inside link member) link named found plain bare apart (ih (above inside link member)) throws

/-! ## What a removal reaches -/

theorem mayRemove_child {program : Program} (il : ILNested program) {region : Region} {x id : ElementId} {element : Element}
    (found : program.element? id = some element) (parent : element.header.parent = some x) (removes : MayRemove program region x) :
    MayRemove program region id := by
  cases removes with
  | removes removes => exact .removes (Removal.removes_child il found parent removes)
  | begun member compensates handlers thrown here lies =>
    refine .begun member compensates handlers thrown found (.inr ?_)
    rcases lies with rfl | within
    · exact .parent found parent
    · exact .trans (.parent found parent) within
  | called here process member calls call =>
    exact .called found (by rw [il.processes id element x _ found parent here]; exact process) member calls call

theorem mayRemove_within {program : Program} (il : ILNested program) {region : Region} {id x : ElementId} (within : Within program id x) :
    MayRemove program region x → MayRemove program region id := by
  induction within with
  | parent found up => exact mayRemove_child il found up
  | trans _ _ inner outer => exact fun removes => inner (outer removes)

/-- The region may remove `id`, or `id` is the anchor's own element in a region that leaves the anchor's occurrence. -/
def Reached (program : Program) (region : Region) (anchor : ScopeOccurrence) (id : ElementId) : Prop :=
  MayRemove program region id ∨ (region.inclusive = false ∧ anchor.element = some id)

/-- Every element whose work lies at the level `holder` opens, and the holder's own, is reached. -/
def Covers (program : Program) (region : Region) (anchor holder : ScopeOccurrence) : Prop :=
  ∀ id, (Interior program holder id ∨ holder.element = some id) → (program.element? id).isSome = true → Reached program region anchor id

/-- What lies inside a reached element is reached. -/
theorem reached_child {program : Program} (il : ILNested program) {region : Region} {anchor : ScopeOccurrence}
    (anchors : Anchors program region anchor) {x id : ElementId} {element : Element} (found : program.element? id = some element)
    (parent : element.header.parent = some x) (reached : Reached program region anchor x) : MayRemove program region id := by
  rcases reached with removes | ⟨_, named⟩
  · exact mayRemove_child il found parent removes
  · cases anchors with
    | root rooted namedRoot rootFound _ =>
      rw [named] at namedRoot
      cases namedRoot
      exact .removes (.inside rooted found rootFound (.parent found parent))
    | level _ _ _ _ calls =>
      cases calls _ named with
      | intro callFound activity _ _ =>
        obtain ⟨scope, scopeFound, scopeOk⟩ := il.parentsScoped id element _ found parent
        exact (Removal.not_scope_of_activity il callFound activity scopeFound scopeOk).elim

theorem reached_within {program : Program} (il : ILNested program) {region : Region} {anchor : ScopeOccurrence}
    (anchors : Anchors program region anchor) {id x : ElementId} (within : Within program id x) :
    Reached program region anchor x → MayRemove program region id := by
  induction within with
  | parent found up => exact reached_child il anchors found up
  | trans _ _ inner outer => exact fun reached => inner (.inl (outer reached))

/-- What has its seat in a covered scope occurrence is reached. -/
theorem covers_seat {program : Program} (il : ILNested program) {region : Region} {anchor holder : ScopeOccurrence}
    (anchors : Anchors program region anchor) (covers : Covers program region anchor holder) {id : ElementId}
    (seat : Seat program holder id) (known : (program.element? id).isSome = true) : Reached program region anchor id := by
  cases seat with
  | interior lies => exact covers id (.inl lies) known
  | own named => exact covers id (.inr named) known
  | below parent found _ lies =>
    obtain ⟨element, here⟩ := Option.isSome_iff_exists.mp known
    rw [ilParent_of_element here] at parent
    exact .inl (reached_child il anchors here parent (covers _ (.inl lies) (by rw [found]; rfl)))

/-- A scope occurrence of a reached element is covered. -/
theorem covers_element {program : Program} (il : ILNested program) {region : Region} {anchor x : ScopeOccurrence}
    (anchors : Anchors program region anchor) {own : ElementId} (named : x.element = some own)
    (reached : Reached program region anchor own) : Covers program region anchor x := by
  intro id lies known
  obtain ⟨element, here⟩ := Option.isSome_iff_exists.mp known
  rcases lies with lies | self
  · cases lies with
    | root none_ => rw [named] at none_; cases none_
    | top none_ => rw [named] at none_; cases none_
    | inside named' parent =>
      rw [named] at named'
      cases named'
      rw [ilParent_of_element here] at parent
      exact .inl (reached_child il anchors here parent reached)
    | called _ named' found activity works here' processOf bound_mem same =>
      rw [named] at named'
      cases named'
      have here' := here'.of_element here ▸ here
      rcases reached with removes | ⟨inclusive, anchored⟩
      · exact .inl (.called here' processOf (Laws.IL.element?_mem found) (Removal.calls_of activity works bound_mem same)
          (by rw [Laws.IL.element?_header found]; exact removes))
      · cases anchors with
        | root _ namedRoot rootFound scopeOk =>
          rw [anchored] at namedRoot
          cases namedRoot
          exact (Removal.not_scope_of_activity il found activity rootFound (scopeOk inclusive)).elim
        | level rooted _ sourced _ calls =>
          exact .inl (.removes (Removal.levelOf_call rooted sourced (calls _ anchored) found activity works bound_mem same here' processOf))
  · rw [named] at self
    cases self
    exact reached

theorem within_known {program : Program} (il : ILNested program) {id x : ElementId} (within : Within program id x) :
    (program.element? x).isSome = true := by
  induction within with
  | parent here up => obtain ⟨scope, scopeFound, _⟩ := il.parentsScoped _ _ _ here up; rw [scopeFound]; rfl
  | trans _ _ _ outer => exact outer

/-- A Compensation throw in a covered scope occurrence is one the region may remove. -/
theorem covers_throw {program : Program} (il : ILNested program) {region : Region} {anchor holder : ScopeOccurrence}
    (anchors : Anchors program region anchor) (covers : Covers program region anchor holder) {thrower : Element}
    (found : program.element? thrower.header.id = some thrower) (compensates : Compensates thrower)
    (lies : Seat program holder thrower.header.id ∨ ∃ x, holder.element = some x ∧ Within program thrower.header.id x) :
    MayRemove program region thrower.header.id := by
  rcases lies with seat | ⟨x, named, within⟩
  · rcases covers_seat il anchors covers seat (by rw [found]; rfl) with removes | ⟨inclusive, named⟩
    · exact removes
    · obtain ⟨_, ⟨_, _, thrown, _⟩, _⟩ := compensates
      cases anchors with
      | root _ namedRoot rootFound scopeOk =>
        rw [named] at namedRoot
        cases namedRoot
        rw [found] at rootFound
        cases rootFound
        have typed : thrower.event?.isSome = true := by rw [thrown]; rfl
        have unscoped := scopeOk inclusive
        rw [Laws.Step.event?_scope? typed] at unscoped
        cases unscoped
      | level _ _ _ _ calls =>
        cases calls _ named with
        | intro callFound activity _ _ =>
          rw [found] at callFound
          cases callFound
          have typed : thrower.event?.isSome = true := by rw [thrown]; rfl
          rw [Laws.Step.event?_activity? typed] at activity
          cases activity
  · have known := within_known il within
    exact reached_within il anchors within (covers x (.inr named) known)

/-- What the region may remove of a scope occurrence entered as `under` says: what its work is of, or for a group's context
the throw that began it. -/
def Held (program : Program) (region : Region) (anchor holder : ScopeOccurrence) : Option ElementId → Prop
  | none => Covers program region anchor holder
  | some thrower => MayRemove program region thrower

/-- A throw that has thrown below a reached scope occurrence is one the region may remove. -/
theorem held_throw {program : Program} (il : ILNested program) {region : Region} {anchor holder : ScopeOccurrence}
    (anchors : Anchors program region anchor) {under : Option ElementId} (held : Held program region anchor holder under)
    {thrower : Element} (throws : Throwing program holder under thrower) : MayRemove program region thrower.header.id := by
  cases throws with
  | here found compensates lies => exact covers_throw il anchors held found compensates lies
  | group => exact held

/-- **Every scope occurrence within the anchor of a removal is reached**, a compensation handler's context below its throw
included. The anchor itself runs work of its element, as the scope occurrence a unit's removal stands in does. -/
theorem held_within {program : Program} (il : ILNested program) {s : State} (distinct : Distinct s) {region : Region}
    {anchor : ScopeOccurrence} (member : anchor ∈ s.scopes) (working : Chain program s anchor none)
    (anchors : Anchors program region anchor) {inner outer : ScopeOccurrenceId} (within : Laws.State.Within s inner outer)
    (at_ : outer = anchor.id) : ∀ holder ∈ s.scopes, holder.id = inner → ∀ under, Chain program s holder under →
      Held program region anchor holder under := by
  induction within with
  | refl scope =>
    intro holder held same under chain
    have := scope_unique distinct held member (same.trans at_)
    subst this
    cases under with
    | some thrower => exact absurd rfl (working.exclusive distinct chain)
    | none =>
      exact fun id lies known => (Removal.covered_anchor il anchors id (by
        rcases lies with lies | self
        · cases lies with
          | root none_ top process => exact .root none_ top fun element found => process element (.inl found)
          | top none_ found => exact .top none_ found
          | inside named parent => exact .inside named parent
          | called one two three four five six seven eight nine =>
            obtain ⟨element, here⟩ := Option.isSome_iff_exists.mp known
            exact .called one two three four five (six.of_element here ▸ here) seven eight nine
        · exact .self self) known).imp_left .removes
  | parent child parent outer _ link upWithin ih =>
    intro holder held same under chain
    have linked : ∀ up ∈ s.scopes, holder.parent = some up.id → up.id = parent := fun up _ linked => by
      simp only [ScopeOccurrence.parent] at link linked
      rw [same, link] at linked
      exact (Option.some.inj linked).symm
    cases chain with
    | root top => simp only [ScopeOccurrence.parent] at link top; rw [same, link] at top; cases top
    | entered inside up named known chained seat =>
      exact covers_element il anchors named (covers_seat il anchors (ih at_ _ inside (linked _ inside up) none chained) seat known)
    | handler inside up named found _ chained throws begins =>
      have removes := held_throw il anchors (ih at_ _ inside (linked _ inside up) _ chained) throws
      refine covers_element il anchors named (.inl ?_)
      exact .begun (Laws.IL.element?_mem throws.known.1) throws.known.2 begins removes found (.inl rfl)
    | group inside up _ _ _ _ _ chained throws =>
      exact held_throw il anchors (ih at_ _ inside (linked _ inside up) _ chained) throws

/-- `place` lies within `anchor`, which runs work of its element (`Removal.AnchoredAt`). -/
structure AnchoredAt (program : Program) (s : State) (region : Region) (place : Place) (anchor : ScopeOccurrence) : Prop
    extends Removal.AnchoredAt program s region place anchor where
  working : Chain program s anchor none

def RunRemoves (program : Program) (s : State) (region : Region) (removed : Place → Prop) : Prop :=
  region.everything = true ∨ ∀ place, removed place →
    (region.inclusive = true ∧ region.root = some place.element) ∨ ∃ anchor, AnchoredAt program s region place anchor

/-- **The removal bridge for work that may lie in a compensation handler** (`Removal.removes_of_run` for `MayRemove`). -/
theorem mayRemove_of_run {program : Program} (il : ILNested program) {s : State} (distinct : Distinct s) {region : Region}
    {removed : Place → Prop} (bounded : RunRemoves program s region removed) {place : Place} {holder : ScopeOccurrence}
    (held : holder ∈ s.scopes) (at_ : holder.id = place.scope) (working : Chain program s holder none)
    (seat : Seat program holder place.element) (known : (program.element? place.element).isSome = true)
    (reached : removed place) : MayRemove program region place.element := by
  rcases bounded with everything | within
  · exact .removes (.everything everything)
  obtain ⟨element, here⟩ := Option.isSome_iff_exists.mp known
  rcases within place reached with ⟨inclusive, rooted⟩ | ⟨anchor, anchored⟩
  · exact .removes (.host rooted inclusive here)
  rcases covers_seat il anchored.anchors (held_within il distinct anchored.member anchored.working anchored.anchors anchored.within rfl
    holder held at_ none working) seat known with removes | ⟨inclusive, named⟩
  · exact removes
  · rw [anchored.own named] at inclusive
    cases inclusive

end Kernel.Proofs.Concurrency.Seat
