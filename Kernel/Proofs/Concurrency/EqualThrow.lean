module

public import Kernel.Proofs.Concurrency.EqualSeat

/-! # Spike: the handlers a Compensation throw begins are those `HandlersOf` names

The riskiest producer of the seats of `EqualSeat`: a handler's context is entered for a record the run found by the walk
outward from the throw (`Feature.Compensation.visibleScopes`), and admission names its handlers off the IL alone. The
bridge is static: a record carries the path its subject was handed up by (`Handed`), the throw the Event Sub-Processes it
climbs out of (`Through`), and both paths end at one level. -/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Throw

open Kernel Kernel.Laws.Flow Kernel.Laws.State
open Kernel.Laws.IL (ILNested)
open Kernel.Proofs.Concurrency.Bridge
open Kernel.Proofs.Concurrency.Seat

theorem scopeHeader {element : Element} {header : Header} {payload : ScopePayload} (typed : element.scope? = some (header, payload)) :
    header = element.header := by
  cases element <;> simp_all [Laws.IL.scope?_activity, Laws.IL.scope?_event, Laws.IL.scope?_scope, Laws.IL.scope?_gateway,
    Laws.IL.scope?_start, Laws.IL.header_scope]

def handlersAt (element : Element) : List ElementId := (element.envelope?.map (·.compensationHandlers)).getD []

/-- What admission keeps of the levels and the compensation handlers, beside `ILNested`. -/
structure ILThrows (program : Program) : Prop where
  nested : ILNested program
  ends : ∀ id element, program.element? id = some element → ∃ fuel, ChainEnds program fuel element.header.parent
  acyclic : ∀ id, ¬ Within program id id
  /-- An Event Sub-Process has no compensation handler. -/
  free : ∀ id element, program.element? id = some element → EventSubProcess element → handlersAt element = []
  /-- A handler lies beside its subject or is its child (`Admission.Flow.handlerReference`). -/
  beside : ∀ id subject handler found, program.element? id = some subject → handler ∈ handlersAt subject →
    program.element? handler = some found → Handler found ∧
      (found.header.parent = subject.header.parent ∨ found.header.parent = some id)
  /-- Elements at one process's level are siblings: those that lie at the level one scope occurrence opens, and a handler
  beside its subject. -/
  levels : ∀ holder one other first second, Interior program holder one → Interior program holder other →
    program.element? one = some first → program.element? other = some second → first.header.parent = none →
    second ∈ program.siblings first.header
  level : ∀ id subject handler found other, program.element? id = some subject → handler ∈ handlersAt subject →
    program.element? handler = some found → subject.header.parent = none → found.header.parent = none →
    subject ∈ program.siblings other → found ∈ program.siblings other
  named : ∀ id element, program.element? id = some element → element.header.id = id
  canonical : ∀ element ∈ program.elements, program.element? element.header.id = some element

/-- `top` is reached from `id` through Event Sub-Processes alone, `id` itself included. -/
inductive Through (program : Program) (id : ElementId) : ElementId → Prop where
  | refl : Through program id id
  | up {at_ sub : ElementId} {element scope : Element} : Through program id at_ → program.element? at_ = some element →
      element.header.parent = some sub → program.element? sub = some scope → EventSubProcess scope → Through program id sub

/-- A record of `id` is handed up to the level `top` lies at: each Scope between has no handler. -/
inductive Handed (program : Program) (id : ElementId) : ElementId → Prop where
  | refl : Handed program id id
  | up {at_ outer : ElementId} {element scope : Element} : Handed program id at_ → program.element? at_ = some element →
      element.header.parent = some outer → program.element? outer = some scope → handlersAt scope = [] → Handed program id outer

theorem Through.trans {program : Program} {a b c : ElementId} (one : Through program a b) (two : Through program b c) :
    Through program a c := by
  induction two with
  | refl => exact one
  | up _ found parent known sub ih => exact .up ih found parent known sub

theorem Handed.trans {program : Program} {a b c : ElementId} (one : Handed program a b) (two : Handed program b c) :
    Handed program a c := by
  induction two with
  | refl => exact one
  | up _ found parent known free ih => exact .up ih found parent known free

theorem Through.handed {program : Program} (il : ILThrows program) {a b : ElementId} (through : Through program a b) :
    Handed program a b := by
  induction through with
  | refl => exact .refl
  | up _ found parent known sub ih => exact .up ih found parent known (il.free _ _ known sub)

theorem Through.known {program : Program} {a b : ElementId} (through : Through program a b)
    (known : (program.element? a).isSome = true) : ∃ element, program.element? b = some element := by
  cases through with
  | refl => exact Option.isSome_iff_exists.mp known
  | up _ _ _ found => exact ⟨_, found⟩

/-- Everything climbs out of its Event Sub-Processes to one element directly in another Scope or at a process's level. -/
theorem through_top {program : Program} {fuel : Nat} : ∀ {id : ElementId} {element : Element},
    program.element? id = some element → ChainEnds program fuel element.header.parent →
    ∃ top found, Through program id top ∧ program.element? top = some found ∧
      ∀ outer scope, found.header.parent = some outer → program.element? outer = some scope → ¬ EventSubProcess scope := by
  induction fuel with
  | zero =>
    intro id element found ends
    generalize at_ : element.header.parent = parent at ends
    cases ends
    exact ⟨id, element, .refl, found, fun _ _ up => by rw [at_] at up; cases up⟩
  | succ fuel ih =>
    intro id element found ends
    generalize at_ : element.header.parent = parent at ends
    cases ends with
    | top => exact ⟨id, element, .refl, found, fun _ _ up => by rw [at_] at up; cases up⟩
    | @up _ outer scope known further =>
      by_cases sub : EventSubProcess scope
      · obtain ⟨top, held, through, rest⟩ := ih known further
        exact ⟨top, held, (Through.up .refl found at_ known sub).trans through, rest⟩
      · exact ⟨id, element, .refl, found, fun _ _ up here => by
          rw [at_] at up; cases up; rw [known] at here; cases here; exact sub⟩

theorem within_step {program : Program} {a x p : ElementId} (within : Within program a x) :
    ∀ {element : Element}, program.element? a = some element → element.header.parent = some p → x = p ∨ Within program p x := by
  induction within with
  | parent found up =>
    intro element here parent
    rw [found] at here
    cases here
    rw [up] at parent
    cases parent
    exact .inl rfl
  | trans _ two inner _ =>
    intro element here parent
    rcases inner here parent with rfl | deeper
    · exact .inr two
    · exact .inr (.trans deeper two)

theorem within_up {program : Program} {a x : ElementId} (within : Within program a x) :
    ∃ element p, program.element? a = some element ∧ element.header.parent = some p := by
  induction within with
  | parent found up => exact ⟨_, _, found, up⟩
  | trans _ _ inner _ => exact inner

/-- What encloses `a` is an Event Sub-Process it climbs out of, or encloses where it climbs to. -/
theorem through_cases {program : Program} {a b x : ElementId} (through : Through program a b) (within : Within program a x) :
    (∃ scope, program.element? x = some scope ∧ EventSubProcess scope) ∨ Within program b x := by
  induction through with
  | refl => exact .inr within
  | up _ found parent known sub ih =>
    rcases ih with inside | above
    · exact .inl inside
    · rcases within_step above found parent with rfl | outer
      · exact .inl ⟨_, known, sub⟩
      · exact .inr outer

theorem through_within {program : Program} {a b : ElementId} (through : Through program a b) : a = b ∨ Within program a b := by
  induction through with
  | refl => exact .inl rfl
  | up _ found parent _ _ ih =>
    rcases ih with rfl | within
    · exact .inr (.parent found parent)
    · exact .inr (.trans within (.parent found parent))

/-- What a throw's handlers are declared under: the level `top`, where it climbs to, lies at. -/
theorem level_of {program : Program} (il : ILThrows program) {thrower top : Element}
    (found : program.element? thrower.header.id = some thrower) (at_ : program.element? top.header.id = some top)
    (through : Through program thrower.header.id top.header.id)
    (last : ∀ outer scope, top.header.parent = some outer → program.element? outer = some scope → ¬ EventSubProcess scope) :
    ∃ held, HandlerLevel program thrower top.header.parent held ∧ top ∈ held ∧
      (top.header.parent = none → held = program.siblings top.header) ∧
      ∀ outer, top.header.parent = some outer → held = program.children (some outer) := by
  rcases up : top.header.parent with _ | outer
  · refine ⟨program.siblings top.header, .inr ⟨fun scope above => ?_, rfl, top, ?_, rfl⟩, Laws.IL.siblings_self at_, fun _ => rfl,
      fun _ none_ => by cases none_⟩
    · rcases through_cases through above.1 with ⟨_, known, sub⟩ | beyond
      · rw [above.2] at known; cases known; exact sub
      · obtain ⟨_, _, here, parent⟩ := within_up beyond
        rw [at_] at here; cases here; rw [up] at parent; cases parent
    · rcases through_within through with same | within
      · rw [same, at_] at found
        cases found
        exact .inl ⟨up, rfl⟩
      · exact .inr ⟨⟨within, at_⟩, up⟩
  · obtain ⟨scope, known, _⟩ := il.nested.parentsScoped _ _ _ at_ up
    have name := il.named _ _ known
    have above : Within program thrower.header.id outer := by
      rcases through_within through with same | within
      · rw [same]; exact .parent at_ up
      · exact .trans within (.parent at_ up)
    refine ⟨program.children (some outer), .inl ⟨scope, ⟨name ▸ above, name ▸ known⟩, last _ _ up known, fun inner around inside => ?_,
      by rw [name], by rw [name]⟩, Laws.IL.children_mem (Laws.IL.element?_mem at_) up, (fun none_ => by cases none_), fun _ same => by cases same; rfl⟩
    rw [name] at inside
    rcases through_cases through around.1 with ⟨_, known, sub⟩ | beyond
    · rw [around.2] at known; cases known; exact sub
    · rcases within_step beyond at_ up with same | further
      · exact (il.acyclic _ (same ▸ inside)).elim
      · exact (il.acyclic _ (.trans further inside)).elim

/-- What is handed up to a declared element is declared, and so is everything beside it but at the level itself. -/
theorem declared_handed {program : Program} (il : ILThrows program) {held : List Element} {a b : ElementId} (handed : Handed program a b) :
    ∀ {first last : Element}, program.element? a = some first → program.element? b = some last → DeclaredIn program held last →
      DeclaredIn program held first ∧ (a = b ∨ ∀ beside ∈ program.elements, beside.header.parent = first.header.parent →
        DeclaredIn program held beside) := by
  have inside : ∀ {outer : ElementId} {scope : Element}, program.element? outer = some scope → scope.scope?.isSome = true →
      DeclaredIn program held scope → ∀ beside ∈ program.elements, beside.header.parent = some outer → DeclaredIn program held beside := by
    intro outer scope known isScope declared beside member parent
    obtain ⟨⟨header, payload⟩, typed⟩ := Option.isSome_iff_exists.mp isScope
    refine .inside declared typed (Laws.IL.children_mem member ?_)
    rw [parent, ← il.named _ _ known, scopeHeader typed]
  induction handed with
  | refl =>
    intro first last one two declared
    rw [one] at two
    cases two
    exact ⟨declared, .inl rfl⟩
  | up below found parent known _ ih =>
    intro first last one two declared
    rw [known] at two
    cases two
    obtain ⟨scope, known', isScope⟩ := il.nested.parentsScoped _ _ _ found parent
    rw [known] at known'
    cases known'
    have each := inside known isScope declared
    obtain ⟨own, rest⟩ := ih one found (each _ (Laws.IL.element?_mem found) parent)
    refine ⟨own, .inr ?_⟩
    rcases rest with rfl | all
    · rw [one] at found
      cases found
      exact fun beside member same => each beside member (same.trans parent)
    · exact all

theorem handed_level {program : Program} {a b : ElementId} (handed : Handed program a b) :
    ∀ {first last : Element}, program.element? a = some first → program.element? b = some last →
      HandedUp program last.header.parent first.header.parent := by
  intro first last one
  suffices each : ∀ {level}, HandedUp program level last.header.parent → program.element? b = some last →
      HandedUp program level first.header.parent from fun two => each .here two
  intro level
  induction handed generalizing last with
  | refl => intro up two; rw [one] at two; cases two; exact up
  | up _ found parent known free ih =>
    intro up two
    rw [known] at two
    cases two
    exact ih (parent ▸ .up known free up) found

/-- **A record handed up to the level a throw climbs to has its handler among the throw's.** -/
theorem handlersOf_level {program : Program} (il : ILThrows program) {thrower top outer subject found : Element} {id handler : ElementId}
    (thrown : program.element? thrower.header.id = some thrower) (at_ : program.element? top.header.id = some top)
    (through : Through program thrower.header.id top.header.id)
    (last : ∀ outer scope, top.header.parent = some outer → program.element? outer = some scope → ¬ EventSubProcess scope)
    (here : program.element? id = some subject) (handles : handler ∈ handlersAt subject)
    (known : program.element? handler = some found) (outerAt : program.element? outer.header.id = some outer)
    (handed : Handed program id outer.header.id) (same : outer.header.parent = top.header.parent)
    (sibling : top.header.parent = none → outer ∈ program.siblings top.header) : HandlersOf program thrower found := by
  obtain ⟨held, level, _, tops, inner⟩ := level_of il thrown at_ through last
  obtain ⟨isHandler, lies⟩ := il.beside _ _ _ _ here handles known
  have outerHeld : outer ∈ held := by
    rcases up : top.header.parent with _ | parent
    · rw [tops up]; exact sibling up
    · rw [inner _ up]; exact Laws.IL.children_mem (Laws.IL.element?_mem outerAt) (same.trans up)
  obtain ⟨own, rest⟩ := declared_handed il handed here outerAt (.here outerHeld)
  have names : subject.header.id = id := il.named _ _ here
  have handlerNames : found.header.id = handler := il.named _ _ known
  refine ⟨isHandler, _, held, level, ?_, id, subject, .inl ⟨subject, Laws.IL.element?_mem here, ?_, names.symm⟩, here, ?_⟩
  · rcases lies with beside | child
    · rcases rest with rfl | all
      · rw [here] at outerAt
        cases outerAt
        rcases up : top.header.parent with _ | parent
        · rw [tops up]
          exact .here (il.level _ _ _ _ _ here handles known (same.trans up) (beside.trans (same.trans up)) (sibling up))
        · rw [inner _ up]
          exact .here (Laws.IL.children_mem (Laws.IL.element?_mem known) (beside.trans (same.trans up)))
      · exact all _ (Laws.IL.element?_mem known) beside
    · obtain ⟨scope, scopeAt, isScope⟩ := il.nested.parentsScoped _ _ _ known child
      rw [here] at scopeAt
      cases scopeAt
      obtain ⟨⟨header, payload⟩, typed⟩ := Option.isSome_iff_exists.mp isScope
      exact .inside own typed (Laws.IL.children_mem (Laws.IL.element?_mem known)
        (by rw [child, ← names, scopeHeader typed]))
  · rw [handlerNames]; exact handles
  · rw [← same]; exact handed_level handed here outerAt

/-! ## The walk outward from the throw -/

/-- The throw `thrower` sees the records of `holder`: it climbs to an element at the level `holder` opens, or to `holder`'s
own, an Event Sub-Process it lies in or the frame of its own. -/
def Sees (program : Program) (thrower : ElementId) (holder : ScopeOccurrence) : Prop :=
  ∃ at_, Through program thrower at_ ∧ (Interior program holder at_ ∨ holder.element = some at_)

/-- Where a record stands retained: handed up to the level `holder` opens, or in the context of its subject's Scope's
handler, where the records of that Scope were handed to. -/
def KeptAt (program : Program) (holder : ScopeOccurrence) (subject : ElementId) : Prop :=
  ∃ level, Handed program subject level ∧ (Interior program holder level ∨
    ∃ own sub one other, holder.element = some own ∧ program.element? own = some sub ∧ EventSubProcess sub ∧
      program.element? level = some one ∧ one.header.parent = some other ∧ sub.header.parent = some other ∧
      ∃ outer, program.element? other = some outer ∧ ¬ EventSubProcess outer)

/-- A throw in an Event Sub-Process or its own frame sees what the scope occurrence above holds. -/
theorem Sees.climb {program : Program} {thrower own : ElementId} {up : ScopeOccurrence}
    (through : Through program thrower own) (known : (program.element? own).isSome = true) (seat : Seat program up own) :
    Sees program thrower up := by
  obtain ⟨element, known⟩ := Option.isSome_iff_exists.mp known
  cases seat with
  | interior lies => exact ⟨own, through, .inl lies⟩
  | own named => exact ⟨own, through, .inr named⟩
  | below parent found sub lies =>
    rw [ilParent_of_element known] at parent
    exact ⟨_, .up through known parent found sub, .inl lies⟩

/-- Inside a scope occurrence of an element that is no Activity, what lies at the level it opens is that element's child. -/
theorem interior_child {program : Program} {holder : ScopeOccurrence} {own id : ElementId} {scope element : Element}
    (lies : Interior program holder id) (named : holder.element = some own) (known : program.element? own = some scope)
    (inactive : scope.activity? = none) (here : program.element? id = some element) : element.header.parent = some own := by
  cases lies with
  | root none_ => rw [named] at none_; cases none_
  | top none_ => rw [named] at none_; cases none_
  | inside same parent => rw [named] at same; cases same; rwa [ilParent_of_element here] at parent
  | called _ same found activity =>
    rw [named] at same; cases same; rw [known] at found; cases found; rw [inactive] at activity; cases activity

/-- What lies at the level one scope occurrence opens has one parent. -/
theorem interior_parents {program : Program} {holder : ScopeOccurrence} {one other : ElementId} {first second : Element}
    (il : ILThrows program) (lies : Interior program holder one) (beside : Interior program holder other)
    (here : program.element? one = some first) (there : program.element? other = some second) :
    second.header.parent = first.header.parent := by
  have each : ∀ {id : ElementId} {element : Element}, Interior program holder id → program.element? id = some element →
      (element.header.parent = none ∧ (holder.element = none ∨ ∃ call found, holder.element = some call ∧
        program.element? call = some found ∧ found.activity?.isSome = true)) ∨
      ∃ own, holder.element = some own ∧ element.header.parent = some own := by
    intro id element lies known
    cases lies with
    | root none_ parent => exact .inl ⟨by rwa [ilParent_of_element known] at parent, .inl none_⟩
    | top none_ child =>
      obtain ⟨found, member, named⟩ := child
      have parentless := (Laws.IL.children_none member).1
      refine .inl ⟨?_, .inl none_⟩
      have := il.canonical _ (Laws.IL.mem_children member)
      rw [named, known] at this
      cases this
      exact parentless
    | inside same parent => exact .inr ⟨_, same, by rwa [ilParent_of_element known] at parent⟩
    | called _ same found activity _ _ _ _ _ parent =>
      exact .inl ⟨by rwa [ilParent_of_element known] at parent, .inr ⟨_, _, same, found, by rw [activity]; rfl⟩⟩
  have clash : ∀ {id own : ElementId} {element call : Element}, program.element? id = some element →
      element.header.parent = some own → program.element? own = some call → call.activity?.isSome = true → False :=
    fun known parent found activity => by
      obtain ⟨scope, at_, isScope⟩ := il.nested.parentsScoped _ _ _ known parent
      rw [found] at at_; cases at_
      rw [il.nested.activityUnscoped _ activity] at isScope; cases isScope
  rcases each lies here with ⟨none_, kind⟩ | ⟨own, named, parent⟩ <;>
    rcases each beside there with ⟨none', kind'⟩ | ⟨own', named', parent'⟩
  · rw [none_, none']
  · rcases kind with none_ | ⟨call, found, same, at_, activity⟩
    · rw [named'] at none_; cases none_
    · rw [named'] at same; cases same; exact (clash there parent' at_ activity).elim
  · rcases kind' with none_ | ⟨call, found, same, at_, activity⟩
    · rw [named] at none_; cases none_
    · rw [named] at same; cases same; exact (clash here parent at_ activity).elim
  · rw [named] at named'; cases named'; rw [parent, parent']

/-- **Every record a throw sees has its handler among `HandlersOf`.** -/
theorem handlersOf_seen {program : Program} (il : ILThrows program) {thrower subject found : Element} {holder : ScopeOccurrence}
    {id handler : ElementId} (thrown : program.element? thrower.header.id = some thrower) (throws : thrower.event?.isSome = true)
    (sees : Sees program thrower.header.id holder) (kept : KeptAt program holder id) (here : program.element? id = some subject)
    (handles : handler ∈ handlersAt subject) (known : program.element? handler = some found) : HandlersOf program thrower found := by
  obtain ⟨at_, through, seen⟩ := sees
  obtain ⟨level, handed, lies⟩ := kept
  have named : ∀ {id element}, program.element? id = some element → program.element? element.header.id = some element :=
    fun known => by rw [il.named _ _ known]; exact known
  obtain ⟨step, stepAt⟩ := through.known (by rw [thrown]; rfl)
  -- Both paths pass one element: the record is handed on out of every Event Sub-Process the throw climbs out of.
  have shared : ∀ {middle : ElementId}, Through program thrower.header.id middle → Handed program id middle →
      HandlersOf program thrower found := fun {middle} climbs reaches => by
    obtain ⟨element, at_⟩ := climbs.known (by rw [thrown]; rfl)
    obtain ⟨fuel, chain⟩ := il.ends _ _ at_
    obtain ⟨top, held, further, topAt, last⟩ := through_top at_ chain
    have name := il.named _ _ topAt
    exact handlersOf_level il thrown (named topAt) (name ▸ climbs.trans further) last here handles known (named topAt)
      (name ▸ reaches.trans (further.handed il)) rfl fun _ => Laws.IL.siblings_self (named topAt)
  have levelKnown : ∃ element, program.element? level = some element := by
    cases handed with
    | refl => exact ⟨_, here⟩
    | up _ _ _ known => exact ⟨_, known⟩
  obtain ⟨outer, outerAt⟩ := levelKnown
  -- An element the throw climbs to is itself, an Event, or an Event Sub-Process.
  have kind : (step.activity? = none) ∧ (step.scope?.isSome = true → EventSubProcess step) := by
    cases through with
    | refl =>
      rw [thrown] at stepAt; cases stepAt
      exact ⟨Laws.Step.event?_activity? throws, fun isScope => by rw [Laws.Step.event?_scope? throws] at isScope; cases isScope⟩
    | up _ _ _ scopeAt isSub =>
      rw [scopeAt] at stepAt; cases stepAt
      have sub := isSub
      obtain ⟨_, _, _, typed, _⟩ := sub
      refine ⟨?_, fun _ => isSub⟩
      rcases activity : step.activity? with _ | found
      · rfl
      · rw [il.nested.activityUnscoped step (by rw [activity]; rfl)] at typed; cases typed
  have inContext : ∀ {own sub one other}, Through program thrower.header.id own → program.element? own = some sub →
      program.element? level = some one → one.header.parent = some other → sub.header.parent = some other →
      (∃ outer, program.element? other = some outer ∧ ¬ EventSubProcess outer) → HandlersOf program thrower found :=
    fun {own sub one other} climbs ownAt oneAt oneUp subUp last => by
      obtain ⟨around, aroundAt, plain⟩ := last
      rw [outerAt] at oneAt; cases oneAt
      refine handlersOf_level il thrown (named ownAt) (il.named _ _ ownAt ▸ climbs) (fun _ _ up at_ => ?_) here handles known
        (named outerAt) (il.named _ _ outerAt ▸ handed) (oneUp.trans subUp.symm) fun none_ => by rw [subUp] at none_; cases none_
      rw [subUp] at up; cases up; rw [aroundAt] at at_; cases at_; exact plain
  rcases seen with interior | own
  · rcases lies with beside | ⟨own, sub, one, other, holds, ownAt, isSub, oneAt, oneUp, subUp, last⟩
    · have parents := interior_parents il interior beside stepAt outerAt
      by_cases inside : ∃ up scope, step.header.parent = some up ∧ program.element? up = some scope ∧ EventSubProcess scope
      · obtain ⟨up, scope, parent, scopeAt, sub⟩ := inside
        exact shared (.up through stepAt parent scopeAt sub)
          (.up handed outerAt (parents.trans parent) scopeAt (il.free _ _ scopeAt sub))
      · exact handlersOf_level il thrown (named stepAt) (il.named _ _ stepAt ▸ through)
          (fun up scope parent scopeAt sub => inside ⟨up, scope, parent, scopeAt, sub⟩) here handles known (named outerAt)
          (il.named _ _ outerAt ▸ handed) parents fun none_ => il.levels _ _ _ _ _ interior beside stepAt outerAt none_
    · have inactive : sub.activity? = none := by
        obtain ⟨_, _, _, typed, _⟩ := isSub
        rcases activity : sub.activity? with _ | found
        · rfl
        · rw [il.nested.activityUnscoped sub (by rw [activity]; rfl)] at typed; cases typed
      exact inContext (.up through stepAt (interior_child interior holds ownAt inactive stepAt) ownAt isSub) ownAt oneAt oneUp subUp last
  · rcases lies with beside | ⟨own', sub, one, other, holds, ownAt, _, oneAt, oneUp, subUp, last⟩
    · have parent := interior_child beside own stepAt kind.1 outerAt
      obtain ⟨scope, scopeAt, isScope⟩ := il.nested.parentsScoped _ _ _ outerAt parent
      rw [stepAt] at scopeAt; cases scopeAt
      exact shared through (.up handed outerAt parent stepAt (il.free _ _ stepAt (kind.2 isScope)))
    · rw [own] at holds; cases holds
      exact inContext through ownAt oneAt oneUp subUp last

end Kernel.Proofs.Concurrency.Throw
