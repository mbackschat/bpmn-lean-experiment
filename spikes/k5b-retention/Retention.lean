import Kernel.Laws.Flow.Walk
import Kernel.Laws.State.Invariant
import Kernel.Laws.IL.Types
import Kernel.Laws.Compensation

/-! Scratch: what a compensation record's place must say (R), what a throw sees (V), and that both give `HandlersOf`. -/

namespace K5b.Retention

open Kernel
open Kernel.Laws.Flow
open Kernel.Laws.State (declaredAt)

def handlersOf (element : Element) : List ElementId := (element.envelope?.map (·.compensationHandlers)).getD []

/-- The program level whose records the scope occurrence `holder` keeps: the process level for the root and for a called
instance's root, which carries the Call's element; its subject's level for a handler's context, which no occurrence owns;
otherwise its own element. -/
inductive HoldsLevel (program : Program) (holder : ScopeOccurrence) : Option ElementId → Prop where
  | root : holder.element = none → HoldsLevel program holder none
  | called : holder.calledInstance.isSome = true → HoldsLevel program holder none
  | own {id : ElementId} : holder.element = some id → holder.calledInstance = none → holder.occurrence.isSome = true →
      HoldsLevel program holder (some id)
  | context {handler : Element} {subject : ElementId} : holder.element = some handler.header.id →
      program.element? handler.header.id = some handler → holder.occurrence = none → holder.calledInstance = none →
      Handler handler → SubjectOf program handler subject → HoldsLevel program holder (some subject)
  | group {id : ElementId} : holder.element = some id → holder.occurrence = none → holder.calledInstance = none →
      (∀ element, program.element? id = some element → ¬ Handler element) → HoldsLevel program holder (some id)

/-- The scope occurrence a Multi-Instance body holds its instances in, where an instance's record waits for its group. It
is named by the occurrence owning it, not by its run, which clearing the scope occurrence in place drops
(`FeatureSlots.clear`) while the records it retains stay. -/
def BodyScope (s : State) (scope : ScopeOccurrenceId) : Prop :=
  ∃ holder id body, s.scopeOf? scope = some holder ∧ holder.occurrence = some id ∧ s.occurrence? id = some body ∧
    body.role = .multiInstanceBody

/-- The context a boundary's handler was begun in, which no occurrence owns. What the handler leaves on completing, its own
record or those inside it, stands here until the context is released (`Feature.Compensation.handlerCompleted`), at no
level of the program; no throw sees it, since the scope occurrence the handler owns ends the walk before it. A Compensation
Event Sub-Process may carry `isForCompensation` too, and a throw in it does see its context, so it is none of these. -/
def HandlerContext (program : Program) (s : State) (scope : ScopeOccurrenceId) : Prop :=
  ∃ holder handler, s.scopeOf? scope = some holder ∧ holder.element = some handler.header.id ∧
    program.element? handler.header.id = some handler ∧ holder.occurrence = none ∧ holder.calledInstance = none ∧
    handler.isCompensationActivity = true ∧ ¬ EventSubProcess handler

/-- **R** for one retained record, its handler named: an instance's record in its own body's scope, where no other record stands, one a boundary's handler
leaves in its context, or one handed up to a level its scope occurrence holds, at a process level to that of the occurrence's own process (`declaredAt`). -/
def Placed (program : Program) (s : State) (record : Compensable) : Prop :=
  ∃ subject, program.element? record.subject = some subject ∧ (∀ id, record.handler = some id → id ∈ handlersOf subject) ∧
    (BodyScope s record.scope → ∃ holder, s.scopeOf? record.scope = some holder ∧ holder.element = some record.subject) ∧
    (BodyScope s record.scope ∨ HandlerContext program s record.scope ∨
      ∃ holder level, s.scopeOf? record.scope = some holder ∧ HoldsLevel program holder level ∧
        HandedUp program level subject.header.parent ∧
        (level = none → ∃ top, Top program subject top ∧ top ∈ declaredAt program s record.scope))

/-- **V** for one scope occurrence a throw sees: no body's scope, no boundary handler's context, and every level it holds is that of the throw, or an Event
Sub-Process passed on the way out to it. -/
def Seen (program : Program) (s : State) (thrower : Element) (level : Option ElementId) (held : List Element)
    (seen : ScopeOccurrenceId) : Prop :=
  ¬ BodyScope s seen ∧ ¬ HandlerContext program s seen ∧ (level = none → held = declaredAt program s seen ∨ s.scopeOf? seen = none ∨
      ∃ holder, s.scopeOf? seen = some holder ∧ ¬ HoldsLevel program holder none) ∧
    ∀ holder, s.scopeOf? seen = some holder → ∀ at_, HoldsLevel program holder at_ → at_ = some thrower.header.id ∨ at_ = level ∨
      ∃ passed, Ancestor program thrower passed ∧ EventSubProcess passed ∧
        (∀ inner, Ancestor program thrower inner → Within program inner.header.id passed.header.id → EventSubProcess inner) ∧
        at_ = some passed.header.id ∧ DeclaredIn program held passed

/-- What admission gives of the program alone. -/
structure Listed (program : Program) : Prop where
  nested : ∀ (id parent : ElementId) (element : Element), program.element? id = some element →
    element.header.parent = some parent → ∃ scope, program.element? parent = some scope ∧ scope.scope?.isSome = true
  named : ∀ id element, program.element? id = some element → element.header.id = id
  handlers : ∀ (id : ElementId) (subject : Element), program.element? id = some subject → ∀ h ∈ handlersOf subject,
    ∃ handler, program.element? h = some handler ∧ Handler handler ∧
      (handler ∈ program.siblings subject.header ∨ handler.header.parent = some subject.header.id)
  /-- A Compensation Event Sub-Process handles only the Scope containing it (`compensation.handlerPlacement`); V rests on
  it, since its context then holds one level, that of the Scope the throws in it lie in. -/
  contained : ∀ (id : ElementId) (subject handler : Element), program.element? id = some subject → ∀ h ∈ handlersOf subject,
    program.element? h = some handler → EventSubProcess handler → handler.header.parent = some subject.header.id
  level : ∀ (top x : Element), x ∈ program.siblings top.header → program.siblings x.header = program.siblings top.header

variable {program : Program}

theorem child_of {id parent : ElementId} {element : Element} (listed : Listed program)
    (found : program.element? id = some element) (at_ : element.header.parent = some parent) :
    element ∈ program.children (some parent) := by
  obtain ⟨scope, isScope, _⟩ := listed.nested id parent element found at_
  exact Laws.IL.children_mem (Laws.IL.element?_mem found) at_ 

theorem inside_of {held : List Element} {parent id : ElementId} {scope element : Element} (listed : Listed program)
    (foundScope : program.element? parent = some scope) (declared : DeclaredIn program held scope)
    (found : program.element? id = some element) (at_ : element.header.parent = some parent) :
    DeclaredIn program held element := by
  obtain ⟨scope', same, isScope⟩ := listed.nested id parent element found at_
  cases foundScope.symm.trans same
  obtain ⟨⟨header, payload⟩, has⟩ := Option.isSome_iff_exists.mp isScope
  refine .inside declared has ?_
  have name : header.id = parent := by
    rw [← listed.named parent scope foundScope]
    cases scope <;> simp_all [Element.scope?, Element.header]
  rw [name]
  exact child_of listed found at_

theorem within_found {inner outer : ElementId} (within : Within program inner outer) :
    ∃ element, program.element? inner = some element := by
  induction within with
  | parent found _ => exact ⟨_, found⟩
  | trans _ _ first _ => exact first

theorem within_declared (listed : Listed program) {held : List Element} {inner outer : ElementId}
    (within : Within program inner outer) : ∀ above, program.element? outer = some above → DeclaredIn program held above →
      ∀ element, program.element? inner = some element → DeclaredIn program held element := by
  induction within with
  | parent found at_ => intro above foundAbove declared element same; cases found.symm.trans same
                        exact inside_of listed foundAbove declared found at_
  | trans _ second firstIH secondIH =>
    intro above foundAbove declared element found
    obtain ⟨middle, foundMiddle⟩ := within_found second
    exact firstIH middle foundMiddle (secondIH above foundAbove declared middle foundMiddle) element found

theorem within_children (listed : Listed program) {inner outer : ElementId} (within : Within program inner outer) :
    ∀ element, program.element? inner = some element → DeclaredIn program (program.children (some outer)) element := by
  induction within with
  | parent found at_ => intro element same; cases found.symm.trans same; exact .here (child_of listed found at_)
  | trans first second _ secondIH =>
    intro element found
    obtain ⟨middle, foundMiddle⟩ := within_found second
    exact within_declared listed first middle foundMiddle (secondIH middle foundMiddle) element found

theorem handed_within {level parent : Option ElementId} (handed : HandedUp program level parent) :
    ∀ outer, level = some outer → ∀ id element, program.element? id = some element → element.header.parent = parent →
      Within program id outer := by
  induction handed with
  | here => intro outer same id element found at_; exact .parent found (at_.trans same)
  | up foundScope _ _ ih =>
    intro outer same id element found at_
    exact .trans (.parent found at_) (ih outer same _ _ foundScope rfl)

theorem handler_declared (listed : Listed program) {held : List Element}
    (isLevel : (∃ l, held = program.children (some l)) ∨ ∃ top : Element, held = program.siblings top.header) {subject handler : Element}
    {id h : ElementId} (found : program.element? id = some subject) (declared : DeclaredIn program held subject)
    (foundHandler : program.element? h = some handler)
    (beside : handler ∈ program.siblings subject.header ∨ handler.header.parent = some subject.header.id) :
    DeclaredIn program held handler := by
  rcases beside with beside | inner
  · have closed : ∀ parent, subject.header.parent = some parent → handler ∈ program.children (some parent) := by
      intro parent at_
      simpa only [Program.siblings, at_] using beside
    cases declared with
    | here member =>
      rcases isLevel with ⟨l, rfl⟩ | ⟨top, rfl⟩
      · exact .here (closed l (Laws.IL.children_parent member))
      · exact .here (listed.level top subject member ▸ beside)
    | inside outer has child => exact .inside outer has (closed _ (Laws.IL.children_parent child))
  · exact inside_of listed (by rw [listed.named id subject found]; exact found) declared foundHandler inner

/-- **R and V give the law**: every handler a run takes from a scope occurrence its throw sees is one the law names. -/
theorem taken_handlersOf (listed : Listed program) {s : State} {thrower : Element} {level : Option ElementId}
    {held : List Element} (atLevel : HandlerLevel program thrower level held)
    (noScope : thrower.scope?.isSome = false) (foundThrower : program.element? thrower.header.id = some thrower)
    {record : Compensable} (placed : Placed program s record) (seen : Seen program s thrower level held record.scope)
    {h : ElementId} (carries : record.handler = some h) :
    ∃ handler, program.element? h = some handler ∧ HandlersOf program thrower handler := by
  obtain ⟨subject, found, lists, _, place⟩ := placed
  obtain ⟨notBody, notContext, process, sees⟩ := seen
  have inList := lists h carries
  obtain ⟨handler, foundHandler, isHandler, beside⟩ := listed.handlers record.subject subject found h inList
  refine ⟨handler, foundHandler, isHandler, .inl ⟨level, held, atLevel, ?_⟩⟩
  rcases place with body | context | ⟨holder, at_, stands, holds, handed, process'⟩
  · exact absurd body notBody
  · exact absurd context notContext
  have subjectOf : SubjectOf program handler subject.header.id := .inl ⟨subject, Laws.IL.element?_mem found, by
    rw [listed.named h handler foundHandler]; exact inList, rfl⟩
  have isLevel : (∃ l, held = program.children (some l)) ∨ ∃ top : Element, held = program.siblings top.header := by
    rcases atLevel with ⟨scope, _, _, _, _, made⟩ | ⟨_, _, top, _, made⟩
    · exact .inl ⟨_, made⟩
    · exact .inr ⟨top, made⟩
  have foundSelf : program.element? subject.header.id = some subject := by rw [listed.named _ _ found]; exact found
  suffices both : DeclaredIn program held subject ∧ TakenFrom program thrower level at_ from
    ⟨handler_declared listed isLevel found both.1 foundHandler beside, subject.header.id, subject, at_, subjectOf, foundSelf,
      both.2, handed⟩
  rcases sees holder stands at_ holds with own | same | ⟨passed, encloses, sub, ⟨inside, same, inHeld⟩⟩
  · -- an Event holds no element
    exfalso
    have within := handed_within handed thrower.header.id own _ _ found rfl
    have : ∀ {i o : ElementId}, Within program i o → ∃ scope, program.element? o = some scope ∧ scope.scope?.isSome = true := by
      intro i o w
      induction w with
      | parent f p => exact listed.nested _ _ _ f p
      | trans _ _ _ second => exact second
    obtain ⟨scope, foundScope, isScope⟩ := this within
    cases foundThrower.symm.trans foundScope
    rw [noScope] at isScope; cases isScope
  · subst same
    refine ⟨?_, .inl rfl⟩
    rcases atLevel with ⟨scope, _, _, _, isLevel, made⟩ | ⟨_, isNone, _, _, _⟩
    · rw [made]
      exact within_children listed (handed_within handed _ isLevel _ _ found rfl) _ found
    · obtain ⟨top, isTop, inProcess⟩ := process' isNone
      have : held = declaredAt program s record.scope := by
        rcases process isNone with same | gone | ⟨other, stands', not⟩
        · exact same
        · rw [stands] at gone; cases gone
        · cases stands.symm.trans stands'; exact absurd (isNone ▸ holds) not
      rw [this]
      rcases isTop with ⟨_, same⟩ | ⟨⟨within, foundTop⟩, _⟩
      · exact same ▸ .here inProcess
      · exact within_declared listed within top foundTop (.here inProcess) subject foundSelf
  · refine ⟨?_, .inr ⟨passed, encloses, sub, inside, same⟩⟩
    exact within_declared listed (handed_within handed _ same _ _ found rfl) passed encloses.2 inHeld subject found

/-- What R needs of a record another keeps as a child (`Compensable.children`), its holder being the record or the kept
record it lies directly within: under a handler it lies under the holder's subject; under a group it is an instance of the
holder's loop, or lies under the holder's subject and that subject names no handler, which would compensate it itself. A
group's nested run takes its children under the original throw, so that last clause is what lets the throw's level reach
them. -/
def KeptUnder (program : Program) (holder : ElementId) (holderHandler : Option ElementId) (child : CompensableChild) : Prop :=
  ∃ subject, program.element? child.subject = some subject ∧ (∀ id, child.handler = some id → id ∈ handlersOf subject) ∧
    (HandedUp program (some holder) subject.header.parent ∧
        (holderHandler = none → ∀ element, program.element? holder = some element → handlersOf element = []) ∨
      holderHandler = none ∧ child.subject = holder)

/-- **A loop's body groups its instances' records**: what a completing body finds retained in its own scope occurrence lies
in the group it makes as `KeptUnder` asks. -/
theorem body_kept {s : State} {record : Compensable} {child : CompensableChild} {holder : ScopeOccurrence} {subject : ElementId}
    (placed : Placed program s record) (inBody : BodyScope s record.scope) (stands : s.scopeOf? record.scope = some holder)
    (element : holder.element = some subject) (sameSubject : child.subject = record.subject)
    (sameHandler : child.handler = record.handler) : KeptUnder program subject none child := by
  obtain ⟨inner, found, lists, own, _⟩ := placed
  obtain ⟨other, stands', same⟩ := own inBody
  cases stands.symm.trans stands'
  exact ⟨inner, sameSubject ▸ found, fun id carried => lists id (sameHandler ▸ carried),
    .inr ⟨rfl, sameSubject.trans (Option.some.inj (same.symm.trans element))⟩⟩

/-- **A Scope keeps what its interior handed up**: a record retained in the scope occurrence a completing Scope `subject`
owns lies under it as `KeptUnder` asks, whether its handler or its group keeps it, where a group's subject names none. -/
theorem scope_kept {s : State} {record : Compensable} {child : CompensableChild} {holder : ScopeOccurrence} {subject : ElementId}
    {handler : Option ElementId} (placed : Placed program s record) (notBody : ¬ BodyScope s record.scope)
    (stands : s.scopeOf? record.scope = some holder) (element : holder.element = some subject)
    (owned : holder.occurrence.isSome = true) (uncalled : holder.calledInstance = none)
    (bare : handler = none → ∀ element, program.element? subject = some element → handlersOf element = [])
    (sameSubject : child.subject = record.subject) (sameHandler : child.handler = record.handler) :
    KeptUnder program subject handler child := by
  obtain ⟨inner, found, lists, _, place⟩ := placed
  refine ⟨inner, sameSubject ▸ found, fun id carried => lists id (sameHandler ▸ carried), .inl ⟨?_, bare⟩⟩
  rcases place with body | ⟨other, _, stands', _, _, unowned, _⟩ | ⟨other, level, stands', holds, handed, _⟩
  · exact absurd body notBody
  · cases stands.symm.trans stands'
    rw [unowned] at owned; cases owned
  · cases stands.symm.trans stands'
    cases holds with
    | root none_ => rw [none_] at element; cases element
    | called isCalled => rw [uncalled] at isCalled; cases isCalled
    | own own_ _ _ => cases own_.symm.trans element; exact handed
    | context _ _ unowned => rw [unowned] at owned; cases owned
    | group _ unowned => rw [unowned] at owned; cases owned

/-- Where the work of `element` stands when it completes, or an instance's body scope the instance's record goes to: in no
loop's body scope, and at the level its IL parent names, or in a boundary handler's context. This is the one fact about
placement that retaining a completion's record needs; `Laws.State.LiesIn` does not give it, since its `self` and `below`
cases also admit places no completion has. -/
def CompletesAt (program : Program) (s : State) (element : Element) (scope : ScopeOccurrenceId) : Prop :=
  ¬ BodyScope s scope ∧ (HandlerContext program s scope ∨
    ∃ holder level, s.scopeOf? scope = some holder ∧ HoldsLevel program holder level ∧ element.header.parent = level ∧
      (level = none → element ∈ declaredAt program s scope))

/-- **The record a completion makes satisfies R** where the completed work stands. -/
theorem made_placed {s : State} {record : Compensable} {subject : Element} (found : program.element? record.subject = some subject)
    (lists : ∀ id, record.handler = some id → id ∈ handlersOf subject) (stands : CompletesAt program s subject record.scope) :
    Placed program s record := by
  obtain ⟨notBody, place⟩ := stands
  refine ⟨subject, found, lists, fun body => absurd body notBody, ?_⟩
  rcases place with context | ⟨holder, level, at_, holds, parent, process⟩
  · exact .inr (.inl context)
  · exact .inr (.inr ⟨holder, level, at_, holds, parent ▸ .here, fun none_ =>
      ⟨subject, .inl ⟨parent.trans none_, rfl⟩, process none_⟩⟩)

/-- What reaches `level` from where a handlerless Scope lies also does from anywhere below it that reaches the Scope. -/
theorem handed_trans {level : Option ElementId} {id : ElementId} {scope : Element} (found : program.element? id = some scope)
    (bare : handlersOf scope = []) (reaches : HandedUp program level scope.header.parent) {parent : Option ElementId}
    (up : HandedUp program (some id) parent) : HandedUp program level parent := by
  generalize at_ : some id = from_ at up
  induction up with
  | here => subst at_; exact .up found bare reaches
  | up foundScope empty _ ih => exact .up foundScope empty ih

/-- **A handlerless Scope hands its records on where R wants them**: a record that stood in the scope occurrence the
completing Scope owned satisfies R once moved to where the Scope stood. -/
theorem moved_placed {s after : State} {record moved : Compensable} {scope : Element} {holder : ScopeOccurrence}
    (listed : Listed program) (placed : Placed program s record) (notBody : ¬ BodyScope s record.scope)
    (stood : s.scopeOf? record.scope = some holder) (element : holder.element = some scope.header.id)
    (owned : holder.occurrence.isSome = true) (uncalled : holder.calledInstance = none)
    (found : program.element? scope.header.id = some scope) (bare : handlersOf scope = [])
    (stands : CompletesAt program after scope moved.scope) (sameSubject : moved.subject = record.subject)
    (sameHandler : moved.handler = record.handler) : Placed program after moved := by
  obtain ⟨subject, foundSubject, lists, _, place⟩ := placed
  obtain ⟨notBody', place'⟩ := stands
  refine ⟨subject, sameSubject ▸ foundSubject, fun id same => lists id (sameHandler ▸ same), fun body => absurd body notBody', ?_⟩
  have inner : HandedUp program (some scope.header.id) subject.header.parent := by
    rcases place with body | ⟨other, _, stood', _, _, unowned, _⟩ | ⟨other, level, stood', holds, handed, _⟩
    · exact absurd body notBody
    · cases stood.symm.trans stood'; rw [unowned] at owned; cases owned
    · cases stood.symm.trans stood'
      cases holds with
      | root none_ => rw [none_] at element; cases element
      | called isCalled => rw [uncalled] at isCalled; cases isCalled
      | own own_ _ _ => cases own_.symm.trans element; exact handed
      | context _ _ unowned => rw [unowned] at owned; cases owned
      | group _ unowned => rw [unowned] at owned; cases owned
  rcases place' with context | ⟨target, level, at_, holds, parent, process⟩
  · exact .inr (.inl context)
  refine .inr (.inr ⟨target, level, at_, holds, handed_trans found bare (parent ▸ .here) inner, fun none_ => ?_⟩)
  have foundSelf : program.element? subject.header.id = some subject := by rw [listed.named _ _ foundSubject]; exact foundSubject
  exact ⟨scope, .inr ⟨⟨handed_within inner _ rfl _ _ foundSelf rfl, found⟩, parent.trans none_⟩, process none_⟩

/-- **A group keeps the throw's reach**: what reaches a level from where a group's subject lies also does from where a
child kept directly under that group lies, so the nested run takes under the throw only what the law lets it. -/
theorem group_handed {level : Option ElementId} {holder : ElementId} {element subject : Element} {child : CompensableChild}
    (found : program.element? holder = some element) (reaches : HandedUp program level element.header.parent)
    (kept : KeptUnder program holder none child) (foundChild : program.element? child.subject = some subject) :
    HandedUp program level subject.header.parent := by
  obtain ⟨inner, foundInner, _, place⟩ := kept
  cases foundChild.symm.trans foundInner
  rcases place with ⟨handed, bare⟩ | ⟨_, same⟩
  · have climbs : ∀ parent, HandedUp program (some holder) parent → HandedUp program level parent := by
      intro parent up
      generalize at_ : some holder = from_ at up
      induction up with
      | here => subst at_; exact .up found (bare rfl element found) reaches
      | up foundScope empty _ ih => exact .up foundScope empty ih
    exact climbs _ handed
  · rw [same] at foundChild; cases found.symm.trans foundChild; exact reaches

/-- **A handler's begin gives R for what it restores**: a child kept directly under `record`, retained in the context its
handler `h` was begun in, stands at the level of `record`'s subject. -/
theorem begun_placed (listed : Listed program) {s : State} {record begun : Compensable} {child : CompensableChild}
    {subject : Element} {h : ElementId} {holder : ScopeOccurrence} (found : program.element? record.subject = some subject)
    (carries : record.handler = some h) (inList : h ∈ handlersOf subject)
    (kept : KeptUnder program record.subject record.handler child)
    (sameSubject : begun.subject = child.subject) (sameHandler : begun.handler = child.handler)
    (stands : s.scopeOf? begun.scope = some holder) (element : holder.element = some h)
    (unowned : holder.occurrence = none) (uncalled : holder.calledInstance = none) : Placed program s begun := by
  obtain ⟨inner, foundInner, lists, place⟩ := kept
  obtain ⟨handler, foundHandler, isHandler, _⟩ := listed.handlers record.subject subject found h inList
  have name : handler.header.id = h := listed.named h handler foundHandler
  refine ⟨inner, sameSubject ▸ foundInner, fun id same => lists id (sameHandler ▸ same), ?_, .inr (.inr ?_)⟩
  · rintro ⟨other, id, _, atScope, owner, _⟩
    cases stands.symm.trans atScope
    rw [unowned] at owner; cases owner
  rcases place with ⟨handed, _⟩ | ⟨bare, _⟩
  · refine ⟨holder, some record.subject, stands, ?_, handed, fun none_ => nomatch none_⟩
    refine .context (handler := handler) (name ▸ element) (name ▸ foundHandler) unowned uncalled isHandler (.inl ?_)
    exact ⟨subject, Laws.IL.element?_mem found, name ▸ inList, (listed.named _ _ found).symm⟩
  · rw [carries] at bare; cases bare

/-! ## The completion hook -/

/-- What `Placed` reads of a state besides the record. -/
structure SamePlaces (s t : State) : Prop where
  scopes : t.scopeMap = s.scopeMap
  occurrences : t.occurrenceMap = s.occurrenceMap
  instances : t.slots.instances = s.slots.instances

namespace SamePlaces

variable {s t : State}

theorem scopeOf? (same : SamePlaces s t) (scope : ScopeOccurrenceId) : t.scopeOf? scope = s.scopeOf? scope := by
  simp only [State.scopeOf?, same.scopes]

theorem occurrence? (same : SamePlaces s t) (id : OccurrenceId) : t.occurrence? id = s.occurrence? id := by
  simp only [State.occurrence?, same.occurrences]

theorem body (same : SamePlaces s t) (scope : ScopeOccurrenceId) : BodyScope t scope ↔ BodyScope s scope := by
  simp only [BodyScope, same.scopeOf?, same.occurrence?]

theorem context (same : SamePlaces s t) (scope : ScopeOccurrenceId) :
    HandlerContext program t scope ↔ HandlerContext program s scope := by
  simp only [HandlerContext, same.scopeOf?]

theorem declared (same : SamePlaces s t) (scope : ScopeOccurrenceId) : declaredAt program t scope = declaredAt program s scope := by
  simp only [declaredAt, same.scopes, same.instances]

theorem placed (same : SamePlaces s t) {record : Compensable} : Placed program t record ↔ Placed program s record := by
  simp only [Placed, same.scopeOf?, same.body, same.context, same.declared]

theorem completesAt (same : SamePlaces s t) {element : Element} {scope : ScopeOccurrenceId} :
    CompletesAt program t element scope ↔ CompletesAt program s element scope := by
  simp only [CompletesAt, same.scopeOf?, same.body, same.context, same.declared]

end SamePlaces

/-- Where a completion's record goes (`Feature.Compensation.placement`): where the completed work stands, or, for a
loop's instance, to the scope occurrence its body holds the instances in. -/
def GoesTo (program : Program) (s : State) (element : Element) (target : ScopeOccurrenceId) : Prop :=
  CompletesAt program s element target ∨
    BodyScope s target ∧ (element.envelope?.bind (·.multiInstance)).isSome = true ∧
      ∃ holder, s.scopeOf? target = some holder ∧ holder.element = some element.header.id

/-- A record retained in the scope occurrence the completing `occurrence` owns, which its completion takes. -/
def Collects (ctx : Ctx) (occurrence : Occurrence) (state : State) (owned : ScopeOccurrence) : Prop :=
  Feature.Compensation.ownedScope? ctx occurrence state = some owned ∧
    ∃ record ∈ state.slots.compensation.retained.values, owned.id = record.scope

/-- What the scope occurrence `owned` a completing `occurrence` collects from is: its own, of its own element, no called
instance's root, and a loop's body scope exactly where the element loops and the occurrence is no instance of it. -/
def OwnsOwn (ctx : Ctx) (occurrence : Occurrence) (state : State) (owned : ScopeOccurrence) : Prop :=
  state.scopeOf? owned.id = some owned ∧ owned.element = some occurrence.element ∧ owned.calledInstance = none ∧
    (BodyScope state owned.id ↔
      (((ctx.program.element? occurrence.element).bind (·.envelope?)).bind (·.multiInstance)).isSome = true ∧
        Feature.Compensation.isInstance occurrence state = false)

/-- **`Hooks.completed` keeps R** (`Feature.Compensation.completed`), given where the completing work's record goes and that
the scope occurrence it owns is its own, each asked only of a completion that writes: one with a handler, or one that
collects a record. Every other completion, a boundary's among them, which no element names, changes no record. `goes`
reads the role the state itself gives (`scopeRole`). -/
theorem completed_placed {ctx : Ctx} (listed : Listed ctx.program) {occurrence : Occurrence} {state after : State}
    (indexed : Laws.State.RetainedIndexed state.slots.compensation)
    (placed : ∀ record ∈ state.slots.compensation.retained.values, Placed ctx.program state record)
    (goes : ∀ element handler target, ctx.program.element? occurrence.element = some element →
      Feature.Compensation.placement ctx occurrence state = some (handler, target) →
        (handler.isSome = true ∨ ∃ owned, Collects ctx occurrence state owned) → GoesTo ctx.program state element target)
    (owns : ∀ owned, (Feature.Compensation.placement ctx occurrence state).isSome = true → Collects ctx occurrence state owned →
      OwnsOwn ctx occurrence state owned)
    (ran : Feature.Compensation.completed ctx occurrence state = .ok after) :
    ∀ record ∈ after.slots.compensation.retained.values, Placed ctx.program after record := by
  have collects_exists : ∀ {owned}, Collects ctx occurrence state owned →
      ∃ element, ctx.program.element? occurrence.element = some element := by
    intro owned ⟨isOwned, _⟩
    have isScope := (Laws.Compensation.ownedScope_spec owned isOwned).2.2
    cases at_ : ctx.program.element? occurrence.element with
    | none => rw [at_] at isScope; cases isScope
    | some element => exact ⟨element, rfl⟩
  have old : ∀ {taken : List Issue} {record : Compensable},
      record ∈ (state.slots.compensation.retained.without taken).values → record ∈ state.slots.compensation.retained.values := by
    intro taken record member
    obtain ⟨k, at_⟩ := Laws.State.Keyed.mem_values_iff.mp member
    rw [Laws.State.without_getElem?] at at_
    split at at_
    · cases at_
    · exact Laws.State.Keyed.mem_values_iff.mpr ⟨k, at_⟩
  rcases Laws.Compensation.completed_spec indexed ran with ⟨_, rfl⟩ | ⟨handler, target, inner, chosen, _, isInner, rest⟩
  · exact placed
  have carried := (Laws.Compensation.placement_from chosen).2
  have collected : ∀ {source}, source ∈ inner → ∃ owned, Collects ctx occurrence state owned ∧ owned.id = source.scope := by
    intro source inside
    obtain ⟨kept, owned, isOwned, at_⟩ := (isInner source).mp inside
    exact ⟨owned, ⟨isOwned, source, kept, at_⟩, at_⟩
  rcases rest with ⟨retains, rfl⟩ | ⟨made, retains, subject, scope, _, _, _, rfl⟩
  · have same : SamePlaces state (state.retain (inner.map (·.completion)) (inner.map fun record => { record with scope := target })) := by
      rw [Laws.State.retain_eq]; exact ⟨rfl, rfl, rfl⟩
    intro record member
    rw [same.placed]
    rw [Laws.State.retain_eq] at member
    rcases Laws.Compensation.mem_adding member with stayed | moved
    · exact placed record (old stayed)
    obtain ⟨source, inside, rfl⟩ := List.mem_map.mp moved
    obtain ⟨kept, _⟩ := (isInner source).mp inside
    obtain ⟨owned, collects, at_⟩ := collected inside
    have isOwned := collects.1
    obtain ⟨element, found⟩ := collects_exists collects
    have name : element.header.id = occurrence.element := listed.named _ _ found
    have foundSelf : ctx.program.element? element.header.id = some element := name ▸ found
    have goesTo := goes element handler target found chosen (.inr ⟨owned, collects⟩)
    obtain ⟨none_, plain⟩ := retains.resolve_left (by simp)
    have notLoop : ((ctx.program.element? occurrence.element).bind (·.envelope?)).bind (·.multiInstance) = none := by
      have filled : inner.isEmpty = false := by cases inner with | nil => cases inside | cons => rfl
      simp only [filled, Bool.not_false, Bool.and_true, Bool.or_eq_false_iff] at plain
      have plain := plain.2
      cases envelope : (ctx.program.element? occurrence.element).bind (·.envelope?) with
      | none => rfl
      | some value => simpa [envelope] using plain
    have bare : handlersOf element = [] := by
      have first : (element.envelope?.bind (·.compensationHandlers.head?)) = none := by
        have at_ := chosen
        unfold Feature.Compensation.placement at at_
        simp only [found, Option.bind_some] at at_ notLoop
        rw [notLoop] at at_
        simp only [Option.isSome_none, Bool.false_and, Bool.false_eq_true, ite_false] at at_
        repeat' split at at_
        all_goals first
          | exact (Prod.mk.inj (Option.some.inj at_)).1.trans none_
          | cases at_
      unfold handlersOf
      cases has : element.envelope? with
      | none => rfl
      | some envelope => simpa [has] using first
    obtain ⟨stands, ownElement, uncalled, bodyIff⟩ := owns owned (by rw [chosen]; rfl) collects
    have notBody : ((ctx.program.element? occurrence.element).bind (·.envelope?)).bind (·.multiInstance) = none →
        ¬ BodyScope state owned.id := fun none_ isBody => by
      have loops := (bodyIff.mp isBody).1
      rw [none_] at loops; cases loops
    have goesTo' : CompletesAt ctx.program state element target := by
      refine goesTo.resolve_right fun ⟨_, loops, _⟩ => ?_
      simp only [found, Option.bind_some] at notLoop
      rw [notLoop] at loops; cases loops
    exact moved_placed listed (placed source kept) (at_ ▸ notBody notLoop) (at_ ▸ stands) (ownElement.trans (congrArg some name.symm))
      (by rw [(Laws.Compensation.ownedScope_spec owned isOwned).2.1]; rfl) uncalled foundSelf bare goesTo' rfl rfl
  · have same : SamePlaces state (state.issuePosition.1.retain (inner.map (·.completion)) [made]) := by
      rw [Laws.State.retain_eq, Laws.State.issuePosition_eq]; exact ⟨rfl, rfl, rfl⟩
    intro record member
    rw [same.placed]
    rw [Laws.State.retain_eq, Laws.State.issuePosition_eq] at member
    rcases Laws.Compensation.mem_adding member with stayed | new
    · exact placed record (old stayed)
    obtain rfl := List.mem_singleton.mp new
    have writes : handler.isSome = true ∨ ∃ owned, Collects ctx occurrence state owned := by
      refine retains.2.1.imp_right fun grouped => ?_
      cases inner with
      | nil => simp at grouped
      | cons first _ => obtain ⟨owned, collects, _⟩ := collected (List.mem_cons_self ..); exact ⟨owned, collects⟩
    obtain ⟨element, found⟩ : ∃ element, ctx.program.element? occurrence.element = some element := by
      rcases writes with named | ⟨_, collects⟩
      · obtain ⟨id, has⟩ := Option.isSome_iff_exists.mp named
        obtain ⟨element, _, found, _⟩ := carried id has
        exact ⟨element, found⟩
      · exact collects_exists collects
    have name : element.header.id = occurrence.element := listed.named _ _ found
    have goesTo := goes element handler target found chosen writes
    have lists : ∀ id, record.handler = some id → id ∈ handlersOf element := by
      intro id carries
      obtain ⟨other, envelope, found', has, inList⟩ := carried id (retains.2.2.symm.trans carries)
      cases found.symm.trans found'
      simpa only [handlersOf, has, Option.map_some, Option.getD_some] using inList
    rcases goesTo with stands | ⟨isBody, _, holder, at_, own⟩
    · exact made_placed (subject ▸ found) lists (scope ▸ stands)
    · exact ⟨element, subject ▸ found, lists, fun _ => ⟨holder, scope ▸ at_, by rw [own, subject, name]⟩, .inl (scope ▸ isBody)⟩

/-! ## The kept forest, and what a begin hands back of it -/

/-- `child` lies directly within the kept record of `children` that its group key's last position names. -/
def HeldIn (children : List CompensableChild) (child holder : CompensableChild) : Prop :=
  holder ∈ children ∧ child.group = holder.group ++ [holder.completion]

/-- Every record `record` keeps, at any depth, lies under what keeps it directly (`KeptUnder`): under `record` itself where
its group key is empty, else under the kept record that key names. -/
def ForestKept (program : Program) (record : Compensable) : Prop :=
  ∀ child ∈ record.children.values,
    (child.group = [] → KeptUnder program record.subject record.handler child) ∧
      (child.group ≠ [] → ∃ holder, HeldIn record.children.values child holder ∧
        KeptUnder program holder.subject holder.handler child)

/-- `KeptUnder` reads a child's subject and handler alone. -/
theorem KeptUnder.congr {holder : ElementId} {handler : Option ElementId} {child other : CompensableChild}
    (kept : KeptUnder program holder handler child) (subject : other.subject = child.subject)
    (sameHandler : other.handler = child.handler) : KeptUnder program holder handler other := by
  obtain ⟨element, found, lists, place⟩ := kept
  exact ⟨element, subject ▸ found, fun id same => lists id (sameHandler ▸ same), by rw [subject]; exact place⟩

/-- What `Feature.Compensation.releaseKept` hands back for each direct child: that child's own record, keeping exactly
the records of `below` whose group key starts with its position, one group shallower. -/
theorem releaseKept_mem (context : ScopeOccurrenceId) : ∀ (direct below : List CompensableChild) (begun : Compensable),
    (direct.map (·.completion)).Nodup → begun ∈ Feature.Compensation.releaseKept context direct below →
    ∃ child ∈ direct, begun.subject = child.subject ∧ begun.handler = child.handler ∧ begun.scope = context ∧
      begun.children = Feature.Compensation.childRecords
        ((below.filter (·.group.head? == some child.completion)).map fun record => { record with group := record.group.tail })
  | [], _, _, _, member => by simp [Feature.Compensation.releaseKept] at member
  | first :: direct, below, begun, distinct, member => by
    unfold Feature.Compensation.releaseKept at member
    simp only [List.partition_eq_filter_filter, List.mem_cons] at member
    rw [List.map_cons, List.nodup_cons] at distinct
    rcases member with rfl | later
    · exact ⟨first, List.mem_cons_self .., rfl, rfl, rfl, rfl⟩
    · obtain ⟨child, inside, subject, handler, scope, children⟩ := releaseKept_mem context direct _ begun distinct.2 later
      refine ⟨child, List.mem_cons_of_mem _ inside, subject, handler, scope, children.trans ?_⟩
      congr 2
      rw [List.filter_filter]
      refine List.filter_congr fun record _ => ?_
      by_cases head : record.group.head? = some child.completion
      · have apart : child.completion ≠ first.completion := fun same => distinct.1 (same ▸ List.mem_map_of_mem inside)
        simp [head, apart]
      · simp [head]

/-- **A begin keeps the forest**: each record it hands back was kept directly under `record` as `KeptUnder` asks, and what
it keeps in turn is a forest again. -/
theorem begunChildren_forest {record begun : Compensable} {context : ScopeOccurrenceId}
    (keyed : Laws.State.Keyed.KeyedOn (·.completion) record.children)
    (forest : ForestKept program record)
    (member : begun ∈ Feature.Compensation.begunChildren record context) :
    (∃ child ∈ record.children.values, KeptUnder program record.subject record.handler child ∧ begun.subject = child.subject ∧
        begun.handler = child.handler) ∧ begun.scope = context ∧ ForestKept program begun := by
  have distinct : (record.children.values.map (·.completion)).Nodup := by
    rw [Laws.State.Keyed.values_eq]; exact Laws.State.Keyed.values_nodup keyed
  rw [Laws.Compensation.begunChildren_eq] at member
  obtain ⟨child, inside, subject, handler, scope, children⟩ :=
    releaseKept_mem context _ _ begun (distinct.sublist (List.filter_sublist.map _)) member
  obtain ⟨isChild, bare⟩ := List.mem_filter.mp inside
  have direct : child.group = [] := List.isEmpty_iff.mp bare
  refine ⟨⟨child, isChild, (forest child isChild).1 direct, subject, handler⟩, scope, ?_⟩
  generalize listed_ : ((record.children.values.filter fun child => !child.group.isEmpty).filter
    (·.group.head? == some child.completion)).map (fun record => { record with group := record.group.tail }) = handed at children
  have distinct' : (handed.map (·.completion)).Nodup := by
    rw [← listed_, List.map_map]
    exact distinct.sublist ((List.filter_sublist.trans List.filter_sublist).map _)
  have members : ∀ {c : CompensableChild}, c ∈ begun.children.values ↔ c ∈ handed := by
    intro c
    rw [children, Laws.State.Keyed.values_eq, Laws.Compensation.childRecords_eq]
    exact Laws.State.Keyed.mem_ofList distinct'
  have from_ : ∀ {c : CompensableChild}, c ∈ handed ↔ ∃ original ∈ record.children.values, ∃ rest,
      original.group = child.completion :: rest ∧ c = { original with group := rest } := by
    intro c
    rw [← listed_]
    simp only [List.mem_map, List.mem_filter, beq_iff_eq]
    constructor
    · rintro ⟨original, ⟨⟨at_, _⟩, head⟩, rfl⟩
      obtain ⟨rest, same⟩ := List.head?_eq_some_iff.mp head
      exact ⟨original, at_, rest, same, by rw [same]; rfl⟩
    · rintro ⟨original, at_, rest, same, rfl⟩
      exact ⟨original, ⟨⟨at_, by simp [same]⟩, by simp [same]⟩, by rw [same]; rfl⟩
  intro c at_
  obtain ⟨original, isKept, rest, group, rfl⟩ := from_.mp (members.mp at_)
  obtain ⟨holder, ⟨isHolder, within⟩, kept⟩ := (forest original isKept).2 (by simp [group])
  rw [group] at within
  constructor
  · intro none_
    subst none_
    have shape : holder.group = [] ∧ holder.completion = child.completion := by
      cases at_group : holder.group with
      | nil => rw [at_group] at within; simpa using within.symm
      | cons _ _ => rw [at_group] at within; simp at within
    have same : holder = child := keyed.eq_of_key (by rw [← Laws.State.Keyed.values_eq]; exact isHolder)
      (by rw [← Laws.State.Keyed.values_eq]; exact isChild) shape.2
    subst same
    exact (subject ▸ handler ▸ kept : KeptUnder program begun.subject begun.handler original).congr rfl rfl
  · intro deeper
    cases at_group : holder.group with
    | nil => rw [at_group] at within; simp at within; exact absurd within.2 deeper
    | cons first above =>
      rw [at_group] at within
      simp only [List.cons_append, List.cons.injEq] at within
      refine ⟨{ holder with group := above }, ⟨members.mpr (from_.mpr ⟨holder, isHolder, above, by rw [at_group, within.1], rfl⟩), within.2⟩, ?_⟩
      exact kept.congr rfl rfl

/-- **What a handler's begin restores satisfies R and is a forest again**: for the records `beginHandler` retains in the
context it entered for `record`'s handler `h`. -/
theorem restored_placed (listed : Listed program) {s : State} {record begun : Compensable} {context : ScopeOccurrenceId}
    {subject : Element} {h : ElementId} {holder : ScopeOccurrence} (found : program.element? record.subject = some subject)
    (carries : record.handler = some h) (inList : h ∈ handlersOf subject)
    (keyed : Laws.State.Keyed.KeyedOn (·.completion) record.children) (forest : ForestKept program record)
    (stands : s.scopeOf? context = some holder) (element : holder.element = some h)
    (unowned : holder.occurrence = none) (uncalled : holder.calledInstance = none)
    (member : begun ∈ Feature.Compensation.begunChildren record context) :
    Placed program s begun ∧ ForestKept program begun := by
  obtain ⟨⟨child, _, kept, sameSubject, sameHandler⟩, scope, again⟩ := begunChildren_forest keyed forest member
  exact ⟨begun_placed listed found carries inList kept sameSubject sameHandler (scope ▸ stands) element unowned uncalled, again⟩

/-- **A record that collects others keeps a forest**: it holds each flat, itself and what it keeps, so the rule holds at
every depth where each collected record keeps a forest and lies under the new record as `KeptUnder` asks. -/
theorem collected_forest {record : Compensable} {inner : List Compensable}
    (apart : ((inner.flatMap Feature.Compensation.keptRecords).map (·.completion)).Nodup)
    (children : record.children = Feature.Compensation.childRecords (inner.flatMap Feature.Compensation.keptRecords))
    (lies : ∀ source ∈ inner, ∀ child : CompensableChild, child.subject = source.subject → child.handler = source.handler →
      KeptUnder program record.subject record.handler child)
    (forests : ∀ source ∈ inner, ForestKept program source) : ForestKept program record := by
  have values : ∀ child, child ∈ record.children.values ↔
      ∃ kept ∈ inner, child ∈ Feature.Compensation.keptRecords kept := fun child => by
    rw [children, Laws.State.Keyed.values_eq, Laws.Compensation.childRecords_eq, Laws.State.Keyed.mem_ofList apart,
      List.mem_flatMap]
  intro child inside
  obtain ⟨source, member, at_⟩ := (values child).mp inside
  have below : ∀ kept ∈ source.children.values,
      { kept with group := source.completion :: kept.group } ∈ record.children.values := fun kept keptIn =>
    (values _).mpr ⟨source, member, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨kept, keptIn, rfl⟩)⟩
  rcases List.mem_cons.mp at_ with rfl | later
  · exact ⟨fun _ => lies source member _ rfl rfl, fun deeper => absurd rfl deeper⟩
  · obtain ⟨old, oldIn, rfl⟩ := List.mem_map.mp later
    refine ⟨fun none_ => (List.cons_ne_nil _ _ none_).elim, fun _ => ?_⟩
    by_cases direct : old.group = []
    · exact ⟨_, ⟨(values _).mpr ⟨source, member, List.mem_cons_self ..⟩, by simp [direct]⟩,
        ((forests source member old oldIn).1 direct).congr rfl rfl⟩
    · obtain ⟨holder, ⟨holderIn, within⟩, kept⟩ := (forests source member old oldIn).2 direct
      exact ⟨_, ⟨below holder holderIn, by simp [within]⟩, kept.congr rfl rfl⟩

/-- **`Hooks.completed` keeps the forest rule** (`Feature.Compensation.completed`): every record retained after a
completion keeps a forest, given that every one retained before did, that the retained records' positions are apart, and
what the owned scope occurrence is (`OwnsOwn`). -/
theorem completed_forest {ctx : Ctx} {occurrence : Occurrence} {state after : State}
    (indexed : Laws.State.RetainedIndexed state.slots.compensation)
    (apart : ((state.slots.compensation.retained.values.flatMap Feature.Compensation.keptRecords).map (·.completion)).Nodup)
    (placed : ∀ record ∈ state.slots.compensation.retained.values, Placed ctx.program state record)
    (forests : ∀ record ∈ state.slots.compensation.retained.values, ForestKept ctx.program record)
    (owns : ∀ owned, (Feature.Compensation.placement ctx occurrence state).isSome = true → Collects ctx occurrence state owned →
      OwnsOwn ctx occurrence state owned)
    (ran : Feature.Compensation.completed ctx occurrence state = .ok after) :
    ∀ record ∈ after.slots.compensation.retained.values, ForestKept ctx.program record := by
  have old : ∀ {taken : List Issue} {record : Compensable},
      record ∈ (state.slots.compensation.retained.without taken).values → record ∈ state.slots.compensation.retained.values := by
    intro taken record member
    obtain ⟨k, at_⟩ := Laws.State.Keyed.mem_values_iff.mp member
    rw [Laws.State.without_getElem?] at at_
    split at at_
    · cases at_
    · exact Laws.State.Keyed.mem_values_iff.mpr ⟨k, at_⟩
  rcases Laws.Compensation.completed_spec indexed ran with ⟨_, rfl⟩ | ⟨handler, target, inner, chosen, perm, isInner, rest⟩
  · exact forests
  rcases rest with ⟨_, rfl⟩ | ⟨made, retains, subject, _, _, _, children, rfl⟩
  · intro record member
    rw [Laws.State.retain_eq] at member
    rcases Laws.Compensation.mem_adding member with stayed | moved
    · exact forests record (old stayed)
    · obtain ⟨source, inside, rfl⟩ := List.mem_map.mp moved
      exact forests source ((isInner source).mp inside).1
  · intro record member
    rw [Laws.State.retain_eq, Laws.State.issuePosition_eq] at member
    rcases Laws.Compensation.mem_adding member with stayed | new
    · exact forests record (old stayed)
    obtain rfl := List.mem_singleton.mp new
    refine collected_forest ?_ children ?_ fun source inside => forests source ((isInner source).mp inside).1
    · have part : ((state.slots.compensation.retained.values.filter fun record =>
          (Feature.Compensation.ownedScope? ctx occurrence state).any (·.id == record.scope)).flatMap
            Feature.Compensation.keptRecords).Sublist
          (state.slots.compensation.retained.values.flatMap Feature.Compensation.keptRecords) := by
        generalize state.slots.compensation.retained.values = all
        induction all with
        | nil => exact .slnil
        | cons first rest more =>
          simp only [List.filter_cons, List.flatMap_cons]
          split
          · exact (List.Sublist.refl _).append more
          · exact more.trans (List.sublist_append_right _ _)
      exact ((perm.flatMap_right _).map _).nodup_iff.mpr (apart.sublist (part.map _))
    · intro source inside child sameSubject sameHandler
      obtain ⟨kept, owned, isOwned, at_⟩ := (isInner source).mp inside
      have isScope := (Laws.Compensation.ownedScope_spec owned isOwned).2.2
      obtain ⟨stands, ownElement, uncalled, bodyIff⟩ := owns owned (by rw [chosen]; rfl) ⟨isOwned, source, kept, at_⟩
      have carries : record.handler = handler := retains.2.2
      rw [subject]
      by_cases isBody : BodyScope state owned.id
      · obtain ⟨loops, plain⟩ := bodyIff.mp isBody
        have bare : handler = none := by
          have at_ := chosen
          unfold Feature.Compensation.placement at at_
          simp only [plain, loops, isScope, Bool.and_self, Bool.false_eq_true, ite_true, ite_false] at at_
          repeat' split at at_
          all_goals first
            | exact (Prod.mk.inj (Option.some.inj at_)).1.symm
            | cases at_
        rw [carries, bare]
        exact body_kept (placed source kept) (at_ ▸ isBody) (at_ ▸ stands) ownElement sameSubject sameHandler
      · rw [carries]
        refine scope_kept (placed source kept) (at_ ▸ isBody) (at_ ▸ stands) ownElement
          (by rw [(Laws.Compensation.ownedScope_spec owned isOwned).2.1]; rfl) uncalled ?_ sameSubject sameHandler
        intro none_ element found
        have first : (element.envelope?.bind (·.compensationHandlers.head?)) = none := by
          have at_ := chosen
          unfold Feature.Compensation.placement at at_
          have notLoop : ¬ ((((ctx.program.element? occurrence.element).bind (·.envelope?)).bind (·.multiInstance)).isSome = true ∧
              Feature.Compensation.isInstance occurrence state = false) := fun both => isBody (bodyIff.mpr both)
          simp only [found, Option.bind_some] at at_ notLoop
          repeat' split at at_
          all_goals first
            | exact (Prod.mk.inj (Option.some.inj at_)).1.trans none_
            | (cases at_; done)
            | (rename_i both
               exact absurd ⟨((Bool.and_eq_true _ _).mp both).1,
                 by simpa using ‹¬ Feature.Compensation.isInstance occurrence state = true›⟩ notLoop)
        unfold handlersOf
        cases has : element.envelope? with
        | none => rfl
        | some envelope => simpa [has] using first

end K5b.Retention
