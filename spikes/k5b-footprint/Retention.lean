import Kernel.Laws.Flow.Walk
import Kernel.Laws.State.Invariant
import Kernel.Laws.IL.Types
import Kernel.Laws.Compensation
import Kernel.Laws.State.RemovalKeeps
import Kernel.Laws.State.Enter
import Kernel.Proofs.Compensation.Compacts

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

/-! ## What entering, clearing and leaving keep -/

/-- What `Placed` reads of a state at the one scope occurrence `scope` a record stands in: its entry, its instance slot,
and the role of the occurrence that owns it. -/
structure SameAt (s t : State) (scope : ScopeOccurrenceId) : Prop where
  entry : t.scopeMap[scope]? = s.scopeMap[scope]?
  instance_ : t.slots.instances[scope]? = s.slots.instances[scope]?
  owner : ∀ holder id, s.scopeOf? scope = some holder → holder.occurrence = some id →
    (t.occurrence? id).map (·.role) = (s.occurrence? id).map (·.role)

/-- A record's place is kept where its own scope occurrence is, whatever else changed. -/
theorem SameAt.placed {s t : State} {record : Compensable} (same : SameAt s t record.scope)
    (placed : Placed program s record) : Placed program t record := by
  have entry : t.scopeOf? record.scope = s.scopeOf? record.scope := by
    rw [Laws.State.scopeOf?_def, Laws.State.scopeOf?_def, same.entry]
  have body : BodyScope t record.scope ↔ BodyScope s record.scope := by
    unfold BodyScope
    rw [entry]
    constructor
    · rintro ⟨holder, id, body, at_, owns, found, role⟩
      have kept := same.owner holder id at_ owns
      rw [found, Option.map_some] at kept
      obtain ⟨other, there, sameRole⟩ := Option.map_eq_some_iff.mp kept.symm
      exact ⟨holder, id, other, at_, owns, there, sameRole.trans role⟩
    · rintro ⟨holder, id, body, at_, owns, found, role⟩
      have kept := same.owner holder id at_ owns
      rw [found, Option.map_some] at kept
      obtain ⟨other, there, sameRole⟩ := Option.map_eq_some_iff.mp kept
      exact ⟨holder, id, other, at_, owns, there, sameRole.trans role⟩
  have declared : declaredAt program t record.scope = declaredAt program s record.scope := by
    simp only [declaredAt, same.entry, same.instance_]
  have context : HandlerContext program t record.scope ↔ HandlerContext program s record.scope := by
    simp only [HandlerContext, entry]
  simpa only [Placed, entry, body, context, declared] using placed

/-- A state that lost scope occurrences and occurrences keeps the place of a record whose scope occurrence it kept: a
scope occurrence that stands in a well-formed state has its owner standing there (`Owned.scopeOwners`). -/
theorem SameAt.shrunk {s t : State} (before : Laws.State.WellFormed program s) (after : Laws.State.WellFormed program t)
    {scope : ScopeOccurrenceId} (entry : t.scopeMap[scope]? = s.scopeMap[scope]?)
    (instance_ : t.slots.instances[scope]? = s.slots.instances[scope]?)
    (fewer : ∀ occurrence ∈ t.occurrences, occurrence ∈ s.occurrences) : SameAt s t scope := by
  refine ⟨entry, instance_, fun holder id at_ owns => ?_⟩
  have stands : t.scopeOf? scope = some holder := by
    rw [Laws.State.scopeOf?_def, entry, ← Laws.State.scopeOf?_def]; exact at_
  obtain ⟨occurrence, inside, rfl, _⟩ := after.owned.scopeOwners holder (Laws.State.scopeOf?_some stands).1 id owns
  rw [Laws.State.occurrence?_of_mem after.distinct.occurrencesKeyed inside,
    Laws.State.occurrence?_of_mem before.distinct.occurrencesKeyed (fewer _ inside)]

/-- **Clearing keeps R** (`State.clearInside`): of a well-formed state cleared into one, every record still retained
stands where it stood. -/
theorem clearInside_placed {le : Issue → Issue → Bool} {s : State} {scope : ScopeOccurrenceId} {keep : List OccurrenceId}
    (before : Laws.State.WellFormed program s) (after : Laws.State.WellFormed program (s.clearInside le scope keep))
    (placed : ∀ record ∈ s.slots.compensation.retained.values, Placed program s record) :
    ∀ record ∈ (s.clearInside le scope keep).slots.compensation.retained.values,
      record ∈ s.slots.compensation.retained.values ∧ Placed program (s.clearInside le scope keep) record := by
  intro record member
  obtain ⟨k, at_⟩ := Laws.State.Keyed.mem_values_iff.mp member
  rw [Laws.State.clearInside_retained before.retainedIn, Std.ExtTreeMap.getElem?_filter'] at at_
  obtain ⟨found, outside⟩ := Option.filter_eq_some_iff.mp at_
  have old := Laws.State.Keyed.mem_values_iff.mpr ⟨k, found⟩
  refine ⟨old, (SameAt.shrunk before after ?_ ?_ ?_).placed (placed record old)⟩
  · rw [Laws.State.clearInside_scopeMap before.distinct.scopesKeyed, Std.ExtTreeMap.getElem?_filter']
    cases entry : s.scopeMap[record.scope]? with
    | none => rfl
    | some holder =>
      have key : holder.id = record.scope := before.distinct.scopesKeyed _ _ entry
      simp only [Option.filter, key, outside, ite_true]
  · obtain ⟨_, made⟩ := Laws.State.clearInside_eq (le := le) s scope keep
    rw [made]
    simp only [Std.ExtTreeMap.getElem?_filter']
    cases s.slots.instances[record.scope]? with
    | none => rfl
    | some data => simp only [Option.filter, outside, ite_true]
  · intro occurrence inside
    rw [Laws.State.clearInside_occurrences before.rangeKeyed] at inside
    exact (List.mem_filter.mp inside).1

/-- **Leaving keeps R** (`State.leaveScope`). -/
theorem leaveScope_placed {le : Issue → Issue → Bool} {s : State} {scope : ScopeOccurrenceId}
    (before : Laws.State.WellFormed program s) (after : Laws.State.WellFormed program (s.leaveScope le scope))
    (placed : ∀ record ∈ s.slots.compensation.retained.values, Placed program s record) :
    ∀ record ∈ (s.leaveScope le scope).slots.compensation.retained.values,
      record ∈ s.slots.compensation.retained.values ∧ Placed program (s.leaveScope le scope) record := by
  intro record member
  obtain ⟨k, at_⟩ := Laws.State.Keyed.mem_values_iff.mp member
  rw [Laws.State.leaveScope_retained before.retainedIn, Std.ExtTreeMap.getElem?_filter',
    Std.ExtTreeMap.getElem?_filter'] at at_
  obtain ⟨found', other⟩ := Option.filter_eq_some_iff.mp at_
  obtain ⟨found, outside⟩ := Option.filter_eq_some_iff.mp found'
  have apart : record.scope ≠ scope := by simpa using other
  have old := Laws.State.Keyed.mem_values_iff.mpr ⟨k, found⟩
  refine ⟨old, (SameAt.shrunk before after ?_ ?_ ?_).placed (placed record old)⟩
  · rw [(Laws.State.leaveScope_eq s scope).1]
    simp only []
    rw [Laws.State.clearInside_scopeMap before.distinct.scopesKeyed, Std.ExtTreeMap.getElem?_erase,
      ite_eq_right (by simpa [Std.LawfulEqCmp.compare_eq_iff_eq] using apart.symm), Std.ExtTreeMap.getElem?_filter']
    cases entry : s.scopeMap[record.scope]? with
    | none => rfl
    | some holder =>
      have key : holder.id = record.scope := before.distinct.scopesKeyed _ _ entry
      simp only [Option.filter, key, outside, ite_true]
  · rw [Laws.State.leaveScope_slots_eq]
    obtain ⟨_, made⟩ := Laws.State.clearInside_eq (le := le) s scope []
    rw [made]
    simp only []
    rw [Std.ExtTreeMap.getElem?_erase, ite_eq_right (by simpa [Std.LawfulEqCmp.compare_eq_iff_eq] using apart.symm),
      Std.ExtTreeMap.getElem?_filter']
    cases s.slots.instances[record.scope]? with
    | none => rfl
    | some data => simp only [Option.filter, outside, ite_true]
  · exact fun occurrence inside => (Laws.State.leaveScope_occurrences s scope).subset inside

/-- **Entering keeps R** (`State.enterScope`), whatever is entered: a fresh scope occurrence takes the place of none. -/
theorem enterScope_placed {frame : Bool} {s : State} (formed : Laws.State.WellFormed program s) (element : ElementId)
    (parent : ScopeOccurrenceId) (locals : List (String × Value)) (occurrence : Option OccurrenceId)
    {record : Compensable} (stands : record.scope ∈ Laws.State.scopeIds s) (placed : Placed program s record) :
    Placed program (s.enterScope element parent locals occurrence frame).1 record := by
  obtain ⟨entry, inside, same⟩ := List.mem_map.mp stands
  have apart : parent.child element (.fresh s.issuing s.issueNext) ≠ record.scope := fun taken =>
    Laws.State.scopes_fresh formed entry inside (same.trans taken.symm)
  refine SameAt.placed (s := s) ⟨?_, ?_, fun _ _ _ _ => ?_⟩ placed
  · rw [Laws.State.enterScope_eq]
    simp only []
    rw [Std.ExtTreeMap.getElem?_insert, ite_eq_right (by simpa [Std.LawfulEqCmp.compare_eq_iff_eq] using apart)]
  · rw [Laws.State.enterScope_eq]
  · rw [Laws.State.enterScope_eq]; rfl

/-! ## What beginning, advancing and releasing runs keep -/

section Runs

open Kernel.Laws.Compensation (RunsOps StoredFrom RecordFrom entered_children begunChildren_keys begunChildren_positions
  begunChildren_scope begunChildren_elements recordsOf_eq putRun_pending contains_joinsOf BeginsEach)

/-- Storing the nested run a group begins, in the context entered for it, keeps `inv` and what has settled: the step of
`Laws.Compensation.runs_keep` before the nested run advances. The proof is that step's own, taken out of it. -/
theorem nested_stored {inv : State → Prop} {settled : State → OccurrenceId → Prop} {ctx : Ctx}
    (ops : RunsOps ctx.program inv settled) {trigger : OccurrenceName} {scope : ScopeOccurrenceId} {state : State}
    {record : Compensable} (holds : inv state) (stands : scope ∈ state.scopes.map (·.id))
    (provenance : ∃ run ∈ state.slots.compensation.runs, run.scope = scope ∧ run.trigger = trigger ∧ record ∈ run.pending.values) :
    inv ((state.enterScope record.subject scope record.snapshot.toList none).1.storeRun {
        trigger, scope := (state.enterScope record.subject scope record.snapshot.toList none).2,
        pending := Feature.Compensation.recordsOf ((Feature.Compensation.begunChildren record
          (state.enterScope record.subject scope record.snapshot.toList none).2).mergeSort (Feature.Compensation.retainedBefore ctx)),
        leave := none, onEnd := .group,
        joins := Feature.Compensation.joinsOf ctx ((Feature.Compensation.begunChildren record
          (state.enterScope record.subject scope record.snapshot.toList none).2).mergeSort (Feature.Compensation.retainedBefore ctx)) }) ∧
      (state.enterScope record.subject scope record.snapshot.toList none).2 ∈
        (state.enterScope record.subject scope record.snapshot.toList none).1.scopes.map (·.id) ∧
      ∀ id, settled (state.enterScope record.subject scope record.snapshot.toList none).1 id →
        settled ((state.enterScope record.subject scope record.snapshot.toList none).1.storeRun {
        trigger, scope := (state.enterScope record.subject scope record.snapshot.toList none).2,
        pending := Feature.Compensation.recordsOf ((Feature.Compensation.begunChildren record
          (state.enterScope record.subject scope record.snapshot.toList none).2).mergeSort (Feature.Compensation.retainedBefore ctx)),
        leave := none, onEnd := .group,
        joins := Feature.Compensation.joinsOf ctx ((Feature.Compensation.begunChildren record
          (state.enterScope record.subject scope record.snapshot.toList none).2).mergeSort (Feature.Compensation.retainedBefore ctx)) }) id := by
  obtain ⟨owner, owned, own, triggered, pending⟩ := provenance
  obtain ⟨link, issuedNext, scopesEq, slotsEq⟩ := ops.entered state record.subject scope record.snapshot.toList
  obtain ⟨⟨unissued, issuedAfter, -⟩, table⟩ := ops.fresh state record.subject scope record.snapshot.toList holds stands
  obtain ⟨at_, found⟩ := Laws.State.Keyed.mem_values_iff.mp pending
  have tabled := ((ops.tabled state holds).pending owner owned at_ record found).2
  have order := Nat.le_of_eq (Laws.State.enterScope_nextOrder state record.subject scope record.snapshot.toList none).symm
  have kept : ∀ child ∈ record.children.values,
      Laws.State.ChildTabled (state.enterScope record.subject scope record.snapshot.toList none).1 child :=
    fun child inside => by
      obtain ⟨k, held⟩ := Laws.State.Keyed.mem_values_iff.mp inside
      exact (tabled.2.2.2 k child held).2.grow table order
  have keys := begunChildren_keys (Laws.State.KeyTabled (state.enterScope record.subject scope record.snapshot.toList none).1)
    record (state.enterScope record.subject scope record.snapshot.toList none).2 fun child inside => (kept child inside).1
  have positions := begunChildren_positions
    (Laws.State.PositionTabled (state.enterScope record.subject scope record.snapshot.toList none).1)
    record (state.enterScope record.subject scope record.snapshot.toList none).2
    fun child inside => ⟨(kept child inside).2.1, (kept child inside).2.2⟩
  have childrenTabled : ∀ child ∈ (Feature.Compensation.begunChildren record
        (state.enterScope record.subject scope record.snapshot.toList none).2).mergeSort
        (Feature.Compensation.retainedBefore ctx),
      Laws.State.RecordTabled (state.enterScope record.subject scope record.snapshot.toList none).1 child :=
    fun child sorted => by
      have inside := List.mem_mergeSort.mp sorted
      exact ⟨begunChildren_scope record _ child inside ▸ issuedAfter, (keys child inside).1, (positions child inside).1,
        fun k grand held => ⟨((positions child inside).2 k grand held).1,
          (keys child inside).2 grand (Laws.State.Keyed.mem_values_iff.mpr ⟨k, held⟩),
          ((positions child inside).2 k grand held).2⟩⟩
  have subject : Laws.Flow.RecordAnchor state record.subject scope :=
    ⟨owner, owned, own, at_, record, found, .inl rfl⟩
  have enter := ops.enter state record.subject scope record.snapshot.toList holds stands subject
  have children := entered_children ops owned own pending record.subject record.snapshot.toList
    (records := (Feature.Compensation.begunChildren record
      (state.enterScope record.subject scope record.snapshot.toList none).2).mergeSort
      (Feature.Compensation.retainedBefore ctx))
    fun child sorted => begunChildren_elements record _ child (List.mem_mergeSort.mp sorted)
  generalize (state.enterScope record.subject scope record.snapshot.toList none).2 = key
    at children childrenTabled link scopesEq unissued issuedAfter ⊢
  generalize (state.enterScope record.subject scope record.snapshot.toList none).1 = entered
    at issuedNext scopesEq slotsEq enter children childrenTabled issuedAfter
  have fresh : ∀ entry ∈ state.scopes, entry.id ≠ key := fun entry member same =>
    unissued (same ▸ ops.issued state holds entry member)
  have scopes : ∀ found, found ∈ entered.scopes ↔ found ∈ state.scopes ∨
      found = { id := key, element := some record.subject, position := .fresh state.issuing (state.issueNext + 1),
                occurrence := none } := fun found => by
    rw [Laws.State.scopes_eq, scopesEq]
    exact Laws.State.mem_scopeList_insert_fresh (ops.keyed state holds)
      (new := { id := key, element := some record.subject,
                position := .fresh state.issuing (state.issueNext + 1), occurrence := none }) fresh
  let withRun := fun (pending : List Compensable) => { entered with
    slots := { entered.slots with compensation := (entered.slots.compensation.putRun
      (.mk trigger key (Feature.Compensation.recordsOf pending) ∅ none .group
        (Feature.Compensation.joinsOf ctx pending) ∅)) }
    reporting := entered.reachReported (entered.slots.compensation.putReach
      (.mk trigger key (Feature.Compensation.recordsOf pending) ∅ none .group
        (Feature.Compensation.joinsOf ctx pending) ∅)) }
  have stored : ∀ pending : List Compensable, (∀ record ∈ pending, RecordFrom ctx.program entered record key) →
      (∀ record ∈ pending, Laws.State.RecordTabled entered record) →
      inv (withRun pending) ∧ ∀ id, settled entered id → settled (withRun pending) id :=
    fun pending from_ tabledPending => by
      have listed : ∀ k held, (Feature.Compensation.recordsOf pending)[k]? = some held →
          held ∈ pending ∧ held.completion = k := fun k held found => by
        rw [recordsOf_eq] at found
        exact ⟨Laws.State.Keyed.mem_ofList_sub (Laws.State.Keyed.mem_values.mpr ⟨k, found⟩),
          Laws.State.Keyed.keyedOn_ofList _ k held found⟩
      refine ops.store entered _ _ enter.1 (fun run member => ?_) (fun run member context running => ?_)
        (putRun_pending enter.1 (fun _ old => old) fun _ _ _ same => by cases same)
        (StoredFrom.put (.held (fun _ member => member) fun run member => ⟨run, member, rfl, rfl, fun _ => id⟩)
          (fun record member => by
            obtain ⟨k, found⟩ := Laws.State.Keyed.mem_values_iff.mp member
            exact from_ record (listed k record found).1) fun _ same => by cases same)
        (fun indexed => Laws.State.putRun_indexed indexed _) (fun formed => Laws.State.putRun_retainedIndexed formed _) (fun counted => Laws.State.putRun_resumes counted _)
          (fun counted => Laws.State.putRun_triggers counted _)
        ((ops.tabled entered enter.1).put (fun k held found => by
            obtain ⟨member, rfl⟩ := listed k held found
            exact ⟨(tabledPending held member).2.2.1, tabledPending held member⟩)
          (fun _ _ none => by simp at none)
          (fun k joined => by
            obtain ⟨held, member, -, rfl⟩ := contains_joinsOf (Std.ExtTreeMap.mem_iff_contains.mp joined)
            exact (tabledPending held member).2.2.1)
          (fun _ none => by simp at none) fun _ none => by cases none)
        (·.put _) (.putRun _ _)
      · rcases Laws.State.mem_putRun_or member with old | new
        · exact .inl old
        · rw [new]
          refine .inr ⟨⟨fun _ _ same => ?_, fun _ running => ?_⟩,
            ⟨List.mem_map.mpr ⟨_, (scopes _).mpr (.inr rfl), rfl⟩, ⟨fun _ held => by
              simp [CompensationRun.resume, RunEnd.resume?] at held, fun _ _ _ held => by
              simp [CompensationRun.resume, RunEnd.resume?] at held⟩,
              triggered ▸ (ops.stands entered owner enter.1 (slotsEq ▸ owned)).2.2.1, fun _ _ _ held => by
              simp [CompensationRun.resume, RunEnd.resume?] at held⟩⟩
          · cases same
          · simp at running
      · rcases Laws.State.mem_putRun_or member with old | new
        · exact .inl ⟨run, old, running⟩
        · rw [new] at running
          simp at running
  have standsNested : key ∈ entered.scopes.map (·.id) := List.mem_map.mpr ⟨_, (scopes _).mpr (.inr rfl), rfl⟩
  rw [Laws.State.storeRun_eq]
  exact ⟨(stored _ children childrenTabled).1, standsNested, (stored _ children childrenTabled).2⟩

end Runs

/-! ## Retention through a run's recursion -/

/-- What a stored record needs of the program alone, wherever it stands: its element, its handler among that element's,
and the kept-record rule at every depth. A run's pending records need this and no place. -/
def Kept (program : Program) (record : Compensable) : Prop :=
  (∃ subject, program.element? record.subject = some subject ∧ ∀ id, record.handler = some id → id ∈ handlersOf subject) ∧
    ForestKept program record ∧ Laws.State.Keyed.KeyedOn (·.completion) record.children

/-- **R over a state**: every retained record stands where R says, and it and every record a run holds pending is `Kept`. -/
structure Retention (program : Program) (s : State) : Prop where
  retained : ∀ record ∈ s.slots.compensation.retained.values, Placed program s record ∧ Kept program record
  pending : ∀ run ∈ s.slots.compensation.runs, ∀ record ∈ run.pending.values, Kept program record

/-- A placed record's scope occurrence stands. -/
theorem Placed.stands {s : State} {record : Compensable} (placed : Placed program s record) :
    record.scope ∈ Laws.State.scopeIds s := by
  have at_ : ∃ holder, s.scopeOf? record.scope = some holder := by
    obtain ⟨_, _, _, _, body | context | ⟨holder, _, found, _⟩⟩ := placed
    · obtain ⟨holder, _, _, found, _⟩ := body; exact ⟨holder, found⟩
    · obtain ⟨holder, _, found, _⟩ := context; exact ⟨holder, found⟩
    · exact ⟨holder, found⟩
  obtain ⟨holder, found⟩ := at_
  obtain ⟨inside, same⟩ := Laws.State.scopeOf?_some found
  exact List.mem_map.mpr ⟨holder, inside, same⟩

/-- A step that changes no place, retains no record and holds none pending that was not `Kept` keeps `Retention`. -/
theorem Retention.same {s t : State} (kept : Retention program s) (same : SamePlaces s t)
    (retained : t.slots.compensation.retained = s.slots.compensation.retained)
    (pending : ∀ run ∈ t.slots.compensation.runs, ∀ record ∈ run.pending.values, Kept program record) :
    Retention program t :=
  ⟨fun record member => by
    have old := kept.retained record (retained ▸ member)
    exact ⟨same.placed.mpr old.1, old.2⟩, pending⟩

/-- A step that changes neither a place nor the compensation slot keeps `Retention`. -/
theorem Retention.unmoved {s t : State} (kept : Retention program s) (scopes : t.scopeMap = s.scopeMap)
    (occurrences : t.occurrenceMap = s.occurrenceMap) (slots : t.slots = s.slots) : Retention program t :=
  kept.same ⟨scopes, occurrences, by rw [slots]⟩ (by rw [slots]) fun run inside => kept.pending run (slots ▸ inside)

theorem Retention.signal {s : State} (kept : Retention program s) (signal : Signal) : Retention program (s.signal signal) := by
  rw [Laws.State.signal_eq]; exact kept.unmoved rfl rfl rfl

theorem Retention.signals {s : State} (kept : Retention program s) (signal : Issue → Signal) :
    ∀ marks : List Issue, Retention program (marks.foldl (fun current completion => current.signal (signal completion)) s) := by
  intro marks
  induction marks generalizing s with
  | nil => exact kept
  | cons mark rest ih => exact ih (kept.signal (signal mark))

theorem Retention.storeRun {s : State} (kept : Retention program s) {run : CompensationRun}
    (pending : ∀ record ∈ run.pending.values, Kept program record) : Retention program (s.storeRun run) := by
  rw [Laws.State.storeRun_eq]
  refine kept.same ⟨rfl, rfl, rfl⟩ (Laws.State.putRun_retained _ _) fun other inside => ?_
  rcases Laws.State.mem_putRun_or inside with old | rfl
  · exact kept.pending other old
  · exact pending

theorem Retention.eraseRun {s : State} (kept : Retention program s) (key : RunKey) : Retention program (s.eraseRun key) := by
  rw [Laws.State.eraseRun_eq]
  refine kept.same ⟨rfl, rfl, rfl⟩ (Laws.State.removeRun_retained _ _) fun other inside => ?_
  rw [Laws.State.runs_eq, Laws.State.removeRun_runMap] at inside
  exact kept.pending other (Laws.State.mem_runList_erase.mp inside).1

theorem Retention.unhold {s : State} (kept : Retention program s) (key : RunKey) (context : ScopeOccurrenceId) :
    Retention program (s.unholdRun key context) := by
  rw [Laws.State.unholdRun_eq]
  refine kept.same ⟨rfl, rfl, rfl⟩ (Laws.State.unholdContext_retained _ _ _) fun other inside => ?_
  rw [Laws.State.runs_eq, Laws.State.unholdContext_runMap, Laws.State.runList_unhold] at inside
  obtain ⟨old, member, rfl⟩ := List.mem_map.mp inside
  have was := kept.pending old member
  split <;> exact was

theorem Retention.leaveScope {le : Issue → Issue → Bool} {s : State} {scope : ScopeOccurrenceId} (kept : Retention program s)
    (before : Laws.State.WellFormed program s) (after : Laws.State.WellFormed program (s.leaveScope le scope)) :
    Retention program (s.leaveScope le scope) := by
  refine ⟨fun record member => ?_, fun run member => ?_⟩
  · obtain ⟨old, placed⟩ := leaveScope_placed before after (fun record inside => (kept.retained record inside).1) record member
    exact ⟨placed, (kept.retained record old).2⟩
  · rw [(Laws.State.leaveScope_slots s scope).2.2, Laws.State.clearInside_runs] at member
    exact kept.pending run (List.mem_filter.mp member).1

theorem Retention.clearInside {le : Issue → Issue → Bool} {s : State} {scope : ScopeOccurrenceId} {keep : List OccurrenceId}
    (kept : Retention program s) (before : Laws.State.WellFormed program s)
    (after : Laws.State.WellFormed program (s.clearInside le scope keep)) : Retention program (s.clearInside le scope keep) := by
  refine ⟨fun record member => ?_, fun run member => ?_⟩
  · obtain ⟨old, placed⟩ := clearInside_placed before after (fun record inside => (kept.retained record inside).1) record member
    exact ⟨placed, (kept.retained record old).2⟩
  · rw [Laws.State.clearInside_runs] at member
    exact kept.pending run (List.mem_filter.mp member).1

theorem Retention.enterScope {s : State} (kept : Retention program s) (formed : Laws.State.WellFormed program s)
    (element : ElementId) (parent : ScopeOccurrenceId) (locals : List (String × Value)) (occurrence : Option OccurrenceId) :
    Retention program (s.enterScope element parent locals occurrence).1 := by
  have slots : (s.enterScope element parent locals occurrence).1.slots = s.slots := by rw [Laws.State.enterScope_eq]
  refine ⟨fun record member => ?_, fun run member => kept.pending run (slots ▸ member)⟩
  have old := kept.retained record (slots ▸ member)
  exact ⟨enterScope_placed formed element parent locals occurrence old.1.stands old.1, old.2⟩

/-- What a begin hands back of a `Kept` record is `Kept` again. -/
theorem begunChildren_kept {record begun : Compensable} {context : ScopeOccurrenceId} (kept : Kept program record)
    (member : begun ∈ Feature.Compensation.begunChildren record context) : Kept program begun := by
  obtain ⟨_, forest, keyed⟩ := kept
  obtain ⟨⟨child, _, ⟨subject, found, lists, _⟩, sameSubject, sameHandler⟩, _, again⟩ := begunChildren_forest keyed forest member
  refine ⟨⟨subject, sameSubject ▸ found, fun id carries => lists id (sameHandler ▸ carries)⟩, again, ?_⟩
  rw [Laws.Compensation.begunChildren_eq] at member
  have distinct : (record.children.values.map (·.completion)).Nodup := by
    rw [Laws.State.Keyed.values_eq]; exact Laws.State.Keyed.values_nodup keyed
  obtain ⟨_, _, _, _, _, children⟩ := releaseKept_mem context _ _ begun (distinct.sublist (List.filter_sublist.map _)) member
  rw [children, Laws.Compensation.childRecords_eq]
  exact Laws.State.Keyed.keyedOn_ofList _

section Recursion

open Kernel.Laws.Compensation (RunsOps BeginsEach FirstOf)

variable {ctx : Ctx}

/-- What each of the three keeps at `fuel`, from a well-formed state. -/
def AdvanceRetains (ctx : Ctx) (fuel : Nat) : Prop :=
  ∀ scope trigger s t, Laws.State.WellFormed ctx.program s → scope ∈ Laws.State.scopeIds s → Retention ctx.program s →
    Feature.Compensation.advance ctx scope trigger s fuel = .ok t → Retention ctx.program t

def ReleaseRetains (ctx : Ctx) (fuel : Nat) : Prop :=
  ∀ context owner s t, Laws.State.WellFormed ctx.program s → context ∈ Laws.State.scopeIds s →
    s.slots.compensation.holder? context = some owner → Retention ctx.program s →
      Feature.Compensation.release ctx context owner s fuel = .ok t → Retention ctx.program t

def BeginRetains (ctx : Ctx) (fuel : Nat) : Prop :=
  ∀ trigger scope s record t context, Laws.State.WellFormed ctx.program s → scope ∈ Laws.State.scopeIds s →
    (∃ run ∈ s.slots.compensation.runs, run.scope = scope ∧ run.trigger = trigger ∧ record ∈ run.pending.values) →
    Retention ctx.program s → Feature.Compensation.beginHandler ctx trigger scope s record fuel = .ok (t, context) →
      Retention ctx.program t

/-- The handlers of one advance begin one after another, each from what the last left. -/
theorem chain_retains {less : Nat} (ops : RunsOps ctx.program (Laws.State.WellFormed ctx.program) Laws.State.Settled)
    (begins : BeginRetains ctx less) {run : CompensationRun} {s t : State} {started : List (ScopeOccurrenceId × Compensable)}
    (chain : BeginsEach (fun current record => Feature.Compensation.beginHandler ctx run.trigger run.scope current record less)
      s started t) (formed : Laws.State.WellFormed ctx.program s) (stands : run.scope ∈ Laws.State.scopeIds s)
    (member : run ∈ s.slots.compensation.runs) (pending : ∀ record ∈ started.map (·.2), record ∈ run.pending.values)
    (kept : Retention ctx.program s) : Retention ctx.program t := by
  induction chain with
  | nil => exact kept
  | cons began _ ih =>
    have source := fun record (first : record ∈ run.pending.values) =>
      (⟨run, member, rfl, rfl, first⟩ : ∃ other ∈ _, other.scope = run.scope ∧ other.trigger = run.trigger ∧ record ∈ other.pending.values)
    have source := source _ (pending _ (List.mem_cons_self ..))
    obtain ⟨formed', _, scopes, _, _, runs⟩ := (Laws.Compensation.runs_keep ops less).2.2 _ _ _ _ _ _ formed stands source began
    refine ih formed' ?_ (runs run member stands) (fun record inside => pending record (List.mem_cons_of_mem _ inside))
      (begins _ _ _ _ _ _ formed stands source kept began)
    obtain ⟨entry, inside, same⟩ := List.mem_map.mp stands
    exact List.mem_map.mpr ⟨entry, scopes entry inside, same⟩

theorem begin_retains {less : Nat} (listed : Listed ctx.program)
    (ops : RunsOps ctx.program (Laws.State.WellFormed ctx.program) Laws.State.Settled) (advances : AdvanceRetains ctx less) :
    BeginRetains ctx (less + 1) := by
  intro trigger scope s record t context formed stands source kept ran
  have after := ((Laws.Compensation.runs_keep ops (less + 1)).2.2 _ _ _ _ _ _ formed stands source ran).1
  obtain ⟨run, member, own, triggered, pending⟩ := source
  have good : Kept ctx.program record := kept.pending run member record pending
  obtain ⟨less', entered, began, facts, same, rfl, shape⟩ := Laws.Compensation.beginHandler_spec ran
  obtain rfl : less' = less := (Nat.succ.inj same).symm
  rcases shape with ⟨_, entering, advanced⟩ | ⟨handler, element, priority, carries, found, _, entering, rfl⟩
  · have entry := kept.enterScope formed record.subject scope record.snapshot.toList none
    obtain ⟨nested, inside, _⟩ := nested_stored (ctx := ctx) (trigger := trigger) ops formed stands ⟨run, member, own, triggered, pending⟩
    rw [entering] at entry nested inside
    have stored := entry.storeRun (run := {
        trigger, scope := context,
        pending := Feature.Compensation.recordsOf ((Feature.Compensation.begunChildren record context).mergeSort
          (Feature.Compensation.retainedBefore ctx)),
        leave := none, onEnd := .group,
        joins := Feature.Compensation.joinsOf ctx ((Feature.Compensation.begunChildren record context).mergeSort
          (Feature.Compensation.retainedBefore ctx)) }) fun begun waits => by
      change begun ∈ (Feature.Compensation.recordsOf _).values at waits
      rw [Laws.Compensation.recordsOf_eq] at waits
      exact begunChildren_kept good (List.mem_mergeSort.mp (Laws.State.Keyed.mem_ofList_sub (by
        rw [Laws.State.Keyed.values_eq] at waits; exact waits)))
    have done := advances _ _ _ _ nested (by rw [Laws.State.storeRun_eq]; exact inside) stored advanced
    rw [Laws.State.recordWrites_eq]
    exact done.unmoved rfl rfl rfl
  · obtain ⟨⟨subject, isSubject, lists⟩, forest, keyed⟩ := good
    have inList := lists handler carries
    -- The last step, a begin queued or the handler's job stood, keeps the scope occurrences, the slots and every occurrence.
    have last : ∀ u : State, ∀ v : State, v = (if ctx.program.standsHandler handler then
          (u.openHandlerJob u.logicalTimeMs priority handler context).1
        else u.signal (.begin { element := handler, scope := context, continuation := .compensation (u.publishedIn ctx.program scope) })) →
        v.scopeMap = u.scopeMap ∧ v.slots = u.slots ∧ ∀ occurrence ∈ u.occurrences, occurrence ∈ v.occurrences := by
      rintro u v rfl
      split
      · refine ⟨(Laws.State.openHandlerJob_kept _ _ _ _ _).1, (Laws.State.openHandlerJob_shape _ _ _ _ _).2, fun occurrence inside => ?_⟩
        rw [Laws.State.openHandlerJob_eq, Laws.State.openSubscription_eq, Laws.State.putItem_eq]
        exact (Laws.State.reserve_reserves u handler context ItemSite.job.role).mem_of inside
      · rw [Laws.State.signal_eq]; exact ⟨rfl, rfl, fun _ inside => inside⟩
    obtain ⟨scopes, slots, occurrences⟩ := last _ _ rfl
    have entry := kept.enterScope formed handler scope record.snapshot.toList none
    have shape := Laws.State.enterScope_eq (frame := false) s handler scope record.snapshot.toList none
    rw [entering] at entry
    have enteredOccurrences : entered.occurrences = s.occurrences := by
      have := congrArg (fun pair => pair.1.occurrences) (entering.symm.trans shape); exact this
    have enteredScopes : entered.scopeMap[context]? = some (ScopeOccurrence.mk context (some handler)
        (.fresh s.issuing (s.issueNext + 1)) none none false) := by
      have map := congrArg (fun pair => pair.1.scopeMap) (entering.symm.trans shape)
      have key := congrArg (·.2) (entering.symm.trans shape)
      simp only at map key
      rw [map, key]; simp
    rw [Laws.State.recordWrites_eq] at after ⊢
    generalize hv : (if ctx.program.standsHandler handler then
        ((entered.retain [] (Feature.Compensation.begunChildren record context)).openHandlerJob
          (entered.retain [] (Feature.Compensation.begunChildren record context)).logicalTimeMs priority handler context).1
      else (entered.retain [] (Feature.Compensation.begunChildren record context)).signal
        (.begin { element := handler, scope := context,
                  continuation := .compensation ((entered.retain [] (Feature.Compensation.begunChildren record context)).publishedIn
                    ctx.program scope) })) = v at scopes slots occurrences after ⊢
    rw [Laws.State.retain_eq] at scopes slots occurrences
    refine ⟨fun begun inside => ?_, fun other inside => ?_⟩
    · change begun ∈ v.slots.compensation.retained.values at inside
      rw [slots] at inside
      rcases Laws.Compensation.mem_adding inside with old | new
      · have was := entry.retained begun (by simpa [Records.without] using old)
        refine ⟨SameAt.placed (s := entered) ⟨by rw [scopes], by rw [slots], fun holder id at_ owns => ?_⟩ was.1, was.2⟩
        obtain ⟨occurrence, there, rfl, _⟩ : ∃ occurrence ∈ entered.occurrences, occurrence.id = id ∧ occurrence.begun = true := by
          obtain ⟨held, _⟩ := Laws.State.scopeOf?_some at_
          have old' : holder ∈ s.scopes ∨ holder.occurrence = none := by
            have map := congrArg (fun pair => pair.1.scopeMap) (entering.symm.trans shape)
            simp only at map
            rw [Laws.State.scopes_eq, map] at held
            rcases Laws.State.mem_scopeList_insert_cases held with old | rfl
            · exact .inl old
            · exact .inr rfl
          rcases old' with old | none_
          · rw [enteredOccurrences]; exact formed.owned.scopeOwners holder old id owns
          · rw [none_] at owns; cases owns
        have keyedS : Laws.State.OccurrencesKeyed entered.occurrenceMap := by
          have map := congrArg (fun pair => pair.1.occurrenceMap) (entering.symm.trans shape)
          simp only at map
          rw [map]; exact formed.distinct.occurrencesKeyed
        rw [Laws.State.occurrence?_of_mem keyedS there]
        exact congrArg (Option.map (·.role)) (Laws.State.occurrence?_of_mem after.distinct.occurrencesKeyed (occurrences _ there))
      · have holder : ({ v with draft := { v.draft with writes := v.draft.writes ++ facts } } : State).scopeOf? context =
            some (ScopeOccurrence.mk context (some handler) (.fresh s.issuing (s.issueNext + 1)) none none false) := by
          rw [Laws.State.scopeOf?_def]
          change (v.scopeMap[context]?).filter _ = _
          rw [scopes, enteredScopes]; simp
        exact ⟨(restored_placed listed isSubject carries inList keyed forest holder rfl rfl rfl new).1,
          begunChildren_kept ⟨⟨subject, isSubject, lists⟩, forest, keyed⟩ new⟩
    · change other ∈ v.slots.compensation.runs at inside
      rw [slots] at inside
      exact entry.pending other inside

theorem release_retains {less : Nat} (ops : RunsOps ctx.program (Laws.State.WellFormed ctx.program) Laws.State.Settled)
    (advances : AdvanceRetains ctx less) : ReleaseRetains ctx (less + 1) := by
  intro context owner s t formed stands found kept ran
  obtain ⟨left, _, _⟩ := Laws.Compensation.leftContext_keeps ops ctx formed stands found
  have gone := kept.leaveScope formed left
  obtain ⟨less', same, ⟨-, rfl⟩ | advancing⟩ := Laws.Compensation.release_spec ran
  · rw [Laws.Compensation.holdEnd_eq]; exact gone.signal _
  · obtain rfl : less' = less := (Nat.succ.inj same).symm
    obtain ⟨formed', parentStands, _⟩ := Laws.Compensation.leaveContext_keeps ops ctx formed stands found
    simp only [Feature.Compensation.leaveContext, Feature.Compensation.unhold] at formed' parentStands
    exact advances _ _ _ _ formed' parentStands (gone.unhold owner.key context) advancing

theorem advance_retains {less : Nat} (ops : RunsOps ctx.program (Laws.State.WellFormed ctx.program) Laws.State.Settled)
    (begins : BeginRetains ctx less) (releases : ReleaseRetains ctx less) : AdvanceRetains ctx (less + 1) := by
  intro scope trigger s t formed stands kept ran
  obtain ⟨less', run, same, first, shape⟩ := Laws.Compensation.advance_spec ran
  obtain rfl : less' = less := (Nat.succ.inj same).symm
  have own : run.scope = scope := first.1.1
  have triggered : run.trigger = trigger := first.1.2
  rcases shape with ⟨_, _, dropped, ended, rfl, endedEq, resumedNone, resumedComplete, resumedOccur, resumedGroup, resumedRaise⟩ |
    ⟨started, begun, _, perm, _, _, chain, rfl⟩
  · have endedKept : Retention ctx.program ended := by
      rw [endedEq]
      cases run.leave with
      | none => exact kept.eraseRun _
      | some occurrence => exact (kept.eraseRun _).signal _
    rcases resumed : run.onEnd with (_ | (⟨occurrence, leave⟩ | ⟨element, at_, leave⟩ | ⟨code, message, decided⟩)) | _
    · rw [resumedNone resumed]; exact endedKept
    · rw [resumedComplete _ _ resumed]; exact endedKept.signal _
    · rw [resumedOccur _ _ _ resumed]; exact endedKept.signal _
    · obtain ⟨_, _, rfl⟩ := resumedRaise _ _ _ resumed; exact endedKept.signal _
    · obtain ⟨owner, found, released⟩ := resumedGroup resumed
      obtain ⟨endedFormed, sameScopes⟩ : Laws.State.WellFormed ctx.program ended ∧ ended.scopes = s.scopes := by
        have erased : ∀ other ∈ (s.slots.compensation.removeRun { scope, trigger }).runs, other ∈ s.slots.compensation.runs :=
          fun other inside => (Laws.State.mem_runList_erase.mp
          (show other ∈ runList (s.slots.compensation.runMap.erase { scope, trigger }) by
            rw [Laws.State.runs_eq, Laws.State.removeRun_runMap] at inside; exact inside)).1
        have rest : ∀ other ∈ s.slots.compensation.runs, other.scope ≠ scope →
            other ∈ (s.slots.compensation.removeRun { scope, trigger }).runs := fun other inside apart => by
          rw [Laws.State.runs_eq, Laws.State.removeRun_runMap]
          exact Laws.State.mem_runList_erase.mpr ⟨inside, fun same =>
            apart ((Laws.State.key_scope _).symm.trans (congrArg RunKey.scope same))⟩
        rw [endedEq, Laws.State.eraseRun_eq]
        cases run.leave with
        | none =>
          have done := Laws.Compensation.ended_store ops formed scope (s.slots.compensation.removeRun { scope, trigger })
            erased rest (Laws.State.removeRun_retained _ _) (Laws.State.removeRun_retainedIn _ _)
            (fun indexed => Laws.State.removeRun_indexed indexed _) (fun counted => Laws.State.removeRun_resumes counted _)
            (fun counted => Laws.State.removeRun_triggers counted _) (·.remove _) _ (.removeRun _ _)
          exact ⟨done.1, done.2.2.1⟩
        | some occurrence =>
          have done := Laws.Compensation.ended_cancel ops formed scope (s.slots.compensation.removeRun { scope, trigger })
            erased rest (Laws.State.removeRun_retained _ _) (Laws.State.removeRun_retainedIn _ _)
            (fun indexed => Laws.State.removeRun_indexed indexed _) (fun counted => Laws.State.removeRun_resumes counted _)
            (fun counted => Laws.State.removeRun_triggers counted _) (·.remove _) _ (.removeRun _ _) occurrence
          exact ⟨done.1, done.2.2.1⟩
      exact releases _ _ _ _ endedFormed (by unfold Laws.State.scopeIds; rw [sameScopes]; exact stands) found endedKept released
  · rw [Laws.Compensation.marked_eq] at perm
    have waits : ∀ record ∈ started.map (·.2), record ∈ run.pending.values := fun record inside =>
      (List.mem_filter.mp (perm.subset inside)).1
    subst own triggered
    have begunKept := chain_retains ops begins chain formed stands first.mem waits kept
    refine Retention.signals (begunKept.storeRun fun record inside => ?_) _ _
    rw [Laws.Compensation.marked_eq] at inside
    obtain ⟨k, found⟩ := Laws.State.Keyed.mem_values_iff.mp inside
    exact kept.pending run first.mem record (Laws.State.Keyed.mem_values_iff.mpr ⟨k, Laws.State.getElem?_of_filter found⟩)

/-- **Beginning, advancing and releasing compensation runs keep R** (`Feature.Compensation.advance`, `release`,
`beginHandler`), at every fuel. -/
theorem runs_retain (listed : Listed ctx.program)
    (ops : RunsOps ctx.program (Laws.State.WellFormed ctx.program) Laws.State.Settled) :
    ∀ fuel, AdvanceRetains ctx fuel ∧ ReleaseRetains ctx fuel ∧ BeginRetains ctx fuel
  | 0 => by
    refine ⟨fun _ _ _ _ _ _ _ ran => ?_, fun _ _ _ _ _ _ _ _ ran => ?_, fun _ _ _ _ _ _ _ _ _ _ ran => ?_⟩
    · obtain ⟨_, _, same, _⟩ := Laws.Compensation.advance_spec ran; exact absurd same (by omega)
    · obtain ⟨_, same, _⟩ := Laws.Compensation.release_spec ran; exact absurd same (by omega)
    · obtain ⟨_, _, _, _, same, _⟩ := Laws.Compensation.beginHandler_spec ran; exact absurd same (by omega)
  | less + 1 =>
    have ⟨advances, releases, begins⟩ := runs_retain listed ops less
    ⟨advance_retains ops begins releases, release_retains ops advances, begin_retains listed ops advances⟩

end Recursion

/-! ## Retention at the compensation hooks -/

section Hooks

open Kernel.Laws.Compensation (RunsOps)

variable {ctx : Ctx} {s t : State}

/-- **`Hooks.completed` keeps `Retention`**: `completed_placed` and `completed_forest` as one statement. -/
theorem Retention.completed (listed : Listed ctx.program) {occurrence : Occurrence}
    (kept : Retention ctx.program s) (indexed : Laws.State.RetainedIndexed s.slots.compensation)
    (apart : ((s.slots.compensation.retained.values.flatMap Feature.Compensation.keptRecords).map (·.completion)).Nodup)
    (goes : ∀ element handler target, ctx.program.element? occurrence.element = some element →
      Feature.Compensation.placement ctx occurrence s = some (handler, target) →
        (handler.isSome = true ∨ ∃ owned, Collects ctx occurrence s owned) → GoesTo ctx.program s element target)
    (owns : ∀ owned, (Feature.Compensation.placement ctx occurrence s).isSome = true → Collects ctx occurrence s owned →
      OwnsOwn ctx occurrence s owned)
    (ran : Feature.Compensation.completed ctx occurrence s = .ok t) : Retention ctx.program t := by
  have placed := completed_placed listed indexed (fun record inside => (kept.retained record inside).1) goes owns ran
  have forest := completed_forest indexed apart (fun record inside => (kept.retained record inside).1)
    (fun record inside => (kept.retained record inside).2.2.1) owns ran
  have old : ∀ {taken : List Issue} {record : Compensable},
      record ∈ (s.slots.compensation.retained.without taken).values → record ∈ s.slots.compensation.retained.values := by
    intro taken record member
    obtain ⟨k, at_⟩ := Laws.State.Keyed.mem_values_iff.mp member
    rw [Laws.State.without_getElem?] at at_
    split at at_
    · cases at_
    · exact Laws.State.Keyed.mem_values_iff.mpr ⟨k, at_⟩
  have rest : (∀ record ∈ t.slots.compensation.retained.values, Laws.State.Keyed.KeyedOn (·.completion) record.children) ∧
      t.slots.compensation.runs = s.slots.compensation.runs := by
    rcases Laws.Compensation.completed_spec indexed ran with ⟨_, rfl⟩ | ⟨handler, target, inner, _, _, isInner, rest⟩
    · exact ⟨fun record inside => (kept.retained record inside).2.2.2, rfl⟩
    rcases rest with ⟨_, rfl⟩ | ⟨made, _, _, _, _, _, children, rfl⟩
    · rw [Laws.State.retain_eq]
      refine ⟨fun record member => ?_, rfl⟩
      rcases Laws.Compensation.mem_adding member with stayed | moved
      · exact (kept.retained record (old stayed)).2.2.2
      · obtain ⟨source, inside, rfl⟩ := List.mem_map.mp moved
        exact (kept.retained source ((isInner source).mp inside).1).2.2.2
    · rw [Laws.State.retain_eq, Laws.State.issuePosition_eq]
      refine ⟨fun record member => ?_, rfl⟩
      rcases Laws.Compensation.mem_adding member with stayed | new
      · exact (kept.retained record (old stayed)).2.2.2
      · obtain rfl := List.mem_singleton.mp new
        rw [children, Laws.Compensation.childRecords_eq]
        exact Laws.State.Keyed.keyedOn_ofList _
  refine ⟨fun record inside => ?_, fun run inside => kept.pending run (rest.2 ▸ inside)⟩
  have at_ := placed record inside
  obtain ⟨subject, found, lists, _⟩ := id at_
  exact ⟨at_, ⟨subject, found, lists⟩, forest record inside, rest.1 record inside⟩

/-- **`Hooks.handlerCompleted` keeps `Retention`**. -/
theorem Retention.handlerCompleted (listed : Listed ctx.program)
    (ops : RunsOps ctx.program (Laws.State.WellFormed ctx.program) Laws.State.Settled) {occurrence : Occurrence}
    (formed : Laws.State.WellFormed ctx.program s) (stands : occurrence.scope ∈ Laws.State.scopeIds s)
    (kept : Retention ctx.program s) (ran : Feature.Compensation.handlerCompleted ctx occurrence s = .ok t) :
    Retention ctx.program t := by
  obtain ⟨owner, found, released⟩ := Laws.Compensation.handlerCompleted_spec ran
  exact (runs_retain listed ops _).2.1 _ _ _ _ formed stands found kept released

/-- **`Hooks.compensationReady` keeps `Retention`**: it begins a join, or ends the run. -/
theorem Retention.ready (listed : Listed ctx.program)
    (ops : RunsOps ctx.program (Laws.State.WellFormed ctx.program) Laws.State.Settled) {scope : ScopeOccurrenceId}
    {trigger : OccurrenceName} {ordinal : Nat} (formed : Laws.State.WellFormed ctx.program s)
    (stands : scope ∈ Laws.State.scopeIds s) (kept : Retention ctx.program s)
    (ran : Feature.Compensation.ready ctx scope trigger ordinal s = .ok t) : Retention ctx.program t := by
  rcases Laws.Compensation.ready_spec ran with ⟨owner, _, _, context, _, _, advanced⟩ |
    ⟨owner, completion, record, join, began, context, begins, rfl⟩
  · have trimmed := (Laws.Compensation.unhold_keeps ops context owner formed).1
    simp only [Feature.Compensation.unhold] at trimmed advanced
    exact (runs_retain listed ops _).1 _ _ _ _ trimmed (by rw [Laws.State.unholdRun_eq]; exact stands)
      (kept.unhold owner.key context) advanced
  · have member := List.mem_of_find?_eq_some join.found
    have own : owner.scope = scope ∧ owner.trigger = trigger := by
      have := List.find?_some join.found
      simpa [Feature.Compensation.isRun] using this
    have waits := Laws.State.Keyed.mem_values_iff.mpr ⟨completion, join.pending⟩
    refine ((runs_retain listed ops _).2.2 _ _ _ _ _ _ formed stands ⟨owner, member, own.1, rfl, waits⟩ kept begins).storeRun
      fun other inside => ?_
    obtain ⟨k, found⟩ := Laws.State.Keyed.mem_values_iff.mp inside
    rw [Std.ExtTreeMap.getElem?_erase] at found
    split at found
    · cases found
    · exact kept.pending owner member other (Laws.State.Keyed.mem_values_iff.mpr ⟨k, found⟩)

/-- **`Hooks.compensate` keeps `Retention`**, where the state holding the run it starts is well-formed, which
`Proofs.Step.compensate_keeps` proves on the way (its `ops.store` step) and does not state. -/
theorem Retention.compensate (listed : Listed ctx.program)
    (ops : RunsOps ctx.program (Laws.State.WellFormed ctx.program) Laws.State.Settled) {scope : ScopeOccurrenceId}
    {activity : Option ElementId} {trigger : OccurrenceName} {leave : Option OccurrenceId} {resume : Option Resume}
    (formed : Laws.State.WellFormed ctx.program s) (stands : scope ∈ Laws.State.scopeIds s) (kept : Retention ctx.program s)
    (starts : ∀ taken : List Compensable, taken.Perm (s.slots.compensation.retained.values.filter fun record =>
        (Feature.Compensation.coveredScopes ctx.program s scope trigger).contains record.scope && activity.all (· == record.subject)) →
      Laws.State.WellFormed ctx.program (s.startRun {
        trigger, scope, leave, onEnd := .resume resume,
        pending := Feature.Compensation.recordsOf taken, joins := Feature.Compensation.joinsOf ctx taken }))
    (ran : Feature.Compensation.compensate ctx scope activity trigger leave resume s = .ok t) : Retention ctx.program t := by
  obtain ⟨taken, perm, advanced⟩ := Laws.Compensation.compensate_spec formed.retainedIn ran
  have chosen : ∀ record ∈ taken, record ∈ s.slots.compensation.retained.values := fun record inside =>
    (List.mem_filter.mp (perm.subset inside)).1
  refine (runs_retain listed ops _).1 _ _ _ _ (starts taken perm) (by rw [Laws.State.startRun_eq]; exact stands) ?_ advanced
  rw [Laws.State.startRun_eq]
  refine ⟨fun record member => ?_, fun run member => ?_⟩
  · obtain ⟨k, at_⟩ := Laws.State.Keyed.mem_values_iff.mp member
    simp only [Laws.State.without_getElem?] at at_
    split at at_
    · cases at_
    · have old := kept.retained record (Laws.State.Keyed.mem_values_iff.mpr ⟨k, at_⟩)
      exact ⟨SameAt.placed (s := s) ⟨rfl, rfl, fun _ _ _ _ => rfl⟩ old.1, old.2⟩
  · rcases Laws.State.mem_putRun_or member with old | rfl
    · exact kept.pending run old
    · intro record inside
      change record ∈ (Feature.Compensation.recordsOf taken).values at inside
      rw [Laws.Compensation.recordsOf_eq] at inside
      exact (kept.retained record (chosen record (Laws.State.Keyed.mem_ofList_sub (by
        rw [Laws.State.Keyed.values_eq] at inside; exact inside)))).2

/-- **`Hooks.dropWithin` keeps `Retention`**: it drops runs alone. -/
theorem Retention.dropWithin (scope : ScopeOccurrenceId) (kept : Retention ctx.program s) :
    Retention ctx.program (Feature.Compensation.dropWithin ctx scope s) := by
  rw [Laws.Compensation.dropWithin_spec, Laws.State.dropRuns_eq]
  refine kept.same ⟨rfl, rfl, rfl⟩ (Laws.State.dropScopes_retained _ _) fun run inside => kept.pending run ?_
  exact ((Laws.State.mem_filter_scope (p := fun x => !(s.inside scope).contains x)).mp
    (Laws.State.dropScopes_runMap _ _ ▸ inside)).1

end Hooks

/-! ## Retention across the commit -/

section Commit

open Kernel.Step (orderJournal RunLog)
open Kernel.Laws.Step
open Kernel.Laws.State (RecordTabled renameCompensable_eq renameChild_eq renameRecords_eq)

/-- The scope occurrence `moved` of `t` is `scope` of `s` under another key: what R reads of it is the same. -/
structure MovedAt (program : Program) (s t : State) (scope moved : ScopeOccurrenceId) (holder now : ScopeOccurrence) : Prop where
  was : s.scopeOf? scope = some holder
  stands : t.scopeOf? moved = some now
  element : now.element = holder.element
  occurrence : now.occurrence.isSome = holder.occurrence.isSome
  called : now.calledInstance.isSome = holder.calledInstance.isSome
  body : BodyScope t moved ↔ BodyScope s scope
  declared : declaredAt program t moved = declaredAt program s scope

theorem HoldsLevel.moved {holder now : ScopeOccurrence} {level : Option ElementId} (element : now.element = holder.element)
    (occurrence : now.occurrence.isSome = holder.occurrence.isSome)
    (called : now.calledInstance.isSome = holder.calledInstance.isSome) (holds : HoldsLevel program holder level) :
    HoldsLevel program now level := by
  have unowned : holder.occurrence = none → now.occurrence = none := fun none_ => by
    rw [none_] at occurrence; exact Option.isNone_iff_eq_none.mp (by simpa using occurrence)
  have uncalled : holder.calledInstance = none → now.calledInstance = none := fun none_ => by
    rw [none_] at called; exact Option.isNone_iff_eq_none.mp (by simpa using called)
  cases holds with
  | root none_ => exact .root (element.trans none_)
  | called is => exact .called (called.trans is)
  | own named calledNone owned => exact .own (element.trans named) (uncalled calledNone) (occurrence.trans owned)
  | context named found none_ calledNone handler subject =>
    exact .context (element.trans named) found (unowned none_) (uncalled calledNone) handler subject
  | group named none_ calledNone plain => exact .group (element.trans named) (unowned none_) (uncalled calledNone) plain

/-- A record moved with its scope occurrence keeps its place. -/
theorem MovedAt.placed {s t : State} {record next : Compensable} {holder now : ScopeOccurrence}
    (moved : MovedAt program s t record.scope next.scope holder now) (subject : next.subject = record.subject)
    (handler : next.handler = record.handler) (placed : Placed program s record) : Placed program t next := by
  obtain ⟨element, found, lists, own, place⟩ := placed
  refine ⟨element, subject ▸ found, fun id carries => lists id (handler ▸ carries), fun isBody => ?_, ?_⟩
  · obtain ⟨other, at_, named⟩ := own (moved.body.mp isBody)
    cases moved.was.symm.trans at_
    exact ⟨now, moved.stands, moved.element.trans (named.trans (congrArg some subject.symm))⟩
  · rcases place with isBody | ⟨other, carrier, at_, named, element_, unowned, uncalled, marked, plain⟩ |
      ⟨other, level, at_, holds, handed, process⟩
    · exact .inl (moved.body.mpr isBody)
    · cases moved.was.symm.trans at_
      refine .inr (.inl ⟨now, carrier, moved.stands, moved.element.trans named, element_, ?_, ?_, marked, plain⟩)
      · have := moved.occurrence; rw [unowned] at this; exact Option.isNone_iff_eq_none.mp (by simpa using this)
      · have := moved.called; rw [uncalled] at this; exact Option.isNone_iff_eq_none.mp (by simpa using this)
    · cases moved.was.symm.trans at_
      exact .inr (.inr ⟨now, level, moved.stands, holds.moved moved.element moved.occurrence moved.called, handed,
        fun none_ => by rw [moved.declared]; exact process none_⟩)

/-- A renaming that keeps a record's kept positions apart keeps it `Kept`. -/
theorem kept_rename {r : Issue → Issue} {record : Compensable}
    (apart : ∀ a b, a ∈ record.children → b ∈ record.children → r a = r b → a = b) (kept : Kept program record) :
    Kept program (renameCompensable r record) := by
  obtain ⟨⟨subject, found, lists⟩, forest, _⟩ := kept
  have values : ∀ child, child ∈ (renameCompensable r record).children.values ↔
      ∃ old ∈ record.children.values, renameChild r old = child := fun child => by
    rw [renameCompensable_eq, renameRecords_eq,
      (Proofs.Compensation.values_rekey_perm (f := renameChild r) apart).mem_iff, List.mem_map]
  have subject_ : (renameCompensable r record).subject = record.subject := by rw [renameCompensable_eq]
  have handler_ : (renameCompensable r record).handler = record.handler := by rw [renameCompensable_eq]
  refine ⟨⟨subject, subject_ ▸ found, fun id carries => lists id (handler_ ▸ carries)⟩, fun child inside => ?_, ?_⟩
  · obtain ⟨old, member, rfl⟩ := (values child).mp inside
    rw [subject_, handler_]
    refine ⟨fun direct => ?_, fun deeper => ?_⟩
    · exact ((forest old member).1 (by simpa [renameChild_eq] using direct)).congr
        (by rw [renameChild_eq]) (by rw [renameChild_eq])
    · obtain ⟨holder, ⟨holderIn, within⟩, lies⟩ := (forest old member).2 (by
        intro none_; exact deeper (by simp [renameChild_eq, none_]))
      refine ⟨renameChild r holder, ⟨(values _).mpr ⟨holder, holderIn, rfl⟩, by simp [renameChild_eq, within]⟩, ?_⟩
      have same : (renameChild r holder).subject = holder.subject ∧ (renameChild r holder).handler = holder.handler := by
        rw [renameChild_eq]; exact ⟨rfl, rfl⟩
      rw [same.1, same.2]
      exact lies.congr (by rw [renameChild_eq]) (by rw [renameChild_eq])
  · intro k value held
    rw [renameCompensable_eq] at held
    obtain ⟨old, was, found', named, rfl⟩ := Laws.State.renameRecords_of held
    rw [renameChild_eq]
    exact (congrArg r (‹Laws.State.Keyed.KeyedOn _ _› old was found')).trans named

/-- **The commit keeps `Retention`** (`Step.orderJournal`): every scope occurrence, its owner, its instance slot and the
records in it move together under the commit's renaming. -/
theorem Retention.commit {schedule : BranchSchedule} {start state after : State} {log : RunLog}
    (formed : Laws.State.WellFormed program state) (counted : Laws.State.CountersFrom start state)
    (batches : state.batchSignals = [] ∧ state.batchTokens = [] ∧ state.batchIntents = [])
    (kept : Retention program state) (made : orderJournal schedule start (.ok (state, log)) = .ok after) :
    Retention program after := by
  have ran := orderJournal_spec formed counted batches made
  have moved := ordered_moved (schedule := schedule) (log := log) formed counted batches
  have facts := ordered_facts log formed counted batches
  have counted' := facts.counted
  have childrenApart : ∀ record, RecordTabled state record → ∀ a b, a ∈ record.children → b ∈ record.children →
      commitRenaming schedule start log (ordered log state) a = commitRenaming schedule start log (ordered log state) b →
      a = b := fun record tabled a b aIn bIn same => by
    obtain ⟨x, xFound⟩ := Proofs.Compensation.getElem?_of_mem aIn
    obtain ⟨y, yFound⟩ := Proofs.Compensation.getElem?_of_mem bIn
    exact position_apart counted' (tabled.2.2.2 a x xFound).1 (tabled.2.2.2 b y yFound).1 same
  have tabled := formed.covered.records
  refine ⟨fun record inside => ?_, fun run inside record waits => ?_⟩
  · obtain ⟨k, found⟩ := Laws.State.Keyed.mem_values_iff.mp inside
    obtain ⟨old, was, oldFound, _, rfl⟩ := compact_retained_of ran moved found
    have oldFound : state.slots.compensation.retained[old]? = some was := oldFound
    have good := kept.retained was (Laws.State.Keyed.mem_values_iff.mpr ⟨old, oldFound⟩)
    refine ⟨?_, kept_rename (childrenApart was (tabled.retained old was oldFound).2) good.2⟩
    obtain ⟨holder, holderIn, named⟩ := List.mem_map.mp good.1.stands
    have nowIn := compact_scopeRecord_mem ran (Laws.State.scopeList_nodup formed.distinct.scopesKeyed)
      (standing_apart counted' facts.rooted facts.issued) (show holder ∈ (ordered log state).scopes from holderIn)
    have holderAt : state.scopeOf? was.scope = some holder := named ▸ Laws.State.scopeOf?_of_mem formed.distinct.scopesKeyed holderIn
    have nowAt := Laws.State.scopeOf?_of_mem (compact_scopesKeyed ran formed.distinct.scopesKeyed) nowIn
    have apart := occurrences_apart (schedule := schedule) (log := log) counted' facts.issued facts.owned facts.rooted
      formed.owned.occurrenceKeys formed.distinct.occurrencesKeyed
    -- The owner moves with the scope occurrence and keeps its role.
    have owner : ∀ id, holder.occurrence = some id → ∃ before now, state.occurrence? id = some before ∧
        after.occurrence? (renameId (commitRenaming schedule start log (ordered log state)) id) = some now ∧ now.role = before.role := by
      intro id owns
      obtain ⟨before, beforeIn, rfl, _⟩ := formed.owned.scopeOwners holder holderIn id owns
      obtain ⟨now, nowIn, renamed⟩ := compact_occurrence_mem ran apart (show before ∈ (ordered log state).occurrences from beforeIn)
      refine ⟨before, now, Laws.State.occurrence?_of_mem formed.distinct.occurrencesKeyed beforeIn, ?_, renamed.role⟩
      rw [← renamed.id]
      exact Laws.State.occurrence?_of_mem (compact_occurrencesKeyed ran formed.distinct.occurrencesKeyed) nowIn
    refine MovedAt.placed (s := state) (record := was) (holder := holder)
      (now := Laws.State.renamedScope (commitRenaming schedule start log (ordered log state)) holder)
      ⟨holderAt, ?_, rfl, by simp only [Option.isSome_map], by simp only [Option.isSome_map], ?_, ?_⟩
      (by rw [renameCompensable_eq]) (by rw [renameCompensable_eq]) good.1
    · rw [renameCompensable_eq, ← named]; exact nowAt
    · rw [renameCompensable_eq]
      simp only [BodyScope]
      rw [← named, nowAt, named, holderAt]
      constructor
      · rintro ⟨_, id', body, same, owns, there, role⟩
        cases same
        obtain ⟨id, isOwner, rfl⟩ := Option.map_eq_some_iff.mp owns
        obtain ⟨before, now, beforeAt, nowAt', sameRole⟩ := owner id isOwner
        cases nowAt'.symm.trans there
        exact ⟨holder, id, before, rfl, isOwner, beforeAt, sameRole ▸ role⟩
      · rintro ⟨_, id, body, same, isOwner, there, role⟩
        cases same
        obtain ⟨before, now, beforeAt, nowAt', sameRole⟩ := owner id isOwner
        cases beforeAt.symm.trans there
        exact ⟨_, _, now, rfl, by simp only [isOwner, Option.map_some], nowAt', sameRole ▸ role⟩
    · rw [renameCompensable_eq, ← named]
      exact childrenOf_renamed (s := state) (Laws.State.scopeOf?_of_mem formed.distinct.scopesKeyed holderIn) nowAt rfl
        (by simp only [Option.isSome_map])
        (compact_instanceAt ran counted' facts.issued facts.rooted formed.instancesStand (List.mem_map_of_mem holderIn))
  · obtain ⟨old, oldIn, rfl⟩ := compact_runs_of ran moved inside
    have oldIn : old ∈ state.slots.compensation.runs := oldIn
    obtain ⟨k, found⟩ := Laws.State.Keyed.mem_values_iff.mp waits
    obtain ⟨at_, was, wasFound, _, rfl⟩ := Laws.State.renameRecords_of found
    exact kept_rename (childrenApart was (tabled.pending old oldIn at_ was wasFound).2)
      (kept.pending old oldIn was (Laws.State.Keyed.mem_values_iff.mpr ⟨at_, wasFound⟩))

end Commit

/-! ## Retention at every other step

Outside the compensation hooks and the commit, a state's scope occurrences change only where one is entered
(`enterScope`, `enterCalled`), cleared (`clearInside`) or left (`leaveScope`, `removeOccurrence`). Every other operation
leaves them, the instance slots and the compensation slot as they are, and `Retention.framed` covers it. -/

section Elsewhere

variable {s t : State}

/-- **A step between well-formed states that keeps the scope occurrences and the slots R reads keeps `Retention`**,
whatever it reserves, begins, withdraws or queues, where an occurrence that stands in both keeps its role. -/
theorem Retention.framed (kept : Retention program s) (before : Laws.State.WellFormed program s)
    (after : Laws.State.WellFormed program t) (scopes : t.scopeMap = s.scopeMap)
    (instances : t.slots.instances = s.slots.instances)
    (retained : t.slots.compensation.retained = s.slots.compensation.retained)
    (runs : ∀ run ∈ t.slots.compensation.runs, run ∈ s.slots.compensation.runs)
    (roles : ∀ was ∈ s.occurrences, ∀ now ∈ t.occurrences, now.id = was.id → now.role = was.role) : Retention program t := by
  refine ⟨fun record inside => ?_, fun run inside => kept.pending run (runs run inside)⟩
  have old := kept.retained record (retained ▸ inside)
  refine ⟨SameAt.placed (s := s) ⟨by rw [scopes], by rw [instances], fun holder id at_ owns => ?_⟩ old.1, old.2⟩
  have there := (Laws.State.scopeOf?_some at_).1
  obtain ⟨was, wasIn, named, _⟩ := before.owned.scopeOwners holder there id owns
  obtain ⟨now, nowIn, named', _⟩ := after.owned.scopeOwners holder
    (by rw [Laws.State.scopes_eq, scopes, ← Laws.State.scopes_eq]; exact there) id owns
  have at_was := Laws.State.occurrence?_of_mem before.distinct.occurrencesKeyed wasIn
  have at_now := Laws.State.occurrence?_of_mem after.distinct.occurrencesKeyed nowIn
  rw [named] at at_was
  rw [named'] at at_now
  rw [at_was, at_now, Option.map_some, Option.map_some, roles was wasIn now nowIn (named'.trans named.symm)]

/-- **Entering a called instance keeps `Retention`** (`State.enterCalled`): its root and its instance slot are fresh. -/
theorem Retention.enterCalled (kept : Retention program s) (formed : Laws.State.WellFormed program s) (called : Program)
    (call : Occurrence) (variables : List (String × Value)) (definition : DefinitionRef) (businessKey : Option String) :
    Retention program (s.enterCalled called call variables definition businessKey).1 := by
  rw [Laws.State.enterCalled_eq]
  refine ⟨fun record inside => ?_, fun run inside => kept.pending run inside⟩
  have old := kept.retained record inside
  obtain ⟨entry, there, same⟩ := List.mem_map.mp old.1.stands
  have apart : call.scope.child call.element (.fresh s.issuing s.issueNext) ≠ record.scope := fun taken =>
    Laws.State.scopes_fresh formed entry there (same.trans taken.symm)
  refine ⟨SameAt.placed (s := s) ⟨?_, ?_, fun _ _ _ _ => rfl⟩ old.1, old.2⟩ <;>
  · simp only []
    rw [Std.ExtTreeMap.getElem?_insert, ite_eq_right (by simpa [Std.LawfulEqCmp.compare_eq_iff_eq] using apart)]

/-- **Removing an occurrence keeps `Retention`** (`State.removeOccurrence`): the scope occurrences it owns are left with
their records, and no other one names it as its owner. -/
theorem Retention.removeOccurrence {le : Issue → Issue → Bool} (kept : Retention program s)
    (formed : Laws.State.WellFormed program s) (id : OccurrenceId) : Retention program (s.removeOccurrence le id) := by
  refine Laws.State.removeOccurrence_kept formed (P := Retention program) (fun t entry formed member owns kept => ?_)
    (fun u v aligned kept => ?_) (fun t _ unowned kept => ?_) kept
  · obtain ⟨owner, present, named, _⟩ := formed.owned.scopeOwners entry member id owns
    have link := formed.ownedBelow entry member owner present (owns.trans (congrArg some named.symm))
    exact kept.leaveScope formed (Laws.State.leaveChild_wellFormed formed member link).1
  · obtain ⟨_, _, rfl⟩ := aligned
    exact kept.unmoved rfl rfl rfl
  · rw [Laws.State.withoutRecord_eq]
    refine ⟨fun record inside => ?_, fun run inside => kept.pending run inside⟩
    have old := kept.retained record inside
    refine ⟨SameAt.placed (s := t) ⟨rfl, rfl, fun holder other at_ owns => ?_⟩ old.1, old.2⟩
    have apart : id ≠ other := fun same => unowned holder (Laws.State.scopeOf?_some at_).1 (same ▸ owns)
    simp only [Laws.State.occurrence?_def]
    rw [Std.ExtTreeMap.getElem?_erase, ite_eq_right (by simpa [Std.LawfulEqCmp.compare_eq_iff_eq] using apart)]

/-- A fresh instance retains nothing and runs no compensation. -/
theorem Retention.initial (instanceId : String) (variables : List (String × Value)) (businessKey : Option String) :
    Retention program (State.initial instanceId variables businessKey) :=
  ⟨fun record inside => by
    obtain ⟨_, found⟩ := Laws.State.Keyed.mem_values_iff.mp inside
    simp [State.initial] at found, fun run inside => by simp [State.initial, Compensations.runs] at inside⟩

end Elsewhere

end K5b.Retention
