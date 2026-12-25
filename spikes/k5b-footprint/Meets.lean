module

public import Breaks
public import Roots
public import Thrown
public import Works
public import Calls
public import Returns
public import Counts
import all Kernel.State
import all Kernel.State.Items
import all Kernel.State.Slots
import all Kernel.State.Tree
import all Kernel.Hooks
import all Kernel.IL.Types
import all Kernel.IL.Types.Options
import all Kernel.IL.Reads
import all Kernel.IL.Footprint
import all Kernel.Laws.IL.Reads
import all Kernel.Feature.Subscriptions
import all Kernel.Feature.Subscriptions.Conditions
import all Kernel.Feature.Compensation
import all Kernel.Feature.MultiInstance
import all Kernel.Feature.MultiInstance.Opening

/-! Scratch (K5b Q3, second half): the effects the accounts cover are ones the hooks' theorems speak of.

A hook's theorem has two halves about effects: the footprint is told by *every* effect that does certain things, and *one* effect lies within
the unit's account. Together they say something of a run only if that one effect does those things. This module proves so for each hook
whose own module does not, from facts of the state alone. -/

@[expose] public section

namespace K5bMeets

open Kernel Kernel.Laws.State Kernel.Laws.Flow Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge
open K5bOffered K5bWaking K5bBegins K5bHung K5bEnters K5bDisarms K5bCompleted K5bRaised K5bThrown K5bWorks K5bCalls K5bReturns K5bRoots
open Kernel.Feature.Subscriptions (conditionOf?)
open Kernel.Feature.Compensation (isInstance)
open K5bAccuracy (Wired)

local instance : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s : State} {v : UnitKey}

/-! ## An occurrence that begins -/

/-- `occurrence` is one the unit issued, or one an earlier unit reserved or held that this unit's queue entry names: nothing waits for it, hangs on
it or is owned by it but what the unit made. -/
structure Beginning (ctx : Ctx) (v : UnitKey) (owner : Element) (occurrence : Occurrence) (s : State) : Prop where
  record : s.occurrenceMap[occurrence.id]? = some occurrence
  seat : occurrence.id.scope = occurrence.scope
  named : ctx.program.element? occurrence.id.element = some owner
  free : ∀ (key : ItemKey) item, s.openItems[key]? = some item → key.occurrence = occurrence.id ∨ item.attachedTo = some occurrence.id → Of v key.ordinal
  unowning : ∀ (x : ScopeOccurrenceId) (entry : ScopeOccurrence), s.scopeMap[x]? = some entry → entry.occurrence = some occurrence.id →
    ∃ (parent : ScopeOccurrenceId) (name : ElementId) (index : Nat), x = parent.child name (.fresh v index)

/-- An effect that begins the occurrence goes on with it: what it reads as it begins holds every name whose write would release it. -/
theorem Beginning.mine {owner : Element} {occurrence : Occurrence} (begins : Beginning ctx v owner occurrence s) {effect : Effect}
    (entered : Entered ctx owner ⟨occurrence.scope, occurrence.element⟩ effect) (acts : effect.acts occurrence.id) : Mine ctx.program v s effect occurrence.id := by
  refine .inr ⟨acts, ⟨_, begins.record⟩, ⟨_, entered.places, begins.seat.symm⟩, begins.free, begins.unowning, fun name awaits scope => ?_⟩
  obtain ⟨element, found, held⟩ := awaits
  rw [begins.named] at found
  cases found
  exact entered.reads _ (release_begins held) scope

theorem entering_entered {owner : Element} {occurrence : Occurrence} {isInstance : Bool} :
    Entered ctx owner ⟨occurrence.scope, occurrence.element⟩ (enteringEffect ctx owner occurrence isInstance) := ⟨fun _ held _ => held, rfl⟩

theorem calling_entered {owner : Element} {occurrence : Occurrence} :
    Entered ctx owner ⟨occurrence.scope, occurrence.element⟩ (callingEffect ctx owner occurrence) := ⟨fun _ held _ => .inl held, rfl⟩

theorem evaluating_entered {owner : Element} {occurrence : Occurrence} {writes : List WriteEvent} :
    Entered ctx owner ⟨occurrence.scope, occurrence.element⟩ (evaluatingEffect ctx owner occurrence.id ⟨occurrence.scope, occurrence.element⟩ writes s) := ⟨fun _ held _ => .inl held, rfl⟩

theorem behaving_entered {owner : Element} {payload : ActivityPayload} {occurrence : Occurrence} :
    Entered ctx owner ⟨occurrence.scope, occurrence.element⟩ (behavingEffect ctx owner payload occurrence) := ⟨fun _ held _ => held, rfl⟩

theorem calling_covers {owner : Element} {occurrence : Occurrence} : Covers ctx owner ⟨occurrence.scope, occurrence.element⟩ (callingEffect ctx owner occurrence) :=
  ⟨fun _ opened => opened, fun _ read => .inr read, rfl⟩

theorem calling_invokes {owner : Element} {occurrence : Occurrence} : Invokes ctx owner occurrence (callingEffect ctx owner occurrence) :=
  ⟨calling_covers, fun _ held _ => .inl held⟩

theorem behaving_works {owner : Element} {payload : ActivityPayload} {occurrence : Occurrence} : Works ctx owner payload occurrence (behavingEffect ctx owner payload occurrence) :=
  ⟨rfl, fun _ held _ => held, fun _ written => written, rfl⟩

/-- An instance's begin works in its scope occurrence alone. -/
theorem entering_solely {owner : Element} {occurrence : Occurrence} (stands : occurrence.scope ∈ s.scopeMap) :
    Solely s (enteringEffect ctx owner occurrence true) occurrence.scope := ⟨⟨rfl, rfl⟩, stands, ⟨_, rfl, rfl⟩⟩

theorem root_founds {call : Element} {place : Place} : Founds ctx call place (rootEffect ctx call place) := ⟨fun _ read => read, rfl, rfl⟩

theorem throwing_covers {owner : Element} {thrown : Throw} {occurrence : Occurrence} {element : OpenItem → ElementId} :
    Covering ctx owner thrown occurrence element s (throwingEffect ctx owner thrown occurrence element s) :=
  ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h⟩

/-! ## An occurrence that completes -/

/-- What `completed` finds once the pipeline has closed what waited for the occurrence and `leave` what hung on it: in the scope occurrences it
owns, only starts of the level its entry opened still wait, unless it is the body of a loop that ends `early`, whose other instances stand. -/
structure Retired (ctx : Ctx) (owner : Element) (occurrence : Occurrence) (early : Bool) (s : State) : Prop where
  formed : WellFormed ctx.program s
  record : s.occurrenceMap[occurrence.id]? = some occurrence
  quiet : ∀ (key : ItemKey) item, s.openItems[key]? = some item → key.occurrence ≠ occurrence.id ∧ item.attachedTo ≠ some occurrence.id
  inner : early = false → ∀ x, Owning s occurrence.id x → ∀ (key : ItemKey) item, s.openItems[key]? = some item → Above key.occurrence.scope x →
    ∃ subscription, Laws.Flow.Held ctx.program false owner subscription ∧ subscription? ctx item.element = some subscription

theorem Retired.seat {owner : Element} {occurrence : Occurrence} {early : Bool} (leaves : Retired ctx owner occurrence early s) : occurrence.id.scope = occurrence.scope :=
  leaves.formed.owned.occurrenceKeys _ (mem_occurrenceList.mpr ⟨_, leaves.record⟩)

theorem owning_named (formed : WellFormed ctx.program s) {id : OccurrenceId} {x : ScopeOccurrenceId} (owns : Owning s id x) :
    ∃ entry, s.scopeMap[x]? = some entry ∧ entry.occurrence = some id := by
  have named := (formed.owners.members _ _).mp owns
  unfold ownerIn at named
  exact Option.bind_eq_some_iff.mp named

/-- An effect that completes the occurrence closes the scope occurrences it owns. -/
theorem Retired.closing {owner : Element} {occurrence : Occurrence} {early : Bool} (leaves : Retired ctx owner occurrence early s) {effect : Effect} (covers : Completes ctx owner occurrence effect)
    (ends : early = true → ∀ x, Owning s occurrence.id x → Ends (conditionReads ctx) s effect x) {x : ScopeOccurrenceId} (owns : Owning s occurrence.id x) : Closing (conditionReads ctx) ctx.program s effect occurrence.id x where
  acts := covers.acts
  stands := ⟨_, leaves.record⟩
  placed := ⟨_, covers.places, leaves.seat.symm⟩
  owned := owning_named leaves.formed owns
  hung item found at_ := by
    obtain ⟨one, two⟩ := leaves.quiet _ _ found
    cases attached : item.attachedTo with
    | none => rw [attached] at at_; exact absurd at_ one
    | some host => rw [attached] at at_ two; exact absurd (congrArg some at_) two
  ends key item found above name reads scope := by
    cases early with
    | true => exact ends rfl x owns key item found above name reads scope
    | false =>
    obtain ⟨subscription, held, declared⟩ := leaves.inner rfl x owns key item found above
    obtain ⟨trigger, condition, holds⟩ := reads
    unfold conditionOf? at condition
    rw [declared] at condition
    exact covers.reads held condition name holds scope

theorem Retired.unhosts {owner : Element} {occurrence : Occurrence} {early : Bool} (leaves : Retired ctx owner occurrence early s) {effect : Effect} (covers : Completes ctx owner occurrence effect) :
    Unhosts (conditionReads ctx) ctx.program s effect occurrence.id :=
  ⟨⟨_, leaves.record⟩, ⟨_, covers.places, leaves.seat.symm⟩, fun key item found at_ => absurd at_ (leaves.quiet key item found).2,
    .inl ⟨covers.acts, fun key item found at_ => absurd at_ (leaves.quiet key item found).1⟩⟩

theorem retiring_completes {owner : Element} {occurrence : Occurrence} {early : Bool} : Completes ctx owner occurrence (retiringEffect ctx owner occurrence early s) :=
  ⟨rfl, rfl, fun held => ⟨rfl, held⟩, fun held condition _ holds _ => .inl ⟨_, _, held, condition, holds⟩⟩

/-- **`completed`, told of the effect its account covers.** -/
theorem completed_meets (wired : Wired ctx) {occurrence : Occurrence} {owner : Element} {early : Bool} (at_ : Retaining ctx occurrence s s) (issuing : s.issuing = v) (stands : occurrence.scope ∈ s.scopeMap)
    (leaves : Retired ctx owner occurrence early s) (runless : s.slots.compensation.runMap = ∅) :
    Told (conditionReads ctx) ctx.program v s (retiringEffect ctx owner occurrence early s) (retainCells occurrence s) :=
  (completed_held (owner := owner) wired at_ issuing stands).2.1 _ retiring_completes.places (unheld_none leaves.formed runless _) (.inl (leaves.unhosts retiring_completes))
    (fun _ owns => leaves.closing retiring_completes (fun ends x owns key item found above name reads scope => .inr ⟨ends, x, owns, key, item, found, above, reads⟩) owns) fun is => ⟨⟨is, rfl⟩, stands, ⟨_, rfl, rfl⟩⟩

/-- What a boundary's occurrence is as it completes: no element of the program is its own, so no account speaks of its completion, but nothing
waits for it any more or hangs on it, and it owns nothing. -/
structure Passing (ctx : Ctx) (occurrence : Occurrence) (s : State) : Prop where
  formed : WellFormed ctx.program s
  record : s.occurrenceMap[occurrence.id]? = some occurrence
  quiet : ∀ (key : ItemKey) item, s.openItems[key]? = some item → key.occurrence ≠ occurrence.id ∧ item.attachedTo ≠ some occurrence.id
  unowning : ∀ x, ¬ Owning s occurrence.id x
  outside : isInstance occurrence s = false

theorem Passing.seat {occurrence : Occurrence} (passes : Passing ctx occurrence s) : occurrence.id.scope = occurrence.scope :=
  passes.formed.owned.occurrenceKeys _ (mem_occurrenceList.mpr ⟨_, passes.record⟩)

theorem Passing.unhosts {occurrence : Occurrence} (passes : Passing ctx occurrence s) :
    Unhosts (conditionReads ctx) ctx.program s (K5bQueues.idlingEffect occurrence.id occurrence.element) occurrence.id :=
  ⟨⟨_, passes.record⟩, ⟨_, rfl, rfl⟩, fun key item found at_ => absurd at_ (passes.quiet key item found).2,
    .inl ⟨rfl, fun key item found at_ => absurd at_ (passes.quiet key item found).1⟩⟩

/-- **`leave` and `completed` of a boundary's own occurrence**, told of an effect every account covers. -/
theorem passing_meets (wired : Wired ctx) {occurrence : Occurrence} (at_ : Retaining ctx occurrence s s) (issuing : s.issuing = v) (stands : occurrence.scope ∈ s.scopeMap)
    (passes : Passing ctx occurrence s) (runless : s.slots.compensation.runMap = ∅) :
    Told (conditionReads ctx) ctx.program v s (K5bQueues.idlingEffect occurrence.id occurrence.element) ⟨DisarmReads occurrence.id s, DisarmWrites occurrence.id s⟩ ∧
      Told (conditionReads ctx) ctx.program v s (K5bQueues.idlingEffect occurrence.id occurrence.element) (retainCells occurrence s) :=
  ⟨disarm_told passes.formed issuing ⟨.inr passes.unhosts, ⟨_, rfl, passes.seat ▸ stands, rfl⟩, fun item hung => absurd hung.2 (passes.quiet _ _ hung.1).2⟩,
    (completed_told wired at_ issuing stands).2 _ (by rw [← passes.seat]; rfl) (unheld_none passes.formed runless _) (.inl passes.unhosts)
      (fun _ owns => absurd owns (passes.unowning _)) fun is => by rw [passes.outside] at is; cases is⟩

/-! ## An occurrence that begins and completes in one unit -/

/-- What a unit does that does both. -/
def join (one two : Effect) : Effect where
  opens thing := one.opens thing ∨ two.opens thing
  uses used := one.uses used ∨ two.uses used
  ends thing := one.ends thing ∨ two.ends thing
  reads cell := one.reads cell ∨ two.reads cell
  writes cell := one.writes cell ∨ two.writes cell
  removes removed := one.removes removed ∨ two.removes removed
  places place := one.places place ∨ two.places place
  acts id := one.acts id ∨ two.acts id
  sole x := one.sole x ∨ two.sole x
  resumes thing := one.resumes thing ∨ two.resumes thing

/-- **Two effects one account covers it covers together.** -/
theorem join_sound {program : Program} {bounded : Region → (Place → Prop) → Prop} {account : Account} {one two : Effect}
    (first : Kernel.Proofs.Concurrency.Bridge.Sound program bounded account one) (second : Kernel.Proofs.Concurrency.Bridge.Sound program bounded account two) :
    Kernel.Proofs.Concurrency.Bridge.Sound program bounded account (join one two) :=
  ⟨fun _ => (·.elim (first.reads _) (second.reads _)), fun _ => (·.elim (first.writes _) (second.writes _)), fun _ => (·.elim (first.opens _) (second.opens _)),
    fun _ => (·.elim (first.uses _) (second.uses _)), fun _ => (·.elim (first.ends _) (second.ends _)), fun _ => (·.elim (first.withdraws _) (second.withdraws _))⟩

/-- What `leave` ends of an occurrence the unit began itself: boundaries it opened for that occurrence and none else. -/
structure Fresh (ctx : Ctx) (v : UnitKey) (owner : Element) (occurrence : Occurrence) (s : State) : Prop where
  begins : Beginning ctx v owner occurrence s
  each : ∀ item, Hung occurrence.id s item → item.site = .boundary occurrence.id ∧ Of v item.id.ordinal ∧ Of v item.id.occurrence.ordinal ∧
    (∀ other, s.occurrenceMap[item.id.occurrence]? = some other → Of v other.activation) ∧ Addressed HangsOn ctx.program item ∧
    ∃ subscription, Laws.Flow.Held ctx.program false owner subscription ∧ subscription? ctx item.element = some subscription

/-- **`leave`, told of an occurrence begun in the same unit**, by what the begin and the completion do together. -/
theorem Fresh.parts {owner : Element} {occurrence : Occurrence} (fresh : Fresh ctx v owner occurrence s) (named : occurrence.id.element = owner.header.id) :
    Completes ctx owner occurrence (join (callingEffect ctx owner occurrence) (completingEffect ctx owner occurrence)) ∧
      Mine ctx.program v s (join (callingEffect ctx owner occurrence) (completingEffect ctx owner occurrence)) occurrence.id ∧
      ∀ item, Hung occurrence.id s item → Made ctx v s (join (callingEffect ctx owner occurrence) (completingEffect ctx owner occurrence)) item := by
  have covers : Completes ctx owner occurrence (join (callingEffect ctx owner occurrence) (completingEffect ctx owner occurrence)) :=
    ⟨.inr rfl, .inr rfl, fun held => .inr ⟨rfl, held⟩, fun held condition _ holds _ => .inr ⟨_, _, held, condition, holds⟩⟩
  refine ⟨covers, fresh.begins.mine ⟨fun _ held _ => .inl (.inl held), .inl rfl⟩ (.inl rfl), fun item hung => ?_⟩
  obtain ⟨site, keyed, numbered, activated, addressed, subscription, held, declared⟩ := fresh.each item hung
  refine ⟨keyed, numbered, activated, addressed, ⟨_, .boundary site, .inl (by rw [named]; rfl)⟩, fun name reads scope => ?_⟩
  obtain ⟨trigger, condition, holds⟩ := reads
  unfold conditionOf? at condition
  rw [declared] at condition
  exact covers.reads held condition name holds scope

/-! ## An idle called instance returns -/

theorem returning_ends (formed : WellFormed ctx.program s) {element : Element} {owner : Occurrence} {work : CallWork} (record : s.occurrenceMap[owner.id]? = some owner)
    {x : ScopeOccurrenceId} (owns : Owning s owner.id x) : Ending s (returningEffect element owner work) owner.id x :=
  ⟨rfl, ⟨_, record⟩, ⟨_, rfl, (formed.owned.occurrenceKeys _ (mem_occurrenceList.mpr ⟨_, record⟩)).symm⟩, owning_named formed owns⟩

/-- Counting a completed instance reads what the loop's completion condition may. -/
theorem counting_reads {owner : Element} {body : OccurrenceId} {x : ScopeOccurrenceId} (name : String) (held : Laws.IL.Holds (beginReads ctx.program owner) name) (scope : ScopeOccurrenceId) :
    (K5bCounts.countingEffect ctx owner body x true).reads (scope, name) := ⟨rfl, held⟩

/-! ## A raise -/

/-- What a raise finds of the Activity that raised and of the throw an Escalation returns to. What still waits for an Activity
that raises is its own work, which the worker's Error answered and no condition wakes; its boundaries were armed as it began, and nothing waits
in its frame. The throw is an Escalation's: a Cancel End, whose occurrence is gone by then, begins compensation (`Laws.Flow.Compensates`). -/
structure Raiser (ctx : Ctx) (raised : Raised) (origin : Origin) (host : Option (Occurrence × Element)) (s : State) : Prop where
  formed : WellFormed ctx.program s
  hosted : ∀ h, origin.host = some h → ∃ o e, host = some (o, e) ∧ o.id = h ∧ s.occurrenceMap[o.id]? = some o ∧ o.scope = origin.scope ∧ o.id.element = e.header.id ∧
    e.envelope?.isSome = true ∧ (∀ (key : ItemKey) item, s.openItems[key]? = some item → key.occurrence = o.id → item.site = .wait ∧ item.element = e.header.id ∧ conditionOf? ctx item.element = none) ∧
    (∀ item, Hung o.id s item → Hanging ctx e o.id s item) ∧
    ∀ x, Owning s o.id x → ∀ (key : ItemKey) item, s.openItems[key]? = some item → ¬ Above key.occurrence.scope x
  thrower : ¬ Errs raised → ∀ id, origin.thrower = some id → (∃ o, s.occurrenceMap[id]? = some o) ∧ id.scope = origin.scope ∧
    ∀ (key : ItemKey) item, s.openItems[key]? = some item → key.occurrence ≠ id

/-- **A raise's effect does what its theorem asks**: it goes on with the Activity that raised and ends its boundaries, asks after the thrower, and
removes what its catcher clears. -/
theorem raising_catches {raised : Raised} {origin : Origin} {host : Option (Occurrence × Element)} {element : ScopeOccurrenceId → ElementId}
    (raiser : Raiser ctx raised origin host s)
    (clears : ∀ x, Drops ctx raised origin s x → x ∈ s.scopeMap ∧ ∀ entry, s.scopeMap[x]? = some entry → Interior ctx.program entry) :
    Catching ctx v raised origin s (raisingEffect ctx raised origin host element s) := by
  have formed := raiser.formed
  have taken : ∀ o e, host = some (o, e) → origin.host = some o.id → s.occurrenceMap[o.id]? = some o → o.scope = origin.scope → o.id.element = e.header.id →
      ∀ {item}, Hung o.id s item → Hanging ctx e o.id s item → Spends (conditionReads ctx) ctx.program (raisingEffect ctx raised origin host element s) item :=
    fun o e same raises record lies named item hung hanging => by
      rcases hanging with armed | riding
      rotate_left
      · exact riding.spends hung.2 (.inl raises)
      obtain ⟨envelope, boundary, enveloped, among, declared⟩ := armed.declared
      refine .ends (.boundary armed.site) ⟨o, e, same, by rw [named], by rw [enveloped]; rfl⟩ (by rw [hung.2]; exact .inl raises) fun name reads at_ => ?_
      obtain ⟨trigger, condition, holds⟩ := reads
      unfold conditionOf? at condition
      rw [declared] at condition
      exact .inl ⟨o, e, same, _, _, .boundary enveloped among, condition, holds⟩
  have waited : ∀ o e, host = some (o, e) → origin.host = some o.id → e.envelope?.isSome = true → ∀ {item : OpenItem}, item.id.occurrence = o.id →
      item.site = .wait ∧ item.element = e.header.id ∧ conditionOf? ctx item.element = none → Spends (conditionReads ctx) ctx.program (raisingEffect ctx raised origin host element s) item :=
    fun o e same raises enveloped item at_ ⟨site, named, calm⟩ => by
      have free : item.attachedTo = none := by unfold OpenItem.attachedTo; rw [site]; rfl
      refine .ends (.wait site) ⟨o, e, same, by rw [named], enveloped⟩ (by rw [free]; exact .inl (at_ ▸ raises)) fun name reads _ => ?_
      obtain ⟨trigger, condition, _⟩ := reads
      rw [calm] at condition; cases condition
  refine ⟨⟨_, .inl rfl, rfl⟩, fun h raises => ?_, fun h raises x owns => ?_, fun calm id thrown => ?_, fun x drops => ?_⟩
  · obtain ⟨o, e, same, rfl, record, lies, named, enveloped, waits, armed, _⟩ := raiser.hosted h raises
    have seat : o.id.scope = o.scope := formed.owned.occurrenceKeys _ (mem_occurrenceList.mpr ⟨_, record⟩)
    refine ⟨⟨_, record⟩, ⟨_, .inl rfl, by rw [seat, lies]⟩, fun key item found at_ => ?_,
      .inl ⟨.inl raises, fun key item found at_ => waited o e same raises enveloped (by rw [formed.distinct.items _ _ found]; exact at_) (waits key item found at_)⟩⟩
    have hung : Hung o.id s item := ⟨by rw [formed.distinct.items _ _ found]; exact found, at_⟩
    exact taken o e same raises record lies named hung (armed item hung)
  · obtain ⟨o, e, same, rfl, record, lies, named, enveloped, waits, armed, empty⟩ := raiser.hosted h raises
    have seat : o.id.scope = o.scope := formed.owned.occurrenceKeys _ (mem_occurrenceList.mpr ⟨_, record⟩)
    refine ⟨⟨.inl raises, ⟨_, record⟩, ⟨_, .inl rfl, by rw [seat, lies]⟩, owning_named formed owns⟩, fun item found at_ => ?_, fun key item found above => absurd above (empty x owns key item found)⟩
    cases attached : item.attachedTo with
    | none => rw [attached] at at_; exact waited o e same raises enveloped at_ (waits _ _ found at_)
    | some host' =>
      rw [attached] at at_
      have hung : Hung o.id s item := ⟨found, by rw [attached]; exact congrArg some at_⟩
      exact taken o e same raises record lies named hung (armed item hung)
  · obtain ⟨stands, lies, quiet⟩ := raiser.thrower calm id thrown
    exact .known ⟨.inr thrown, stands, ⟨_, .inl rfl, lies.symm⟩, fun _ _ found at_ => absurd at_ (quiet _ _ found)⟩ rfl
  · obtain ⟨stands, interior⟩ := clears x drops
    exact raising_drops drops stands interior

end K5bMeets

#print axioms K5bMeets.Beginning.mine
#print axioms K5bMeets.completed_meets
#print axioms K5bMeets.join_sound
#print axioms K5bMeets.Fresh.parts
#print axioms K5bMeets.returning_ends
#print axioms K5bMeets.raising_catches
#print axioms K5bMeets.passing_meets
