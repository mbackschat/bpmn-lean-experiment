module

public import Kernel.Proofs.Concurrency.Bridge
public import Kernel.Proofs.Concurrency.EqualSettled
public import Kernel.Proofs.Concurrency.EqualClear
import all Kernel.State
import all Kernel.State.Items

/-! # Spike: from `Apart'` to footprints apart, once for every pair of units

`Bridge.Effect` says what a unit does in the law's vocabulary, a `Footprint` which cells of the state it touches.
`Told unit s effect footprint` is what one unit owes to join them: every cell it touches is its own, or the effect tells of
it. `told_apart` turns `Apart'` of two effects into the two footprints apart, for any two units; nothing here names a
feature. -/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Equal

open Kernel Kernel.Laws.State Kernel.Proofs.Concurrency.Bridge
open Kernel.Laws.Flow (Thing Use Contends)

/-- The element the subscription of `item` hangs on, which the law's `Thing` names it by (`Laws.Flow.Anchors`): the waiting
element, a boundary's host, an arm's gateway. An Event Sub-Process start hangs on the element whose entry opened it, which
`opener` names. -/
inductive HangsOn (program : Program) (item : OpenItem) : ElementId → Prop where
  | wait : item.site = .wait → HangsOn program item item.element
  | boundary {host : OccurrenceId} : item.site = .boundary host → HangsOn program item host.element
  | arm {gateway : OccurrenceId} : item.site = .arm gateway → HangsOn program item gateway.element
  | start {id : ElementId} {element : Element} : item.site = .start → program.element? item.element = some element →
      (∃ scope parent, element.header.parent = some scope ∧ program.element? scope = some parent ∧ parent.header.parent = some id) → HangsOn program item id

/-- `item` waits for what the text of its element names: a Signal's item is opened by a subscription that hears the Signal
of its address and hangs where that subscription's visit anchors. Each unit that opens an item owes it of that item. -/
def Addressed (program : Program) (item : OpenItem) : Prop :=
  ∀ detail, item.kind.view.signal = some detail → ∃ visit signal,
    Laws.Flow.ProgramCatching program (fun subscription => (triggerView subscription.trigger).signal = some signal) visit ∧
      (program.options.signalNames = .identifier → signal.signalRef.map SignalAddress.qualified = some detail.address) ∧
      ∀ id, HangsOn program item id → Laws.Flow.Anchors program visit id

/-- The element `entry` is an occurrence of is a Scope or an Activity, as every scope occurrence below a process is. -/
def Interior (program : Program) (entry : ScopeOccurrence) : Prop :=
  ∀ id, entry.element = some id → ∃ element, program.element? id = some element ∧ (element.scope?.isSome = true ∨ element.activity?.isSome = true)

/-- The effect removes all that stands within `base` but `base`'s own element. -/
def Reaches (program : Program) (s : State) (effect : Effect) (base : ScopeOccurrenceId) : Prop :=
  ∃ entry removed, s.scopeMap[base]? = some entry ∧ Interior program entry ∧ effect.removes removed ∧
    ∀ place : Place, place.scope ∈ s.scopeMap → Above place.scope base → entry.element ≠ some place.element → removed place

/-- Each subscription hangs on one element. -/
theorem HangsOn.unique {program : Program} {item : OpenItem} {a b : ElementId} (one : HangsOn program item a) (two : HangsOn program item b) : a = b := by
  cases one with
  | wait site => cases two <;> simp_all
  | boundary site => cases two <;> simp_all
  | arm site => cases two <;> simp_all
  | start site found under =>
    cases two with
    | start _ found' under' =>
      obtain ⟨_, _, a1, a2, a3⟩ := under
      obtain ⟨_, _, b1, b2, b3⟩ := under'
      simp_all
    | _ => simp_all

/-- The unit ends the open `item`, which stands and which a use its effect takes covers, and with it the occurrence that
waits for it alone and runs nothing. -/
structure Takes (program : Program) (s : State) (effect : Effect) (item : OpenItem) (occurrence : Occurrence) : Prop where
  stands : s.openItems[item.id]? = some item
  record : s.occurrenceMap[item.id.occurrence]? = some occurrence
  addressed : Addressed program item
  hangs : ∃ id, HangsOn program item id ∧ effect.uses { thing := .subscriptions id, takes := true }
  alone : ∀ (key : ItemKey) other, s.openItems[key]? = some other → key.occurrence = item.id.occurrence → key = item.id
  unowning : ∀ (x : ScopeOccurrenceId) (entry : ScopeOccurrence), s.scopeMap[x]? = some entry → entry.occurrence ≠ some item.id.occurrence
  placed : ∃ place, effect.places place ∧ place.scope = item.id.occurrence.scope

/-- What the occurrence that waits for `item` holds. -/
inductive Held (s : State) (item : OpenItem) (occurrence : Occurrence) : Cell → Prop where
  | record : Held s item occurrence (.record item.id.occurrence)
  | itemOrdinal : Held s item occurrence (.itemOrdinal item.id.occurrence)
  | owners : Held s item occurrence (.owners item.id.occurrence)
  | attached : Held s item occurrence (.attached item.id.occurrence)
  | body : Held s item occurrence (.body item.id.occurrence)
  | ref : Held s item occurrence (.ref (key s occurrence))
  | item : Held s item occurrence (.item item.id)
  | items : Held s item occurrence (.itemsWhere fun other => other.id.occurrence == item.id.occurrence)
  /-- Whether its end listeners raised, which its record's removal erases (`State.withoutRecord`). -/
  | endRaised : Held s item occurrence (.endRaised item.id.occurrence)

/-- The cells a unit writes, as its effect tells: its own, a name, the scans an item it opened or an occurrence it held
enters, what an occurrence whose item it takes holds with the scans that item leaves, and what stands in a scope occurrence it
removes the work of. -/
inductive Wrote (program : Program) (unit : UnitKey) (s : State) (effect : Effect) : Cell → Prop where
  | own {c} : Owns unit c → Wrote program unit s effect c
  | binding {base scope name} : base ∈ s.scopeMap → Above base scope → effect.writes (scope, name) → Wrote program unit s effect (.binding scope name)
  | opened {item : OpenItem} {p} : Of unit item.id.occurrence.ordinal → Addressed program item → (∃ id, HangsOn program item id ∧ effect.opens (.subscriptions id)) →
      p item = true → Wrote program unit s effect (.itemsWhere p)
  | taken {item occurrence c} : Takes program s effect item occurrence → ¬ c.Scan → Held s item occurrence c → Wrote program unit s effect c
  | closed {item occurrence p} : Takes program s effect item occurrence → p item = true → Wrote program unit s effect (.itemsWhere p)
  | removed {base c} : Reaches program s effect base → c ≠ .idled s.issuing → c ≠ .parkedBy s.issuing → Clears base s c → Wrote program unit s effect c
  /-- The instance's status and failure, which only a removal of everything writes (`Step.endInstance`). -/
  | ended {c removed place} : effect.removes removed → (∀ place : Place, place.scope ∈ s.scopeMap → removed place) → effect.places place →
      place.scope ∈ s.scopeMap → c = .status ∨ c = .failure → Wrote program unit s effect c

/-- The cells a unit reads, as its effect tells: its own, what no unit of a closure writes, the place its work lies at with
what names it, a name, a scan of the items whose openings its uses cover, what an occurrence whose item it takes holds, and
what it removes, and the Error a handler that stands handles, which only a removal of the whole instance writes. -/
inductive Read (program : Program) (unit : UnitKey) (s : State) (effect : Effect) : Cell → Prop where
  | own {c} : Owns unit c → Read program unit s effect c
  | clock : Read program unit s effect .clock
  | handledError {place : Place} : effect.places place → place.scope ∈ s.scopeMap → Read program unit s effect .handledError
  | placed {place : Place} {c} : effect.places place → place.scope ∈ s.scopeMap → Placed s place.scope c → Read program unit s effect c
  | binding {base scope name} : base ∈ s.scopeMap → Above base scope → effect.reads (scope, name) → Read program unit s effect (.binding scope name)
  | scanned {p} : (∀ item, p item = true → Addressed program item → ∀ id, HangsOn program item id →
      ∃ used, effect.uses used ∧ used.thing = .subscriptions id ∧ used.named = false) → Read program unit s effect (.itemsWhere p)
  | held {item occurrence c} : Takes program s effect item occurrence → Held s item occurrence c → Read program unit s effect c
  | removing {base c} : Reaches program s effect base → ¬ c.Scan → c ≠ .idled s.issuing → c ≠ .parkedBy s.issuing → Clears base s c →
      Read program unit s effect c
  | ended {c removed place} : effect.removes removed → (∀ place : Place, place.scope ∈ s.scopeMap → removed place) → effect.places place →
      place.scope ∈ s.scopeMap → c = .status ∨ c = .failure → Read program unit s effect c

/-- **What one unit owes**: its effect tells of every cell its footprint touches. -/
structure Told (program : Program) (unit : UnitKey) (s : State) (effect : Effect) (footprint : Footprint) : Prop where
  writes : ∀ c, footprint.writes c → Wrote program unit s effect c
  reads : ∀ c, footprint.reads c → Read program unit s effect c

/-- What a unit that removes reaches lies within a scope occurrence it reaches and places its work in. -/
def RootedRemoval (program : Program) (s : State) (effect : Effect) : Prop :=
  ∀ base, Reaches program s effect base → ∃ place, effect.places place ∧ Reaches program s effect place.scope ∧ Above base place.scope

/-- **What a unit owes to run beside a removal**: its effect places its token, the names and the items it touches, in
scope occurrences that stand, and none of its work is of an element a scope occurrence around it is an occurrence of. -/
structure Beside (program : Program) (unit : UnitKey) (s : State) (effect : Effect) (footprint : Footprint) : Prop where
  stands : ∀ place, effect.places place → place.scope ∈ s.scopeMap
  seat : ∀ token, s.queuedTokens[unit]? = some token → ∃ place, effect.places place ∧ place.scope = token.busyScope
  named : ∀ cell, effect.reads cell ∨ effect.writes cell → ∃ place, effect.places place ∧ Above place.scope cell.1
  seen : ∀ p (key : ItemKey) item, footprint.reads (.itemsWhere p) → s.openItems[key]? = some item → p item = true →
    ∃ place, effect.places place ∧ place.scope = key.occurrence.scope
  outside : ∀ place, effect.places place → ∀ x entry, Above place.scope x → s.scopeMap[x]? = some entry → Interior program entry →
    entry.element ≠ some place.element
  rooted : RootedRemoval program s effect

/-- No work of `other` lies within a scope occurrence `own` removes the work of. -/
theorem beside_clear {program : Program} {s : State} {own other : Effect} {v : UnitKey} {G : Footprint} (beside : Beside program v s other G)
    (withdraws : ∀ removed place, ¬ (own.removes removed ∧ other.places place ∧ removed place)) {base : ScopeOccurrenceId}
    (reaches : Reaches program s own base) {place : Place} (places : other.places place) : ¬ Above place.scope base := fun above => by
  obtain ⟨entry, removed, stands, interior, removes, all⟩ := reaches
  exact withdraws removed place ⟨removes, places, all place (beside.stands place places) above (beside.outside place places base entry above stands interior)⟩

theorem above_of {base x : ScopeOccurrenceId} (inside : State.atOrBelow base x = true) : Above x base := atOrBelow_suffix.mp inside
theorem above_of_below {base x : ScopeOccurrenceId} (inside : State.below base.segments x.segments = true) : Above x base := above_of (atOrBelow_below inside)

/-- **What a unit that has not run owns, no removal of work its token lies outside of clears.** -/
theorem clears_unowned {program : Program} {s : State} (formed : WellFormed program s) (idle : s.issuing = .ofRoot .seed) {v : UnitKey}
    (fresh : s.transitions.contains v = false ∧ v ≠ .ofRoot .seed) {base : ScopeOccurrenceId} {c : Cell} (clears : Clears base s c)
    (shared : c ≠ .running) (seated : ∀ token, s.queuedTokens[v]? = some token → ¬ Above token.busyScope base) (owned : Owns v c) : False := by
  have untabled := untabled_of formed idle fresh.1 fresh.2
  have standing : ∀ {x : ScopeOccurrenceId} {entry}, s.scopeMap[x]? = some entry → x ∈ s.scopeMap := fun found =>
    Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [found]; rfl)
  cases clears with
  | running => exact shared rfl
  | idled => cases owned; exact fresh.2 idle
  | reported => cases owned; exact fresh.2 idle
  | scope _ found => cases owned with | scope own => exact above_untabled formed untabled (standing found) (List.suffix_refl _) own
  | binding _ _ found => cases owned with | binding _ own => exact above_untabled formed untabled (standing found) (List.suffix_refl _) own
  | bound _ found => cases owned with | bound own => exact above_untabled formed untabled (standing found) (List.suffix_refl _) own
  | owners _ found named =>
    cases owned with
    | owners own =>
      obtain ⟨occurrence, member, rfl, _⟩ := formed.owned.scopeOwners _ (by rw [scopes_eq]; exact mem_scopeList.mpr ⟨_, found⟩) _ named
      obtain ⟨key, stands⟩ := mem_occurrenceList.mp member
      exact record_untabled formed untabled stands (by rw [← formed.distinct.occurrencesKeyed _ _ stands]; exact own)
  | record _ found => cases owned with | record own => exact record_untabled formed untabled found own
  | itemOrdinal _ found => cases owned with | itemOrdinal own => exact record_untabled formed untabled found own
  | ref _ found =>
    cases owned with
    | ref own =>
      obtain ⟨index, same⟩ := own
      obtain ⟨slot, tabled⟩ := formed.covered.activations _ (mem_occurrenceList.mpr ⟨_, found⟩) v index same
      rw [untabled index] at tabled
      cases tabled
  | item _ found =>
    cases owned with
    | item own =>
      obtain ⟨index, same⟩ := own
      have tabled := (formed.issued.items _ (mem_itemList.mpr ⟨_, found⟩)).2.2 v index (by rw [formed.distinct.items _ _ found]; exact same)
      rw [untabled index] at tabled
      cases tabled
  | attached _ found named =>
    cases owned with
    | attached own =>
      obtain ⟨occurrence, member, rfl, _⟩ := formed.owned.attachments _ (mem_itemList.mpr ⟨_, found⟩) _ named
      obtain ⟨key, stands⟩ := mem_occurrenceList.mp member
      exact record_untabled formed untabled stands (by rw [← formed.distinct.occurrencesKeyed _ _ stands]; exact own)
  | token within found =>
    cases owned with
    | taken => exact seated _ found (above_of within)
    | token index => exact (formed.queues.absent fresh.1 fresh.2).1 index (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [found]; rfl))
  | held _ found =>
    cases owned with
    | held own =>
      obtain ⟨index, same⟩ := own
      have tabled := (formed.covered.held _ _ found).2.2.2.2.2 v index same
      rw [untabled index] at tabled
      cases tabled
  | endRaised _ found => cases owned with | endRaised own => exact record_untabled formed untabled found own
  | _ => cases owned

/-- What names a place no removal around it clears. -/
theorem clears_unplaced {program : Program} {s : State} (formed : WellFormed program s) {base τ : ScopeOccurrenceId} {c : Cell}
    (clears : Clears base s c) (placed : Placed s τ c) : Above τ base := by
  have up : ∀ {x : ScopeOccurrenceId} {entry : ScopeOccurrence} {o : OccurrenceId} {owner : Occurrence}, s.scopeMap[x]? = some entry →
      entry.occurrence = some o → s.occurrenceMap[o]? = some owner → Above x owner.scope := fun found owned stands => by
    have keyed := formed.distinct.occurrencesKeyed _ _ stands
    have linked := formed.ownedBelow _ (by rw [scopes_eq]; exact mem_scopeList.mpr ⟨_, found⟩) _ (mem_occurrenceList.mpr ⟨_, stands⟩) (by rw [owned, keyed])
    rw [ScopeOccurrence.parent_eq, formed.distinct.scopesKeyed _ _ found] at linked
    obtain ⟨_, same⟩ := ScopeOccurrenceId.parent?_eq_some.mp linked
    unfold Above
    rw [same]
    exact List.suffix_cons _ _
  cases placed with
  | scope above => cases clears with | scope inside _ => exact (above_of_below inside).trans above
  | owner above found owned =>
    cases clears with
    | record within stands =>
      have keyed := formed.owned.occurrenceKeys _ (mem_occurrenceList.mpr ⟨_, stands⟩)
      rw [formed.distinct.occurrencesKeyed _ _ stands] at keyed
      rw [keyed] at within
      exact ((above_of within).trans (up found owned stands)).trans above
  | home above found owned stands at_ =>
    cases clears with | scope inside _ => exact (((above_of_below inside).trans at_).trans (up found owned stands)).trans above
  | instanceId => cases clears
  | calls above => cases clears with | calls inside _ => exact (above_of_below inside).trans above

/-- A scan of what an occurrence holds meets its own items alone. -/
theorem held_scan {s : State} {item other : OpenItem} {occurrence : Occurrence} {p : OpenItem → Bool}
    (held : Held s item occurrence (.itemsWhere p)) (hit : p other = true) : other.id.occurrence = item.id.occurrence := by
  cases held
  simpa using hit

/-- What a standing occurrence holds is no cell of a unit that issued nothing. -/
theorem held_unowned {program : Program} {s : State} (formed : WellFormed program s) {effect : Effect} {item : OpenItem} {occurrence : Occurrence}
    (takes : Takes program s effect item occurrence) {w : UnitKey} (untabled : Untabled w s) {c : Cell} (held : Held s item occurrence c) : ¬ Owns w c := by
  have none_ := record_untabled formed untabled takes.record
  intro owned
  cases held with
  | record => cases owned with | record own => exact none_ own
  | itemOrdinal => cases owned with | itemOrdinal own => exact none_ own
  | endRaised => cases owned with | endRaised own => exact none_ own
  | owners => cases owned with | owners own => exact none_ own
  | attached => cases owned with | attached own => exact none_ own
  | body => cases owned
  | items => cases owned
  | ref =>
    cases owned with
    | ref own =>
      obtain ⟨index, same⟩ := own
      obtain ⟨slot, tabled⟩ := formed.covered.activations _ (mem_occurrenceList.mpr ⟨_, takes.record⟩) w index same
      rw [untabled index] at tabled
      cases tabled
  | item =>
    cases owned with
    | item own =>
      obtain ⟨index, same⟩ := own
      have tabled := (formed.issued.items _ (mem_itemList.mpr ⟨_, takes.stands⟩)).2.2 w index same
      rw [untabled index] at tabled
      cases tabled

/-- What names a place is nothing an occurrence that runs nothing holds. -/
theorem held_unplaced {program : Program} {s : State} {effect : Effect} {item : OpenItem} {occurrence : Occurrence}
    (takes : Takes program s effect item occurrence) {τ : ScopeOccurrenceId} {c : Cell} (held : Held s item occurrence c) : ¬ Placed s τ c := by
  intro placed
  cases placed with
  | owner _ found owned => cases held; exact takes.unowning _ _ found owned
  | _ => cases held

/-- Two records with one public key are one. -/
theorem same_key {program : Program} {s : State} (formed : WellFormed program s) {a b : OccurrenceId} {one two : Occurrence}
    (found : s.occurrenceMap[a]? = some one) (found' : s.occurrenceMap[b]? = some two) (same : key s one = key s two) : a = b := by
  have eq := Laws.Compensation.same_of_nodup_map formed.distinct.keys (mem_occurrenceList.mpr ⟨_, found⟩) (mem_occurrenceList.mpr ⟨_, found'⟩) same
  rw [← formed.distinct.occurrencesKeyed _ _ found, ← formed.distinct.occurrencesKeyed _ _ found', eq]

/-- Two units that take what holds one cell take one thing, which the law refuses. -/
theorem held_apart {program : Program} {s : State} (formed : WellFormed program s) {own other : Effect}
    (handling : ∀ used, other.uses used → ¬ Contends used own.toHandling) {item item' : OpenItem} {occurrence occurrence' : Occurrence}
    (takes : Takes program s own item occurrence) (takes' : Takes program s other item' occurrence') {c : Cell}
    (held : Held s item occurrence c) (held' : Held s item' occurrence' c) : False := by
  have one : item.id.occurrence = item'.id.occurrence := by
    generalize same : c = c' at held'
    cases held <;> cases held' <;> first
      | exact Cell.noConfusion same
      | skip
    case record.record => exact Cell.record.inj same
    case itemOrdinal.itemOrdinal => exact Cell.itemOrdinal.inj same
    case owners.owners => exact Cell.owners.inj same
    case attached.attached => exact Cell.attached.inj same
    case body.body => exact Cell.body.inj same
    case endRaised.endRaised => exact Cell.endRaised.inj same
    case ref.ref => exact same_key formed takes.record takes'.record (Cell.ref.inj same)
    case item.item => exact congrArg ItemKey.occurrence (Cell.item.inj same)
    case items.items => simpa using congrFun (Cell.itemsWhere.inj same) item
  have items : item.id = item'.id := takes'.alone _ _ takes.stands one
  have same : item = item' := Option.some.inj (takes.stands.symm.trans (items ▸ takes'.stands))
  subst same
  obtain ⟨id, hangs, uses⟩ := takes.hangs
  obtain ⟨id', hangs', uses'⟩ := takes'.hangs
  cases hangs.unique hangs'
  exact handling _ uses' (.inl ⟨_, uses, rfl, .inl rfl⟩)

/-- What a removal clears of a standing occurrence lies around it. -/
theorem clears_held {program : Program} {s : State} (formed : WellFormed program s) {effect : Effect} {item : OpenItem} {occurrence : Occurrence}
    (takes : Takes program s effect item occurrence) {base : ScopeOccurrenceId} {c : Cell} (clears : Clears base s c)
    (held : Held s item occurrence c) : Above item.id.occurrence.scope base := by
  have owned : ∀ {x : ScopeOccurrenceId} {entry : ScopeOccurrence}, s.scopeMap[x]? = some entry → entry.occurrence = some item.id.occurrence → False :=
    fun found at_ => takes.unowning _ _ found at_
  cases held with
  | record => cases clears with | record within _ => exact above_of within
  | itemOrdinal => cases clears with | itemOrdinal within _ => exact above_of within
  | endRaised => cases clears with | endRaised within _ => exact above_of within
  | owners => cases clears with | owners _ found at_ => exact (owned found at_).elim
  | body =>
    cases clears with
    | body _ found =>
      obtain ⟨standing, entries⟩ := formed.covered.bodies _ _ found
      obtain ⟨entry, member, same⟩ := List.mem_map.mp standing
      obtain ⟨_, stands⟩ := mem_scopeList.mp (scopes_eq s ▸ member)
      exact (owned stands (entries entry member same).2).elim
  | item => cases clears with | item within _ => exact above_of within
  | attached =>
    cases clears with
    | attached within found at_ =>
      have member := mem_itemList.mpr ⟨_, found⟩
      obtain ⟨host, inside, named, _, scope⟩ := formed.owned.attachments _ member _ at_
      obtain ⟨waited, inside', named', _, scope'⟩ := formed.owned.itemOccurrences _ member
      have here := formed.owned.occurrenceKeys _ inside
      have there := formed.owned.occurrenceKeys _ inside'
      rw [named] at here
      rw [named', formed.distinct.items _ _ found] at there
      exact above_of (by rw [here, scope, ← scope', ← there]; exact within)
  | items =>
    generalize same : (fun other : OpenItem => other.id.occurrence == item.id.occurrence) = p at clears
    cases clears with
    | @itemsWhere _ other _ within found hit =>
      have one := held_scan (s := s) (occurrence := occurrence) .items (same ▸ hit)
      rw [formed.distinct.items _ _ found] at one
      exact above_of (one ▸ within)
  | ref =>
    generalize same : key s occurrence = k at clears
    cases clears with
    | ref within found => exact above_of (by rw [same_key formed takes.record found same]; exact within)

/-! ## Two removals -/

/-- No called instance is entered twice: a called scope occurrence is named by the key of the occurrence that called it. -/
def CalledOnce (s : State) : Prop :=
  ∀ (x y : ScopeOccurrenceId) (one two : ScopeOccurrence) (name : InstanceName), s.scopeMap[x]? = some one → s.scopeMap[y]? = some two →
    one.calledInstance = some name → two.calledInstance = some name → x = y

/-- Two scope occurrences around one lie one around the other. -/
theorem above_linear {x base base' : ScopeOccurrenceId} (one : Above x base) (two : Above x base') : Above base base' ∨ Above base' base :=
  (List.suffix_or_suffix_of_suffix one two).symm

/-- The scope occurrence an owned one's owner runs in is the one directly around it. -/
theorem owned_parent {program : Program} {s : State} (formed : WellFormed program s) {x : ScopeOccurrenceId} {entry : ScopeOccurrence} {o : OccurrenceId}
    (found : s.scopeMap[x]? = some entry) (named : entry.occurrence = some o) : x.parent? = some o.scope := by
  have member : entry ∈ s.scopes := by rw [scopes_eq]; exact mem_scopeList.mpr ⟨_, found⟩
  obtain ⟨owner, stands, same, _⟩ := formed.owned.scopeOwners _ member _ named
  have linked := formed.ownedBelow _ member _ stands (by rw [named, same])
  rw [ScopeOccurrence.parent_eq, formed.distinct.scopesKeyed _ _ found, ← formed.owned.occurrenceKeys _ stands, same] at linked
  exact linked

/-- The host of an item stands in the item's own scope occurrence. -/
theorem attached_scope {program : Program} {s : State} (formed : WellFormed program s) {key : ItemKey} {item : OpenItem} {host : OccurrenceId}
    (found : s.openItems[key]? = some item) (named : item.attachedTo = some host) : host.scope = key.occurrence.scope := by
  have member := mem_itemList.mpr ⟨_, found⟩
  obtain ⟨_, inside, at_, _, scope⟩ := formed.owned.attachments _ member _ named
  obtain ⟨_, inside', at', _, scope'⟩ := formed.owned.itemOccurrences _ member
  have here := formed.owned.occurrenceKeys _ inside
  have there := formed.owned.occurrenceKeys _ inside'
  rw [at_] at here
  rw [at', formed.distinct.items _ _ found] at there
  rw [here, scope, ← scope', ← there]

/-- **Removals of scope occurrences that lie apart clear nothing both**: every entry a removal clears lies within what it
removes, the compensation registry's included, and the scans and the reports aside no entry lies within two. -/
theorem clears_apart {program : Program} {s : State} (formed : WellFormed program s) (called : CalledOnce s) {base base' : ScopeOccurrenceId} {c : Cell}
    (apart : ∀ {x}, Above x base → Above x base' → False) (shared : c ≠ .running) (idled : c ≠ .idled s.issuing) (reported : c ≠ .parkedBy s.issuing)
    (keyed : ¬ c.Scan) (one : Clears base s c) (two : Clears base' s c) : False := by
  have around : ∀ {x b : ScopeOccurrenceId} {entry : ScopeOccurrence} {o : OccurrenceId}, State.below b.segments x.segments = true →
      s.scopeMap[x]? = some entry → entry.occurrence = some o → Above o.scope b := fun {x b entry o} inside found named => by
    have parent := owned_parent formed found named
    have below_ := above_of_below inside
    obtain ⟨_, same⟩ := ScopeOccurrenceId.parent?_eq_some.mp parent
    unfold Above at below_ ⊢
    rw [same] at below_ inside
    rcases List.suffix_cons_iff.mp below_ with whole | rest
    · exact absurd (below_length inside) (by rw [whole]; exact Nat.lt_irrefl _)
    · exact rest
  cases one with
  | running => exact shared rfl
  | idled => exact idled rfl
  | reported => exact reported rfl
  | run inside _ => cases two with | run inside' _ => exact apart (above_of inside) (above_of inside')
  | retained inside found =>
    cases two with
    | retained inside' found' =>
      cases Option.some.inj (found.symm.trans found')
      exact apart (above_of_below inside) (above_of_below inside')
  | scope inside _ => cases two with | scope inside' _ => exact apart (above_of_below inside) (above_of_below inside')
  | scopeOrdinal inside _ => cases two with | scopeOrdinal inside' _ => exact apart (above_of_below inside) (above_of_below inside')
  | occurrenceOrdinal inside _ => cases two with | occurrenceOrdinal inside' _ => exact apart (above_of_below inside) (above_of_below inside')
  | binding _ inside _ => cases two with | binding _ inside' _ => exact apart (above_of_below inside) (above_of_below inside')
  | bound inside _ => cases two with | bound inside' _ => exact apart (above_of_below inside) (above_of_below inside')
  | calls inside _ => cases two with | calls inside' _ => exact apart (above_of_below inside) (above_of_below inside')
  | owners inside found named => cases two with | owners inside' found' named' => exact apart (around inside found named) (around inside' found' named')
  | left inside found named =>
    cases two with
    | left inside' found' named' =>
      cases called _ _ _ _ _ found found' named named'
      exact apart (above_of_below inside) (above_of_below inside')
  | body inside found =>
    cases two with
    | body inside' found' =>
      cases Option.some.inj (found.symm.trans found')
      exact apart (above_of inside) (above_of inside')
  | record inside _ => cases two with | record inside' _ => exact apart (above_of inside) (above_of inside')
  | itemOrdinal inside _ => cases two with | itemOrdinal inside' _ => exact apart (above_of inside) (above_of inside')
  | @ref _ occurrence inside found =>
    generalize same : key s occurrence = k at two
    cases two with
    | ref inside' found' =>
      cases same_key formed found found' same
      exact apart (above_of inside) (above_of inside')
  | item inside _ => cases two with | item inside' _ => exact apart (above_of inside) (above_of inside')
  | itemsWhere => exact keyed trivial
  | attached inside found named =>
    cases two with
    | attached inside' found' named' =>
      exact apart (above_of inside) ((attached_scope formed found named).symm.trans (attached_scope formed found' named') ▸ above_of inside')
  | token inside found =>
    cases two with
    | token inside' found' =>
      cases Option.some.inj (found.symm.trans found')
      exact apart (above_of inside) (above_of inside')
  | parked inside _ => cases two with | parked inside' _ => exact apart (above_of inside) (above_of inside')
  | held inside _ => cases two with | held inside' _ => exact apart (above_of inside) (above_of inside')
  | heldWhere => exact keyed trivial
  | interrupted inside _ => cases two with | interrupted inside' _ => exact apart (above_of_below inside) (above_of_below inside')
  | endRaised inside _ => cases two with | endRaised inside' _ => exact apart (above_of inside) (above_of inside')
  | holder _ inside => cases two with | holder _ inside' => exact apart (above_of inside) (above_of inside')

/-- **What two units remove lies apart**: neither places its work within what the other removes. -/
theorem removals_apart {program : Program} {s : State} {own other : Effect} {u v : UnitKey} {F G : Footprint} (beside : Beside program u s own F)
    (beside' : Beside program v s other G) (withdraws : ∀ removed place, ¬ (own.removes removed ∧ other.places place ∧ removed place))
    (withdraws' : ∀ removed place, ¬ (other.removes removed ∧ own.places place ∧ removed place)) {base base' : ScopeOccurrenceId}
    (reaches : Reaches program s own base) (reaches' : Reaches program s other base') {x : ScopeOccurrenceId} (one : Above x base) (two : Above x base') : False := by
  obtain ⟨place, places, root, within⟩ := beside.rooted base reaches
  obtain ⟨place', places', root', within'⟩ := beside'.rooted base' reaches'
  rcases above_linear (x := x) (base := place.scope) (base' := place'.scope) (List.IsSuffix.trans within one) (List.IsSuffix.trans within' two) with inner | inner
  · exact beside_clear beside withdraws' root' places inner
  · exact beside_clear beside' withdraws root places' inner

/-- A cell one unit writes is none an effect apart from its own reads. -/
theorem wrote_unread {program : Program} {s : State} (formed : WellFormed program s) (idle : s.issuing = .ofRoot .seed) {u v : UnitKey}
    (unrelated : Unrelated u v) (freshU : s.transitions.contains u = false ∧ u ≠ .ofRoot .seed)
    (freshV : s.transitions.contains v = false ∧ v ≠ .ofRoot .seed) {own other : Effect} {F G : Footprint}
    (footprint : ∀ cell, ¬ (own.writes cell ∧ other.reads cell))
    (handling : ∀ used, other.uses used → ¬ Contends used own.toHandling)
    (withdraws : ∀ removed place, ¬ (own.removes removed ∧ other.places place ∧ removed place))
    (withdraws' : ∀ removed place, ¬ (other.removes removed ∧ own.places place ∧ removed place))
    (besideV : (∃ base, Reaches program s own base) → Beside program v s other G) (besideU : (∃ base, Reaches program s other base) → Beside program u s own F)
    (called : (∃ base, Reaches program s own base) → (∃ base, Reaches program s other base) → CalledOnce s)
    {c : Cell} (shared : c ≠ .running) (reads : G.reads c) (wrote : Wrote program u s own c) (read : Read program v s other c) : False := by
  have newU := untabled_of formed idle freshU.1 freshU.2
  have newV := untabled_of formed idle freshV.1 freshV.2
  cases wrote with
  | own owned =>
    cases read with
    | own owned' => exact shared (owns_apart unrelated owned owned')
    | clock => cases owned
    | handledError => cases owned
    | placed _ stands placed => exact placed_unowned formed newU stands placed owned
    | binding stands above _ => exact above_unowned formed newU stands above (.inr (.inl ⟨_, rfl⟩)) owned
    | scanned => cases owned
    | held takes held => exact held_unowned formed takes newU held owned
    | removing reaches _ _ _ clears =>
      have beside := besideU ⟨_, reaches⟩
      refine clears_unowned formed idle freshU clears shared (fun token queued => ?_) owned
      obtain ⟨place, places, same⟩ := beside.seat token queued
      exact same ▸ beside_clear beside withdraws' reaches places
    | ended _ _ _ _ is => rcases is with rfl | rfl <;> cases owned
  | binding stands above writes =>
    cases read with
    | own owned' => exact above_unowned formed newV stands above (.inr (.inl ⟨_, rfl⟩)) owned'
    | placed _ _ placed => cases placed
    | binding _ _ reads => exact footprint _ ⟨writes, reads⟩
    | held _ held => cases held
    | removing reaches _ _ _ clears =>
      have beside := besideU ⟨_, reaches⟩
      obtain ⟨place, places, above⟩ := beside.named _ (.inr writes)
      cases clears with
      | binding _ inside _ => exact beside_clear beside withdraws' reaches places ((above_of_below inside).trans above)
    | ended _ _ _ _ is => rcases is with h | h <;> cases h
  | opened anchored addressed opens hit =>
    obtain ⟨id, hangs, opens⟩ := opens
    cases read with
    | own owned' => cases owned'
    | placed _ _ placed => cases placed
    | scanned covers =>
      obtain ⟨used, uses, thing, unnamed⟩ := covers _ hit addressed id hangs
      exact handling used uses (.inr ⟨unnamed, .inl (thing ▸ opens)⟩)
    | held takes held => exact record_untabled formed newU takes.record (held_scan held hit ▸ anchored)
    | removing _ keyed => exact keyed trivial
    | ended _ _ _ _ is => rcases is with h | h <;> cases h
  | taken takes keyed held =>
    cases read with
    | own owned' => exact held_unowned formed takes newV held owned'
    | clock => cases held
    | handledError => cases held
    | placed _ _ placed => exact held_unplaced takes held placed
    | binding => cases held
    | scanned => exact keyed trivial
    | held takes' held' => exact held_apart formed handling takes takes' held held'
    | removing reaches _ _ _ clears =>
      obtain ⟨place, places, same⟩ := takes.placed
      exact beside_clear (besideU ⟨_, reaches⟩) withdraws' reaches places (same ▸ clears_held formed takes clears held)
    | ended _ _ _ _ is => rcases is with rfl | rfl <;> cases held
  | closed takes hit =>
    cases read with
    | own owned' => cases owned'
    | placed _ _ placed => cases placed
    | scanned covers =>
      obtain ⟨id, hangs, taken⟩ := takes.hangs
      obtain ⟨used, uses, thing, _⟩ := covers _ hit takes.addressed id hangs
      exact handling used uses (.inl ⟨_, taken, thing.symm, .inl rfl⟩)
    | held takes' held =>
      have one := takes'.alone _ _ takes.stands (held_scan held hit)
      obtain rfl := Option.some.inj (takes.stands.symm.trans (one ▸ takes'.stands))
      exact held_apart formed handling takes takes' .item .item
    | removing _ keyed => exact keyed trivial
    | ended _ _ _ _ is => rcases is with h | h <;> cases h
  | removed reaches idled reported clears =>
    have beside := besideV ⟨_, reaches⟩
    cases read with
    | own owned =>
      refine clears_unowned formed idle freshV clears shared (fun token queued => ?_) owned
      obtain ⟨place, places, same⟩ := beside.seat token queued
      exact same ▸ beside_clear beside withdraws reaches places
    | clock => cases clears
    | handledError => cases clears
    | placed places _ placed => exact beside_clear beside withdraws reaches places (clears_unplaced formed clears placed)
    | binding _ _ names =>
      obtain ⟨place, places, above⟩ := beside.named _ (.inl names)
      cases clears with
      | binding _ inside _ => exact beside_clear beside withdraws reaches places ((above_of_below inside).trans above)
    | scanned =>
      cases clears with
      | itemsWhere within found hit =>
        obtain ⟨place, places, same⟩ := beside.seen _ _ _ reads found hit
        exact beside_clear beside withdraws reaches places (same ▸ above_of within)
    | held takes held =>
      obtain ⟨place, places, same⟩ := takes.placed
      exact beside_clear beside withdraws reaches places (same ▸ clears_held formed takes clears held)
    | removing reaches' keyed _ _ clears' =>
      exact clears_apart formed (called ⟨_, reaches⟩ ⟨_, reaches'⟩) (removals_apart (besideU ⟨_, reaches'⟩) beside withdraws withdraws' reaches reaches') shared idled reported keyed clears clears'
    | ended _ _ _ _ is => rcases is with rfl | rfl <;> cases clears
  | ended removes all places stands is =>
    cases read with
    | own owned' => rcases is with rfl | rfl <;> cases owned'
    | clock => rcases is with h | h <;> cases h
    | handledError => rcases is with h | h <;> cases h
    | placed _ _ placed => rcases is with rfl | rfl <;> cases placed
    | binding => rcases is with h | h <;> cases h
    | scanned => rcases is with h | h <;> cases h
    | held _ held => rcases is with rfl | rfl <;> cases held
    | removing _ _ _ _ clears => rcases is with rfl | rfl <;> cases clears
    | ended removes' all' _ _ _ => exact withdraws' _ _ ⟨removes', places, all' _ stands⟩

/-- A keyed cell one unit writes is none an effect apart from its own writes. -/
theorem wrote_unwritten {program : Program} {s : State} (formed : WellFormed program s) (idle : s.issuing = .ofRoot .seed) {u v : UnitKey}
    (unrelated : Unrelated u v) (freshU : s.transitions.contains u = false ∧ u ≠ .ofRoot .seed)
    (freshV : s.transitions.contains v = false ∧ v ≠ .ofRoot .seed) {own other : Effect} {F G : Footprint}
    (footprint : ∀ cell, ¬ (own.writes cell ∧ other.writes cell)) (handling : ∀ used, other.uses used → ¬ Contends used own.toHandling)
    (withdraws : ∀ removed place, ¬ (own.removes removed ∧ other.places place ∧ removed place))
    (withdraws' : ∀ removed place, ¬ (other.removes removed ∧ own.places place ∧ removed place))
    (besideV : (∃ base, Reaches program s own base) → Beside program v s other G) (besideU : (∃ base, Reaches program s other base) → Beside program u s own F)
    (called : (∃ base, Reaches program s own base) → (∃ base, Reaches program s other base) → CalledOnce s)
    {c : Cell} (shared : c ≠ .running) (keyed : ¬ c.Scan) (wrote : Wrote program u s own c) (wrote' : Wrote program v s other c) : False := by
  have newU := untabled_of formed idle freshU.1 freshU.2
  have newV := untabled_of formed idle freshV.1 freshV.2
  cases wrote with
  | own owned =>
    cases wrote' with
    | own owned' => exact shared (owns_apart unrelated owned owned')
    | binding stands above _ => exact above_unowned formed newU stands above (.inr (.inl ⟨_, rfl⟩)) owned
    | opened | closed => cases owned
    | taken takes _ held => exact held_unowned formed takes newU held owned
    | removed reaches _ _ clears =>
      have beside := besideU ⟨_, reaches⟩
      refine clears_unowned formed idle freshU clears shared (fun token queued => ?_) owned
      obtain ⟨place, places, same⟩ := beside.seat token queued
      exact same ▸ beside_clear beside withdraws' reaches places
    | ended _ _ _ _ is => rcases is with rfl | rfl <;> cases owned
  | binding stands above writes =>
    cases wrote' with
    | own owned' => exact above_unowned formed newV stands above (.inr (.inl ⟨_, rfl⟩)) owned'
    | binding _ _ writes' => exact footprint _ ⟨writes, writes'⟩
    | taken _ _ held => cases held
    | removed reaches _ _ clears =>
      have beside := besideU ⟨_, reaches⟩
      obtain ⟨place, places, above⟩ := beside.named _ (.inr writes)
      cases clears with
      | binding _ inside _ => exact beside_clear beside withdraws' reaches places ((above_of_below inside).trans above)
    | ended _ _ _ _ is => rcases is with h | h <;> cases h
  | opened | closed => exact keyed trivial
  | taken takes _ held =>
    cases wrote' with
    | own owned' => exact held_unowned formed takes newV held owned'
    | binding => cases held
    | opened | closed => exact keyed trivial
    | taken takes' _ held' => exact held_apart formed handling takes takes' held held'
    | removed reaches _ _ clears =>
      obtain ⟨place, places, same⟩ := takes.placed
      exact beside_clear (besideU ⟨_, reaches⟩) withdraws' reaches places (same ▸ clears_held formed takes clears held)
    | ended _ _ _ _ is => rcases is with rfl | rfl <;> cases held
  | removed reaches idled reported clears =>
    have beside := besideV ⟨_, reaches⟩
    cases wrote' with
    | own owned =>
      refine clears_unowned formed idle freshV clears shared (fun token queued => ?_) owned
      obtain ⟨place, places, same⟩ := beside.seat token queued
      exact same ▸ beside_clear beside withdraws reaches places
    | binding _ _ writes =>
      obtain ⟨place, places, above⟩ := beside.named _ (.inr writes)
      cases clears with
      | binding _ inside _ => exact beside_clear beside withdraws reaches places ((above_of_below inside).trans above)
    | opened | closed => exact keyed trivial
    | taken takes _ held =>
      obtain ⟨place, places, same⟩ := takes.placed
      exact beside_clear beside withdraws reaches places (same ▸ clears_held formed takes clears held)
    | removed reaches' _ _ clears' =>
      exact clears_apart formed (called ⟨_, reaches⟩ ⟨_, reaches'⟩) (removals_apart (besideU ⟨_, reaches'⟩) beside withdraws withdraws' reaches reaches') shared idled reported keyed clears clears'
    | ended _ _ _ _ is => rcases is with rfl | rfl <;> cases clears
  | ended removes all places stands is =>
    cases wrote' with
    | own owned' => rcases is with rfl | rfl <;> cases owned'
    | binding => rcases is with h | h <;> cases h
    | opened | closed => exact keyed trivial
    | taken _ _ held => rcases is with rfl | rfl <;> cases held
    | removed _ _ _ clears => rcases is with rfl | rfl <;> cases clears
    | ended removes' all' _ _ _ => exact withdraws' _ _ ⟨removes', places, all' _ stands⟩

/-- **Effects apart, footprints apart**: for any two units, what the diamond's premise says of their effects keeps every cell
one writes out of what the other touches. A unit that removes asks the other how it lies beside a removal (`Beside`); two
that both remove lie apart of it (`removals_apart`), and an entry lies within one of them alone (`clears_apart`). -/
theorem told_apart {program : Program} {s : State} (formed : WellFormed program s) (idle : s.issuing = .ofRoot .seed) {u v : UnitKey}
    (unrelated : Unrelated u v) (freshU : s.transitions.contains u = false ∧ u ≠ .ofRoot .seed)
    (freshV : s.transitions.contains v = false ∧ v ≠ .ofRoot .seed) {own other : Effect} (apart : Apart' own other) {F G : Footprint}
    (told : Told program u s own F) (told' : Told program v s other G)
    (besideU : (∃ base, Reaches program s other base) → Beside program u s own F) (besideV : (∃ base, Reaches program s own base) → Beside program v s other G)
    (called : (∃ base, Reaches program s own base) → (∃ base, Reaches program s other base) → CalledOnce s) :
    (∀ c, F.writes c → c ≠ .running → ¬ G.reads c ∧ (¬ c.Scan → ¬ G.writes c)) ∧
      ∀ c, G.writes c → c ≠ .running → ¬ F.reads c := by
  have back : Unrelated v u := ⟨unrelated.1.symm, fun index => ⟨(unrelated.2 index).2.2.1, (unrelated.2 index).2.2.2, (unrelated.2 index).1, (unrelated.2 index).2.1⟩⟩
  have out := fun removed place => (apart.withdraws removed place).1
  have out' := fun removed place => (apart.withdraws removed place).2
  refine ⟨fun c writes shared => ⟨fun reads => ?_, fun keyed writes' => ?_⟩, fun c writes shared reads => ?_⟩
  · exact wrote_unread formed idle unrelated freshU freshV (fun cell both => (apart.footprint cell).1 ⟨both.1, .inl both.2⟩) apart.handling.2
      out out' besideV besideU called shared reads (told.writes c writes) (told'.reads c reads)
  · exact wrote_unwritten formed idle unrelated freshU freshV (fun cell both => (apart.footprint cell).1 ⟨both.1, .inr both.2⟩) apart.handling.2 out out' besideV besideU called
      shared keyed (told.writes c writes) (told'.writes c writes')
  · exact wrote_unread formed idle back freshV freshU (fun cell both => (apart.footprint cell).2 ⟨both.1, both.2⟩) apart.handling.1 out' out besideU besideV
      (fun a b => called b a) shared reads (told'.writes c writes) (told.reads c reads)

end Kernel.Proofs.Concurrency.Equal
