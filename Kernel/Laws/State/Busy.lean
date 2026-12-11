module

public import Kernel.State.Busy
public import Kernel.Laws.State.Token
import all Kernel.State.Busy

/-! # Laws of the kernel state: the indexes' upkeep as equations

`Kernel.State.Busy`'s upkeep of the idle reports and of the token, owner and item indexes, and what each open item and
occurrence keeps busy or reaches, as the equations of their bodies, which only this module sees. The laws of each index
(`Kernel.Laws.State.Map`, `Kernel.Laws.State.TokenIndex`, `Kernel.Laws.State.Owners`, `Kernel.Laws.State.ItemIndex`) and
of the busy index (`Kernel.Laws.State.BusyIndex`) reason from them. Nothing executable imports this module.
-/

public section

namespace Kernel.Laws.State

open Kernel

theorem leftRecord_def (left : LeftInstances) (names : List InstanceName) :
    leftRecord left names = names.foldl (fun left name => left.insert name ()) left := by
  unfold leftRecord; rfl

theorem idleInsert_def (reports : IdleReports) (issuer : UnitKey) (scopes : List ScopeOccurrenceId) :
    idleInsert reports issuer scopes = if scopes.isEmpty then reports
      else reports.insert issuer (scopes.foldl (fun set scope => set.insert scope ()) (reports.getD issuer ∅)) := by
  unfold idleInsert; rfl

theorem idleReport_def (reports : IdleReports) (issuer : UnitKey) (scopes : List ScopeOccurrenceId) :
    idleReport reports issuer scopes = idleInsert reports issuer (scopes.filter (· != ScopeOccurrenceId.ofSegments [])) := by
  unfold idleReport; rfl

theorem idleReportedScopes_def (reports : IdleReports) :
    idleReportedScopes reports = reports.toList.flatMap fun (_, reported) => reported.keys := by
  unfold idleReportedScopes; rfl

theorem idleSeed_def (count : TreeMap ScopeOccurrenceId Nat compare) (scopes : List ScopeOccurrenceId) :
    idleSeed count scopes = idleReport ∅ (.ofRoot .seed) (scopes.filter fun scope => count.getD scope 0 == 0) := by
  unfold idleSeed; rfl

theorem tokensAdd_def (index : TokenIndex) (scope : ScopeOccurrenceId) (unit : UnitKey) :
    tokensAdd index scope unit = index.insert scope ((index.getD scope ∅).insert unit ()) := by
  unfold tokensAdd; rfl

theorem tokensDrop_def (index : TokenIndex) (scope : ScopeOccurrenceId) (unit : UnitKey) :
    tokensDrop index scope unit =
      let rest := (index.getD scope ∅).erase unit
      if rest.isEmpty then index.erase scope else index.insert scope rest := by
  unfold tokensDrop; rfl

theorem tokensReplaced_def (index : TokenIndex) (old : Option ScopeOccurrenceId) (unit : UnitKey) :
    tokensReplaced index old unit = match old with
      | some scope => tokensDrop index scope unit
      | none => index := by
  unfold tokensReplaced; rfl

theorem tokensTakeOne_def (taken : TokenIndex × List UnitKey × List ScopeOccurrenceId) (scope : ScopeOccurrenceId) :
    tokensTakeOne taken scope =
      let held := (taken.1.getD scope ∅).keys
      (taken.1.erase scope, held ++ taken.2.1, held.map (fun _ => scope) ++ taken.2.2) := by
  unfold tokensTakeOne; rfl

theorem tokensTake_def (index : TokenIndex) (scopes : List ScopeOccurrenceId) :
    tokensTake index scopes = scopes.foldl tokensTakeOne (index, [], []) := by
  unfold tokensTake; rfl

theorem ownersPut_some (index : OwnerIndex) (scope : ScopeOccurrenceId) (owner : OccurrenceId) :
    ownersPut index scope (some owner) = index.insert owner ((index.getD owner ∅).insert scope ()) := by
  unfold ownersPut; rfl

theorem ownersPut_none (index : OwnerIndex) (scope : ScopeOccurrenceId) : ownersPut index scope none = index := by
  unfold ownersPut; rfl

theorem ownersDrop_some (index : OwnerIndex) (scope : ScopeOccurrenceId) (owner : OccurrenceId) :
    ownersDrop index scope (some owner) =
      let rest := (index.getD owner ∅).erase scope
      if rest.isEmpty then index.erase owner else index.insert owner rest := by
  unfold ownersDrop; rfl

theorem ownersDrop_none (index : OwnerIndex) (scope : ScopeOccurrenceId) : ownersDrop index scope none = index := by
  unfold ownersDrop; rfl

theorem ownedIn_def (index : OwnerIndex) (scopes : ScopeMap) (owner : OccurrenceId) :
    ownedIn index scopes owner = (index.getD owner ∅).keys.filterMap fun scope => (scopes[scope]?).filter (·.occurrence == some owner) := by
  unfold ownedIn; rfl

theorem ownersOf_def (scopes : ScopeMap) :
    ownersOf scopes = scopes.foldl (fun index scope entry => ownersPut index scope entry.occurrence) ∅ := by
  unfold ownersOf; rfl

section ItemIndex

variable {κ : Type} [Ord κ] [Std.TransOrd κ]

theorem itemsPut_some (index : ItemIndex κ) (item : ItemKey) (k : κ) :
    itemsPut index item (some k) = index.insert k ((index.getD k ∅).insert item ()) := by
  unfold itemsPut; rfl

theorem itemsPut_none (index : ItemIndex κ) (item : ItemKey) : itemsPut index item none = index := by
  unfold itemsPut; rfl

theorem itemsDrop_some (index : ItemIndex κ) (item : ItemKey) (k : κ) :
    itemsDrop index item (some k) =
      let rest := (index.getD k ∅).erase item
      if rest.isEmpty then index.erase k else index.insert k rest := by
  unfold itemsDrop; rfl

theorem itemsDrop_none (index : ItemIndex κ) (item : ItemKey) : itemsDrop index item none = index := by
  unfold itemsDrop; rfl

theorem itemsIn_def [DecidableEq κ] (index : ItemIndex κ) (items : OpenItems) (named : OpenItem → Option κ) (k : κ) :
    itemsIn index items named k = (index.getD k ∅).keys.filterMap fun key => (items[key]?).filter (named · == some k) := by
  unfold itemsIn; rfl

theorem itemsOf_def (named : OpenItem → Option κ) (items : OpenItems) :
    itemsOf named items = items.foldl (fun index key item => itemsPut index key (named item)) ∅ := by
  unfold itemsOf; rfl

end ItemIndex

theorem byElement_def (item : OpenItem) : item.byElement = some item.element.value := by
  unfold OpenItem.byElement; rfl

theorem openItem_busy_def (item : OpenItem) : item.busy = if item.passive then [] else [item.scope] := by
  unfold OpenItem.busy; rfl

theorem occurrence_busy_def (occurrence : Occurrence) :
    occurrence.busy = if occurrence.begun then [occurrence.scope] else [] := by
  unfold Occurrence.busy; rfl

theorem openItem_positionElement_def (item : OpenItem) :
    item.positionElement = (item.attachedTo.map (·.element)).getD item.element := by
  unfold OpenItem.positionElement; rfl

theorem openItem_reachKey_def (item : OpenItem) : item.reachKey = match item.committedFlow with
    | some flow => .flow flow
    | none => .element item.positionElement := by
  unfold OpenItem.reachKey; rfl

theorem openItem_elementReach_def (item : OpenItem) :
    item.elementReach = if item.passive then [] else [(item.scope, item.reachKey)] := by
  unfold OpenItem.elementReach; rfl

theorem scopeOccurrence_elementReach_def (scope : ScopeOccurrence) : scope.elementReach = match scope.parent, scope.element with
    | some parent, some element => [(parent, .element element)]
    | _, _ => [] := by
  unfold ScopeOccurrence.elementReach; rfl

end Kernel.Laws.State
