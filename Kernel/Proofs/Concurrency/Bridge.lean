module

public import Kernel.Laws.Flow.Concurrent
public import Kernel.State

/-! # Proofs: from `Apart` to the diamond's premise (KD8)

The bridge from P6's order-invariance premise `Laws.Flow.Apart`, stated over the IL accounts of a `Concurrent` pair, to
the diamond's premise `Apart'` over what two units do at run time (KD8, T4d: neither unit writes where the other is
enabled), one lemma per `Laws.Flow.Account` field (footprint, begins, completes, withdraws, resumes, compensates, exposed),
never per mechanism or pair.

A unit's run-time `Effect` is what K5b's footprint-soundness lemmas (KD2′) read off its micro-step: the variables it reads
and writes by scope occurrence and name, the elements whose occurrences it begins and completes, the removals it makes,
each as the set of places it removes, the anchors of the subscriptions it resumes, the subjects of the records it
compensates, and the places its work lies at. `Sound` is the bound K5b proves of each unit against the account its ghost
lineage gives it (`Ghost.Holds`), one clause per account field but `exposed`. The removal clauses go through `bounded`,
the run-time reading of a region over the scope tree at the state the units run on. That a removal one unit
makes within a region it withdraws reaches a place of the other unit's work only at an element the other exposes is a
fact of the pair, not of either unit (`ExposedApart`): an account that exposes only the holders telling two occurrences
of one work apart (`Laws.Flow.itselfHeld`) is reached by its own removals inside its own holder occurrence, which remove
no holder, so no per-unit clause bounds it. Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Bridge

open Kernel Kernel.Laws.Flow

/-- Where a unit's work lies at run time: an element in a scope occurrence. -/
structure Place where
  scope : ScopeOccurrenceId
  element : ElementId

/-- What a unit does at run time, as the diamond reads it. -/
structure Effect where
  reads : ScopeOccurrenceId × String → Prop
  writes : ScopeOccurrenceId × String → Prop
  begins : ElementId → Prop
  completes : ElementId → Prop
  removes : (Place → Prop) → Prop
  resumes : ElementId → Prop
  compensates : ElementId → Prop
  places : Place → Prop

/-- A name set holds `name`: it names it, or every name. -/
def Holds (set : NameSet) (name : String) : Prop := set.all = true ∨ name ∈ set.names

/-- **The diamond's premise** for two units' effects: neither writes a cell the other reads or writes, resumes a
subscription the other begins, compensates a record the other completes, or makes a removal reaching a place of the
other's work. -/
structure Apart' (own other : Effect) : Prop where
  footprint : ∀ cell, ¬ (own.writes cell ∧ (other.reads cell ∨ other.writes cell)) ∧
    ¬ (other.writes cell ∧ own.reads cell)
  resumes : ∀ id, ¬ (own.resumes id ∧ other.begins id) ∧ ¬ (other.resumes id ∧ own.begins id)
  compensates : ∀ id, ¬ (own.compensates id ∧ other.completes id) ∧ ¬ (other.compensates id ∧ own.completes id)
  withdraws : ∀ removed place, ¬ (own.removes removed ∧ other.places place ∧ removed place) ∧
    ¬ (other.removes removed ∧ own.places place ∧ removed place)

/-- **`effect` stays within `account`**, one clause per account field; `bounded region removed` reads that the
run-time removal `removed` lies within the IL region `region`. K5b's footprint-soundness obligation per unit. -/
structure Sound (program : Program) (bounded : Region → (Place → Prop) → Prop) (account : Account) (effect : Effect) :
    Prop where
  reads : ∀ cell, effect.reads cell → ∃ found, account.footprint found ∧ Holds found.reads cell.2
  writes : ∀ cell, effect.writes cell → ∃ found, account.footprint found ∧ Holds found.writes cell.2
  begins : ∀ id, effect.begins id → account.begins id
  completes : ∀ id, effect.completes id → account.completes id
  withdraws : ∀ removed, effect.removes removed → ∃ region, account.withdraws region ∧ bounded region removed
  resumes : ∀ id, effect.resumes id → account.resumes id
  compensates : ∀ id, effect.compensates id → account.compensates id

/-- **A removal `own`'s effect `e` makes within a region its account withdraws reaches a place of `other`'s work only at
an element `other`'s account exposes and the region removes** (K5b, per pair of units enabled together): the `exposed`
half of the `withdraws` bridge, stated of the pair since `bounded` reads where a removal lies, not which unit made it. -/
def ExposedApart (program : Program) (bounded : Region → (Place → Prop) → Prop) (own other : Account) (e e' : Effect) :
    Prop :=
  ∀ region removed place, own.withdraws region → e.removes removed → bounded region removed → e'.places place →
    removed place → ∃ id, other.exposed id ∧ Removes program region id

/-! ## Name sets

`Kernel.IL.Footprint`'s name-set operations are hidden from every module but `Laws.IL`, so the one fact the footprint
bridge reads of them is stated here and proved there (`NameLaws`). -/

/-- Two footprints race when one writes a name the other reads or writes: `Footprint.races` read by names. -/
structure NameLaws : Prop where
  writes : ∀ (own other : Footprint) name, Holds own.writes name → Holds other.reads name ∨ Holds other.writes name →
    own.races other = true
  reads : ∀ (own other : Footprint) name, Holds other.writes name → Holds own.reads name → own.races other = true

/-! ## The bridges, one per account field -/

/-- **footprint**: two accounts that do not race bound effects that write no cell the other reads or writes. -/
theorem bridge_footprint {program : Program} {bounded : Region → (Place → Prop) → Prop} {left right : Account}
    {own other : Effect} (laws : NameLaws) (apart : ¬ Races left right) (sound : Sound program bounded left own)
    (sound' : Sound program bounded right other) (cell : ScopeOccurrenceId × String) :
    ¬ (own.writes cell ∧ (other.reads cell ∨ other.writes cell)) ∧
      ¬ (other.writes cell ∧ own.reads cell) := by
  refine ⟨fun ⟨written, touched⟩ => ?_, fun ⟨written, read⟩ => ?_⟩
  · obtain ⟨found, inLeft, holds⟩ := sound.writes cell written
    rcases touched with read | wrote
    · obtain ⟨found', inRight, holds'⟩ := sound'.reads cell read
      exact apart ⟨found, found', inLeft, inRight, laws.writes found found' cell.2 holds (.inl holds')⟩
    · obtain ⟨found', inRight, holds'⟩ := sound'.writes cell wrote
      exact apart ⟨found, found', inLeft, inRight, laws.writes found found' cell.2 holds (.inr holds')⟩
  · obtain ⟨found', inRight, holds'⟩ := sound'.writes cell written
    obtain ⟨found, inLeft, holds⟩ := sound.reads cell read
    exact apart ⟨found, found', inLeft, inRight, laws.reads found found' cell.2 holds' holds⟩

/-- **begins**: an element whose occurrence the effect begins, the account begins. -/
theorem bridge_begins {program : Program} {bounded : Region → (Place → Prop) → Prop} {account : Account} {effect : Effect}
    (sound : Sound program bounded account effect) {id : ElementId} (begun : effect.begins id) : account.begins id :=
  sound.begins id begun

/-- **completes**: an element whose occurrence the effect completes, the account completes. -/
theorem bridge_completes {program : Program} {bounded : Region → (Place → Prop) → Prop} {account : Account}
    {effect : Effect} (sound : Sound program bounded account effect) {id : ElementId} (done : effect.completes id) :
    account.completes id :=
  sound.completes id done

/-- **withdraws**: a removal the effect makes lies within a region the account withdraws. -/
theorem bridge_withdraws {program : Program} {bounded : Region → (Place → Prop) → Prop} {account : Account}
    {effect : Effect} (sound : Sound program bounded account effect) {removed : Place → Prop}
    (removes : effect.removes removed) : ∃ region, account.withdraws region ∧ bounded region removed :=
  sound.withdraws removed removes

/-- **resumes**: a subscription the effect resumes, the account resumes. -/
theorem bridge_resumes {program : Program} {bounded : Region → (Place → Prop) → Prop} {account : Account}
    {effect : Effect} (sound : Sound program bounded account effect) {id : ElementId} (resumed : effect.resumes id) :
    account.resumes id :=
  sound.resumes id resumed

/-- **compensates**: a record's subject the effect compensates, the account compensates. -/
theorem bridge_compensates {program : Program} {bounded : Region → (Place → Prop) → Prop} {account : Account}
    {effect : Effect} (sound : Sound program bounded account effect) {id : ElementId} (undone : effect.compensates id) :
    account.compensates id :=
  sound.compensates id undone

/-- **exposed**: a removal `own` makes within a region it withdraws, reaching a place of `other`'s work, removes an
element `other` exposes. -/
theorem bridge_exposed {program : Program} {bounded : Region → (Place → Prop) → Prop} {own other : Account}
    {e e' : Effect} (exposed : ExposedApart program bounded own other e e') {region : Region} {removed : Place → Prop}
    {place : Place} (withdrawn : own.withdraws region) (removes : e.removes removed) (within : bounded region removed)
    (lies : e'.places place) (reached : removed place) : ∃ id, other.exposed id ∧ Removes program region id :=
  exposed region removed place withdrawn removes within lies reached

/-! ## Assembly -/

/-- One direction of interference, at run time: `own`'s account does not act on `other`'s, so `own`'s effect resumes
nothing `other`'s begins, compensates nothing it completes and removes no place of its work. -/
theorem quiet_of_not_interferes {program : Program} {bounded : Region → (Place → Prop) → Prop} {left right : Account}
    {own other : Effect} (apart : ¬ Interferes program left right) (sound : Sound program bounded left own)
    (sound' : Sound program bounded right other) (exposed : ExposedApart program bounded left right own other) :
    (∀ id, ¬ (own.resumes id ∧ other.begins id)) ∧ (∀ id, ¬ (own.compensates id ∧ other.completes id)) ∧
      ∀ removed place, ¬ (own.removes removed ∧ other.places place ∧ removed place) := by
  refine ⟨fun id ⟨resumed, begun⟩ => apart (.inr (.inl ⟨id, bridge_resumes sound resumed, bridge_begins sound' begun⟩)),
    fun id ⟨undone, done⟩ =>
      apart (.inr (.inr ⟨id, bridge_compensates sound undone, bridge_completes sound' done⟩)),
    fun removed place ⟨removes, lies, reached⟩ => ?_⟩
  obtain ⟨region, withdrawn, within⟩ := bridge_withdraws sound removes
  obtain ⟨id, exposes, removing⟩ := bridge_exposed exposed withdrawn removes within lies reached
  exact apart (.inl ⟨region, id, withdrawn, exposes, removing⟩)

/-- **The bridge**: two accounts that neither race nor interfere either way bound effects that meet the diamond's
premise, given the pair's `exposed` half in each direction. -/
theorem apart'_of_accounts {program : Program} {bounded : Region → (Place → Prop) → Prop} {left right : Account}
    {own other : Effect} (laws : NameLaws) (races : ¬ Races left right) (acts : ¬ Interferes program left right)
    (acts' : ¬ Interferes program right left) (sound : Sound program bounded left own)
    (sound' : Sound program bounded right other) (exposed : ExposedApart program bounded left right own other)
    (exposed' : ExposedApart program bounded right left other own) : Apart' own other := by
  obtain ⟨resumes, compensates, withdraws⟩ := quiet_of_not_interferes acts sound sound' exposed
  obtain ⟨resumes', compensates', withdraws'⟩ := quiet_of_not_interferes acts' sound' sound exposed'
  exact ⟨bridge_footprint laws races sound sound', fun id => ⟨resumes id, resumes' id⟩,
    fun id => ⟨compensates id, compensates' id⟩, fun removed place => ⟨withdraws removed place, withdraws' removed place⟩⟩

/-- The diamond's premise is symmetric. -/
theorem Apart'.symm {own other : Effect} (apart : Apart' own other) : Apart' other own where
  footprint cell := by
    obtain ⟨first, second⟩ := apart.footprint cell
    refine ⟨fun ⟨written, touched⟩ => ?_, fun ⟨written, read⟩ => first ⟨written, .inl read⟩⟩
    rcases touched with read | wrote
    · exact second ⟨written, read⟩
    · exact first ⟨wrote, .inr written⟩
  resumes id := ⟨(apart.resumes id).2, (apart.resumes id).1⟩
  compensates id := ⟨(apart.compensates id).2, (apart.compensates id).1⟩
  withdraws removed place := ⟨(apart.withdraws removed place).2, (apart.withdraws removed place).1⟩

/-- **Under `Apart`, every `Concurrent` pair's sound effects meet the diamond's premise**, in either orientation. -/
theorem apart'_of_concurrent {program : Program} {bounded : Region → (Place → Prop) → Prop} {mechanism : QueuingMechanism}
    {left right : Account} {own other : Effect} (laws : NameLaws) (apart : Apart program)
    (concurrent : Concurrent program mechanism left right) (sound : Sound program bounded left own)
    (sound' : Sound program bounded right other) (exposed : ExposedApart program bounded left right own other)
    (exposed' : ExposedApart program bounded right left other own) : Apart' own other :=
  have separate := apart mechanism (mechanism_mem_all mechanism) left right concurrent
  apart'_of_accounts laws separate.1 separate.2.1 separate.2.2 sound sound' exposed exposed'

end Kernel.Proofs.Concurrency.Bridge
