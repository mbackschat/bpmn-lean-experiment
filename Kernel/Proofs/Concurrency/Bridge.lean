module

public import Kernel.Laws.Flow.Concurrent
public import Kernel.Laws.IL
public import Kernel.State

/-! # Proofs: from `Apart` to the diamond's premise (KD8)

The bridge from P6's order-invariance premise `Laws.Flow.Apart`, stated over the IL accounts of a `Concurrent` pair, to
the diamond's premise `Apart'` over what two units do at run time (KD8, T4d: neither unit writes where the other is
enabled), one lemma per `Laws.Flow.Account` field, the things a unit handles one field (footprint, withdraws, handling,
exposed), never per mechanism or pair.

A unit's run-time `Effect` is what K5b's footprint-soundness lemmas (KD2′) read off its micro-step: the variables it
reads and writes by scope occurrence and name, what it does to standing things (`Laws.Flow.Handling`, the one shape an
account and an effect share, so the one table `Laws.Flow.Contends` judges both), the removals it makes, each as the set
of places it removes, and the places its work lies at, those of the things it uses included. `Sound` is the bound K5b
proves of each unit against the account its ghost lineage gives it (`Ghost.Holds`), one clause per account field but
`exposed`. The removal clauses go through `bounded`, the run-time reading of a region over the scope tree at the state
the units run on (`Proofs.Concurrency.Removal.RunRemoves`). That a removal one unit makes within a region it withdraws
reaches a place of the other unit's work only at an element the other exposes is a fact of the pair, not of either unit
(`ExposedApart`): an account that exposes only the holders telling two occurrences of one work apart
(`Laws.Flow.Account.twin`) is reached by its own removals inside its own holder occurrence, which remove no holder, so
no per-unit clause bounds it. Nothing executable imports this module.
-/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Bridge

open Kernel Kernel.Laws.Flow

/-- Where a unit's work lies at run time: an element in a scope occurrence. -/
structure Place where
  scope : ScopeOccurrenceId
  element : ElementId

/-- What a unit does at run time, as the diamond reads it. A thing is named by the element it stands at, so two effects
on two occurrences of it count as one on it. -/
structure Effect extends Handling where
  reads : ScopeOccurrenceId × String → Prop
  writes : ScopeOccurrenceId × String → Prop
  removes : (Place → Prop) → Prop
  places : Place → Prop
  /-- The standing occurrences it begins or goes on with because its own queue entry names them. -/
  acts : OccurrenceId → Prop := fun _ => False
  /-- The standing scope occurrences it works in alone: all the work there is its own queue entry's. -/
  sole : ScopeOccurrenceId → Prop := fun _ => False
  /-- The standing subscriptions its own queue entry resumes and ends: a fired one, and what hangs beside it. -/
  resumes : Thing → Prop := fun _ => False

/-- A name set holds `name`: it names it, or every name. -/
def Holds (set : NameSet) (name : String) : Prop := set.all = true ∨ name ∈ set.names

/-- **The diamond's premise** for two units' effects: neither writes a cell the other reads or writes, uses a standing
thing in a way its order against the other's acts on it decides (`Laws.Flow.Contends`), or makes a removal reaching a
place of the other's work. -/
structure Apart' (own other : Effect) : Prop where
  footprint : ∀ cell, ¬ (own.writes cell ∧ (other.reads cell ∨ other.writes cell)) ∧
    ¬ (other.writes cell ∧ own.reads cell)
  handling : (∀ used, own.uses used → ¬ Contends used other.toHandling) ∧
    ∀ used, other.uses used → ¬ Contends used own.toHandling
  withdraws : ∀ removed place, ¬ (own.removes removed ∧ other.places place ∧ removed place) ∧
    ¬ (other.removes removed ∧ own.places place ∧ removed place)

/-- **`effect` stays within `account`**, one clause per account field; `bounded region removed` reads that the
run-time removal `removed` lies within the IL region `region`. K5b's footprint-soundness obligation per unit. -/
structure Sound (program : Program) (bounded : Region → (Place → Prop) → Prop) (account : Account) (effect : Effect) :
    Prop where
  reads : ∀ cell, effect.reads cell → ∃ found, account.footprint found ∧ Holds found.reads cell.2
  writes : ∀ cell, effect.writes cell → ∃ found, account.footprint found ∧ Holds found.writes cell.2
  opens : ∀ thing, effect.opens thing → account.opens thing
  uses : ∀ used, effect.uses used → ∃ declared, account.uses declared ∧ declared.thing = used.thing ∧
    declared.named = used.named ∧ (used.takes = true → declared.takes = true)
  ends : ∀ thing, effect.ends thing → account.ends thing
  withdraws : ∀ removed, effect.removes removed → ∃ region, account.withdraws region ∧ bounded region removed

/-- **A removal `own`'s effect `e` makes within a region its account withdraws reaches a place of `other`'s work only at
an element `other`'s account exposes and the region may remove** (K5b, per pair of units enabled together): the `exposed`
half of the `withdraws` bridge, stated of the pair since `bounded` reads where a removal lies, not which unit made it. -/
def ExposedApart (program : Program) (bounded : Region → (Place → Prop) → Prop) (own other : Account) (e e' : Effect) :
    Prop :=
  ∀ region removed place, own.withdraws region → e.removes removed → bounded region removed → e'.places place →
    removed place → ∃ id, other.exposed id ∧ MayRemove program region id

/-! ## The bridges, one per account field -/

/-- **footprint**: two accounts that do not race bound effects that write no cell the other reads or writes, since a
name one footprint writes and the other reads or writes makes them race (`Laws.IL.races_of_writes`,
`Laws.IL.races_of_reads`, read off the name-set operations only `Laws.IL` sees). -/
theorem bridge_footprint {program : Program} {bounded : Region → (Place → Prop) → Prop} {left right : Account}
    {own other : Effect} (apart : ¬ Races left right) (sound : Sound program bounded left own)
    (sound' : Sound program bounded right other) (cell : ScopeOccurrenceId × String) :
    ¬ (own.writes cell ∧ (other.reads cell ∨ other.writes cell)) ∧
      ¬ (other.writes cell ∧ own.reads cell) := by
  refine ⟨fun ⟨written, touched⟩ => ?_, fun ⟨written, read⟩ => ?_⟩
  · obtain ⟨found, inLeft, holds⟩ := sound.writes cell written
    rcases touched with read | wrote
    · obtain ⟨found', inRight, holds'⟩ := sound'.reads cell read
      exact apart ⟨found, found', inLeft, inRight, Laws.IL.races_of_writes found found' cell.2 holds (.inl holds')⟩
    · obtain ⟨found', inRight, holds'⟩ := sound'.writes cell wrote
      exact apart ⟨found, found', inLeft, inRight, Laws.IL.races_of_writes found found' cell.2 holds (.inr holds')⟩
  · obtain ⟨found', inRight, holds'⟩ := sound'.writes cell written
    obtain ⟨found, inLeft, holds⟩ := sound.reads cell read
    exact apart ⟨found, found', inLeft, inRight, Laws.IL.races_of_reads found found' cell.2 holds' holds⟩

/-- **handling**: a use of the one effect that conflicts with what the other does to the thing is, in the accounts, a use
that conflicts with what the other account does to it. The lemma reads things alone, never which construct acted. -/
theorem bridge_handling {program : Program} {bounded : Region → (Place → Prop) → Prop} {left right : Account}
    {own other : Effect} (sound : Sound program bounded left own) (sound' : Sound program bounded right other) {used : Use}
    (uses : own.uses used) (contends : Contends used other.toHandling) :
    ∃ declared, left.uses declared ∧ Contends declared right.toHandling := by
  obtain ⟨declared, inside, thing, ⟨named, takes⟩⟩ := sound.uses used uses
  refine ⟨declared, inside, contends.mono thing named takes sound'.opens sound'.ends fun found held => ?_⟩
  obtain ⟨declared', inside', thing', ⟨_, takes'⟩⟩ := sound'.uses found held
  exact ⟨declared', inside', thing', takes'⟩

/-- **withdraws**: a removal the effect makes lies within a region the account withdraws. -/
theorem bridge_withdraws {program : Program} {bounded : Region → (Place → Prop) → Prop} {account : Account}
    {effect : Effect} (sound : Sound program bounded account effect) {removed : Place → Prop}
    (removes : effect.removes removed) : ∃ region, account.withdraws region ∧ bounded region removed :=
  sound.withdraws removed removes

/-- **exposed**: a removal `own` makes within a region it withdraws, reaching a place of `other`'s work, removes an
element `other` exposes. -/
theorem bridge_exposed {program : Program} {bounded : Region → (Place → Prop) → Prop} {own other : Account}
    {e e' : Effect} (exposed : ExposedApart program bounded own other e e') {region : Region} {removed : Place → Prop}
    {place : Place} (withdrawn : own.withdraws region) (removes : e.removes removed) (within : bounded region removed)
    (lies : e'.places place) (reached : removed place) : ∃ id, other.exposed id ∧ MayRemove program region id :=
  exposed region removed place withdrawn removes within lies reached

/-! ## Assembly -/

/-- One direction of interference, at run time: `own`'s account does not act on `other`'s, so no use `own`'s effect makes of
a standing thing conflicts with `other`'s, and it removes no place of `other`'s work. -/
theorem quiet_of_not_interferes {program : Program} {bounded : Region → (Place → Prop) → Prop} {left right : Account}
    {own other : Effect} (apart : ¬ Interferes program left right) (sound : Sound program bounded left own)
    (sound' : Sound program bounded right other) (exposed : ExposedApart program bounded left right own other) :
    (∀ used, own.uses used → ¬ Contends used other.toHandling) ∧
      ∀ removed place, ¬ (own.removes removed ∧ other.places place ∧ removed place) := by
  refine ⟨fun used uses contends => apart (.inr (bridge_handling sound sound' uses contends)),
    fun removed place ⟨removes, lies, reached⟩ => ?_⟩
  obtain ⟨region, withdrawn, within⟩ := bridge_withdraws sound removes
  obtain ⟨id, exposes, removing⟩ := bridge_exposed exposed withdrawn removes within lies reached
  exact apart (.inl ⟨region, id, withdrawn, exposes, removing⟩)

/-- **The bridge**: two accounts that neither race nor interfere either way bound effects that meet the diamond's
premise, given the pair's `exposed` half in each direction. -/
theorem apart'_of_accounts {program : Program} {bounded : Region → (Place → Prop) → Prop} {left right : Account}
    {own other : Effect} (races : ¬ Races left right) (acts : ¬ Interferes program left right)
    (acts' : ¬ Interferes program right left) (sound : Sound program bounded left own)
    (sound' : Sound program bounded right other) (exposed : ExposedApart program bounded left right own other)
    (exposed' : ExposedApart program bounded right left other own) : Apart' own other := by
  obtain ⟨handling, withdraws⟩ := quiet_of_not_interferes acts sound sound' exposed
  obtain ⟨handling', withdraws'⟩ := quiet_of_not_interferes acts' sound' sound exposed'
  exact ⟨bridge_footprint races sound sound', ⟨handling, handling'⟩,
    fun removed place => ⟨withdraws removed place, withdraws' removed place⟩⟩

/-- The diamond's premise is symmetric. -/
theorem Apart'.symm {own other : Effect} (apart : Apart' own other) : Apart' other own where
  footprint cell := by
    obtain ⟨first, second⟩ := apart.footprint cell
    refine ⟨fun ⟨written, touched⟩ => ?_, fun ⟨written, read⟩ => first ⟨written, .inl read⟩⟩
    rcases touched with read | wrote
    · exact second ⟨written, read⟩
    · exact first ⟨wrote, .inr written⟩
  handling := ⟨apart.handling.2, apart.handling.1⟩
  withdraws removed place := ⟨(apart.withdraws removed place).2, (apart.withdraws removed place).1⟩

/-- **Under `Apart`, every `Concurrent` pair's sound effects meet the diamond's premise**, in either orientation. -/
theorem apart'_of_concurrent {program : Program} {bounded : Region → (Place → Prop) → Prop} {mechanism : QueuingMechanism}
    {left right : Account} {own other : Effect} (apart : Apart program)
    (concurrent : Concurrent program mechanism left right) (sound : Sound program bounded left own)
    (sound' : Sound program bounded right other) (exposed : ExposedApart program bounded left right own other)
    (exposed' : ExposedApart program bounded right left other own) : Apart' own other :=
  have separate := apart.1 mechanism (mechanism_mem_all mechanism) left right concurrent
  apart'_of_accounts separate.1 separate.2.1 separate.2.2 sound sound' exposed exposed'

end Kernel.Proofs.Concurrency.Bridge
