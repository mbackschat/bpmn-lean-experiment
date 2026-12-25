module

public import Scribes
import all Closers
import all Scribes
import all Tells
import all EqualAt
import all EqualApart
import all EqualBegin
import all EqualEffect
import all EqualLocal
import all Tallied
import all Writes
import all Strangers
import all Siblings
import all Passes
import all Counts
import all Settles
import all Removes
import all Works
import all Cancels
import all Crosses
import all Fired
import all Signalled
import all Stages
import all Unit
import all Leaves
import all Mixed
import all Lineage
import all EqualWrite
import all EqualNames
import all Kernel.State
import all Kernel.State.Items
import all Kernel.State.Wait
import all Kernel.State.Token
import all Kernel.State.Removal
import all Kernel.State.Busy
import all Kernel.State.Draft
import all Kernel.Hooks
import all Kernel.IL.Types
import all Kernel.Step
import all Kernel.Step.Begin
import all Kernel.Step.Stale
import all Kernel.Step.Outputs
import all Kernel.Step.Release
import all Kernel.Registry
import all Kernel.Feature.Flow
import all Kernel.Feature.Data
import all Kernel.Feature.Compensation
import all Kernel.Feature.Subscriptions
import all Kernel.Laws.Step
import all Kernel.Step.Finish
import all Kernel.State.Tree
import all Kernel.Feature.Scopes
import all Kernel.Laws.Hooks

/-! # Spike (K5b, third pilot): two completions that write lie apart, by what their effects say

`told_apart` takes units that write. What it asks beyond the two effects (`Apart'`) is discharged here from the state each completion starts in:
neither removes, uses or works alone, and each scope occurrence that goes is empty. -/

@[expose] public section

namespace K5bClosers

open Kernel Kernel.Step Kernel.Feature.Flow Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge K5bOffered K5bUnit K5bTallied
open Kernel.Laws.State hiding ordered HangsOn Fired
open Kernel.State (atOrBelow below)
open K5bCancels (Gone Departed Stranger Foreign)
open K5bSignalled (Rim Brim)
open K5bWrites (targets held_targets)
open K5bAccuracy (Wired)

local instance waitsExits : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t u m : State} {v w : UnitKey} {x x' : ScopeOccurrenceId} {entry entry' : ScopeOccurrence} {o o' : Occurrence}
  {writes writes' : List (String × Value)} {names : ElementId → String → Prop}

/-- **What the completion does**, in the vocabulary of effects: it goes on with the Sub-Process and writes its outputs where that stands. -/
def closerEffect (o : Occurrence) (writes : List (String × Value)) : Effect := { K5bWrites.outputEffect o.scope o.element writes with acts := (· = o.id) }

/-- The cells the effect names; the others are those of the record and the scope occurrence it leaves by (`Departed`). -/
def spoken (v : UnitKey) (o : Occurrence) (x : ScopeOccurrenceId) (writes : List (String × Value)) (s : State) : Foot :=
  ⟨fun c => (closerCells v o x writes s).reads c ∧ ¬ Departed o.id x o s c, fun c => (closerCells v o x writes s).writes c ∧ ¬ Departed o.id x o s c⟩

theorem Closes.homed (closes : Closes ctx v x entry o s) : o.id.scope = o.scope := closes.rest.formed.owned.occurrenceKeys _ (mem_occurrenceList.mpr ⟨_, closes.idles.record⟩)

theorem Closes.stands (closes : Closes ctx v x entry o s) : o.scope ∈ s.scopeMap :=
  scopeMap_of_ids closes.rest.formed.distinct (closes.rest.formed.owned.occurrenceScopes _ (mem_occurrenceList.mpr ⟨_, closes.idles.record⟩))

theorem Closes.closing (closes : Closes ctx v x entry o s) : Closing names ctx.program s (closerEffect o writes) o.id x where
  acts := rfl
  stands := ⟨o, closes.idles.record⟩
  placed := ⟨⟨o.scope, o.element⟩, rfl, closes.homed.symm⟩
  owned := let ⟨e, found, owns, _⟩ := closes.bare.entry; ⟨e, found, owns⟩
  hung item stands hangs := by
    obtain ⟨one, two⟩ := closes.waits _ item stands
    cases attached : item.attachedTo with
    | none => rw [attached] at hangs; exact absurd hangs one
    | some host => rw [attached] at hangs two; exact absurd (congrArg some hangs) two
  ends key item stands above := absurd (atOrBelow_suffix.mpr above) (closes.bare.items key item stands)

theorem Closes.unhosts (closes : Closes ctx v x entry o s) : Unhosts names ctx.program s (closerEffect o writes) o.id where
  stands := ⟨o, closes.idles.record⟩
  placed := ⟨⟨o.scope, o.element⟩, rfl, closes.homed.symm⟩
  takes key item stands attached := absurd attached (closes.waits key item stands).2
  known := .inl ⟨rfl, fun key item stands same => absurd same (closes.waits key item stands).1⟩

/-- **Its effect tells of its cells**, where no compensation run holds a scope occurrence. -/
theorem closer_told (closes : Closes ctx v x entry o s) (free : ∀ y, s.slots.compensation.holders.getD y ∅ = ∅) : Told names ctx.program v s (closerEffect o writes) (spoken v o x writes s) := by
  have closing : Closing names ctx.program s (closerEffect o writes) o.id x := closes.closing
  have place : (closerEffect o writes).places ⟨o.scope, o.element⟩ := rfl
  refine ⟨fun c written => ?_, fun c read => ?_⟩
  · obtain ⟨written, other⟩ := written
    rcases written with leaving | written
    · cases leaving with
      | brim brim => exact .own brim.owns
      | reported => exact .own .reported
      | record => exact absurd (.gone .record) other
      | itemOrdinal => exact absurd (.gone .itemOrdinal) other
      | endRaised => exact absurd (.gone .endRaised) other
      | ref => exact absurd (.gone .ref) other
      | attached => exact .unhosted closes.unhosts rfl
      | owners => exact .closing closing .owners
      | inner kept =>
        cases kept with
        | scope => exact .closing closing .scope
        | binding name => exact .closing closing (.binding name)
        | bound => exact .closing closing .bound
        | interrupted => exact .closing closing .interrupted
        | calls => exact absurd .calls other
        | scopeOrdinal lies => exact absurd (.scopeOrdinal lies) other
        | occurrenceOrdinal lies => exact absurd (.occurrenceOrdinal lies) other
    · cases written with
      | running => exact .own .running
      | binding above held => exact .binding place closes.stands above ⟨above, held_targets.mp held⟩
  · obtain ⟨read, other⟩ := read
    rcases read with leaving | naming | read
    · cases leaving with
      | brim brim => exact .own brim.owns
      | reported => exact .own .reported
      | record => exact absurd (.gone .record) other
      | itemOrdinal => exact absurd (.gone .itemOrdinal) other
      | endRaised => exact absurd (.gone .endRaised) other
      | ref => exact absurd (.gone .ref) other
      | attached => exact .unhosting closes.unhosts .attached
      | owners => exact .closing closing .owners
      | inner kept =>
        cases kept with
        | scope => exact .closing closing .scope
        | binding name => exact .closing closing (.binding name)
        | bound => exact .closing closing .bound
        | interrupted => exact .closing closing .interrupted
        | calls => exact absurd .calls other
        | scopeOrdinal lies => exact absurd (.scopeOrdinal lies) other
        | occurrenceOrdinal lies => exact absurd (.occurrenceOrdinal lies) other
    · cases naming with
      | instanceId => exact .instanceId
      | @scope z above =>
        by_cases same : z = x
        · subst same; exact .closing closing .scope
        · obtain ⟨e, found, owns, _⟩ := closes.bare.entry
          obtain ⟨_, segments⟩ := ScopeOccurrenceId.parent?_eq_some.mp (owned_parent closes.rest.formed found owns)
          refine .placed place closes.stands (.scope ?_)
          rw [← closes.homed]
          unfold Above at above ⊢
          rw [segments] at above
          rcases List.suffix_cons_iff.mp above with whole | rest
          · exact absurd (ScopeOccurrenceId.ext (whole.trans segments.symm)) same
          · exact rest
    · cases read with
      | running => exact .own .running
      | transients => exact .transients
      | named above named => exact .named place closes.stands above (free _) named
      | landing landing =>
        cases landing with
        | calls above => exact .placed place closes.stands (.calls above)
        | chain reads =>
          cases reads with
          | scope above => exact .placed place closes.stands (.scope above)
          | binding above held => exact .rewritten place closes.stands above ⟨above, held_targets.mp held⟩

/-- **What a pair of completions owes beside their effects**: they are two, and each is in a unit of its own. -/
structure Pair (v w : UnitKey) (o o' : Occurrence) : Prop where
  unrelated : Unrelated v w
  acts : o.id ≠ o'.id

theorem Pair.symm (pair : Pair v w o o') : Pair w v o' o := ⟨K5bGeneral.Unrelated.symm pair.unrelated, pair.acts.symm⟩

/-- The other's work stands in no scope occurrence that goes, which holds nothing. -/
theorem Closes.beside (closes : Closes ctx v x entry o s) (other : Closes ctx w x' entry' o' s) : ¬ Above o'.scope x := fun above =>
  closes.bare.records _ _ other.idles.record (atOrBelow_suffix.mpr (other.homed.symm ▸ above))

theorem closer_reaches {base : ScopeOccurrenceId} : ¬ Reaches ctx.program s (closerEffect o writes) base := fun ⟨_, _, _, _, removes, _⟩ => removes

/-- What the one leaves by, the other tells nothing of. -/
theorem closer_foreign (closes : Closes ctx v x entry o s) (other : Closes ctx w x' entry' o' s) (pair : Pair v w o o') (called : CalledOnce s) (unheld : s.slots.heldMap[o.id]? = none) :
    Foreign names ctx.program w s (closerEffect o' writes') o.id o x where
  formed := closes.rest.formed
  untabled := untabled_of closes.rest.formed (congrArg Prod.fst closes.rest.running) other.idles.unrun other.idles.unseeded
  record := closes.idles.record
  idle same := pair.acts same
  quiet item stands same := absurd same (closes.waits _ item stands).1
  unheld := unheld
  outside _ reaches := absurd reaches closer_reaches
  away y e found owns place places := by
    have : y ∈ s.owners.getD o.id ∅ := (closes.rest.formed.owners.members _ _).mpr (by unfold ownerIn; rw [found]; exact owns)
    cases closes.region y this
    cases places
    exact closes.beside other
  owned := let ⟨e, found, owns, _⟩ := closes.bare.entry; ⟨e, found, owns⟩
  beyond _ reaches := absurd reaches closer_reaches
  called := called

theorem departed_apart (closes : Closes ctx v x entry o s) (other : Closes ctx w x' entry' o' s) (acts : o.id ≠ o'.id) {c : Cell} (one : Departed o.id x o s c) (two : Departed o'.id x' o' s c) : False := by
  have formed := closes.rest.formed
  have keys : key s o ≠ key s o' := fun same => acts (Option.some.inj (((formed.refs (key s o) o.id).mpr ⟨o, closes.idles.record, rfl⟩).symm.trans ((formed.refs (key s o) o'.id).mpr ⟨o', other.idles.record, same.symm⟩)))
  obtain ⟨e, found, owns, uncalled⟩ := closes.bare.entry
  obtain ⟨e', found', owns', _⟩ := other.bare.entry
  have scopes : x ≠ x' := fun same => by subst same; cases found.symm.trans found'; exact acts (Option.some.inj (owns.symm.trans owns'))
  cases one with
  | gone gone =>
    cases gone with
    | ref =>
      generalize at_ : Cell.ref (key s o) = c at two
      cases two with
      | gone gone => cases gone with
        | ref => exact keys (Cell.ref.inj at_)
        | _ => cases at_
      | _ => cases at_
    | record => cases two with | gone gone => (generalize at_ : Cell.record o.id = c at gone; cases gone <;> first | exact acts (Cell.record.inj at_) | cases at_)
    | itemOrdinal => cases two with | gone gone => (generalize at_ : Cell.itemOrdinal o.id = c at gone; cases gone <;> first | exact acts (Cell.itemOrdinal.inj at_) | cases at_)
    | endRaised => cases two with | gone gone => (generalize at_ : Cell.endRaised o.id = c at gone; cases gone <;> first | exact acts (Cell.endRaised.inj at_) | cases at_)
  | calls => cases two with | gone gone => cases gone | calls => exact scopes rfl
  | scopeOrdinal lies => cases two with | gone gone => cases gone | scopeOrdinal lies' => exact scopes (lies.symm.trans lies')
  | occurrenceOrdinal lies => cases two with | gone gone => cases gone | occurrenceOrdinal lies' => exact scopes (lies.symm.trans lies')
  | left at_ named => cases found.symm.trans at_; cases uncalled.symm.trans named

/-- **Two completions that write touch no cell the other writes**, from their effects lying apart and nothing else of the pair. -/
theorem closers_apart (closes : Closes ctx v x entry o s) (other : Closes ctx w x' entry' o' s) (pair : Pair v w o o') (called : CalledOnce s) (free : ∀ y, s.slots.compensation.holders.getD y ∅ = ∅)
    (unheld : s.slots.heldMap[o.id]? = none) (unheld' : s.slots.heldMap[o'.id]? = none) (apart : Apart' (closerEffect o writes) (closerEffect o' writes')) :
    (∀ c, (closerCells v o x writes s).writes c → c ≠ .running → ¬ (closerCells w o' x' writes' s).reads c ∧ (¬ c.Scan → ¬ (closerCells w o' x' writes' s).writes c)) ∧
      ∀ c, (closerCells w o' x' writes' s).writes c → c ≠ .running → ¬ (closerCells v o x writes s).reads c := by
  let names : ElementId → String → Prop := fun _ _ => False
  have told : Told names ctx.program v s (closerEffect o writes) (spoken v o x writes s) := closer_told closes free
  have told' : Told names ctx.program w s (closerEffect o' writes') (spoken w o' x' writes' s) := closer_told other free
  have mine := fun {c} => (closer_foreign (names := names) (writes' := writes') closes other pair called unheld).departed (c := c)
  have theirs := fun {c} => (closer_foreign (names := names) (writes' := writes) other closes pair.symm called unheld').departed (c := c)
  have both := fun {c} => departed_apart closes other pair.acts (c := c)
  obtain ⟨one, two⟩ := told_apart closes.rest.formed (congrArg Prod.fst closes.rest.running) pair.unrelated ⟨closes.idles.unrun, closes.idles.unseeded⟩ ⟨other.idles.unrun, other.idles.unseeded⟩ apart told told'
    (fun ⟨_, reaches⟩ => absurd reaches closer_reaches) (fun ⟨_, reaches⟩ => absurd reaches closer_reaches) (fun ⟨_, reaches⟩ => absurd reaches closer_reaches) ⟨fun _ used => used.elim, fun _ used => used.elim⟩
    (fun id ⟨a, b⟩ => pair.acts (a.symm.trans b)) (fun _ _ => ⟨fun sole => sole.elim, fun sole => sole.elim⟩)
    (fun id y vacates place places => by
      obtain ⟨e, found, owns⟩ := vacates.ending.owned
      cases vacates.ending.acts; cases places
      cases closes.region y ((closes.rest.formed.owners.members _ _).mpr (by unfold ownerIn; rw [found]; exact owns))
      exact closes.beside other)
    (fun id y vacates place places => by
      obtain ⟨e, found, owns⟩ := vacates.ending.owned
      cases vacates.ending.acts; cases places
      cases other.region y ((closes.rest.formed.owners.members _ _).mpr (by unfold ownerIn; rw [found]; exact owns))
      exact other.beside closes)
    (fun _ reaches => absurd reaches closer_reaches) (fun _ reaches => absurd reaches closer_reaches)
  refine ⟨fun c written own => ?_, fun c written own read => ?_⟩
  · by_cases extra : Departed o.id x o s c
    · refine ⟨fun read => ?_, fun _ written' => ?_⟩
      · by_cases extra' : Departed o'.id x' o' s c
        · exact both extra extra'
        · exact (mine extra).2 (told'.reads c ⟨read, extra'⟩)
      · by_cases extra' : Departed o'.id x' o' s c
        · exact both extra extra'
        · exact (mine extra).1 (told'.writes c ⟨written', extra'⟩)
    · have := one c ⟨written, extra⟩ own
      by_cases extra' : Departed o'.id x' o' s c
      · exact absurd (told.writes c ⟨written, extra⟩) (theirs extra').1
      · exact ⟨fun read => this.1 ⟨read, extra'⟩, fun keyed written' => this.2 keyed ⟨written', extra'⟩⟩
  · by_cases extra : Departed o.id x o s c
    · by_cases extra' : Departed o'.id x' o' s c
      · exact both extra extra'
      · exact (mine extra).1 (told'.writes c ⟨written, extra'⟩)
    · by_cases extra' : Departed o'.id x' o' s c
      · exact (theirs extra').2 (told.reads c ⟨read, extra⟩)
      · exact two c ⟨written, extra'⟩ own ⟨read, extra⟩

end K5bClosers

#print axioms K5bClosers.closers_apart
