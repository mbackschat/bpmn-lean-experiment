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
  {writes writes' : List (String × Value)} {names : ElementId → String → Prop} {reads reads' : ScopeOccurrenceId × String → Prop} {uses uses' : Laws.Flow.Use → Prop}

/-- **What the completion does**, in the vocabulary of effects: it goes on with the Sub-Process and writes its outputs where that stands. -/
def hearing (o : Occurrence) (writes : List (String × Value)) (reads : ScopeOccurrenceId × String → Prop) (uses : Laws.Flow.Use → Prop) : Effect :=
  { K5bWrites.outputEffect o.scope o.element writes with acts := (· = o.id), reads, uses }

/-- And where no condition hears it, it reads and uses nothing. -/
abbrev closerEffect (o : Occurrence) (writes : List (String × Value)) : Effect := hearing o writes (fun _ => False) fun _ => False

/-- The cells the effect names; the others are those of the record and the scope occurrence it leaves by (`Departed`). -/
def spoken (v : UnitKey) (o : Occurrence) (x : ScopeOccurrenceId) (writes : List (String × Value)) (s : State) : Foot :=
  ⟨fun c => (closerCells v o x writes s).reads c ∧ ¬ Departed o.id x o s c, fun c => (closerCells v o x writes s).writes c ∧ ¬ Departed o.id x o s c⟩

theorem Closes.homed (closes : Closes ctx v x entry o s) : o.id.scope = o.scope := closes.rest.formed.owned.occurrenceKeys _ (mem_occurrenceList.mpr ⟨_, closes.idles.record⟩)

theorem Closes.stands (closes : Closes ctx v x entry o s) : o.scope ∈ s.scopeMap :=
  scopeMap_of_ids closes.rest.formed.distinct (closes.rest.formed.owned.occurrenceScopes _ (mem_occurrenceList.mpr ⟨_, closes.idles.record⟩))

theorem Closes.closing (closes : Closes ctx v x entry o s) : Closing names ctx.program s (hearing o writes reads uses) o.id x where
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

theorem Closes.unhosts (closes : Closes ctx v x entry o s) : Unhosts names ctx.program s (hearing o writes reads uses) o.id where
  stands := ⟨o, closes.idles.record⟩
  placed := ⟨⟨o.scope, o.element⟩, rfl, closes.homed.symm⟩
  takes key item stands attached := absurd attached (closes.waits key item stands).2
  known := .inl ⟨rfl, fun key item stands same => absurd same (closes.waits key item stands).1⟩

/-- **Its effect tells of its cells**, where no compensation run holds a scope occurrence. -/
theorem closer_told (closes : Closes ctx v x entry o s) (free : ∀ y, s.slots.compensation.holders.getD y ∅ = ∅) : Told names ctx.program v s (hearing o writes reads uses) (spoken v o x writes s) := by
  have closing : Closing names ctx.program s (hearing o writes reads uses) o.id x := closes.closing
  have place : (hearing o writes reads uses).places ⟨o.scope, o.element⟩ := rfl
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

theorem closer_reaches {base : ScopeOccurrenceId} : ¬ Reaches ctx.program s (hearing o writes reads uses) base := fun ⟨_, _, _, _, removes, _⟩ => removes

/-- What the one leaves by, the other tells nothing of. -/
theorem closer_foreign (closes : Closes ctx v x entry o s) (other : Closes ctx w x' entry' o' s) (pair : Pair v w o o') (called : CalledOnce s) (unheld : s.slots.heldMap[o.id]? = none) :
    Foreign names ctx.program w s (hearing o' writes' reads' uses') o.id o x where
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

/-- **Two completions that write touch no cell the other writes, whoever hears them**, from their effects lying apart and nothing else of the pair. `H` and
`H'` are what each touches beside the completion's own cells, told by its effect. -/
theorem hearings_apart (closes : Closes ctx v x entry o s) (other : Closes ctx w x' entry' o' s) (pair : Pair v w o o') (called : CalledOnce s) (free : ∀ y, s.slots.compensation.holders.getD y ∅ = ∅)
    (unheld : s.slots.heldMap[o.id]? = none) (unheld' : s.slots.heldMap[o'.id]? = none) (apart : Apart' (hearing o writes reads uses) (hearing o' writes' reads' uses')) {H H' : Foot}
    (hears : Told names ctx.program v s (hearing o writes reads uses) H) (hears' : Told names ctx.program w s (hearing o' writes' reads' uses') H') :
    (∀ c, ((closerCells v o x writes s).writes c ∨ H.writes c) → c ≠ .running → ¬ ((closerCells w o' x' writes' s).reads c ∨ H'.reads c) ∧ (¬ c.Scan → ¬ ((closerCells w o' x' writes' s).writes c ∨ H'.writes c))) ∧
      ∀ c, ((closerCells w o' x' writes' s).writes c ∨ H'.writes c) → c ≠ .running → ¬ ((closerCells v o x writes s).reads c ∨ H.reads c) := by
  have with_ : ∀ {k : UnitKey} {E : Effect} {A B : Foot}, Told names ctx.program k s E A → Told names ctx.program k s E B → Told names ctx.program k s E ⟨fun c => A.reads c ∨ B.reads c, fun c => A.writes c ∨ B.writes c⟩ :=
    fun one two => ⟨fun c => (Or.elim · (one.writes c) (two.writes c)), fun c => (Or.elim · (one.reads c) (two.reads c))⟩
  have told := with_ (closer_told (names := names) (writes := writes) (reads := reads) (uses := uses) closes free) hears
  have told' := with_ (closer_told (names := names) (writes := writes') (reads := reads') (uses := uses') other free) hears'
  have split : ∀ {k : UnitKey} {p : Occurrence} {z : ScopeOccurrenceId} {ws : List (String × Value)} {B : Foot} {c : Cell}, ((closerCells k p z ws s).reads c ∨ B.reads c) → Departed p.id z p s c ∨ ((spoken k p z ws s).reads c ∨ B.reads c) := fun {_ p z _ _ c} read => by
    by_cases extra : Departed p.id z p s c
    · exact .inl extra
    · exact .inr (read.imp (⟨·, extra⟩) id)
  have split' : ∀ {k : UnitKey} {p : Occurrence} {z : ScopeOccurrenceId} {ws : List (String × Value)} {B : Foot} {c : Cell}, ((closerCells k p z ws s).writes c ∨ B.writes c) → Departed p.id z p s c ∨ ((spoken k p z ws s).writes c ∨ B.writes c) := fun {_ p z _ _ c} written => by
    by_cases extra : Departed p.id z p s c
    · exact .inl extra
    · exact .inr (written.imp (⟨·, extra⟩) id)
  have mine := fun {c} => (closer_foreign (names := names) (writes' := writes') (reads' := reads') (uses' := uses') closes other pair called unheld).departed (c := c)
  have theirs := fun {c} => (closer_foreign (names := names) (writes' := writes) (reads' := reads) (uses' := uses) other closes pair.symm called unheld').departed (c := c)
  have both := fun {c} => departed_apart closes other pair.acts (c := c)
  obtain ⟨one, two⟩ := told_apart closes.rest.formed (congrArg Prod.fst closes.rest.running) pair.unrelated ⟨closes.idles.unrun, closes.idles.unseeded⟩ ⟨other.idles.unrun, other.idles.unseeded⟩ apart told told'
    (fun ⟨_, reaches⟩ => absurd reaches closer_reaches) (fun ⟨_, reaches⟩ => absurd reaches closer_reaches) (fun ⟨_, reaches⟩ => absurd reaches closer_reaches) ⟨fun _ _ no => no, fun _ _ no => no⟩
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
  refine ⟨fun c written own => ⟨fun read => ?_, fun keyed written' => ?_⟩, fun c written own read => ?_⟩
  · rcases split' written with gone | spoke <;> rcases split read with gone' | spoke'
    · exact both gone gone'
    · exact (mine gone).2 (told'.reads c spoke')
    · exact (theirs gone').1 (told.writes c spoke)
    · exact (one c spoke own).1 spoke'
  · rcases split' written with gone | spoke <;> rcases split' written' with gone' | spoke'
    · exact both gone gone'
    · exact (mine gone).1 (told'.writes c spoke')
    · exact (theirs gone').1 (told.writes c spoke)
    · exact (one c spoke own).2 keyed spoke'
  · rcases split read with gone | spoke <;> rcases split' written with gone' | spoke'
    · exact both gone gone'
    · exact (mine gone).1 (told'.writes c spoke')
    · exact (theirs gone').2 (told.reads c spoke)
    · exact two c spoke' own spoke

/-- **Two completions that write touch no cell the other writes**, where nothing hears them. -/
theorem closers_apart (closes : Closes ctx v x entry o s) (other : Closes ctx w x' entry' o' s) (pair : Pair v w o o') (called : CalledOnce s) (free : ∀ y, s.slots.compensation.holders.getD y ∅ = ∅)
    (unheld : s.slots.heldMap[o.id]? = none) (unheld' : s.slots.heldMap[o'.id]? = none) (apart : Apart' (closerEffect o writes) (closerEffect o' writes')) :
    (∀ c, (closerCells v o x writes s).writes c → c ≠ .running → ¬ (closerCells w o' x' writes' s).reads c ∧ (¬ c.Scan → ¬ (closerCells w o' x' writes' s).writes c)) ∧
      ∀ c, (closerCells w o' x' writes' s).writes c → c ≠ .running → ¬ (closerCells v o x writes s).reads c := by
  have none_ : ∀ {k : UnitKey} {E : Effect}, Told (fun _ _ => False) ctx.program k s E ⟨fun _ => False, fun _ => False⟩ := ⟨fun _ no => no.elim, fun _ no => no.elim⟩
  obtain ⟨one, two⟩ := hearings_apart closes other pair called free unheld unheld' apart none_ none_
  exact ⟨fun c written own => ⟨fun read => (one c (.inl written) own).1 (.inl read), fun keyed written' => (one c (.inl written) own).2 keyed (.inl written')⟩, fun c written own read => two c (.inl written) own (.inl read)⟩

end K5bClosers

#print axioms K5bClosers.closers_apart
