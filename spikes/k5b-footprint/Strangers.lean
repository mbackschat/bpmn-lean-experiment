module

public import Passes
import all Passes
import all Removes
import all Cancels
import all Crosses
import all Fired
import all Signalled
import all Settles
import all Stages
import all Unit
import all Mixed
import all Kernel.Laws.State.MultiInstanceRun
import all Kernel.State
import all Kernel.State.Items
import all Kernel.State.Removal

/-! # Spike (K5b, repricing): what a host leaves by, no other unit tells of

The vocabulary of `EqualEffect` names no cell of a completed or cancelled host's own record, nor what its scope occurrence counts by. `Departed`
does; here are the few facts under which the footprint of any other unit, whatever its kind, touches none of them. -/

@[expose] public section

namespace K5bCancels

open Kernel Kernel.Step Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge K5bOffered K5bUnit K5bSignalled K5bStages K5bPlain K5bCarried
open Kernel.Laws.State hiding ordered HangsOn Fired
open Kernel.State (atOrBelow below)

variable {names : ElementId → String → Prop} {program : Program} {s : State} {w : UnitKey} {effect : Effect} {id : OccurrenceId} {x : ScopeOccurrenceId} {o : Occurrence}

/-- The standing occurrence `id` is a stranger to the unit `w`, of effect `effect`. -/
structure Stranger (names : ElementId → String → Prop) (program : Program) (w : UnitKey) (s : State) (effect : Effect) (id : OccurrenceId) (o : Occurrence) : Prop where
  formed : WellFormed program s
  untabled : Untabled w s
  record : s.occurrenceMap[id]? = some o
  idle : ¬ effect.acts id
  /-- The unit neither ends nor wakes what waits for it. -/
  quiet : ∀ item : OpenItem, s.openItems[item.id]? = some item → item.id.occurrence = id → ¬ Spends names program effect item ∧ ¬ Wakened names program s effect item
  unheld : s.slots.heldMap[id]? = none
  /-- It lies in no region the unit clears. -/
  outside : ∀ base, Reaches program s effect base → ¬ Above id.scope base
  /-- And the unit works in none of its scope occurrences. -/
  away : ∀ (y : ScopeOccurrenceId) entry, s.scopeMap[y]? = some entry → entry.occurrence = some id → ∀ place, effect.places place → ¬ Above place.scope y

/-- **No other unit tells of its record.** -/
theorem Stranger.gone (stranger : Stranger names program w s effect id o) {c : Cell} (gone : Gone id o s c) : ¬ Wrote names program w s effect c ∧ ¬ Read names program w s effect c := by
  obtain ⟨formed, untabled, record, idle, quiet, unheld, outside, away⟩ := stranger
  have fresh : ¬ Of w id.ordinal := fun own => by rw [of_new formed untabled own] at record; cases record
  have same : ∀ {i : OccurrenceId} {r : Occurrence}, s.occurrenceMap[i]? = some r → key s r = key s o → i = id := fun {i r} at_ equal =>
    Option.some.inj (((formed.refs (key s o) i).mpr ⟨r, at_, equal⟩).symm.trans ((formed.refs (key s o) id).mpr ⟨o, record, rfl⟩))
  have owned : ¬ Owns w c := fun own => by
    cases gone with
    | ref =>
      cases own with
      | ref own =>
        obtain ⟨index, same⟩ := own
        obtain ⟨slot, tabled⟩ := formed.covered.activations _ (mem_occurrenceList.mpr ⟨_, record⟩) w index same
        rw [untabled index] at tabled; cases tabled
    | _ => cases own; exact fresh (by assumption)
  have held : ∀ {item : OpenItem} {r}, Takes names program s effect item r → ¬ Held s item r c := fun {item r} takes held => by
    have : item.id.occurrence ≠ id := fun at_ => (quiet item takes.stands at_).1 takes.spends
    cases gone with
    | ref =>
      generalize named : Cell.ref (key s o) = c at held
      cases held with
      | ref => exact this (same takes.record (Cell.ref.inj named).symm)
      | _ => cases named
    | _ => cases held; exact this rfl
  have acted : ∀ {i}, Acting program w s effect i → ¬ Acted i c := fun {i} acting acted => by
    cases gone <;> cases acted <;> exact idle acting.acts
  have clears : ∀ {base}, Reaches program s effect base → ¬ Clears base s c := fun {base} reaches clears => by
    cases gone with
    | ref =>
      generalize named : Cell.ref (key s o) = c at clears
      cases clears with
      | ref inside at_ => cases same at_ (Cell.ref.inj named).symm; exact outside base reaches (above_of inside)
      | _ => cases named
    | record => cases clears with | record inside _ => exact outside base reaches (above_of inside)
    | itemOrdinal => cases clears with | itemOrdinal inside _ => exact outside base reaches (above_of inside)
    | endRaised => cases clears with | endRaised inside _ => exact outside base reaches (above_of inside)
  have shape : c = .record id ∨ c = .itemOrdinal id ∨ c = .endRaised id ∨ c = .ref (key s o) := by cases gone <;> simp
  refine ⟨fun wrote => ?_, fun read => ?_⟩
  · cases wrote with
    | own own => exact owned own
    | acted acting at_ => exact acted acting at_
    | taken takes _ at_ => exact held takes at_
    | removed reaches _ _ _ at_ => exact clears reaches at_
    | closing _ at_ => cases at_ <;> simp at shape
    | counting _ at_ => cases at_ <;> simp at shape
    | ended _ _ _ _ at_ => cases at_ <;> simp at shape
    | solely _ _ at_ => obtain ⟨_, rfl⟩ := at_; simp at shape
    | unhosted _ at_ => subst at_; simp at shape
    | gone _ at_ => subst at_; simp at shape
    | recorded _ at_ => subst at_; simp at shape
    | marked _ _ _ at_ => subst at_; simp at shape
    | _ => simp at shape
  · cases read with
    | own own => exact owned own
    | acted acting at_ => exact acted acting at_
    | held takes at_ => exact held takes at_
    | removing reaches _ _ _ _ at_ => exact clears reaches at_
    | closing _ at_ => cases at_ <;> simp at shape
    | counting _ at_ => cases at_ <;> simp at shape
    | leaving _ _ at_ => cases at_ <;> simp at shape
    | ended _ _ _ _ at_ => cases at_ <;> simp at shape
    | unhosting _ at_ => cases at_ <;> simp at shape
    | known known at_ => subst at_; simp at shape; exact idle (shape ▸ known.acts)
    | released at_ releases same' => subst same'; simp at shape; subst shape; rw [unheld] at at_; cases at_
    | woken wakened at_ =>
      cases at_ with
      | record => simp at shape; exact (quiet _ wakened.stands shape).2 wakened
      | _ => simp at shape
    | placed places _ at_ =>
      cases at_ with
      | owner above found owner => simp at shape; subst shape; exact away _ _ found owner _ places above
      | _ => simp at shape
    | named places stood above _ at_ =>
      rcases at_ with chain | rfl | ⟨_, rfl⟩ | ⟨sc, i, found, owns, rfl | ⟨_, _, chain⟩⟩ | ⟨_, _, rfl⟩ | ⟨p, sc, body, parent, found, owns, rfl | rfl | ⟨_, _, chain⟩⟩
      · cases chain; simp at shape
      · simp at shape
      · simp at shape
      · simp at shape; subst shape; exact away _ _ found owns _ places above
      · cases chain; simp at shape
      · simp at shape
      · simp at shape
      · simp at shape; subst shape
        obtain ⟨_, segments⟩ := ScopeOccurrenceId.parent?_eq_some.mp parent
        exact away _ _ found owns _ places (List.IsSuffix.trans ⟨[_], by rw [segments]; rfl⟩ above)
      · cases chain; simp at shape
    | solely _ at_ => obtain ⟨_, rfl⟩ := at_; simp at shape
    | gone _ at_ => subst at_; simp at shape
    | marked _ _ _ at_ => subst at_; simp at shape
    | _ => simp at shape

/-- The scope occurrence `x` the stranger owns is none of the unit's either. -/
structure Foreign (names : ElementId → String → Prop) (program : Program) (w : UnitKey) (s : State) (effect : Effect) (id : OccurrenceId) (o : Occurrence) (x : ScopeOccurrenceId) : Prop extends
    Stranger names program w s effect id o where
  owned : ∃ entry, s.scopeMap[x]? = some entry ∧ entry.occurrence = some id
  /-- It lies in no region the unit clears, and is none. -/
  beyond : ∀ base, Reaches program s effect base → ¬ Above x base
  called : CalledOnce s

/-- **No other unit tells of what a host leaves by**, whatever kind it is. -/
theorem Foreign.departed (foreign : Foreign names program w s effect id o x) {c : Cell} (departed : Departed id x o s c) : ¬ Wrote names program w s effect c ∧ ¬ Read names program w s effect c := by
  obtain ⟨entry, found, owns⟩ := foreign.owned
  have formed := foreign.formed
  have stands : x ∈ s.scopeMap := Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [found]; rfl)
  have old : ¬ Entered w x := unentered formed foreign.untabled stands
  have inner : ∀ {base y}, Reaches program s effect base → below base.segments y.segments = true → y ≠ x := fun {base y} reaches inside same => foreign.beyond base reaches (same ▸ above_of_below inside)
  have counted : ∀ {body y}, Counting names program s effect body y → y ≠ x := fun {body y} counting same => by
    obtain ⟨entry', found', bare⟩ := counting.bare
    subst same; cases found.symm.trans found'; cases owns.symm.trans bare
  have away : ∀ place, effect.places place → ¬ Above place.scope x := foreign.away x entry found owns
  by_cases gone : Gone id o s c
  · exact foreign.toStranger.gone gone
  have shape : c = .calls x ∨ (∃ slot : ScopeSlot, slot.parent = x ∧ c = .scopeOrdinal slot) ∨ (∃ slot : ScopeSlot, slot.parent = x ∧ c = .occurrenceOrdinal slot) ∨ ∃ name, entry.calledInstance = some name ∧ c = .left name := by
    cases departed with
    | gone at_ => exact absurd at_ gone
    | calls => exact .inl rfl
    | scopeOrdinal lies => exact .inr (.inl ⟨_, lies, rfl⟩)
    | occurrenceOrdinal lies => exact .inr (.inr (.inl ⟨_, lies, rfl⟩))
    | left at_ called => cases found.symm.trans at_; exact .inr (.inr (.inr ⟨_, called, rfl⟩))
  clear departed gone
  have owned : ¬ Owns w c := fun own => by
    rcases shape with rfl | ⟨slot, lies, rfl⟩ | ⟨slot, lies, rfl⟩ | ⟨name, called, rfl⟩ <;> cases own
    exact old ⟨_, _, _, rfl, by assumption⟩
  have clears : ∀ {base}, Reaches program s effect base → ¬ Clears base s c := fun {base} reaches clears => by
    rcases shape with rfl | ⟨slot, lies, rfl⟩ | ⟨slot, lies, rfl⟩ | ⟨name, called, rfl⟩
    · cases clears with | calls inside _ => exact inner reaches inside rfl
    · cases clears with | scopeOrdinal inside _ => exact inner reaches inside lies
    · cases clears with | occurrenceOrdinal inside _ => exact inner reaches inside lies
    · cases clears with | left inside at_ called' => exact inner reaches inside (foreign.called _ _ _ _ _ at_ found called' called)
  have counts : ∀ {body y}, Counting names program s effect body y → ¬ Counted s body y c := fun {body y} counting at_ => by
    rcases shape with rfl | ⟨slot, lies, rfl⟩ | ⟨slot, lies, rfl⟩ | ⟨name, called, rfl⟩
    · cases at_; exact counted counting rfl
    · cases at_ with | scopeOrdinal lies' => exact counted counting (lies'.symm.trans lies)
    · cases at_ with | occurrenceOrdinal lies' => exact counted counting (lies'.symm.trans lies)
    · cases at_
  have none_ : ∀ c', c = c' → (∀ y, c' ≠ .calls y) → (∀ slot, c' ≠ .scopeOrdinal slot) → (∀ slot, c' ≠ .occurrenceOrdinal slot) → (∀ name, c' ≠ .left name) → False := fun c' same a b d e => by
    subst same
    rcases shape with rfl | ⟨slot, _, rfl⟩ | ⟨slot, _, rfl⟩ | ⟨name, _, rfl⟩
    · exact a _ rfl
    · exact b _ rfl
    · exact d _ rfl
    · exact e _ rfl
  refine ⟨fun wrote => ?_, fun read => ?_⟩
  · cases wrote with
    | own own => exact owned own
    | removed reaches _ _ _ at_ => exact clears reaches at_
    | counting counting at_ => exact counts counting at_
    | solely _ _ at_ => obtain ⟨_, rfl⟩ := at_; exact none_ _ rfl nofun nofun nofun nofun
    | unhosted _ at_ => exact none_ _ at_ nofun nofun nofun nofun
    | gone _ at_ => exact none_ _ at_ nofun nofun nofun nofun
    | marked _ _ _ at_ => exact none_ _ at_ nofun nofun nofun nofun
    | acted _ at_ => cases at_ <;> exact none_ _ rfl nofun nofun nofun nofun
    | taken _ _ at_ => cases at_ <;> exact none_ _ rfl nofun nofun nofun nofun
    | closing _ at_ => cases at_ <;> exact none_ _ rfl nofun nofun nofun nofun
    | ended _ _ _ _ at_ => cases at_ <;> exact none_ _ rfl nofun nofun nofun nofun
    | _ => exact none_ _ rfl nofun nofun nofun nofun
  · cases read with
    | own own => exact owned own
    | removing reaches _ _ _ _ at_ => exact clears reaches at_
    | counting counting at_ => exact counts counting at_
    | placed places _ at_ =>
      cases at_ with
      | calls above =>
        rcases shape with same | ⟨_, _, no⟩ | ⟨_, _, no⟩ | ⟨_, _, no⟩
        · cases same; exact away _ places above
        all_goals cases no
      | _ => exact none_ _ rfl nofun nofun nofun nofun
    | solely _ at_ => obtain ⟨_, rfl⟩ := at_; exact none_ _ rfl nofun nofun nofun nofun
    | gone _ at_ => exact none_ _ at_ nofun nofun nofun nofun
    | marked _ _ _ at_ => exact none_ _ at_ nofun nofun nofun nofun
    | known _ at_ => exact none_ _ at_ nofun nofun nofun nofun
    | released _ _ at_ => exact none_ _ at_ nofun nofun nofun nofun
    | acted _ at_ => cases at_ <;> exact none_ _ rfl nofun nofun nofun nofun
    | held _ at_ => cases at_ <;> exact none_ _ rfl nofun nofun nofun nofun
    | closing _ at_ => cases at_ <;> exact none_ _ rfl nofun nofun nofun nofun
    | leaving _ _ at_ => cases at_ <;> exact none_ _ rfl nofun nofun nofun nofun
    | unhosting _ at_ => cases at_ <;> exact none_ _ rfl nofun nofun nofun nofun
    | woken _ at_ => cases at_ <;> exact none_ _ rfl nofun nofun nofun nofun
    | ended _ _ _ _ at_ => cases at_ <;> exact none_ _ rfl nofun nofun nofun nofun
    | named _ _ _ _ at_ =>
      rcases at_ with chain | rfl | ⟨_, rfl⟩ | ⟨_, _, _, _, rfl | ⟨_, _, chain⟩⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl | rfl | ⟨_, _, chain⟩⟩
      all_goals first | (cases chain; exact none_ _ rfl nofun nofun nofun nofun) | exact none_ _ rfl nofun nofun nofun nofun
    | _ => exact none_ _ rfl nofun nofun nofun nofun


/-! ## Two removals -/

section removals

open K5bMixed (Mixed)
open K5bAccuracy (Wired)
open K5bFired
open K5bBreaks (Seized alike_self)
open K5bWaking (conditionReads)
open K5bWipes

local instance : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {t u : State} {v : UnitKey} {id' : OccurrenceId} {x' : ScopeOccurrenceId} {o' : Occurrence} {e e' : ElementId} {element element' : ScopeOccurrenceId → ElementId}

/-- What each of the two is known by at the state both are offered at. -/
structure Both (ctx : Ctx) (v : UnitKey) (id : OccurrenceId) (x : ScopeOccurrenceId) (o : Occurrence) (w : UnitKey) (id' : OccurrenceId) (x' : ScopeOccurrenceId) (o' : Occurrence) (s : State) : Prop where
  unseeded : v ≠ .ofRoot .seed
  unseeded' : w ≠ .ofRoot .seed
  site : Site ctx v (.cancel id) s
  site' : Site ctx w (.cancel id') s
  ending : Ending ctx id x o s
  ending' : Ending ctx id' x' o' s
  /-- Neither host is held for its InputSet: each has begun. -/
  unheld : s.slots.heldMap[id]? = none
  unheld' : s.slots.heldMap[id']? = none
  untokened : s.queuedTokens[v]? = none
  untokened' : s.queuedTokens[w]? = none
  apart : Separate s id id'
  unrelated : Unrelated v w
  called : CalledOnce s

theorem Both.symm (at_ : Both ctx v id x o w id' x' o' s) : Both ctx w id' x' o' v id x o s :=
  ⟨at_.unseeded', at_.unseeded, at_.site', at_.site, at_.ending', at_.ending, at_.unheld', at_.unheld, at_.untokened', at_.untokened, at_.apart.symm,
    ⟨at_.unrelated.1.symm, fun index => ⟨(at_.unrelated.2 index).2.2.1, (at_.unrelated.2 index).2.2.2, (at_.unrelated.2 index).1, (at_.unrelated.2 index).2.1⟩⟩, at_.called⟩

/-- One host is foreign to the unit that ends the other. -/
theorem Both.foreign (at_ : Both ctx v id x o w id' x' o' s) : Foreign (conditionReads ctx) ctx.program w s (hostEffect ctx e id' element s) id o x := by
  obtain ⟨_, unseeded', site, site', ending, ending', unheld, _, _, _, apart, _, called⟩ := at_
  have formed := site.rest.formed
  have run := site.rest.running
  simp only [runningOf, Prod.mk.injEq] at run
  obtain ⟨entry, found, named⟩ := owned_entry formed ending.cancelable.owned
  refine { formed, untabled := untabled_of formed run.1 site'.unrun unseeded', record := ending.cancelable.record, idle := fun same => apart.hosts same, quiet := fun item stood at_ => ⟨fun spends => ?_, fun wakened => ?_⟩, unheld, outside := fun base reaches => ?_,
           away := fun y entry' found' owns place places => ?_, owned := ⟨entry, found, named⟩, beyond := fun base reaches => ?_, called }
  · have free := (ending.seized.waits item stood at_).2.2
    cases spends with
    | takes _ uses => exact uses
    | ends _ ends => exact ends
    | resumes _ _ acts => rw [free] at acts; exact apart.hosts (at_.symm.trans acts)
    | hung attached => rw [free] at attached; cases attached
  · rcases wakened.written with ⟨_, _, _, writes⟩ | first
    · exact writes
    · exact first.sole
  · obtain ⟨y, inside, within⟩ := reaches_region formed reaches
    exact fun above => (apart.outside' y inside).1 (List.IsSuffix.trans within above)
  · exact apart.unplaced ((formed.owners.members _ _).mpr (by unfold ownerIn; rw [found']; exact owns)) places
  · obtain ⟨y, inside, within⟩ := reaches_region formed reaches
    exact fun above => (apart.outside' y inside).2 x ending.region (List.IsSuffix.trans within above)

/-- A variable the removal touches lies in the region it removes. -/
theorem binding_inside {y : ScopeOccurrenceId} {name : String} (touched : CancelReads id x o s (.binding y name) ∨ CancelWrites id x o s (.binding y name)) : Above y x := by
  have wiped : ¬ WipeWrites (cancelArea id s) s (.binding y name) := fun written => by
    cases written with
    | hosted _ written => cases written
    | held _ written => cases written
  have left : Leaves x s (.binding y name) → Above y x := fun left => by
    cases left with
    | cleared clears => cases clears with | binding _ inside _ => exact above_of_below inside
    | binding => exact List.suffix_refl _
  rcases touched with read | written
  · cases read with
    | withdrawn read =>
      cases read with
      | own written _ => exact absurd written wiped
      | hosted _ read => cases read with | own written _ => cases written
      | asks asked => cases asked
    | gone gone => cases gone
    | leaves read => cases read with | left at_ _ => exact left at_
  · cases written with
    | withdrawn written => exact absurd written wiped
    | gone gone => cases gone
    | leaves at_ => exact left at_

/-- **What one host's end leaves by, the other removal does not touch.** -/
theorem Both.extra (at_ : Both ctx v id x o w id' x' o' s) {c : Cell} (extra : Extra id x o (taken v s) c) (touched : (cancelUnit v id x o s).reads c ∨ (cancelUnit v id x o s).writes c) :
    ¬ (cancelUnit w id' x' o' s).reads c ∧ ¬ (cancelUnit w id' x' o' s).writes c := by
  have formed := at_.site.rest.formed
  have foreign := at_.foreign (e := id'.element) (element := fun _ => id'.element)
  have told := named_told (e := id'.element) (element := fun _ => id'.element) at_.site' at_.ending'
  have named : Departed id x o s c ∨ ∃ y name, c = .binding y name := by
    rcases extra with (gone | _) | bound
    · refine .inl (.gone ?_)
      cases gone with
      | ref => rw [taken_key]; exact .ref
      | _ => constructor
    · exact .inl .calls
    · exact .inl (.scopeOrdinal (by assumption))
    · exact .inl (.occurrenceOrdinal (by assumption))
    · exact .inl (.left (by assumption) (by assumption))
    · exact .inr bound
  have mine : ∀ {v id x o y name}, (cancelUnit v id x o s).reads (.binding y name) ∨ (cancelUnit v id x o s).writes (.binding y name) → Above y x := fun {v id x o y name} touched => by
    rcases touched with (rim | read) | (rim | written)
    · cases rim
    · exact binding_inside (.inl read)
    · cases rim
    · exact binding_inside (.inr written)
  have both : Extra id' x' o' (taken w s) c → (cancelUnit w id' x' o' s).reads c ∨ (cancelUnit w id' x' o' s).writes c → False := fun extra' touched' => by
    rcases named with departed | ⟨y, name, rfl⟩
    · obtain ⟨entry, found, named⟩ := owned_entry formed at_.ending.cancelable.owned
      obtain ⟨entry', found', named'⟩ := owned_entry formed at_.ending'.cancelable.owned
      have hosts := at_.apart.hosts
      have regions : x ≠ x' := fun same => by
        subst same; cases found.symm.trans found'; exact hosts (Option.some.inj (named.symm.trans named'))
      have refs : key s o ≠ key s o' := fun same => hosts (Option.some.inj
        (((formed.refs (key s o) id).mpr ⟨o, at_.ending.cancelable.record, rfl⟩).symm.trans ((formed.refs (key s o) id').mpr ⟨o', at_.ending'.cancelable.record, same.symm⟩)))
      rcases extra' with departed' | ⟨_, _, rfl⟩
      · cases departed with
        | gone gone =>
          cases gone with
          | record => cases departed' with | gone gone' => cases gone'; exact hosts rfl
          | itemOrdinal => cases departed' with | gone gone' => cases gone'; exact hosts rfl
          | endRaised => cases departed' with | gone gone' => cases gone'; exact hosts rfl
          | ref =>
            generalize at_c : Cell.ref (key s o) = c' at departed'
            cases departed' with
            | gone gone' =>
              cases gone' with
              | ref => rw [taken_key] at at_c; exact refs (Cell.ref.inj at_c)
              | _ => cases at_c
            | _ => cases at_c
        | calls => cases departed' with | gone gone' => cases gone' | calls => exact regions rfl
        | scopeOrdinal lies => cases departed' with | gone gone' => cases gone' | scopeOrdinal lies' => exact regions (lies.symm.trans lies')
        | occurrenceOrdinal lies => cases departed' with | gone gone' => cases gone' | occurrenceOrdinal lies' => exact regions (lies.symm.trans lies')
        | left at_x called => cases departed' with | gone gone' => cases gone' | left at_y called' => exact regions (at_.called _ _ _ _ _ at_x at_y called called')
      · cases departed with | gone gone => cases gone
    · have one := mine touched
      have two := mine touched'
      rcases List.suffix_or_suffix_of_suffix one two with inside | inside
      · exact (at_.apart.outside x at_.ending.region).2 x' at_.ending'.region inside
      · exact (at_.apart.outside' x' at_.ending'.region).2 x at_.ending.region inside
  have others : ¬ Extra id' x' o' (taken w s) c → (around w (K5bCancels.named id' x' o' (taken w s))).reads c ∨ (around w (K5bCancels.named id' x' o' (taken w s))).writes c → False := fun no touched' => by
    rcases named with departed | ⟨y, name, rfl⟩
    · exact touched'.elim (fun read => (foreign.departed departed).2 (told.reads _ read)) fun written => (foreign.departed departed).1 (told.writes _ written)
    · exact no (.inr ⟨_, _, rfl⟩)
  refine ⟨fun read => ?_, fun written => ?_⟩
  · by_cases extra' : Extra id' x' o' (taken w s) c
    · exact both extra' (.inl read)
    · exact others extra' (.inl (read.imp_right fun read => ⟨read, extra'⟩))
  · by_cases extra' : Extra id' x' o' (taken w s) c
    · exact both extra' (.inr written)
    · exact others extra' (.inr (written.imp_right fun written => ⟨written, extra'⟩))

/-- **The two removals' cells lie apart.** -/
theorem Both.cells (at_ : Both ctx v id x o w id' x' o' s) :
    (∀ c, (cancelUnit v id x o s).writes c → c ≠ .running → ¬ (cancelUnit w id' x' o' s).reads c ∧ (¬ c.Scan → ¬ (cancelUnit w id' x' o' s).writes c)) ∧
      ∀ c, (cancelUnit w id' x' o' s).writes c → c ≠ .running → ¬ (cancelUnit v id x o s).reads c := by
  have formed := at_.site.rest.formed
  have run := at_.site.rest.running
  simp only [runningOf, Prod.mk.injEq] at run
  have apart := at_.apart
  let bears : ScopeOccurrenceId → ElementId := fun _ => id.element
  obtain ⟨one, two⟩ := told_apart formed run.1 at_.unrelated ⟨at_.site.unrun, at_.unseeded⟩ ⟨at_.site'.unrun, at_.unseeded'⟩ (apart.apart (e := id.element) (e' := id'.element) (element := bears))
    (named_told at_.site at_.ending) (named_told at_.site' at_.ending') (fun _ => cancel_beside apart at_.site at_.ending at_.untokened) (fun _ => cancel_beside apart.symm at_.site' at_.ending' at_.untokened') (fun _ _ => at_.called)
    ⟨fun _ no => no.elim, fun _ no => no.elim⟩ (fun _ both => apart.hosts (both.1.symm.trans both.2)) (fun _ _ => ⟨fun no => no.elim, fun no => no.elim⟩)
    (fun _ _ vacates _ places => apart.unplaced (vacates_region formed vacates) places) (fun _ _ vacates _ places => apart.symm.unplaced (vacates_region formed vacates) places)
    (fire_rooted formed at_.ending.interior) (fire_rooted formed at_.ending'.interior)
  refine ⟨fun c written own => ?_, fun c written own read => ?_⟩
  · by_cases extra : Extra id x o (taken v s) c
    · exact ⟨(at_.extra extra (.inr written)).1, fun _ => (at_.extra extra (.inr written)).2⟩
    · by_cases extra' : Extra id' x' o' (taken w s) c
      · exact ⟨fun read => (at_.symm.extra extra' (.inl read)).2 written, fun _ write => (at_.symm.extra extra' (.inr write)).2 written⟩
      · have apart := one c (written.imp_right fun written => ⟨written, extra⟩) own
        exact ⟨fun read => apart.1 (read.imp_right fun read => ⟨read, extra'⟩), fun keyed write => apart.2 keyed (write.imp_right fun write => ⟨write, extra'⟩)⟩
  · by_cases extra : Extra id x o (taken v s) c
    · exact (at_.extra extra (.inl read)).2 written
    · by_cases extra' : Extra id' x' o' (taken w s) c
      · exact (at_.symm.extra extra' (.inr written)).1 read
      · exact two c (written.imp_right fun written => ⟨written, extra'⟩) own (read.imp_right fun read => ⟨read, extra⟩)

/-! ## Each survives the other -/

/-- What a cancellation writes of the entries it removes held something before. -/
theorem removal_fewer (wired : Wired ctx) (unseeded : v ≠ .ofRoot .seed) (ending : Ending ctx id x o s) (site : Site ctx v (.cancel id) s) (ran : act ctx v (.cancel id) s = .ok t) :
    (∀ y : ScopeOccurrenceId, s.scopeMap[y]? = none → t.scopeMap[y]? = none) ∧ (∀ i : OccurrenceId, s.occurrenceMap[i]? = none → t.occurrenceMap[i]? = none) ∧
      (∀ i : OccurrenceId, s.slots.parkedMap[i]? = none → t.slots.parkedMap[i]? = none) ∧ ∀ issue : Issue, s.slots.compensation.retained[issue]? = none → t.slots.compensation.retained[issue]? = none := by
  have start : CancelStart ctx v id x o s s := ⟨site, ending.cancelable⟩
  obtain ⟨_, _, kept⟩ := (cancel_held wired unseeded ending.keyed ending.around start).located s start (fun c _ => .refl c s) t () (lift_ok.mpr ran)
  have still : ∀ c, ¬ (cancelUnit v id x o s).writes c → c.Agree s t := fun c unwritten => ((kept c).2 unwritten).1
  obtain ⟨entry, found, _⟩ := owned_entry site.rest.formed ending.cancelable.owned
  refine ⟨fun y none_ => ?_, fun i none_ => ?_, fun i none_ => ?_, fun issue none_ => ?_⟩
  · have := still (.scope y) fun written => by
      rcases written with rim | written
      · cases rim
      · cases written with
        | withdrawn written => cases written with
          | hosted _ written => cases written
          | held _ written => cases written
        | gone gone => cases gone
        | leaves left => cases left with
          | cleared clears => cases clears with | scope _ found => cases (show s.scopeMap[y]? = _ from found).symm.trans none_
          | scope => cases found.symm.trans none_
    simp only [Cell.Agree] at this; first | exact this.trans none_ | (rw [this]; exact none_)
  · have := still (.record i) fun written => by
      rcases written with rim | written
      · cases rim
      · cases written with
        | withdrawn written => cases written with
          | hosted _ written =>
            rename_i at_
            cases (show _ = id from at_)
            cases written with
            | record hung =>
              obtain ⟨_, there⟩ := (ending.seized.hung _ ⟨hung.1, hung.2⟩).elim (·.1.record) (·.record)
              cases there.symm.trans none_
          | held _ written => cases written
        | gone gone => cases gone; cases ending.cancelable.record.symm.trans none_
        | leaves left => cases left with
          | cleared clears => cases clears with | record _ found => cases (show s.occurrenceMap[i]? = _ from found).symm.trans none_
    simp only [Cell.Agree] at this; first | exact this.trans none_ | (rw [this]; exact none_)
  · have := still (.parked i) fun written => by
      rcases written with rim | written
      · cases rim
      · cases written with
        | withdrawn written => cases written with
          | hosted _ written => cases written
          | held _ written => cases written
        | gone gone => cases gone
        | leaves left => cases left with
          | cleared clears => cases clears with | parked _ found => cases (show s.slots.parkedMap[i]? = _ from found).symm.trans none_
    simp only [Cell.Agree] at this; first | exact this.trans none_ | (rw [this]; exact none_)
  · have := still (.retained issue) fun written => by
      rcases written with rim | written
      · cases rim
      · cases written with
        | withdrawn written => cases written with
          | hosted _ written => cases written
          | held _ written => cases written
        | gone gone => cases gone
        | leaves left => cases left with
          | cleared clears => cases clears with | retained _ found => cases (show s.slots.compensation.retained[issue]? = _ from found).symm.trans none_
          | retained found _ => cases (show s.slots.compensation.retained[issue]? = _ from found).symm.trans none_
    simp only [Cell.Agree] at this; first | exact this.trans none_ | (rw [this]; exact none_)

theorem erases {κ ν : Type} [Ord κ] [Std.TransOrd κ] [Std.LawfulEqOrd κ] {k : κ} {a : ν} : ∀ (gone : List κ) {m : TreeMap κ ν compare}, (gone.foldl (·.erase ·) m)[k]? = some a → m[k]? = some a
  | [], _, found => found
  | g :: rest, m, found => by
    have := erases rest found
    rw [Std.ExtTreeMap.getElem?_erase] at this
    split at this
    · cases this
    · exact this

/-- It only removes tokens, compensation records and loops: what stands after it stood before. -/
theorem removal_shrinks (wired : Wired ctx) (unseeded : v ≠ .ofRoot .seed) (ending : Ending ctx id x o s) (site : Site ctx v (.cancel id) s) (ran : act ctx v (.cancel id) s = .ok t) :
    (∀ (unit : UnitKey) token, t.queuedTokens[unit]? = some token → s.queuedTokens[unit]? = some token) ∧
      (∀ (issue : Issue) record, t.slots.compensation.retained[issue]? = some record → s.slots.compensation.retained[issue]? = some record) ∧
      ∀ (i : OccurrenceId) run, t.slots.multiInstanceMap[i]? = some run → s.slots.multiInstanceMap[i]? = some run := by
  have start : CancelStart ctx v id x o s s := ⟨site, ending.cancelable⟩
  obtain ⟨left, dispatched, batched, rfl⟩ := act_ended wired unseeded (cancel_works ending.keyed (taken v s)) site start.body ran
  have body := start.body.held
  rw [dispatch_cancel body.record ending.keyed, cancel_eq body.record ending.keyed body.alike.formed body.owned, leave_erased] at dispatched
  obtain ⟨_, slots, tokens, _⟩ := withdrawn_leaves body.alike.formed body.owned
  obtain ⟨_, made⟩ := Kernel.Laws.State.clearInside_eq (le := ctx.positionLe) (((taken v s).withdrawOccurrence id).withoutRecord id) x []
  rw [made] at dispatched
  cases dispatched
  rw [ended_tokens batched.tokens, ended_same.2.2.2.2.2.1]
  refine ⟨fun unit token found => ?_, fun issue record found => ?_, fun i run found => ?_⟩
  · have := erases _ found
    rw [withoutRecord_eq] at this; dsimp only at this; rw [tokens] at this; exact this
  · dsimp only [noted, erased] at found
    rw [dropRetainedIn_eq] at found
    have := erases _ found
    rw [dropRetainedIn_eq] at this
    have := erases _ this
    rw [withoutRecord_eq] at this; dsimp only at this; rw [slots] at this; exact this
  · have := clearRuns_sub _ found
    rw [withoutRecord_eq] at this; dsimp only at this; rw [slots] at this; exact this

/-- **The pending removal survives the other**: its signal, its host, and all its region holds. -/
theorem Both.survives (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (mixed : Mixed ctx s) (at_ : Both ctx v id x o w id' x' o' s) (ran : act ctx v (.cancel id) s = .ok t) :
    CancelStart ctx w id' x' o' s t := by
  have cells := at_.cells.1
  obtain ⟨items, helds, bodies, tokens, runless, compact, quiet, running⟩ := cancel_absent wired at_.unseeded at_.ending at_.site ran
  obtain ⟨tokens', retained', bodies'⟩ := removal_shrinks wired at_.unseeded at_.ending at_.site ran
  obtain ⟨scopes, records, parkeds, retaineds⟩ := removal_fewer wired at_.unseeded at_.ending at_.site ran
  have kept := act_mixed wired asked mixed at_.untokened at_.site.queued ran
  have begun : CancelStart ctx v id x o s s := ⟨at_.site, at_.ending.cancelable⟩
  obtain ⟨_, _, agree⟩ := (cancel_held wired at_.unseeded at_.ending.keyed at_.ending.around begun).located s begun (fun c _ => .refl c s) t () (lift_ok.mpr ran)
  have same : ∀ c, (cancelUnit w id' x' o' s).reads c → c ≠ .running → c.Agree s t := fun c reads own => ((agree c).2 fun writes => (cells c writes own).1 reads).1
  have cancelable := at_.ending'.cancelable
  have region := at_.ending'.region
  have closed : ∀ key, (cancelArea id' s).closes key → t.openItems[key]? = s.openItems[key]? := fun key closes => by
    cases stood : s.openItems[key]? with
    | none => exact items key stood
    | some other => have := same (.item key) (.inr (.withdrawn (.own (.item (item := other) stood closes) fun no => no))) nofun; simp only [Cell.Agree] at this; exact this.trans stood
  have clears : ∀ c, Clears x' (taken w s) c → ¬ c.Scan → c ≠ .running → c.Agree s t := fun c clears keyed own => same c (.inr (.leaves (.left (.cleared clears) keyed))) own
  have helds' : ∀ i : OccurrenceId, atOrBelow x' i.scope = true → t.slots.heldMap[i]? = s.slots.heldMap[i]? := fun i inside => by
    cases stood : s.slots.heldMap[i]? with
    | none => exact helds i stood
    | some other => have := clears (.held i) (.held inside stood) (fun no => no) nofun; simp only [Cell.Agree] at this; exact this.trans stood
  have owned := cancelable.owned
  rw [owned_ids cancelable.alike.formed] at owned
  refine ⟨⟨⟨kept.placed.1, compact, quiet, running⟩, ?_, ?_⟩, ⟨⟨kept.placed.1, runless, closed, fun y inside i below => ?_⟩, ?_, ?_, ⟨fun y inside => ?_, fun i inside => ?_, fun key inside => closed key (.inr ⟨x', region, inside⟩),
    fun unit token inside => ?_, fun i inside => ?_, helds', fun key _ => by rw [runless, cancelable.alike.runless], fun issue record inside => ?_, fun i run inside => ?_⟩⟩⟩
  · have := same (.signal w) (.inl .taking) nofun
    simp only [Cell.Agree] at this; exact this.trans at_.site'.queued
  · have := same (.transition w) (.inl .transition) nofun
    simp only [Cell.Agree] at this
    exact (Std.ExtTreeMap.contains_eq_isSome_getElem?.trans (this ▸ rfl)).trans (Std.ExtTreeMap.contains_eq_isSome_getElem?.symm.trans at_.site'.unrun)
  · have only : y = x' := List.mem_singleton.mp (owned ▸ Std.ExtTreeMap.mem_keys.mpr inside)
    exact helds' i (only ▸ below)
  · have := same (.record id') (.inr (.gone .record)) nofun
    simp only [Cell.Agree] at this; exact this.trans cancelable.record
  · have := same (.owners id') (.inr (.withdrawn (.asks rfl))) nofun
    simp only [Cell.Agree] at this
    rw [owned_ids kept.placed.1, Std.ExtTreeMap.getD_eq_getD_getElem?, this, ← Std.ExtTreeMap.getD_eq_getD_getElem?]; exact owned
  · cases stood : s.scopeMap[y]? with
    | none => exact scopes y stood
    | some entry =>
      by_cases root : y = x'
      · subst root; have := same (.scope y) (.inr (.leaves (.left .scope fun no => no))) nofun; simp only [Cell.Agree] at this; exact this.trans stood
      · have := clears (.scope y) (.scope (entry := entry) (by simpa [atOrBelow_def, root, Ne.symm root] using inside) stood) (fun no => no) nofun; simp only [Cell.Agree] at this; exact this.trans stood
  · cases stood : s.occurrenceMap[i]? with
    | none => exact records i stood
    | some other => have := clears (.record i) (.record inside stood) (fun no => no) nofun; simp only [Cell.Agree] at this; exact this.trans stood
  · refine ⟨tokens' unit token, fun stood => ?_⟩
    have := clears (.token unit) (.token inside stood) (fun no => no) nofun; simp only [Cell.Agree] at this; exact this.trans stood
  · cases stood : s.slots.parkedMap[i]? with
    | none => exact parkeds i stood
    | some other => have := clears (.parked i) (.parked inside stood) (fun no => no) nofun; simp only [Cell.Agree] at this; exact this.trans stood
  · refine ⟨retained' issue record, fun stood => ?_⟩
    have := same (.retained issue) (.inr (.leaves (.left (if root : record.scope = x' then .retained stood root else .cleared (.retained (by simpa [atOrBelow_def, root, Ne.symm root] using inside) stood)) fun no => no))) nofun
    simp only [Cell.Agree] at this; exact this.trans stood
  · refine ⟨bodies' i run, fun stood => ?_⟩
    have := clears (.body i) (.body inside stood) (fun no => no) nofun; simp only [Cell.Agree] at this; exact this.trans stood

/-! ## The exchange -/

/-- **Two removals of regions apart exchange**: the reference order ran both, so the other runs both too and ends in the same state, and every
state on either way keeps the invariant. -/
theorem removals_meet (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (mixed : Mixed ctx s) (at_ : Both ctx v id x o w id' x' o' s) {y : State}
    (ran : act ctx v (.cancel id) s = .ok t) (ran' : act ctx w (.cancel id') t = .ok y) :
    ∃ u, act ctx w (.cancel id') s = .ok u ∧ act ctx v (.cancel id) u = .ok y ∧ Mixed ctx t ∧ Mixed ctx u ∧ Mixed ctx y := by
  obtain ⟨cells, cells'⟩ := at_.cells
  have begun : CancelStart ctx v id x o s s := ⟨at_.site, at_.ending.cancelable⟩
  have begun' : CancelStart ctx w id' x' o' s s := ⟨at_.site', at_.ending'.cancelable⟩
  have atT := at_.survives wired asked mixed ran
  have atU : ∀ u b, lift (act ctx w (.cancel id')) s = .ok (u, b) → CancelStart ctx v id x o s u := fun u _ made => at_.symm.survives wired asked mixed (lift_ok.mp made)
  have keptT := act_mixed wired asked mixed at_.untokened at_.site.queued ran
  have tokensT := (cancel_absent wired at_.unseeded at_.ending at_.site ran).2.2.2.1 w at_.untokened'
  have keptU : ∀ u, act ctx w (.cancel id') s = .ok u → Mixed ctx u ∧ u.queuedTokens[v]? = none := fun u made =>
    ⟨act_mixed wired asked mixed at_.untokened' at_.site'.queued made, (cancel_absent wired at_.unseeded' at_.ending' at_.site' made).2.2.2.1 v at_.untokened⟩
  obtain ⟨u, one, two⟩ := units_meet (a := ()) (b := ()) (lift_ok.mpr ran) (lift_ok.mpr ran') (cancel_held wired at_.unseeded at_.ending.keyed at_.ending.around begun)
    (cancel_held wired at_.unseeded' at_.ending'.keyed at_.ending'.around begun') begun begun' atT atU
    at_.site.rest atT.site.rest (fun u b made => (atU u b made).site.rest)
    (fun z _ made => by
      obtain ⟨compact, quiet, running⟩ := cancel_rests wired at_.unseeded' at_.ending'.keyed atT.self (lift_ok.mp made)
      exact ⟨(act_mixed wired asked keptT tokensT atT.site.queued (lift_ok.mp made)).placed.1, compact, quiet, running⟩)
    (fun u b z _ made then_ => by
      have there := atU u b made
      obtain ⟨keptU, tokensU⟩ := keptU u (lift_ok.mp made)
      obtain ⟨compact, quiet, running⟩ := cancel_rests wired at_.unseeded at_.ending.keyed there.self (lift_ok.mp then_)
      exact ⟨(act_mixed wired asked keptU tokensU there.site.queued (lift_ok.mp then_)).placed.1, compact, quiet, running⟩) cells cells'
  obtain ⟨keptU', tokensU⟩ := keptU u ((lift_ok (a := ())).mp one)
  exact ⟨u, (lift_ok (a := ())).mp one, (lift_ok (a := ())).mp two, keptT, keptU', act_mixed wired asked keptT tokensT atT.site.queued ran'⟩


/-! ## Where two hosts stand apart -/

/-- The elements an effect names its places by are none that a scope occurrence `host` owns runs. -/
def Within (s : State) (host host' : OccurrenceId) (e' : ElementId) (element' : ScopeOccurrenceId → ElementId) : Prop :=
  ∀ x ∈ s.owners.getD host ∅, ∀ entry, s.scopeMap[x]? = some entry → entry.element ≠ some e' ∧ ∀ y ∈ s.owners.getD host' ∅, entry.element ≠ some (element' y)

/-- **Effects apart keep the hosts apart**, so what the bridge gives of two units apart by their accounts is all an exchange asks. -/
theorem _root_.K5bFired.Separate.of_apart (formed : WellFormed ctx.program s) (hosts : id ≠ id') (stands : id.scope ∈ s.scopeMap) (stands' : id'.scope ∈ s.scopeMap)
    {element element' : ScopeOccurrenceId → ElementId} (within : Within s id id' e' element') (within' : Within s id' id e element)
    (apart : Kernel.Proofs.Concurrency.Bridge.Apart' (hostEffect ctx e id element s) (hostEffect ctx e' id' element' s)) : Separate s id id' where
  hosts := hosts
  outside x inside := ⟨fun above => (apart.withdraws _ ⟨id'.scope, e'⟩).1 ⟨⟨x, inside, rfl⟩, .inl rfl, stands', above, fun entry found => (within x inside entry found).1⟩,
    fun y inside' above => (apart.withdraws _ ⟨y, element' y⟩).1 ⟨⟨x, inside, rfl⟩, .inr ⟨y, inside', rfl⟩, owned_stands formed inside', above, fun entry found => (within x inside entry found).2 y inside'⟩⟩
  outside' y inside := ⟨fun above => (apart.withdraws _ ⟨id.scope, e⟩).2 ⟨⟨y, inside, rfl⟩, .inl rfl, stands, above, fun entry found => (within' y inside entry found).1⟩,
    fun x inside' above => (apart.withdraws _ ⟨x, element x⟩).2 ⟨⟨y, inside, rfl⟩, .inr ⟨x, inside', rfl⟩, owned_stands formed inside', above, fun entry found => (within' y inside entry found).2 x inside'⟩⟩

/-- **Two units concurrent in an admitted program end hosts that stand apart**, where each is charged with the regions it ends. -/
theorem _root_.K5bFired.Separate.of_concurrent {left right : Laws.Flow.WorkUnit} {mechanism : QueuingMechanism} (edge : ctx.program.options.conditionalRetrigger = .edge) (formed : WellFormed ctx.program s) (hosts : id ≠ id')
    (stands : id.scope ∈ s.scopeMap) (stands' : id'.scope ∈ s.scopeMap) {element element' : ScopeOccurrenceId → ElementId} (within : Within s id id' e' element') (within' : Within s id' id e element)
    (admitted : Laws.Flow.Apart ctx.program) (concurrent : Laws.Flow.Concurrent ctx.program mechanism (left.account ctx.program) (right.account ctx.program))
    (charged : Charged ctx left id s) (charged' : Charged ctx right id' s)
    (exposed : Kernel.Proofs.Concurrency.Bridge.ExposedApart ctx.program (Kernel.Proofs.Concurrency.Removal.RunRemoves ctx.program s) (left.account ctx.program) (right.account ctx.program) (hostEffect ctx e id element s) (hostEffect ctx e' id' element' s))
    (exposed' : Kernel.Proofs.Concurrency.Bridge.ExposedApart ctx.program (Kernel.Proofs.Concurrency.Removal.RunRemoves ctx.program s) (right.account ctx.program) (left.account ctx.program) (hostEffect ctx e' id' element' s) (hostEffect ctx e id element s)) :
    Separate s id id' :=
  K5bFired.Separate.of_apart formed hosts stands stands' within within'
    (Kernel.Proofs.Concurrency.Bridge.apart'_of_concurrent admitted concurrent (charged.sound edge formed) (charged'.sound edge formed) exposed exposed')

end removals

end K5bCancels
