module

public import Strangers
import all Strangers
import all Passes
import all Removes
import all Cancels
import all Crosses
import all Fired
import all Kernel.State

/-! # Spike (K5b, second trial): two units lie apart by what each is, never by which pair they are

`Tells` is what one pending unit owes of its footprint: every cell is told by its effect, or is one it leaves by (`Extra`). `Sep` is what the pair
owes: the occurrences the two go on with differ, and neither works in a scope occurrence the other's owns. `tells_apart` gives the cells of any
two such units apart, with one proof for every two kinds. A footprint may be widened by the cells a start predicate asks of the state, so the same
theorem says that no other unit writes one of those. -/

@[expose] public section

namespace K5bGeneral

open Kernel Kernel.Step Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge K5bOffered K5bUnit K5bSignalled K5bStages K5bPlain K5bCarried K5bCancels
open Kernel.Laws.State hiding ordered HangsOn Fired
open Kernel.State (atOrBelow below)

variable {names : ElementId → String → Prop} {program : Program} {s : State} {v w : UnitKey} {e e' : Effect} {F G : Foot}

/-- What a unit has for itself: the scope occurrence it works in and the standing occurrence it goes on with, if any. -/
structure Own where
  home : ScopeOccurrenceId
  acts : Option OccurrenceId
  /-- Whether it ends that occurrence, and so leaves by cells of its own (`Extra`). -/
  ends : Bool

/-- The scope occurrences that occurrence owns, which the unit may end. -/
def Own.region (own : Own) (s : State) (x : ScopeOccurrenceId) : Prop := ∃ id, own.acts = some id ∧ x ∈ s.owners.getD id ∅

/-- **What a pair of units owes.** -/
structure Sep (s : State) (p q : Own) : Prop where
  acts : ∀ id, p.acts = some id → q.acts ≠ some id
  clear : ∀ x, p.region s x → ¬ Above q.home x ∧ ∀ y, q.region s y → ¬ Above y x
  clear' : ∀ y, q.region s y → ¬ Above p.home y ∧ ∀ x, p.region s x → ¬ Above x y

theorem Sep.symm {p q : Own} (sep : Sep s p q) : Sep s q p := ⟨fun id one two => sep.acts id two one, sep.clear', sep.clear⟩

/-- What a unit leaves by that no kind of write names: the record of the occurrence it goes on with, what the scope occurrence that owns
counts by, and the variables in there. -/
inductive Extra (own : Own) (s : State) : Cell → Prop where
  | gone {id o c} : own.ends = true → own.acts = some id → s.occurrenceMap[id]? = some o → Gone id o s c → Extra own s c
  | departed {id o x c} : own.ends = true → own.acts = some id → own.region s x → s.occurrenceMap[id]? = some o → Departed id x o s c → Extra own s c
  | binding {x y name} : own.ends = true → y ∈ s.scopeMap → own.region s x → Above y x → Extra own s (.binding y name)

/-- A unit that writes no variable, uses nothing another may, and removes only what its own occurrence owns. -/
structure Calm (program : Program) (own : Own) (e : Effect) (s : State) : Prop where
  writes : ∀ cell, ¬ e.writes cell
  uses : ∀ used, ¬ e.uses used
  ends : ∀ thing, ¬ e.ends thing
  sole : ∀ x, ¬ e.sole x
  acts : ∀ id, e.acts id → own.acts = some id
  homes : own.home ∈ s.scopeMap
  homed : ∃ place, e.places place ∧ place.scope = own.home
  places : ∀ place, e.places place → place.scope = own.home ∨ own.region s place.scope
  removes : ∀ removed, e.removes removed → ∃ x, own.region s x ∧ ∀ place, removed place → Above place.scope x
  rooted : RootedRemoval program s e

/-- **What one pending unit owes of its footprint.** -/
structure Tells (names : ElementId → String → Prop) (program : Program) (v : UnitKey) (own : Own) (e : Effect) (F : Foot) (s : State) : Prop where
  unseeded : v ≠ .ofRoot .seed
  unrun : s.transitions.contains v = false
  /-- A token under its key lies where it works. -/
  seat : ∀ token, s.queuedTokens[v]? = some token → token.busyScope = own.home
  /-- An occurrence it ends is not held for its InputSet. -/
  unheld : ∀ id, own.ends = true → own.acts = some id → s.slots.heldMap[id]? = none
  /-- What waits for that occurrence hangs nowhere. -/
  waits : ∀ item : OpenItem, s.openItems[item.id]? = some item → own.acts = some item.id.occurrence → item.attachedTo = none
  calm : Calm program own e s
  writes : ∀ c, F.writes c → Extra own s c ∨ Wrote names program v s e c
  reads : ∀ c, F.reads c → Extra own s c ∨ Read names program v s e c
  bindings : ∀ (y : ScopeOccurrenceId) name, y ∈ s.scopeMap → F.reads (.binding y name) → Extra own s (.binding y name) ∨ Above own.home y
  unscanned : ∀ p, ¬ F.reads (.itemsWhere p)

variable {p q : Own}

theorem region_stands (formed : WellFormed program s) {x : ScopeOccurrenceId} (inside : p.region s x) : x ∈ s.scopeMap ∧ ∃ id entry, p.acts = some id ∧ s.scopeMap[x]? = some entry ∧ entry.occurrence = some id := by
  obtain ⟨id, acts, inside⟩ := inside
  have owned := (formed.owners.members _ _).mp inside
  unfold ownerIn at owned
  obtain ⟨entry, found, owns⟩ := Option.bind_eq_some_iff.mp owned
  exact ⟨Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [found]; rfl), id, entry, acts, found, owns⟩

theorem region_of (formed : WellFormed program s) {x : ScopeOccurrenceId} {entry : ScopeOccurrence} {id : OccurrenceId} (acts : p.acts = some id)
    (found : s.scopeMap[x]? = some entry) (owns : entry.occurrence = some id) : p.region s x :=
  ⟨id, acts, (formed.owners.members _ _).mpr (by unfold ownerIn; rw [found]; exact owns)⟩

theorem Calm.reaches (calm : Calm program p e s) {base : ScopeOccurrenceId} (reaches : Reaches program s e base) : ∃ x, p.region s x ∧ Above base x := by
  obtain ⟨entry, removed, found, _, removes, all⟩ := reaches
  have stands : base ∈ s.scopeMap := Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [found]; rfl)
  have other : ∃ e : ElementId, entry.element ≠ some e := by
    cases entry.element with
    | none => exact ⟨p.home.segments.head?.elim ⟨""⟩ fun _ => ⟨""⟩, by simp⟩
    | some e => exact ⟨⟨e.value ++ "x"⟩, fun same => by
        have := congrArg String.length (congrArg ElementId.value (Option.some.inj same)); simp at this⟩
  obtain ⟨e₀, apart⟩ := other
  obtain ⟨x, inside, lies⟩ := calm.removes _ removes
  exact ⟨x, inside, lies _ (all ⟨base, e₀⟩ stands (List.suffix_refl _) apart)⟩

/-- No work of the other lies in a scope occurrence this one may end. -/
theorem Sep.unplaced (sep : Sep s p q) (calm : Calm program q e' s) {x : ScopeOccurrenceId} (inside : p.region s x) {place : Place} (places : e'.places place) : ¬ Above place.scope x :=
  (calm.places place places).elim (fun same => same ▸ (sep.clear x inside).1) ((sep.clear x inside).2 _)

theorem Sep.unreached (sep : Sep s p q) (calm : Calm program q e' s) {x base : ScopeOccurrenceId} (inside : p.region s x) (reaches : Reaches program s e' base) : ¬ Above x base ∧ ¬ Above base x := by
  obtain ⟨y, within, above⟩ := calm.reaches reaches
  exact ⟨fun no => (sep.clear' y within).2 x inside (List.IsSuffix.trans above no), fun no => (above_linear above no).elim ((sep.clear x inside).2 y within) ((sep.clear' y within).2 x inside)⟩

theorem Sep.outside (sep : Sep s p q) (calm : Calm program q e' s) {base : ScopeOccurrenceId} (reaches : Reaches program s e' base) : ¬ Above p.home base := fun no => by
  obtain ⟨y, within, above⟩ := calm.reaches reaches
  exact (sep.clear' y within).1 (List.IsSuffix.trans above no)

/-- **What the one goes on with is foreign to the other.** `homes` ties the record to the place. -/
theorem foreign_of (formed : WellFormed program s) (idle : s.issuing = .ofRoot .seed) (called : CalledOnce s) (a : Tells names program v p e F s) (b : Tells names program w q e' G s) (sep : Sep s p q)
    {id : OccurrenceId} {o : Occurrence} (ends : p.ends = true) (acts : p.acts = some id) (record : s.occurrenceMap[id]? = some o) (lies : ∀ base, Reaches program s e' base → ¬ Above id.scope base) : Stranger names program w s e' id o where
  formed := formed
  untabled := untabled_of formed idle b.unrun b.unseeded
  record := record
  idle no := sep.acts id acts (b.calm.acts _ no)
  quiet item stood at_ := by
    have free := a.waits item stood (at_ ▸ acts)
    refine ⟨fun spends => ?_, fun wakened => ?_⟩
    · cases spends with
      | takes _ uses => exact b.calm.uses _ uses
      | ends _ ends => exact b.calm.ends _ ends
      | resumes _ _ acts' => rw [free] at acts'; exact sep.acts id acts (at_ ▸ b.calm.acts _ acts')
      | hung attached => rw [free] at attached; cases attached
    · rcases wakened.written with ⟨_, _, _, writes⟩ | first
      · exact b.calm.writes _ writes
      · exact b.calm.sole _ first.sole
  unheld := a.unheld id ends acts
  outside := lies
  away y entry found owns place places := sep.unplaced b.calm (region_of formed acts found owns) places

/-- **Its region's variables are none the other tells of.** -/
theorem binding_foreign (formed : WellFormed program s) (idle : s.issuing = .ofRoot .seed) (b : Tells names program w q e' G s) (sep : Sep s p q) {x y : ScopeOccurrenceId} {name : String}
    (stands : y ∈ s.scopeMap) (inside : p.region s x) (above : Above y x) : ¬ Wrote names program w s e' (.binding y name) ∧ ¬ Read names program w s e' (.binding y name) := by
  have untabled := untabled_of formed idle b.unrun b.unseeded
  have own : ¬ Owns w (.binding y name) := fun own => by
    generalize at_ : Cell.binding y name = c at own
    cases own with
    | binding _ entered => cases at_; exact unentered formed untabled stands ⟨_, _, _, rfl, entered⟩
    | _ => cases at_
  have clears : ∀ {base}, Reaches program s e' base → ¬ Clears base s (.binding y name) := fun {base} reaches clears => by
    cases clears with
    | binding _ within _ =>
      obtain ⟨no, no'⟩ := sep.unreached b.calm inside reaches
      exact (above_linear above (above_of_below within)).elim no no'
  have ending : ∀ {id x'}, Ending s e' id x' → x' ≠ y := fun {id x'} ending same => by
    obtain ⟨entry, found, owns⟩ := ending.owned
    exact (sep.clear x inside).2 x' (region_of formed (b.calm.acts _ ending.acts) found owns) (same ▸ above)
  refine ⟨fun wrote => ?_, fun read => ?_⟩
  · generalize at_ : Cell.binding y name = c at wrote
    cases wrote with
    | own owned => exact own (at_ ▸ owned)
    | binding _ _ _ writes => exact b.calm.writes _ writes
    | solely solely _ _ => exact b.calm.sole _ solely.sole
    | acted _ at_c => cases at_c <;> cases at_
    | unhosted _ at_c => cases at_.trans at_c
    | taken _ _ at_c => cases at_c <;> cases at_
    | gone _ at_c => cases at_.trans at_c
    | removed reaches _ _ _ at_c => exact clears reaches (at_ ▸ at_c)
    | recorded _ at_c => cases at_
    | marked _ _ _ at_c => cases at_.trans at_c
    | closing closing at_c =>
      cases at_c with
      | binding => cases at_; exact ending closing.toEnding rfl
      | _ => cases at_
    | counting counting _ => exact b.calm.sole _ counting.sole
    | ended _ _ _ _ at_c => cases at_c <;> cases at_
    | _ => cases at_
  · generalize at_ : Cell.binding y name = c at read
    cases read with
    | own owned => exact own (at_ ▸ owned)
    | placed _ _ at_c => cases at_c <;> cases at_
    | binding places _ around _ => cases at_; exact sep.unplaced b.calm inside places (List.IsSuffix.trans above around)
    | solely solely _ => exact b.calm.sole _ solely.sole
    | rewritten _ _ _ writes => exact b.calm.writes _ writes
    | woken wakened _ =>
      rcases wakened.written with ⟨_, _, _, writes⟩ | first
      · exact b.calm.writes _ writes
      · exact b.calm.sole _ first.sole
    | acted _ at_c => cases at_c <;> cases at_
    | unhosting _ at_c => cases at_c <;> cases at_
    | known _ at_c => cases at_.trans at_c
    | released _ _ at_c => cases at_.trans at_c
    | held _ at_c => cases at_c <;> cases at_
    | gone _ at_c => cases at_.trans at_c
    | removing reaches _ _ _ _ at_c => exact clears reaches (at_ ▸ at_c)
    | named _ _ _ _ at_c => exact named_unbound (at_ ▸ at_c)
    | marked _ _ _ at_c => cases at_.trans at_c
    | ended _ _ _ _ at_c => cases at_c <;> cases at_
    | closing closing at_c =>
      cases at_c with
      | binding => cases at_; exact ending closing.toEnding rfl
      | _ => cases at_
    | counting counting _ => exact b.calm.sole _ counting.sole
    | leaving leaves _ at_c =>
      cases at_c with
      | binding => cases at_; exact ending leaves rfl
      | _ => cases at_
    | _ => cases at_

/-- An occurrence's own scope occurrences lie directly in the one it stands in. -/
theorem owner_around (formed : WellFormed program s) {x : ScopeOccurrenceId} {entry : ScopeOccurrence} {id : OccurrenceId} (found : s.scopeMap[x]? = some entry) (owns : entry.occurrence = some id) : Above x id.scope := by
  obtain ⟨_, segments⟩ := ScopeOccurrenceId.parent?_eq_some.mp (owned_parent formed found owns)
  exact ⟨[_], by rw [segments]; rfl⟩

/-- **What a unit leaves by, no other tells of.** The unit works where its occurrence stands (`seat`). -/
theorem extra_foreign (formed : WellFormed program s) (idle : s.issuing = .ofRoot .seed) (called : CalledOnce s) (a : Tells names program v p e F s) (b : Tells names program w q e' G s) (sep : Sep s p q)
    (seat : ∀ id, p.acts = some id → id.scope = p.home) {c : Cell} (extra : Extra p s c) : ¬ Wrote names program w s e' c ∧ ¬ Read names program w s e' c := by
  have outside : ∀ {id}, p.acts = some id → ∀ base, Reaches program s e' base → ¬ Above id.scope base := fun acts base reaches => seat _ acts ▸ sep.outside b.calm reaches
  cases extra with
  | gone ends acts record gone => exact (foreign_of formed idle called a b sep ends acts record (outside acts)).gone gone
  | @departed id o x c ends acts inside record departed =>
    obtain ⟨_, id', entry, acts', found, owns⟩ := region_stands formed inside
    cases acts.symm.trans acts'
    exact Foreign.departed { foreign_of formed idle called a b sep ends acts record (outside acts) with
      owned := ⟨entry, found, owns⟩, beyond := fun base reaches => (sep.unreached b.calm inside reaches).1, called } departed
  | binding _ stands inside above => exact binding_foreign formed idle b sep stands inside above

/-- Two units leave by nothing both. -/
theorem extras_apart (formed : WellFormed program s) (called : CalledOnce s) (sep : Sep s p q) {c : Cell} (one : Extra p s c) (two : Extra q s c) : False := by
  have hosts : ∀ {id id' o o'}, p.acts = some id → q.acts = some id' → s.occurrenceMap[id]? = some o → s.occurrenceMap[id']? = some o' → id ≠ id' ∧ key s o ≠ key s o' := fun {id id' o o'} acts acts' record record' =>
    have other : id ≠ id' := fun same => sep.acts id acts (same ▸ acts')
    ⟨other, fun same => other (Option.some.inj (((formed.refs (key s o) id).mpr ⟨o, record, rfl⟩).symm.trans ((formed.refs (key s o) id').mpr ⟨o', record', same.symm⟩)))⟩
  have regions : ∀ {x x'}, p.region s x → q.region s x' → x ≠ x' := fun inside inside' same => (sep.clear _ inside).2 _ inside' (same ▸ List.suffix_refl _)
  have both : ∀ {id id' o o' c}, p.acts = some id → q.acts = some id' → s.occurrenceMap[id]? = some o → s.occurrenceMap[id']? = some o' → Gone id o s c → Gone id' o' s c → False := fun {id id' o o' c} acts acts' record record' gone gone' => by
    obtain ⟨other, keys⟩ := hosts acts acts' record record'
    cases gone with
    | ref =>
      generalize at_ : Cell.ref (key s o) = c at gone'
      cases gone' with
      | ref => exact keys (Cell.ref.inj at_)
      | _ => cases at_
    | _ => cases gone'; exact other rfl
  have mixed : ∀ {id id' : OccurrenceId} {o o' : Occurrence} {x : ScopeOccurrenceId} {c : Cell}, Gone id o s c → Departed id' x o' s c → Gone id' o' s c := fun {_ _ _ _ _ _} gone departed => by
    cases departed with
    | gone gone => exact gone
    | _ => cases gone
  cases one with
  | gone _ acts record gone =>
    cases two with
    | gone _ acts' record' gone' => exact both acts acts' record record' gone gone'
    | departed _ acts' _ record' departed => exact both acts acts' record record' gone (mixed gone departed)
    | binding => cases gone
  | departed _ acts inside record departed =>
    cases two with
    | gone _ acts' record' gone' => exact both acts acts' record record' (mixed gone' departed) gone'
    | departed _ acts' inside' record' departed' =>
      cases departed with
      | gone gone => exact both acts acts' record record' gone (mixed gone departed')
      | calls => cases departed' with | gone gone' => cases gone' | calls => exact regions inside inside' rfl
      | scopeOrdinal lies => cases departed' with | gone gone' => cases gone' | scopeOrdinal lies' => exact regions inside inside' (lies.symm.trans lies')
      | occurrenceOrdinal lies => cases departed' with | gone gone' => cases gone' | occurrenceOrdinal lies' => exact regions inside inside' (lies.symm.trans lies')
      | left at_x named => cases departed' with | gone gone' => cases gone' | left at_y named' => exact regions inside inside' (called _ _ _ _ _ at_x at_y named named')
    | binding => cases departed with | gone gone => cases gone
  | binding _ stands inside above =>
    cases two with
    | gone _ _ _ gone => cases gone
    | departed _ _ _ _ departed => cases departed with | gone gone => cases gone
    | binding _ _ inside' above' => exact (above_linear above above').elim ((sep.clear' _ inside').2 _ inside) ((sep.clear _ inside).2 _ inside')

/-- What a unit tells beside its extras. -/
def rest (own : Own) (F : Foot) (s : State) : Foot := ⟨fun c => F.reads c ∧ ¬ Extra own s c, fun c => F.writes c ∧ ¬ Extra own s c⟩

theorem Tells.told (a : Tells names program v p e F s) : Told names program v s e (rest p F s) :=
  ⟨fun c written => (a.writes c written.1).resolve_left written.2, fun c read => (a.reads c read.1).resolve_left read.2⟩

theorem Tells.beside (a : Tells names program v p e F s) (b : Tells names program w q e' G s) (formed : WellFormed program s) (sep : Sep s p q) : Beside names program v s e' e (rest p F s) where
  stands place places := (a.calm.places place places).elim (fun same => same ▸ a.calm.homes) fun inside => (region_stands formed inside).1
  seat token found := by
    obtain ⟨place, places, same⟩ := a.calm.homed
    exact ⟨place, places, same.trans (a.seat token found).symm⟩
  named scope name stands reads := by
    rcases reads with read | written
    · obtain ⟨place, places, same⟩ := a.calm.homed
      exact .inl ⟨place, places, .inl (same ▸ (a.bindings scope name stands read.1).resolve_left read.2)⟩
    · exact (a.calm.writes _ written).elim
  seen p _ _ reads := (a.unscanned p reads.1).elim
  outside place places x _ reaches above _ _ := by
    rcases a.calm.places place places with same | inside
    · exact (sep.outside b.calm reaches (same ▸ above)).elim
    · exact ((sep.unreached b.calm inside reaches).1 above).elim
  rooted := a.calm.rooted

theorem Unrelated.symm (unrelated : Unrelated v w) : Unrelated w v :=
  ⟨unrelated.1.symm, fun index => ⟨(unrelated.2 index).2.2.1, (unrelated.2 index).2.2.2, (unrelated.2 index).1, (unrelated.2 index).2.1⟩⟩

/-- **Two units apart touch no cell the other writes**, one proof for every two kinds. -/
theorem tells_apart (formed : WellFormed program s) (idle : s.issuing = .ofRoot .seed) (called : CalledOnce s) (a : Tells names program v p e F s) (b : Tells names program w q e' G s) (sep : Sep s p q)
    (unrelated : Unrelated v w) (seat : ∀ id, p.acts = some id → id.scope = p.home) (seat' : ∀ id, q.acts = some id → id.scope = q.home) :
    (∀ c, F.writes c → c ≠ .running → ¬ G.reads c ∧ (¬ c.Scan → ¬ G.writes c)) ∧ ∀ c, G.writes c → c ≠ .running → ¬ F.reads c := by
  have mine := fun {c} => extra_foreign formed idle called a b sep seat (c := c)
  have theirs := fun {c} => extra_foreign formed idle called b a sep.symm seat' (c := c)
  have both := fun {c} => extras_apart formed called sep (c := c)
  have region : ∀ {v : UnitKey} {names p} {e : Effect} {F : Foot}, Tells names program v p e F s → ∀ {id x}, Vacates names program v s e id x → p.region s x := fun {_ _ _ _ _} a {id x} vacates => by
    obtain ⟨entry, found, owns⟩ := vacates.ending.owned
    exact region_of formed (a.calm.acts _ vacates.ending.acts) found owns
  obtain ⟨one, two⟩ := told_apart formed idle unrelated ⟨a.unrun, a.unseeded⟩ ⟨b.unrun, b.unseeded⟩ (own := e) (other := e')
    ⟨fun _ => ⟨fun no => a.calm.writes _ no.1, fun no => b.calm.writes _ no.1⟩, ⟨fun _ no => (a.calm.uses _ no).elim, fun _ no => (b.calm.uses _ no).elim⟩,
      fun removed place => ⟨fun ⟨removes, places, reached⟩ => by obtain ⟨x, inside, lies⟩ := a.calm.removes _ removes; exact sep.unplaced b.calm inside places (lies _ reached),
        fun ⟨removes, places, reached⟩ => by obtain ⟨x, inside, lies⟩ := b.calm.removes _ removes; exact sep.symm.unplaced a.calm inside places (lies _ reached)⟩⟩
    a.told b.told (fun _ => a.beside b formed sep) (fun _ => b.beside a formed sep.symm) (fun _ _ => called)
    ⟨fun _ no => (a.calm.uses _ no).elim, fun _ no => (b.calm.uses _ no).elim⟩ (fun id both => sep.acts id (a.calm.acts _ both.1) (b.calm.acts _ both.2))
    (fun x _ => ⟨fun no => (a.calm.sole x no).elim, fun no => (b.calm.sole x no).elim⟩)
    (fun _ _ vacates _ places => sep.unplaced b.calm (region a vacates) places) (fun _ _ vacates _ places => sep.symm.unplaced a.calm (region b vacates) places) a.calm.rooted b.calm.rooted
  refine ⟨fun c written own => ?_, fun c written own read => ?_⟩
  · by_cases extra : Extra p s c
    · exact ⟨fun read => (b.reads c read).elim (both extra) (mine extra).2, fun _ written' => (b.writes c written').elim (both extra) (mine extra).1⟩
    · have := one c ⟨written, extra⟩ own
      by_cases extra' : Extra q s c
      · exact absurd ((a.writes c written).resolve_left extra) (theirs extra').1
      · exact ⟨fun read => this.1 ⟨read, extra'⟩, fun keyed written' => this.2 keyed ⟨written', extra'⟩⟩
  · by_cases extra : Extra p s c
    · exact (b.writes c written).elim (both extra) (mine extra).1
    · by_cases extra' : Extra q s c
      · exact absurd ((a.reads c read).resolve_left extra) (theirs extra').2
      · exact two c ⟨written, extra'⟩ own ⟨read, extra⟩

end K5bGeneral
