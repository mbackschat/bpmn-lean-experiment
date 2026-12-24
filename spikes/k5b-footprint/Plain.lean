module

public import Carried
public import Offered
import all Kernel.State
import all Kernel.State.Items
import all Kernel.State.Wait

/-! # Spike (K5b, measurement 1 of the repricing): what a unit owes that touches nothing an earlier unit made

`Owes` lists what every unit owes so that what its hooks tell inside it is told at its start. Most of it speaks of removals, of occurrences
an earlier unit issued and of items the unit takes. A unit whose effect names none of these owes the rest alone (`Began`): that what it made
belongs to what it made, or lies where something stood. Most tokens and begins are such units: one that throws a Signal is, for its use takes nothing; a Terminate End, a
completion, a firing and an idle check are not. -/

@[expose] public section

namespace K5bPlain

open Kernel Kernel.Laws.State Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge K5bCarried

variable {names : ElementId → String → Prop} {program : Program} {v : UnitKey} {s t : State} {effect : Effect}

/-- The effect touches nothing an earlier unit made but by reading, writing names and waking conditions: the occurrences it goes on with it
issued itself. -/
structure Plain (v : UnitKey) (s : State) (effect : Effect) : Prop where
  acts : ∀ id, effect.acts id → Of v id.ordinal
  /-- Alone it works at most in a called instance its Call entered, never in an instance of a loop, whose scope occurrence belongs to nothing. -/
  sole : ∀ x, effect.sole x → ∃ entry id, s.scopeMap[x]? = some entry ∧ entry.occurrence = some id
  removes : ∀ removed, ¬ effect.removes removed
  takes : ∀ used, effect.uses used → used.takes = false

/-- Where the unit's work lies: in a scope occurrence it entered and that stands, or at a place of its effect that stood as it started. -/
def Seat (v : UnitKey) (s : State) (effect : Effect) (t : State) (x : ScopeOccurrenceId) : Prop :=
  Entered v x ∧ x ∈ t.scopeMap ∨ ∃ place, effect.places place ∧ place.scope ∈ s.scopeMap ∧ place.scope = x

/-- **What a plain unit made belongs to what it made**, and what it did not make of the compensation records, the loops and the held
occurrences stands as it was. -/
structure Began (names : ElementId → String → Prop) (program : Program) (v : UnitKey) (s : State) (effect : Effect) (t : State) : Prop where
  tends : ∀ (key : ItemKey) i, t.openItems[key]? = some i → Of v key.ordinal →
    Of v key.occurrence.ordinal ∧ Of v (i.attachedTo.getD key.occurrence).ordinal ∧ Seat v s effect t key.occurrence.scope
  nested : ∀ x, x ∈ t.scopeMap → Entered v x → ∀ parent, x.parent? = some parent → Seat v s effect t parent
  /-- Where it works, something stood as it started, or it entered the scope occurrence. -/
  seats : ∀ place, effect.places place → place.scope ∈ t.scopeMap → Seat v s effect t place.scope
  /-- What it entered it entered for an occurrence that lies so too. -/
  hosted : ∀ (x : ScopeOccurrenceId) entry id o, t.scopeMap[x]? = some entry → Entered v x → entry.occurrence = some id → t.occurrenceMap[id]? = some o → Seat v s effect t o.scope
  owner : ∀ (x : ScopeOccurrenceId) entry id, t.scopeMap[x]? = some entry → Entered v x → entry.occurrence = some id → Of v id.ordinal
  /-- A record keeps its public key. -/
  keyed : ∀ (id : OccurrenceId) o, t.occurrenceMap[id]? = some o → (Of v id.ordinal ∧ Of v (key t o).activation) ∨ ∃ before, s.occurrenceMap[id]? = some before ∧ key t o = key s before
  /-- An item it opened whose element has a condition is that condition's. -/
  woken : ∀ i, Of v i.id.ordinal → Wakened names program t effect i → i.kind.view.conditional.isSome = true
  retained : ∀ (issue : Issue) (r : Compensable), t.slots.compensation.retained[issue]? = some r → Of v issue ∨ s.slots.compensation.retained[issue]? = some r
  body : ∀ (id : OccurrenceId) (run : MultiInstanceRecord), t.slots.multiInstanceMap[id]? = some run → Of v id.ordinal ∨ ∃ run', s.slots.multiInstanceMap[id]? = some run' ∧ run'.scope = run.scope
  held : ∀ (id : OccurrenceId) entry, t.slots.heldMap[id]? = some entry → Releases program t effect id → ∃ entry', s.slots.heldMap[id]? = some entry'
  runless : t.slots.compensation.runMap = ∅ ∧ ∀ x, s.slots.compensation.holders.getD x ∅ = ∅

/-- No scope occurrence that stands is one a unit entered that has issued nothing. -/
theorem unentered (formed : WellFormed program s) (untabled : Untabled v s) {x : ScopeOccurrenceId} (stands : x ∈ s.scopeMap) : ¬ Entered v x := by
  rintro ⟨_, _, _, rfl, own⟩; exact above_untabled formed untabled stands (List.suffix_refl _) own

/-- What an item of the start hangs on or waits for no unit issues that has issued nothing. -/
theorem hosted_untabled (formed : WellFormed program s) (untabled : Untabled v s) {key : ItemKey} {i : OpenItem} (found : s.openItems[key]? = some i) :
    ¬ Of v (i.attachedTo.getD i.id.occurrence).ordinal := fun own => by
  cases hangs : i.attachedTo with
  | none => rw [hangs] at own; exact waited_untabled formed untabled found own
  | some host =>
    rw [hangs] at own
    obtain ⟨o, inside, same, _⟩ := formed.owned.attachments _ (mem_itemList.mpr ⟨_, found⟩) _ hangs
    obtain ⟨_, there⟩ := mem_occurrenceList.mp inside
    exact record_untabled formed untabled there (by rw [← formed.distinct.occurrencesKeyed _ _ there, same]; exact own)

theorem Plain.spends (plain : Plain v s effect) {i : OpenItem} (spends : Spends names program effect i) : Of v (i.attachedTo.getD i.id.occurrence).ordinal := by
  rcases spends with ⟨_, uses⟩ | ⟨_, _, acts, _⟩ | ⟨_, _, acts⟩ | ⟨hangs, _, _, _, acts⟩
  · cases plain.takes _ uses
  · exact plain.acts _ acts
  · exact plain.acts _ acts
  · rw [hangs]; exact plain.acts _ acts

/-- It ends nothing that stood as it started. -/
theorem Plain.unspent (plain : Plain v s effect) (formed : WellFormed program s) (untabled : Untabled v s) {key : ItemKey} {i : OpenItem} (found : s.openItems[key]? = some i) :
    ¬ Spends names program effect i := fun spends => hosted_untabled formed untabled found (plain.spends spends)

/-- It goes on with nothing that stood. -/
theorem Plain.unacted (plain : Plain v s effect) (formed : WellFormed program s) (untabled : Untabled v s) {id : OccurrenceId} (stands : ∃ o, s.occurrenceMap[id]? = some o) :
    ¬ effect.acts id := fun acts => by
  obtain ⟨_, stands⟩ := stands
  rw [of_new formed untabled (plain.acts _ acts)] at stands; cases stands

/-- Where it works alone it did so from the start. -/
theorem Plain.solely (plain : Plain v s effect) {x : ScopeOccurrenceId} (alone : Solely t effect x) : Solely s effect x :=
  let ⟨_, _, here, _⟩ := plain.sole _ alone.sole
  ⟨alone.sole, Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [here]; rfl), alone.placed⟩

theorem Plain.unreached (plain : Plain v s effect) {u : State} {base : ScopeOccurrenceId} : ¬ Reaches program u effect base :=
  fun ⟨_, _, _, _, removes, _⟩ => plain.removes _ removes

/-- All that lies around a seat was entered by the unit or lies around its work. -/
theorem Began.around (began : Began names program v s effect t) {y : ScopeOccurrenceId} : ∀ (n : Nat) (x : ScopeOccurrenceId), x.segments.length = n → Seat v s effect t x → Above x y →
    Around' v s effect y := by
  intro n
  induction n with
  | zero =>
    rintro x len (⟨⟨parent, name, issue, rfl, _⟩, _⟩ | ⟨place, places, stood, rfl⟩) above
    · simp at len
    · exact .inr ⟨place, places, stood, above⟩
  | succ n more =>
    rintro x len (⟨entered, stands⟩ | ⟨place, places, stood, rfl⟩) above
    · by_cases same : y = x
      · exact .inl (same ▸ entered)
      · obtain ⟨parent, name, issue, rfl, own⟩ := entered
        have up : (parent.child name issue).parent? = some parent := ScopeOccurrenceId.parent?_eq_some.mpr ⟨_, rfl⟩
        have within : Above parent y := (List.suffix_cons_iff.mp above).resolve_left fun segments => same (by
          obtain ⟨path, spine, ok⟩ := y; cases segments; subst ok
          exact ScopeOccurrenceId.mk.injEq .. ▸ ⟨rfl, ((parent.child name issue).spineOk).symm⟩)
        exact more parent (Nat.succ.inj len) (began.nested _ stands ⟨parent, name, issue, rfl, own⟩ _ up) within
    · exact .inr ⟨place, places, stood, above⟩

/-- A scope occurrence that belongs to what the unit goes on with is one it entered. -/
theorem entered (carried : Carried names program v s effect t) (formed : WellFormed program s) (untabled : Untabled v s) (plain : Plain v s effect) {id : OccurrenceId} {x : ScopeOccurrenceId}
    (ending : Ending t effect id x) : Entered v x := by
  obtain ⟨entry, found, owner⟩ := ending.owned
  refine (carried.scope _ _ found).resolve_left fun here => ?_
  obtain ⟨o, inside, same, _⟩ := formed.owned.scopeOwners _ (by rw [scopes_eq]; exact mem_scopeList.mpr ⟨_, here⟩) _ owner
  obtain ⟨_, there⟩ := mem_occurrenceList.mp inside
  rw [(formed.distinct.occurrencesKeyed _ _ there).symm.trans same, of_new formed untabled (plain.acts _ ending.acts)] at there; cases there

/-- **A plain unit owes no more.** -/
theorem Began.owes (plain : Plain v s effect) (began : Began names program v s effect t) (carried : Carried names program v s effect t) (formed : WellFormed program s)
    (untabled : Untabled v s) : Owes names program v s effect t where
  acting _ acting := .inl (plain.acts _ acting.acts)
  takes i o takes := by
    have hosts := plain.spends takes.spends
    have own : Of v i.id.ordinal := (carried.item _ _ takes.stands).2.resolve_right (by
      rintro ⟨before, stood, like⟩
      obtain ⟨ids, _, site⟩ := Owes.gone_like like
      have host : before.attachedTo = i.attachedTo := congrArg ItemSite.host? site
      exact hosted_untabled formed untabled stood (by rw [host, ids]; exact hosts))
    have waits := (began.tends _ _ takes.stands own).1
    refine .inl ⟨own, waits, ((began.keyed _ _ takes.record).resolve_right ?_).2⟩
    rintro ⟨before, stood, _⟩
    rw [of_new formed untabled waits] at stood; cases stood
  hung key i found own := .inl (began.tends key i found own).2.1
  waits key i found own := .inl (began.tends key i found own).1
  entered x entry id found entered owner := .inl (began.owner x entry id found entered owner)
  home key i y found own above := began.around _ _ rfl (began.tends key i found own).2.2 above
  seats _ places stands _ above := began.around _ _ rfl (began.seats _ places stands) above
  hosted _ _ _ _ _ found entered owner owned above := began.around _ _ rfl (began.hosted _ _ _ _ found entered owner owned) above
  reaches _ reaches := absurd reaches plain.unreached
  ends _ reaches := absurd reaches plain.unreached
  closing _ _ closing := .inl (entered carried formed untabled plain closing.toEnding)
  counting body x counting := by
    obtain ⟨entry, id, here, owner⟩ := plain.sole _ counting.sole
    obtain ⟨entry', found, bare⟩ := counting.bare
    rcases carried.scope _ _ found with there | entered
    · rw [here] at there; cases there; rw [owner] at bare; cases bare
    · exact absurd entered (unentered formed untabled (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [here]; rfl)))
  ending _ _ ending := .inl (entered carried formed untabled plain ending)
  ran _ _ ending := absurd ending.acts (plain.unacted formed untabled ending.stands)
  woken := began.woken
  everything _ removes := absurd removes (plain.removes _)
  retained issue r found := (began.retained issue r found).imp_right fun same => ⟨r, same, .inl rfl⟩
  body id run found := (began.body id run found).imp_left .inl
  bare x alone bare := ⟨plain.solely alone, fun key i found within => by
    rcases carried.gone _ _ found with ⟨now, stands⟩ | ended | ⟨_, reaches, _⟩
    · exact bare key now stands within
    · exact absurd ended.spends (plain.unspent formed untabled found)
    · exact absurd reaches plain.unreached⟩
  solely _ alone := plain.solely alone
  runless := began.runless
  releases id entry found releases := by
    obtain ⟨entry', stood⟩ := began.held id entry found releases
    refine ⟨entry', stood, releases.placed, releases.written, fun key i there at_ => ?_⟩
    rcases carried.gone _ _ there with ⟨now, stands⟩ | ended | ⟨_, reaches, _⟩
    · exact releases.free _ _ stands at_
    · exact plain.unspent formed untabled there ended.spends
    · exact plain.unreached reaches
  clears _ _ reaches := absurd reaches plain.unreached

/-- **What a plain unit changes at a cell that is no scan** is its own, a name it writes, or what a condition it wakes read last. -/
theorem Plain.wrote (plain : Plain v s effect) (formed : WellFormed program s) (untabled : Untabled v s) {c : Cell} (told : Wrote names program v s effect c) (keyed : ¬ c.Scan) :
    Owns v c ∨ (∃ scope name, c = .binding scope name) ∨ ∃ item : OpenItem, Wakened names program s effect item ∧ c = .item item.id := by
  cases told with
  | own owned => exact .inl owned
  | binding => exact .inr (.inl ⟨_, _, rfl⟩)
  | solely _ _ at_ => obtain ⟨_, rfl⟩ := at_; exact .inr (.inl ⟨_, _, rfl⟩)
  | acted acting => exact absurd acting.acts (plain.unacted formed untabled acting.stands)
  | unhosted ends =>
    rcases ends.known with ⟨acts, _⟩ | ⟨_, _, found, hangs⟩
    · exact absurd acts (plain.unacted formed untabled ends.stands)
    · exact absurd (ends.takes _ _ found hangs) (plain.unspent formed untabled found)
  | opened | stood | holding | closed | rescanned => exact absurd trivial keyed
  | taken takes => exact absurd takes.spends (plain.unspent formed untabled takes.stands)
  | gone ended => exact absurd ended.spends (plain.unspent formed untabled ended.stands)
  | removed reaches => exact absurd reaches plain.unreached
  | recorded wakes at_ => exact .inr (.inr ⟨_, wakes, by rw [at_]⟩)
  | marked reaches => exact absurd reaches plain.unreached
  | closing closing => exact absurd closing.acts (plain.unacted formed untabled closing.stands)
  | counting counting =>
    obtain ⟨entry, id, here, owner⟩ := plain.sole _ counting.sole
    obtain ⟨entry', found, bare⟩ := counting.bare
    rw [here] at found; cases found; rw [owner] at bare; cases bare
  | ended removes => exact absurd removes (plain.removes _)

/-- What stands of the unit so far, said of what it made and of the items: all that the cells it changed do not say. -/
structure Made (names : ElementId → String → Prop) (program : Program) (v : UnitKey) (s : State) (effect : Effect) (t : State) : Prop where
  item : ∀ (key : ItemKey) i, t.openItems[key]? = some i → i.id = key ∧ (Of v key.ordinal ∨ ∃ before : OpenItem, s.openItems[key]? = some before ∧ Like before i)
  kept : ∀ (key : ItemKey) i, s.openItems[key]? = some i → ∃ now, t.openItems[key]? = some now
  keyed : ∀ (id : OccurrenceId) o, t.occurrenceMap[id]? = some o → (Of v id.ordinal ∧ Of v (key t o).activation) ∨ ∃ before, s.occurrenceMap[id]? = some before ∧ key t o = key s before
  tends : ∀ (key : ItemKey) i, t.openItems[key]? = some i → Of v key.ordinal →
    Of v key.occurrence.ordinal ∧ Of v (i.attachedTo.getD key.occurrence).ordinal ∧ Seat v s effect t key.occurrence.scope
  nested : ∀ x, x ∈ t.scopeMap → Entered v x → ∀ parent, x.parent? = some parent → Seat v s effect t parent
  /-- Where it works, something stood as it started, or it entered the scope occurrence. -/
  seats : ∀ place, effect.places place → place.scope ∈ t.scopeMap → Seat v s effect t place.scope
  /-- What it entered it entered for an occurrence that lies so too. -/
  hosted : ∀ (x : ScopeOccurrenceId) entry id o, t.scopeMap[x]? = some entry → Entered v x → entry.occurrence = some id → t.occurrenceMap[id]? = some o → Seat v s effect t o.scope
  owner : ∀ (x : ScopeOccurrenceId) entry id, t.scopeMap[x]? = some entry → Entered v x → entry.occurrence = some id → Of v id.ordinal
  woken : ∀ i, Of v i.id.ordinal → Wakened names program t effect i → i.kind.view.conditional.isSome = true
  /-- No write of the unit releases an occurrence it holds itself. -/
  holds : ∀ (id : OccurrenceId) entry, t.slots.heldMap[id]? = some entry → Of v id.ordinal → ¬ Releases program t effect id
  runless : t.slots.compensation.runMap = ∅ ∧ ∀ x, s.slots.compensation.holders.getD x ∅ = ∅

variable (plain : Plain v s effect) (formed : WellFormed program s) (untabled : Untabled v s) (told : ∀ c, ¬ c.Agree s t → Wrote names program v s effect c)
include plain formed untabled told

/-- A cell that neither names a binding, an item nor a scan is as it was, or the unit's own. -/
theorem Plain.same {c : Cell} (keyed : ¬ c.Scan) (unbound : ∀ scope name, c ≠ .binding scope name) (unlisted : ∀ key, c ≠ .item key) : c.Agree s t ∨ Owns v c :=
  (Classical.em (c.Agree s t)).imp id fun changed => (plain.wrote formed untabled (told _ changed) keyed).resolve_right (by
    rintro (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩)
    · exact unbound _ _ rfl
    · exact unlisted _ rfl)

theorem Made.carried (made : Made names program v s effect t) : Carried names program v s effect t where
  told := told
  scope x entry found := by
    rcases plain.same formed untabled told (c := .scope x) (fun h => h) (fun _ _ h => by cases h) (fun _ h => by cases h) with same | own
    · exact .inl ((Eq.symm same).trans found)
    · cases own with | scope own => exact .inr ⟨_, _, _, rfl, own⟩
  record id o found := by
    rcases plain.same formed untabled told (c := .record id) (fun h => h) (fun _ _ h => by cases h) (fun _ h => by cases h) with same | own
    · exact .inl ⟨o, (Eq.symm same).trans found, rfl⟩
    · cases own with | record own => exact .inr own
  item := made.item
  gone key i found := .inl (made.kept key i found)

theorem Made.began (made : Made names program v s effect t) : Began names program v s effect t where
  tends := made.tends
  nested := made.nested
  seats := made.seats
  hosted := made.hosted
  keyed := made.keyed
  owner := made.owner
  woken := made.woken
  retained issue r found := by
    rcases plain.same formed untabled told (c := .retained issue) (fun h => h) (fun _ _ h => by cases h) (fun _ h => by cases h) with same | own
    · exact .inr ((Eq.symm same).trans found)
    · cases own with | retained own => exact .inl own
  body id run found := by
    rcases plain.same formed untabled told (c := .body id) (fun h => h) (fun _ _ h => by cases h) (fun _ h => by cases h) with same | own
    · exact .inr ⟨run, (Eq.symm same).trans found, rfl⟩
    · cases own with | body own => exact .inl own
  held id entry found releases := by
    rcases plain.same formed untabled told (c := .held id) (fun h => h) (fun _ _ h => by cases h) (fun _ h => by cases h) with same | own
    · exact ⟨entry, (Eq.symm same).trans found⟩
    · cases own with | held own => exact absurd releases (made.holds _ _ found own)
  runless := made.runless

/-- **Such a unit's start is among them**: the facts can be met. -/
theorem Made.start (formed : WellFormed program s) (untabled : Untabled v s) (runless : s.slots.compensation.runMap = ∅ ∧ ∀ x, s.slots.compensation.holders.getD x ∅ = ∅) :
    Made names program v s effect s where
  item key i found := ⟨formed.distinct.items _ _ found, .inr ⟨i, found, .inl rfl⟩⟩
  kept key i found := ⟨i, found⟩
  keyed id o found := .inr ⟨o, found, rfl⟩
  tends key i found own := absurd own (item_old formed untabled found)
  nested x stands entered := absurd entered (unentered formed untabled stands)
  seats place places stands := .inr ⟨place, places, stands, rfl⟩
  hosted x entry id o found entered := absurd entered (unentered formed untabled (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [found]; rfl)))
  owner x entry id found entered := absurd entered (unentered formed untabled (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [found]; rfl)))
  woken i own wakes := absurd own (item_old formed untabled wakes.stands)
  holds id entry found own := by rw [unissued_held formed untabled own] at found; cases found
  runless := runless

include plain formed untabled told in
/-- What a hook tells of the state it runs in it tells of the state the unit starts from, whether it succeeds or fails. -/
theorem Made.tells {F : Kernel.Proofs.Concurrency.Equal.Footprint} (made : Made names program v s effect t) (issuing : t.issuing = v) (idle : s.issuing = .ofRoot .seed)
    (tells : Told names program v t effect F) : Told names program v s effect F := by
  have carried := made.carried plain formed untabled told
  have owes := (made.began plain formed untabled told).owes plain carried formed untabled
  exact ⟨fun c written => owes.wrote carried formed untabled issuing idle (tells.writes c written), fun c read => owes.read carried formed untabled (tells.reads c read)⟩

/-- **One more hook of a plain unit.** Where the unit stands at `t`, a hook that tells what it does there tells it at the unit's start, for what it
reads and for all the unit has written once it ran. Nothing of the hook is asked again. -/
theorem Made.next {α : Type} {Holds : State → Prop} {f : State → Except Failure (State × α)} {F : Kernel.Proofs.Concurrency.Equal.Footprint} {t' : State} {a : α}
    (made : Made names program v s effect t) (issuing : t.issuing = v) (idle : s.issuing = .ofRoot .seed)
    (holds : Holds t) (runs : K5bOffered.Runs Holds f F t) (tells : Told names program v t effect F) (ran : f t = .ok (t', a)) :
    Told names program v s effect F ∧ ∀ c, ¬ c.Agree s t' → Wrote names program v s effect c := by
  have back := made.tells plain formed untabled told issuing idle tells
  refine ⟨back, fun c changed => ?_⟩
  by_cases written : F.writes c
  · exact back.writes c written
  · obtain ⟨_, _, cells⟩ := runs.located t holds (fun c _ => .refl c t) t' a ran
    exact told c fun before => changed (before.trans ((cells c).2 written).1)

/-! ## What needs no proof hook by hook

What a unit wrote so far is told of cell by cell, and the indexes of a well-formed state hold every item and scope occurrence under what it
hangs on or belongs to. So whatever the unit made shows in a cell that only its own may have changed: most of `Made` follows, for every hook at
once, and a hook owes `Seated` alone. -/

/-- What the cells do not say of a plain unit: where the occurrences it issued lie, and what it writes of what it reads itself. -/
structure Seated (names : ElementId → String → Prop) (program : Program) (v : UnitKey) (s : State) (effect : Effect) (t : State) : Prop where
  record : ∀ (id : OccurrenceId) o, t.occurrenceMap[id]? = some o → Of v id.ordinal → Seat v s effect t id.scope
  /-- An instance's scope occurrence belongs to no occurrence. -/
  inner : ∀ (x : ScopeOccurrenceId) entry, t.scopeMap[x]? = some entry → entry.occurrence = none → Entered v x → ∀ parent, x.parent? = some parent → Seat v s effect t parent
  /-- It takes no wait, and rewrites none but a condition's. -/
  kept : ∀ (key : ItemKey) i, s.openItems[key]? = some i → ∃ now, t.openItems[key]? = some now ∧ (now = i ∨ i.kind.view.conditional.isSome = true)
  woken : ∀ i, Of v i.id.ordinal → Wakened names program t effect i → i.kind.view.conditional.isSome = true
  holds : ∀ (id : OccurrenceId) entry, t.slots.heldMap[id]? = some entry → Of v id.ordinal → ¬ Releases program t effect id

/-- An item that did not stand so as the unit started waits for an occurrence of the unit, or the unit evaluated it. -/
theorem Plain.opened {key : ItemKey} {i : OpenItem} (found : t.openItems[key]? = some i) (keyed : i.id = key) (new : s.openItems[key]? ≠ some i) :
    Of v i.id.occurrence.ordinal ∨ ∃ before kind, Wakened names program s effect before ∧ kind.view.conditional.isSome = true ∧ i = { before with kind } := by
  classical
  have fresh : ∀ {key' : ItemKey} {other : OpenItem}, s.openItems[key']? = some other → other ≠ i := fun there same => by
    have := formed.distinct.items _ _ there
    subst same
    exact new (by rw [← keyed, this]; exact there)
  have wrote := told (.itemsWhere fun other => decide (other = i)) fun agree => by
    have := congrArg (·[key]?) agree
    simp only [Std.ExtTreeMap.getElem?_filter, found] at this
    cases there : s.openItems[key]? with
    | none => rw [there] at this; simp at this
    | some other => rw [there] at this; simp [Option.filter, fresh there] at this
  generalize is : Cell.itemsWhere (fun other => decide (other = i)) = c at wrote
  cases wrote with
  | own owned => subst is; cases owned
  | opened mine _ _ _ there =>
    cases is; cases of_decide_eq_true there
    exact .inl (mine.resolve_right fun acting => plain.unacted formed untabled acting.stands acting.acts)
  | stood own _ there => cases is; cases of_decide_eq_true there; exact .inl own
  | closed ended there => cases is; exact absurd (of_decide_eq_true there) (fresh ended.stands)
  | rescanned wakes conditional there => cases is; exact .inr ⟨_, _, wakes, conditional, (of_decide_eq_true there).symm⟩
  | removed reaches => exact absurd reaches plain.unreached
  | acted _ acted => subst is; cases acted
  | taken _ scan _ => subst is; exact absurd trivial scan
  | closing _ closed => subst is; cases closed
  | counting _ counted => subst is; cases counted
  | solely _ _ at_ => obtain ⟨_, at_⟩ := at_; subst is; cases at_
  | marked _ _ _ at_ => subst is; cases at_
  | unhosted _ at_ => subst is; cases at_
  | gone _ at_ => subst is; cases at_
  | ended _ _ _ _ final => subst is; cases final
  | _ => cases is

/-- What stood where the unit started has the key it had. -/
theorem Plain.named {id : OccurrenceId} {o : Occurrence} (stood : s.occurrenceMap[id]? = some o) : key t o = key s o := by
  have named := plain.same formed untabled told (c := .instanceId) (fun h => h) (fun _ _ h => by cases h) (fun _ h => by cases h)
  have stands := scopeMap_of_ids formed.distinct (formed.owned.occurrenceScopes o (mem_occurrenceList.mpr ⟨_, stood⟩))
  simp only [key]
  rw [instanceOf_seen (s := s) (fun c chain => ?_) (named.resolve_right fun own => by cases own)]
  cases chain with
  | scope above =>
    refine (plain.same formed untabled told (c := .scope _) (fun h => h) (fun _ _ h => by cases h) (fun _ h => by cases h)).resolve_right fun own => ?_
    cases own with | scope own => exact above_untabled formed untabled stands above own

/-- **All of `Made` but `Seated` follows from what the unit told.** -/
theorem Plain.made (formed' : WellFormed program t) (runless : s.slots.compensation.runMap = ∅ ∧ ∀ x, s.slots.compensation.holders.getD x ∅ = ∅)
    (seated : Seated names program v s effect t) : Made names program v s effect t := by
  have scope : ∀ x entry, t.scopeMap[x]? = some entry → s.scopeMap[x]? = some entry ∨ Entered v x := fun x entry found => by
    rcases plain.same formed untabled told (c := .scope x) (fun h => h) (fun _ _ h => by cases h) (fun _ h => by cases h) with same | own
    · exact .inl ((Eq.symm same).trans found)
    · cases own with | scope own => exact .inr ⟨_, _, _, rfl, own⟩
  have waits : ∀ (key : ItemKey) i, t.openItems[key]? = some i → Of v key.ordinal → Of v key.occurrence.ordinal := fun key i found own => by
    obtain rfl := formed'.distinct.items _ _ found
    rcases plain.opened formed untabled told found rfl (fun there => item_old formed untabled there own) with own | ⟨before, kind, wakes, _, rfl⟩
    · exact own
    · exact absurd own (item_old formed untabled wakes.stands)
  have housed : ∀ (id : OccurrenceId) o, t.occurrenceMap[id]? = some o → o.id = id ∧ id.scope = o.scope := fun id o found => by
    have ids := formed'.distinct.occurrencesKeyed _ _ found
    exact ⟨ids, ids ▸ formed'.owned.occurrenceKeys o (mem_occurrenceList.mpr ⟨_, found⟩)⟩
  have owner : ∀ (x : ScopeOccurrenceId) entry id, t.scopeMap[x]? = some entry → Entered v x → entry.occurrence = some id → Of v id.ordinal :=
    fun x entry id found entered owned => by
      have now : x ∈ t.owners.getD id ∅ := (formed'.owners.members id x).mpr (by simp [ownerIn, found, owned])
      refine (plain.same formed untabled told (c := .owners id) (fun h => h) (fun _ _ h => by cases h) (fun _ h => by cases h)).elim (fun same => ?_)
        fun own => by cases own with | owners own => exact own
      rw [Std.ExtTreeMap.getD_eq_getD_getElem?, show t.owners[id]? = s.owners[id]? from same, ← Std.ExtTreeMap.getD_eq_getD_getElem?] at now
      have there := (formed.owners.members id x).mp now
      unfold ownerIn at there
      cases here : s.scopeMap[x]? with
      | none => rw [here] at there; cases there
      | some _ => exact absurd entered (unentered formed untabled (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [here]; rfl)))
  have hosted : ∀ (x : ScopeOccurrenceId) entry id o, t.scopeMap[x]? = some entry → Entered v x → entry.occurrence = some id → t.occurrenceMap[id]? = some o → Seat v s effect t o.scope :=
    fun x entry id o found entered owned there => (housed _ _ there).2 ▸ seated.record id o there (owner x entry id found entered owned)
  refine { item := fun key i found => ?_, kept := fun key i found => (seated.kept key i found).imp fun _ => And.left, keyed := fun id o found => ?_, tends := fun key i found own => ⟨waits key i found own, ?_, ?_⟩,
           nested := fun x stands entered parent up => ?_, seats := fun place places stands => ?_, hosted, owner, woken := seated.woken, holds := seated.holds, runless := ⟨?_, runless.2⟩ }
  · have keyed := formed'.distinct.items _ _ found
    refine ⟨keyed, ?_⟩
    by_cases own : Of v key.ordinal
    · exact .inl own
    · refine .inr ?_
      cases here : s.openItems[key]? with
      | none =>
        rcases plain.wrote formed untabled (told (.item key) fun same => by rw [show t.openItems[key]? = s.openItems[key]? from same, here] at found; cases found) (fun h => h) with mine | ⟨_, _, no⟩ | ⟨before, wakes, at_⟩
        · cases mine with | item mine => exact absurd mine own
        · cases no
        · cases at_; rw [wakes.stands] at here; cases here
      | some before =>
        obtain ⟨now, there, kept⟩ := seated.kept key before here
        rw [found] at there; cases there
        refine ⟨before, rfl, ?_⟩
        rcases kept with rfl | conditional
        · exact .inl rfl
        · by_cases new : s.openItems[key]? = some i
          · rw [here] at new; cases new; exact .inl rfl
          · rcases plain.opened formed untabled told found keyed new with mine | ⟨old, kind, wakes, reads, rfl⟩
            · rw [keyed, ← formed.distinct.items _ _ here] at mine
              exact absurd mine (waited_untabled formed untabled here)
            · have there := wakes.stands
              rw [show old.id = key from keyed, here] at there; cases there
              exact .inr ⟨conditional, reads, rfl⟩
  · by_cases own : Of v id.ordinal
    · refine .inl ⟨own, ?_⟩
      have now := (formed'.refs (key t o) id).mpr ⟨o, found, rfl⟩
      refine (plain.same formed untabled told (c := .ref (key t o)) (fun h => h) (fun _ _ h => by cases h) (fun _ h => by cases h)).elim (fun same => ?_)
        fun own => by cases own with | ref own => exact own
      obtain ⟨_, there, _⟩ := (formed.refs (key t o) id).mp ((Eq.symm same).trans now)
      exact absurd own (record_untabled formed untabled there)
    · have here : s.occurrenceMap[id]? = some o := by
        rcases plain.same formed untabled told (c := .record id) (fun h => h) (fun _ _ h => by cases h) (fun _ h => by cases h) with same | mine
        · exact (Eq.symm same).trans found
        · cases mine with | record mine => exact absurd mine own
      exact .inr ⟨o, here, plain.named formed untabled told here⟩
  · cases hangs : i.attachedTo with
    | none => exact waits key i found own
    | some host =>
      have now : key ∈ t.attached.getD host ∅ := (formed'.attached.members host key).mpr (by simp [namedIn, found, hangs])
      refine (plain.same formed untabled told (c := .attached host) (fun h => h) (fun _ _ h => by cases h) (fun _ h => by cases h)).elim (fun same => ?_)
        fun own => by cases own with | attached own => exact own
      rw [Std.ExtTreeMap.getD_eq_getD_getElem?, show t.attached[host]? = s.attached[host]? from same, ← Std.ExtTreeMap.getD_eq_getD_getElem?] at now
      have there := (formed.attached.members host key).mp now
      unfold namedIn at there
      cases here : s.openItems[key]? with
      | none => rw [here] at there; cases there
      | some _ => exact absurd own (item_old formed untabled here)
  · obtain rfl := formed'.distinct.items _ _ found
    obtain ⟨_, there⟩ := waits_at formed' found
    exact seated.record _ _ there (waits _ i found own)
  · obtain ⟨entry, found⟩ := Option.isSome_iff_exists.mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp stands)
    cases owned : entry.occurrence with
    | none => exact seated.inner x entry found owned entered parent up
    | some id =>
      have member : entry ∈ t.scopes := by rw [scopes_eq]; exact mem_scopeList.mpr ⟨_, found⟩
      obtain ⟨o, inside, same, _⟩ := formed'.owned.scopeOwners _ member _ owned
      obtain ⟨_, there⟩ := mem_occurrenceList.mp inside
      have below := formed'.ownedBelow _ member o inside (by rw [owned, same])
      have ids := formed'.distinct.occurrencesKeyed _ _ there
      have at_ : parent = o.scope := by
        have xs := formed'.distinct.scopesKeyed _ _ found
        rw [ScopeOccurrence.parent_eq, xs, up] at below; exact Option.some.inj below
      exact at_ ▸ hosted x entry id o found entered owned (by rw [← same, ids]; exact there)
  · obtain ⟨entry, found⟩ := Option.isSome_iff_exists.mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp stands)
    rcases scope _ _ found with here | entered
    · exact .inr ⟨place, places, Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [here]; rfl), rfl⟩
    · exact .inl ⟨entered, stands⟩
  · refine Std.ExtTreeMap.ext_getElem? fun key => ?_
    rw [← runless.1]
    exact (plain.same formed untabled told (c := .run key) (fun h => h) (fun _ _ h => by cases h) (fun _ h => by cases h)).resolve_right fun own => by cases own

end K5bPlain

#print axioms K5bPlain.Began.owes
#print axioms K5bPlain.Made.next

#print axioms K5bPlain.Plain.made
