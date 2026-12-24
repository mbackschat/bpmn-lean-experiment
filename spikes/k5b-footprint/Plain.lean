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

/-- **One more hook of a plain unit.** Where the unit stands at `t`, a hook that tells what it does there tells it at the unit's start, for what it
reads and for all the unit has written once it ran. Nothing of the hook is asked again. -/
theorem Made.next {α : Type} {Holds : State → Prop} {f : State → Except Failure (State × α)} {F : Kernel.Proofs.Concurrency.Equal.Footprint} {t' : State} {a : α}
    (made : Made names program v s effect t) (issuing : t.issuing = v) (idle : s.issuing = .ofRoot .seed)
    (holds : Holds t) (runs : K5bOffered.Runs Holds f F t) (tells : Told names program v t effect F) (ran : f t = .ok (t', a)) :
    Told names program v s effect F ∧ ∀ c, ¬ c.Agree s t' → Wrote names program v s effect c := by
  have carried := made.carried plain formed untabled told
  have owes := (made.began plain formed untabled told).owes plain carried formed untabled
  have back : ∀ c, F.writes c → Wrote names program v s effect c := fun c written => owes.wrote carried formed untabled issuing idle (tells.writes c written)
  refine ⟨⟨back, fun c read => owes.read carried formed untabled (tells.reads c read)⟩, fun c changed => ?_⟩
  by_cases written : F.writes c
  · exact back c written
  · obtain ⟨_, _, cells⟩ := runs.located t holds (fun c _ => .refl c t) t' a ran
    exact told c fun before => changed (before.trans ((cells c).2 written).1)

end K5bPlain

#print axioms K5bPlain.Began.owes
#print axioms K5bPlain.Made.next
