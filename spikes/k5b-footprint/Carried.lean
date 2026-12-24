module

public import EqualEffect
import all Kernel.State
import all Kernel.State.Items
import all Kernel.State.Wait

/-! # Spike (K5b, measurement 1 of the repricing): what a hook tells of a state inside its unit, told of the state the unit starts from

A hook's `Told` speaks of the state the hook runs in, and `told_apart` compares two units at the one state both start from. `Carried` relates the
two: **whatever the unit has changed so far, its effect already tells of at the start.** That follows from the hooks before (`Runs` says what they
write, `Told` that it is told), so what stands inside the unit either stood before or is told of already. The other fields say what a change may
be, which the cells do not. -/

@[expose] public section

namespace K5bCarried

open Kernel Kernel.Laws.State Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge

variable {names : ElementId → String → Prop} {program : Program} {v : UnitKey} {s t : State} {effect : Effect}

theorem conditional_unsignalled {kind : OpenKind} (waits : kind.view.conditional.isSome = true) : kind.view.signal = none := by
  cases kind with
  | timer | job => unfold OpenKind.view at waits ⊢; dsimp only at waits ⊢; split at waits <;> cases waits
  | conditional => rfl
  | _ => cases waits

theorem conditional_unjobbed {kind : OpenKind} (waits : kind.view.conditional.isSome = true) : kind.view.job = none ∧ kind.view.timer = none := by
  cases kind with
  | timer | job => unfold OpenKind.view at waits ⊢; dsimp only at waits ⊢; split at waits <;> cases waits
  | conditional => exact ⟨rfl, rfl⟩
  | _ => cases waits

theorem _root_.Kernel.Proofs.Concurrency.Equal.HangsOn.congr {i j : OpenItem} {id : ElementId} (hangs : HangsOn program i id) (sites : j.site = i.site) (elements : j.element = i.element) : HangsOn program j id := by
  cases i; cases j; cases sites; cases elements
  cases hangs with
  | wait at_ => exact .wait at_
  | boundary at_ => exact .boundary at_
  | arm at_ => exact .arm at_
  | start at_ found under => exact .start at_ found under
  | called at_ found parent stands top process member calls => exact .called at_ found parent stands top process member calls

theorem _root_.Kernel.Proofs.Concurrency.Equal.UsedAt.congr {i j : OpenItem} {id : ElementId} (hangs : UsedAt program i id) (sites : j.site = i.site) (elements : j.element = i.element) : UsedAt program j id := by
  cases i; cases j; cases sites; cases elements
  cases hangs with
  | wait at_ => exact .wait at_
  | boundary at_ => exact .boundary at_
  | arm at_ => exact .arm at_
  | start at_ found under => exact .start at_ found under

/-- The unit entered the scope occurrence. -/
def Entered (v : UnitKey) (x : ScopeOccurrenceId) : Prop := ∃ (parent : ScopeOccurrenceId) (name : ElementId) (issue : Issue), x = parent.child name issue ∧ Of v issue

/-- `item` is `before`, but for what its condition read last. -/
def Like (before item : OpenItem) : Prop :=
  item = before ∨ before.kind.view.conditional.isSome = true ∧ item.kind.view.conditional.isSome = true ∧ item = { before with kind := item.kind }

structure Carried (names : ElementId → String → Prop) (program : Program) (v : UnitKey) (s : State) (effect : Effect) (t : State) : Prop where
  told : ∀ c, ¬ c.Agree s t → Wrote names program v s effect c
  /-- All of the unit's work lies where something stood as it started. -/
  seats : ∀ place, effect.places place → place.scope ∈ s.scopeMap
  /-- No scope occurrence changes while it stands. -/
  scope : ∀ (x : ScopeOccurrenceId) entry, t.scopeMap[x]? = some entry → s.scopeMap[x]? = some entry ∨ Entered v x
  /-- No record moves to another scope occurrence. -/
  record : ∀ (id : OccurrenceId) o, t.occurrenceMap[id]? = some o → (∃ before, s.occurrenceMap[id]? = some before ∧ before.scope = o.scope) ∨ Of v id.ordinal
  /-- An item changes only in what its condition read last. -/
  item : ∀ (key : ItemKey) i, t.openItems[key]? = some i → i.id = key ∧ (Of v key.ordinal ∨ ∃ before : OpenItem, s.openItems[key]? = some before ∧ Like before i)
  /-- What no longer waits the unit ended, or it cleared the scope occurrence where it waited, in which nothing stands now but the unit's own. -/
  gone : ∀ (key : ItemKey) i, s.openItems[key]? = some i → (∃ now, t.openItems[key]? = some now) ∨ Ended names program s effect i ∨
    ∃ base, Reaches program s effect base ∧ Ends names s effect base ∧ Above key.occurrence.scope base ∧ ∀ (id : OccurrenceId) o, t.occurrenceMap[id]? = some o → Above id.scope base → Of v id.ordinal
  /-- A record keeps its public key. -/
  keyed : ∀ (id : OccurrenceId) o, t.occurrenceMap[id]? = some o → (Of v id.ordinal ∧ Of v (key t o).activation) ∨ ∃ before, s.occurrenceMap[id]? = some before ∧ key t o = key s before

theorem of_new {id : OccurrenceId} (formed : WellFormed program s) (untabled : Untabled v s) (own : Of v id.ordinal) : s.occurrenceMap[id]? = none := by
  cases found : s.occurrenceMap[id]? with
  | none => rfl
  | some o => exact absurd own (record_untabled formed untabled found)

theorem item_old (formed : WellFormed program s) (untabled : Untabled v s) {key : ItemKey} {i : OpenItem} (found : s.openItems[key]? = some i) : ¬ Of v key.ordinal := by
  rintro ⟨index, same⟩
  have := (formed.issued.items i (mem_itemList.mpr ⟨_, found⟩)).2.2 v index (by rw [formed.distinct.items _ _ found]; exact same)
  rw [untabled index] at this; cases this

namespace Carried

/-- A scope occurrence around one that stood as the unit started is none the unit entered. -/
theorem scope_above (carried : Carried names program v s effect t) (formed : WellFormed program s) (untabled : Untabled v s) {base x : ScopeOccurrenceId} (stands : base ∈ s.scopeMap)
    (above : Above base x) {entry : ScopeOccurrence} (found : t.scopeMap[x]? = some entry) : s.scopeMap[x]? = some entry := by
  rcases carried.scope x entry found with same | ⟨parent, name, issue, rfl, own⟩
  · exact same
  · exact absurd own (above_untabled formed untabled stands above)

/-- **An item that stands otherwise than as the unit started is told of in every scan**, whatever its condition reads next: the unit opened it, or
it evaluated it. -/
theorem rescan (carried : Carried names program v s effect t) (formed : WellFormed program s) {key : ItemKey} {i : OpenItem}
    (found : t.openItems[key]? = some i) (new : s.openItems[key]? ≠ some i) {j : OpenItem} (like : Like i j) {p : OpenItem → Bool} (hit : p j = true) :
    Wrote names program v s effect (.itemsWhere p) := by
  classical
  have keyed := (carried.item _ _ found).1
  have fresh : ∀ {key' : ItemKey} {other : OpenItem}, s.openItems[key']? = some other → other ≠ i := fun there same => by
    have := formed.distinct.items _ _ there
    subst same
    exact new (by rw [← keyed, this]; exact there)
  have wrote := carried.told (.itemsWhere fun other => decide (other = i)) fun agree => by
    have := congrArg (·[key]?) agree
    simp only [Std.ExtTreeMap.getElem?_filter, found] at this
    cases there : s.openItems[key]? with
    | none => rw [there] at this; simp at this
    | some other => rw [there] at this; simp [Option.filter, fresh there] at this
  generalize is : Cell.itemsWhere (fun other => decide (other = i)) = c at wrote
  cases wrote with
  | own owned => subst is; cases owned
  | opened mine addressed hangs reads there =>
    cases is
    cases of_decide_eq_true there
    rcases like with rfl | ⟨conditional, conditional', shape⟩
    · exact .opened mine addressed hangs reads hit
    · refine .opened (item := j) (by rw [shape]; exact mine) (fun detail signal => ?_) (by rw [shape]; exact (hangs.imp fun _ at_ => ⟨at_.1.congr rfl rfl, at_.2⟩)) (by rw [shape]; exact reads) hit
      rw [conditional_unsignalled conditional'] at signal; cases signal
  | stood own' job there =>
    cases is
    cases of_decide_eq_true there
    rcases like with rfl | ⟨conditional, _, _⟩
    · exact .stood own' job hit
    · rw [(conditional_unjobbed conditional).1] at job; cases job
  | closed ended there => cases is; exact absurd (of_decide_eq_true there) (fresh ended.stands)
  | @rescanned i' _ kind wakes conditional there =>
    cases is
    have shape' := of_decide_eq_true there
    rcases like with rfl | ⟨_, conditional', shape⟩
    · exact .rescanned wakes conditional (by rw [shape']; exact hit)
    · refine .rescanned (kind := j.kind) wakes conditional' ?_
      rw [shape, ← shape'] at hit
      exact hit
  | removed _ _ _ _ clears =>
    subst is
    cases clears with | itemsWhere _ there hit' => exact absurd (of_decide_eq_true hit') (fresh there)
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

/-- An item that changed while it stood is one the unit evaluated. -/
theorem evaluated (carried : Carried names program v s effect t) (formed : WellFormed program s) (untabled : Untabled v s) {key : ItemKey} {i now : OpenItem}
    (found : s.openItems[key]? = some i) (stood : t.openItems[key]? = some now) (changed : now ≠ i) : Wakened names program s effect i := by
  classical
  have keyed := (carried.item _ _ stood).1
  have old := item_old formed untabled found
  have fresh : ∀ {key' : ItemKey} {other : OpenItem}, s.openItems[key']? = some other → other ≠ now := fun there same => by
    have := formed.distinct.items _ _ there
    subst same
    rw [← this, keyed, found] at there
    exact changed (Option.some.inj there).symm
  have wrote := carried.told (.itemsWhere fun other => decide (other = now)) fun agree => by
    have := congrArg (·[key]?) agree
    simp only [Std.ExtTreeMap.getElem?_filter, stood, found] at this
    simp [Option.filter, fresh found] at this
  generalize is : Cell.itemsWhere (fun other => decide (other = now)) = c at wrote
  have waits : ∃ o, s.occurrenceMap[key.occurrence]? = some o := by
    obtain rfl := formed.distinct.items _ _ found
    exact waits_at formed found
  cases wrote with
  | own owned => subst is; cases owned
  | opened mine _ _ _ there =>
    cases is
    cases of_decide_eq_true there
    rw [keyed] at mine
    rcases mine with own | acting
    · obtain ⟨_, stands⟩ := waits
      exact absurd own (record_untabled formed untabled stands)
    · exact absurd (acting.free _ _ found (.inl rfl)) old
  | stood own _ there =>
    cases is
    cases of_decide_eq_true there
    rw [keyed] at own
    obtain ⟨_, stands⟩ := waits
    exact absurd own (record_untabled formed untabled stands)
  | closed ended there => cases is; exact absurd (of_decide_eq_true there) (fresh ended.stands)
  | @rescanned i' _ kind wakes _ there =>
    cases is
    have ids := congrArg OpenItem.id (of_decide_eq_true there)
    have here := wakes.stands
    rw [show i'.id = key from ids.trans keyed, found] at here
    cases here; exact wakes
  | removed _ _ _ _ clears =>
    subst is
    cases clears with | itemsWhere _ there hit' => exact absurd (of_decide_eq_true hit') (fresh there)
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

theorem opened (carried : Carried names program v s effect t) (formed : WellFormed program s) (untabled : Untabled v s) {key : ItemKey} {i : OpenItem}
    (found : t.openItems[key]? = some i) (own : Of v key.ordinal) {j : OpenItem} (like : Like i j) {p : OpenItem → Bool} (hit : p j = true) :
    Wrote names program v s effect (.itemsWhere p) := carried.rescan formed found (fun there => item_old formed untabled there own) like hit

theorem placed (carried : Carried names program v s effect t) (formed : WellFormed program s) (untabled : Untabled v s) {base : ScopeOccurrenceId} (stands : base ∈ s.scopeMap) {c : Cell}
    (at_ : Placed t base c) : Placed s base c := by
  cases at_ with
  | scope above => exact .scope above
  | owner above found owned => exact .owner above (carried.scope_above formed untabled stands above found) owned
  | @home x entry o owner y above found owned owner' inside =>
    have here := carried.scope_above formed untabled stands above found
    rcases carried.record o owner owner' with ⟨before, there, same⟩ | own
    · exact .home above here owned there (same ▸ inside)
    · obtain ⟨owner, inside, same, _⟩ := formed.owned.scopeOwners _ (by rw [scopes_eq]; exact mem_scopeList.mpr ⟨_, here⟩) _ owned
      obtain ⟨_, there⟩ := mem_occurrenceList.mp inside
      rw [formed.distinct.occurrencesKeyed _ _ there |>.symm.trans same] at there
      rw [of_new formed untabled own] at there; cases there
  | instanceId => exact .instanceId
  | calls above => exact .calls above

/-! ## What an effect does to an item, whichever of its two forms -/

theorem spends_like {before i : OpenItem} (like : Like before i) (spends : Spends names program effect i) : Spends names program effect before := by
  rcases like with rfl | ⟨_, waits, shape⟩
  · exact spends
  have site : before.site = i.site := by rw [shape]
  have element : before.element = i.element := by rw [shape]
  have ids : before.id = i.id := by rw [shape]
  have host : before.attachedTo = i.attachedTo := congrArg ItemSite.host? site
  cases spends with
  | takes at_ uses => exact .takes (at_.congr site element) uses
  | ends at_ ends acts reads => exact .ends (at_.congr site element) ends (by rw [host, ids]; exact acts) (by rw [element]; exact reads)
  | resumes at_ fired acts => exact .resumes (at_.congr site element) fired (by rw [host, ids]; exact acts)
  | hung _ timed _ _ _ => exact absurd timed (by rw [(conditional_unjobbed waits).1, (conditional_unjobbed waits).2]; simp)

theorem addressed_like {before i : OpenItem} (like : Like before i) (addressed : Addressed UsedAt program i) : Addressed UsedAt program before := by
  rcases like with rfl | ⟨conditional, _, _⟩
  · exact addressed
  · intro detail signal; rw [conditional_unsignalled conditional] at signal; cases signal

theorem ended_back (carried : Carried names program v s effect t) {i : OpenItem} (ended : Ended names program t effect i) :
    Of v i.id.ordinal ∨ ∃ before, s.openItems[i.id]? = some before ∧ Like before i ∧ Ended names program s effect before := by
  rcases (carried.item _ _ ended.stands).2 with own | ⟨before, found, like⟩
  · exact .inl own
  · have ids : before.id = i.id := by rcases like with rfl | ⟨_, _, shape⟩; rfl; rw [shape]
    exact .inr ⟨before, found, like, by rw [ids]; exact found, addressed_like like ended.addressed, spends_like like ended.spends, by rw [ids]; exact ended.placed⟩

theorem wakened_back (carried : Carried names program v s effect t) {i : OpenItem} (wakes : Wakened names program t effect i) :
    Of v i.id.ordinal ∨ ∃ before, s.openItems[i.id]? = some before ∧ Like before i ∧ Wakened names program s effect before := by
  rcases (carried.item _ _ wakes.stands).2 with own | ⟨before, found, like⟩
  · exact .inl own
  · refine .inr ⟨before, found, like, ?_⟩
    rcases like with rfl | ⟨_, _, shape⟩
    · exact ⟨found, wakes.hangs, wakes.reads, wakes.written⟩
    · have site : i.site = before.site := by rw [shape]
      have element : i.element = before.element := by rw [shape]
      have ids : i.id = before.id := by rw [shape]
      refine ⟨by rw [← ids]; exact found, fun id at_ => wakes.hangs id (at_.congr site element), by rw [← element]; exact wakes.reads, ?_⟩
      rw [← element]
      exact wakes.written.imp id fun first => ⟨by rw [← ids]; exact first.sole, by rw [← ids]; exact first.placed, fun id at_ => first.unnamed id (at_.congr site element), (congrArg ItemSite.host? site).symm.trans first.unhung⟩

/-- What an occurrence that stood has waiting or hanging, the unit ended or it still waits. -/
theorem spent (carried : Carried names program v s effect t) (formed : WellFormed program s) (untabled : Untabled v s) {id : OccurrenceId} {o : Occurrence}
    (stands : t.occurrenceMap[id]? = some o) (old : ¬ Of v id.ordinal) {key : ItemKey} {i : OpenItem} (found : s.openItems[key]? = some i) (at_ : key.occurrence.scope = id.scope)
    (now : ∀ i', t.openItems[key]? = some i' → i'.site = i.site → Spends names program effect i') : Spends names program effect i := by
  rcases carried.gone _ _ found with ⟨i', stood⟩ | ended | ⟨base, _, _, above, none_⟩
  · rcases (carried.item _ _ stood).2 with own | ⟨before, there, like⟩
    · exact absurd own (item_old formed untabled found)
    · rw [found] at there; cases there
      exact spends_like like (now _ stood (by rcases like with rfl | ⟨_, _, shape⟩; rfl; rw [shape]))
  · exact ended.spends
  · exact absurd (none_ _ _ stands (at_ ▸ above)) old

theorem known_back (carried : Carried names program v s effect t) (formed : WellFormed program s) (untabled : Untabled v s) {id : OccurrenceId} (known : Known names program t effect id) :
    Of v id.ordinal ∨ Known names program s effect id := by
  obtain ⟨o, stands⟩ := known.stands
  rcases carried.record _ _ stands with ⟨before, there, _⟩ | own
  · refine .inr ⟨known.acts, ⟨_, there⟩, known.placed, fun key i found at_ => ?_⟩
    exact carried.spent formed untabled stands (record_untabled formed untabled there) found (at_ ▸ rfl) fun _ stood _ => known.quiet _ _ stood at_
  · exact .inl own

theorem unhosts_back (carried : Carried names program v s effect t) (formed : WellFormed program s) (untabled : Untabled v s) {host : OccurrenceId} (ends : Unhosts names program t effect host)
    (hung : ∀ (key : ItemKey) i, t.openItems[key]? = some i → Of v key.ordinal → i.attachedTo = some host → Mine program v s effect host) :
    Mine program v s effect host ∨ Unhosts names program s effect host := by
  obtain ⟨o, stands⟩ := ends.stands
  by_cases own : Of v host.ordinal
  · exact .inl (.inl own)
  obtain ⟨before, there, _⟩ := (carried.record _ _ stands).resolve_right own
  have old := record_untabled formed untabled there
  have takes : ∀ (key : ItemKey) item, s.openItems[key]? = some item → item.attachedTo = some host → Spends names program effect item := fun key i found at_ =>
    carried.spent formed untabled stands old found (attached_scope formed found at_).symm fun _ stood site => ends.takes _ _ stood ((congrArg ItemSite.host? site).trans at_)
  rcases ends.known with ⟨acts, quiet⟩ | ⟨key, i, found, at_⟩
  · exact .inr ⟨⟨_, there⟩, ends.placed, takes, .inl ⟨acts, fun key i found at_ => carried.spent formed untabled stands old found (at_ ▸ rfl) fun _ stood _ => quiet _ _ stood at_⟩⟩
  · rcases (carried.item _ _ found).2 with own | ⟨before, stood, like⟩
    · exact .inl (hung _ _ found own at_)
    · exact .inr ⟨⟨_, there⟩, ends.placed, takes, .inr ⟨key, before, stood, by rcases like with rfl | ⟨_, _, shape⟩; exact at_; rw [shape] at at_; exact at_⟩⟩

end Carried

/-- What a unit owes of its own run, at each state a hook of it runs in. Most is a fact of one hook's theorem, already asked for there. -/
structure Owes (names : ElementId → String → Prop) (program : Program) (v : UnitKey) (s : State) (effect : Effect) (t : State) : Prop where
  /-- What it still goes on with, nothing hung on or waited for as it started. -/
  acting : ∀ id, Acting program v t effect id → Mine program v s effect id
  /-- An item it takes away with its occurrence stood as the unit started, and was all that waited for that occurrence. -/
  takes : ∀ i o, Takes names program t effect i o → ∃ before o', Like before i ∧ key t o = key s o' ∧ Takes names program s effect before o'
  hung : ∀ (key : ItemKey) i, t.openItems[key]? = some i → Of v key.ordinal → Mine program v s effect (i.attachedTo.getD key.occurrence)
  waits : ∀ (key : ItemKey) i, t.openItems[key]? = some i → Of v key.ordinal → Mine program v s effect key.occurrence
  /-- What it entered it entered for an occurrence it goes on with. -/
  entered : ∀ (x : ScopeOccurrenceId) entry id, t.scopeMap[x]? = some entry → Entered v x → entry.occurrence = some id → Mine program v s effect id
  /-- Where its own occurrences run: in what it entered, or where its work lies. -/
  home : ∀ (key : ItemKey) i y, t.openItems[key]? = some i → Of v key.ordinal → Above key.occurrence.scope y → Entered v y ∨ ∃ place, effect.places place ∧ Above place.scope y
  reaches : ∀ base, Reaches program t effect base → Reaches program s effect base
  ends : ∀ base, Reaches program t effect base → Ends names t effect base → Ends names s effect base
  closing : ∀ id x, Closing names program t effect id x → Entered v x ∨ Closing names program s effect id x
  counting : ∀ body x, Counting names program t effect body x → Counting names program s effect body x
  ending : ∀ id x, Ending t effect id x → Entered v x ∨ Ending s effect id x
  /-- Whose instances ran in the scope occurrence it closes, as the unit started. -/
  ran : ∀ id x, Ending s effect id x → (∀ run : MultiInstanceRecord, t.slots.multiInstanceMap[id]? = some run → run.scope = x) → ∀ run : MultiInstanceRecord, s.slots.multiInstanceMap[id]? = some run → run.scope = x
  /-- A condition it evaluates is one. -/
  woken : ∀ i, Wakened names program t effect i → i.kind.view.conditional.isSome = true
  everything : ∀ removed, effect.removes removed → (∀ place : Place, place.scope ∈ t.scopeMap → removed place) → ∀ place : Place, place.scope ∈ s.scopeMap → removed place
  /-- A compensation record moves outward, or the unit made it. -/
  retained : ∀ (issue : Issue) (r : Compensable), t.slots.compensation.retained[issue]? = some r → Of v issue ∨
    (∃ r', s.slots.compensation.retained[issue]? = some r' ∧ (r' = r ∨ Wrote names program v s effect (.retained issue) ∧ Wrote names program v s effect (.touchedRecord issue) ∧ Read names program v s effect (.retained issue) ∧ Read names program v s effect (.touchedRecord issue)))
  /-- A loop's record stays where its body runs. -/
  body : ∀ (id : OccurrenceId) (run : MultiInstanceRecord), t.slots.multiInstanceMap[id]? = some run → Mine program v s effect id ∨ ∃ run', s.slots.multiInstanceMap[id]? = some run' ∧ run'.scope = run.scope
  bare : ∀ x, Solely t effect x → Bare v t x → Solely s effect x ∧ Bare v s x
  solely : ∀ x, Solely t effect x → Solely s effect x
  /-- No compensation runs. -/
  runless : t.slots.compensation.runMap = ∅ ∧ ∀ x, s.slots.compensation.holders.getD x ∅ = ∅
  releases : ∀ (id : OccurrenceId) entry, t.slots.heldMap[id]? = some entry → Releases program t effect id → ∃ entry', s.slots.heldMap[id]? = some entry' ∧ Releases program s effect id
  /-- What clears clears nothing the unit made but cells the effect tells of. -/
  clears : ∀ base c, Reaches program t effect base → Clears base t c → Clears base s c ∨ Wrote names program v s effect c ∧ (¬ c.Scan → Read names program v s effect c)

namespace Owes

theorem gone_like {before i : OpenItem} (like : Like before i) : before.id = i.id ∧ before.element = i.element ∧ before.site = i.site := by
  rcases like with rfl | ⟨_, _, shape⟩
  · exact ⟨rfl, rfl, rfl⟩
  · rw [shape]; exact ⟨rfl, rfl, rfl⟩

theorem acted_of {id : OccurrenceId} (mine : Mine program v s effect id) {c : Cell} (acted : Acted id c) : Wrote names program v s effect c ∧ Read names program v s effect c := ⟨mine.wrote acted, mine.read acted⟩

theorem cleared (owes : Owes names program v s effect t) {scope : ScopeOccurrenceId} (cleared : Cleared names program t effect scope) : Cleared names program s effect scope := by
  obtain ⟨base, reaches, ends, above⟩ := cleared
  exact ⟨base, owes.reaches _ reaches, owes.ends _ reaches ends, above⟩

/-- What a scope occurrence that stood holds of the retained records, or the effect tells of it already. -/
theorem kept (owes : Owes names program v s effect t) {issue : Issue} {r : Compensable} (found : t.slots.compensation.retained[issue]? = some r) :
    s.slots.compensation.retained[issue]? = some r ∨ (Wrote names program v s effect (.retained issue) ∧ Wrote names program v s effect (.touchedRecord issue)) ∧
      Read names program v s effect (.retained issue) ∧ Read names program v s effect (.touchedRecord issue) := by
  rcases owes.retained _ _ found with own | ⟨r', there, rfl | ⟨a, b, c, d⟩⟩
  · exact .inr ⟨⟨.own (.retained own), .own (.touchedRecord own)⟩, .own (.retained own), .own (.touchedRecord own)⟩
  · exact .inl there
  · exact .inr ⟨⟨a, b⟩, c, d⟩

theorem closed {W : Cell → Prop} (owned : ∀ {c}, Owns v c → W c) (acted : ∀ {id c}, Mine program v s effect id → Acted id c → W c)
    (moved : ∀ {issue}, (Wrote names program v s effect (.retained issue) ∧ Wrote names program v s effect (.touchedRecord issue)) ∧
      Read names program v s effect (.retained issue) ∧ Read names program v s effect (.touchedRecord issue) → W (.retained issue) ∧ W (.touchedRecord issue))
    (owes : Owes names program v s effect t) (carried : Carried names program v s effect t) (formed : WellFormed program s) (untabled : Untabled v s) {id : OccurrenceId} {x : ScopeOccurrenceId}
    (ending : Ending t effect id x) (closes : Entered v x ∨ Ending s effect id x ∧ ∀ c, Closed s id x c → W c) {c : Cell} (closed : Closed t id x c) : W c := by
  rcases closes with entered | ⟨ending', all⟩
  · obtain ⟨entry, found, owner⟩ := ending.owned
    have mine := owes.entered _ _ _ found entered owner
    obtain ⟨parent, name, issue, rfl, own⟩ := entered
    cases closed with
    | owners => exact acted mine .owners
    | body => exact acted mine .body
    | scope => exact owned (.scope own)
    | binding name => exact owned (.binding name own)
    | bound => exact owned (.bound own)
    | interrupted => exact owned (.interrupted own)
    | retained there at_ =>
      rcases owes.kept there with same | told
      · exact absurd own (scope_untabled untabled (by rw [← at_]; exact (formed.covered.records.retained _ _ same).2.1))
      · exact (moved told).1
    | touched there at_ =>
      rcases owes.kept there with same | told
      · exact absurd own (scope_untabled untabled (by rw [← at_]; exact (formed.covered.records.retained _ _ same).2.1))
      · exact (moved told).2
  · cases closed with
    | retained there at_ => exact (owes.kept there).elim (fun same => all _ (.retained same at_)) fun told => (moved told).1
    | touched there at_ => exact (owes.kept there).elim (fun same => all _ (.touched same at_)) fun told => (moved told).2
    | body only => exact all _ (.body (owes.ran _ _ ending' only))
    | owners => exact all _ .owners
    | scope => exact all _ .scope
    | binding name => exact all _ (.binding name)
    | bound => exact all _ .bound
    | interrupted => exact all _ .interrupted

theorem counted (owes : Owes names program v s effect t) (_carried : Carried names program v s effect t) (_formed : WellFormed program s) {body : OccurrenceId} {x : ScopeOccurrenceId}
    (counting : Counting names program s effect body x) {c : Cell} (counted : Counted t body x c) : Wrote names program v s effect c ∧ Read names program v s effect c := by
  have both : ∀ {c}, Counted s body x c → Wrote names program v s effect c ∧ Read names program v s effect c := fun at_ => ⟨.counting counting at_, .counting counting at_⟩
  cases counted with
  | retained there at_ => rcases owes.kept there with same | told; exact both (.retained same at_); exact ⟨told.1.1, told.2.1⟩
  | touched there at_ => rcases owes.kept there with same | told; exact both (.touched same at_); exact ⟨told.1.2, told.2.2⟩
  | scope => exact both .scope
  | binding name => exact both (.binding name)
  | bound => exact both .bound
  | interrupted => exact both .interrupted
  | calls => exact both .calls
  | scopeOrdinal at_ => exact both (.scopeOrdinal at_)
  | occurrenceOrdinal at_ => exact both (.occurrenceOrdinal at_)
  | body => exact both .body
  | touchedBody => exact both .touchedBody
  | seat => exact both .seat

/-- **What a hook writes inside the unit, the effect tells at the unit's start.** -/
theorem wrote (owes : Owes names program v s effect t) (carried : Carried names program v s effect t) (formed : WellFormed program s) (untabled : Untabled v s)
    (issuing : t.issuing = v) (idle : s.issuing = .ofRoot .seed) {c : Cell} (told : Wrote names program v t effect c) : Wrote names program v s effect c := by
  cases told with
  | own owned => exact .own owned
  | binding places _ above writes => exact .binding places (carried.seats _ places) above writes
  | solely alone bare at_ => obtain ⟨alone, bare⟩ := owes.bare _ alone bare; exact .solely alone bare at_
  | acted acting acted => exact (acted_of (owes.acting _ acting) acted).1
  | unhosted ends at_ =>
    subst at_
    rcases carried.unhosts_back formed untabled ends fun key i found own at_ => by have := owes.hung key i found own; rwa [at_] at this with mine | ends
    · exact mine.wrote .attached
    · exact .unhosted ends rfl
  | opened mine addressed hangs reads hit =>
    exact .opened (mine.elim .inl (owes.acting _)) addressed hangs reads hit
  | stood own job hit => exact .stood own job hit
  | holding mine reads hit => exact .holding (mine.elim .inl (owes.acting _)) reads hit
  | @taken i o c takes scan held =>
    obtain ⟨before, o', like, keys, takes'⟩ := owes.takes _ _ takes
    obtain ⟨ids, _, _⟩ := gone_like like
    refine .taken takes' scan ?_
    cases held with
    | ref => rw [keys]; exact .ref
    | items => exact absurd trivial scan
    | _ => rw [← ids]; constructor
  | gone ended at_ =>
    subst at_
    rcases carried.ended_back ended with own | ⟨before, _, like, ended'⟩
    · exact .own (.item own)
    · exact .gone ended' (by rw [(gone_like like).1])
  | @closed i p ended hit =>
    rcases carried.ended_back ended with own | ⟨before, _, like, ended'⟩
    · exact carried.opened formed untabled ended.stands own (.inl rfl) hit
    · by_cases same : s.openItems[i.id]? = some i
      · exact .closed ⟨same, ended.addressed, ended.spends, ended.placed⟩ hit
      · exact carried.rescan formed ended.stands same (.inl rfl) hit
  | removed reaches ends one two clears' =>
    rcases owes.clears _ _ reaches clears' with clears | told
    · by_cases same : c = .idled s.issuing ∨ c = .parkedBy s.issuing
      · exfalso; rcases same with same | same <;> cases clears' <;> first | exact one rfl | exact two rfl | cases same
      · exact .removed (owes.reaches _ reaches) (owes.ends _ reaches ends) (fun h => same (.inl h)) (fun h => same (.inr h)) clears
    · exact told.1
  | recorded wakes at_ =>
    subst at_
    rcases carried.wakened_back wakes with own | ⟨before, _, like, wakes'⟩
    · exact .own (.item own)
    · exact .recorded wakes' (gone_like like).1.symm
  | @rescanned i p kind wakes conditional hit =>
    rcases carried.wakened_back wakes with own | ⟨before, _, like, wakes'⟩
    · exact carried.opened formed untabled wakes.stands own (.inr ⟨owes.woken _ wakes, conditional, rfl⟩) hit
    · refine .rescanned wakes' conditional ?_
      rcases like with rfl | ⟨_, _, shape⟩
      · exact hit
      · rw [shape] at hit; exact hit
  | marked reaches places at_ is => exact .marked (owes.reaches _ reaches) places at_ is
  | closing closing closed => exact Owes.closed (names := names) .own (fun mine acted => mine.wrote acted) (fun told => told.1) owes carried formed untabled closing.toEnding ((owes.closing _ _ closing).imp_right fun closing => ⟨closing.toEnding, fun _ closed => .closing closing closed⟩) closed
  | counting counting counted => exact (owes.counted carried formed (owes.counting _ _ counting) counted).1
  | ended removes all places stands final => exact .ended removes (owes.everything _ removes all) places (carried.seats _ places) final

/-- What naming a scope occurrence around the unit's work reads. -/
theorem named (_owes : Owes names program v s effect t) (carried : Carried names program v s effect t) (formed : WellFormed program s) (untabled : Untabled v s) {x : ScopeOccurrenceId} (stands : x ∈ s.scopeMap)
    (unheld : t.slots.compensation.holders.getD x ∅ = ∅) {c : Cell} (at_ : NamedReads x t c) : NamedReads x s c := by
  have old : ∀ {y entry id o}, Above x y → t.scopeMap[y]? = some entry → entry.occurrence = some id → t.occurrenceMap[id]? = some o →
      s.scopeMap[y]? = some entry ∧ ∃ before, s.occurrenceMap[id]? = some before ∧ before.scope = o.scope := fun above found owner owned => by
    have here := carried.scope_above formed untabled stands above found
    refine ⟨here, (carried.record _ _ owned).resolve_right fun own => ?_⟩
    obtain ⟨owner', inside, same, _⟩ := formed.owned.scopeOwners _ (by rw [scopes_eq]; exact mem_scopeList.mpr ⟨_, here⟩) _ owner
    obtain ⟨_, there⟩ := mem_occurrenceList.mp inside
    rw [(formed.distinct.occurrencesKeyed _ _ there).symm.trans same, of_new formed untabled own] at there; cases there
  rcases at_ with chain | rfl | holder | ⟨sc, id, found, owner, at_⟩ | ⟨key, least, _⟩ | ⟨p, sc, body, parent, found, owner, at_⟩
  · exact .inl chain
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inl holder))
  · have here := carried.scope_above formed untabled stands (List.suffix_refl _) found
    refine .inr (.inr (.inr (.inl ⟨sc, id, here, owner, at_.imp_right ?_⟩)))
    rintro ⟨o, owned, chain⟩
    obtain ⟨_, before, there, same⟩ := old (List.suffix_refl _) found owner owned
    exact ⟨before, there, same ▸ chain⟩
  · rw [unheld] at least; simp at least
  · have above : Above x p := by
      obtain ⟨_, same⟩ := ScopeOccurrenceId.parent?_eq_some.mp parent
      show p.segments <:+ x.segments
      rw [same]; exact List.suffix_cons _ _
    have here := carried.scope_above formed untabled stands above found
    refine .inr (.inr (.inr (.inr (.inr ⟨p, sc, body, parent, here, owner, at_.imp_right fun at_ => at_.imp_right ?_⟩))))
    rintro ⟨o, owned, chain⟩
    obtain ⟨_, before, there, same⟩ := old above found owner owned
    exact ⟨before, there, same ▸ chain⟩

/-- **What a hook reads inside the unit, the effect tells at the unit's start.** -/
theorem read (owes : Owes names program v s effect t) (carried : Carried names program v s effect t) (formed : WellFormed program s) (untabled : Untabled v s)
    {c : Cell} (told : Read names program v t effect c) : Read names program v s effect c := by
  cases told with
  | own owned => exact .own owned
  | clock => exact .clock
  | instanceId => exact .instanceId
  | transients => exact .transients
  | completionBase => exact .completionBase
  | handledError places _ => exact .handledError places (carried.seats _ places)
  | placed places _ at_ => exact .placed places (carried.seats _ places) (carried.placed formed untabled (carried.seats _ places) at_)
  | binding places _ above reads => exact .binding places (carried.seats _ places) above reads
  | solely alone at_ => exact .solely (owes.solely _ alone) at_
  | rewritten places _ above writes => exact .rewritten places (carried.seats _ places) above writes
  | scanned plain uses => exact .scanned plain uses
  | @wakened p reads meets =>
    refine .wakened reads fun key i found hit => ?_
    rcases carried.gone _ _ found with ⟨i', stood⟩ | ended | cleared
    · by_cases same : i' = i
      · subst same
        rcases meets _ _ stood hit with wakes | ended | cleared
        · rcases carried.wakened_back wakes with own | ⟨before, there, _, wakes'⟩
          · exact absurd (by rw [← formed.distinct.items _ _ found]; exact own) (item_old formed untabled found)
          · rw [formed.distinct.items _ _ found, found] at there; cases there; exact .inl wakes'
        · rcases carried.ended_back ended with own | ⟨before, there, _, ended'⟩
          · exact absurd (by rw [← formed.distinct.items _ _ found]; exact own) (item_old formed untabled found)
          · rw [formed.distinct.items _ _ found, found] at there; cases there; exact .inr (.inl ended')
        · exact .inr (.inr (owes.cleared cleared))
      · exact .inl (carried.evaluated formed untabled found stood same)
    · exact .inr (.inl ended)
    · obtain ⟨base, reaches, ends, above, _⟩ := cleared
      exact .inr (.inr ⟨base, reaches, ends, above⟩)
  | @woken i c wakes around =>
    rcases carried.wakened_back wakes with own | ⟨before, _, like, wakes'⟩
    · have old : ∀ y, Above i.id.occurrence.scope y ∨ Hosts t i y → Entered v y ∨ ∃ place, effect.places place ∧ Above place.scope y := by
        rintro y (above | hosts)
        · exact owes.home _ _ _ wakes.stands own above
        · obtain ⟨entry, found, owner⟩ := hosts.owned
          rcases carried.scope _ _ found with here | entered
          · exfalso
            rcases owes.hung _ _ wakes.stands own with mine | acting
            · obtain ⟨owner', inside, same, _⟩ := formed.owned.scopeOwners _ (by rw [scopes_eq]; exact mem_scopeList.mpr ⟨_, here⟩) _ owner
              obtain ⟨_, there⟩ := mem_occurrenceList.mp inside
              rw [(formed.distinct.occurrencesKeyed _ _ there).symm.trans same, of_new formed untabled mine] at there; cases there
            · exact (acting.alone formed untabled).unowning _ _ here owner
          · exact .inl entered
      cases around with
      | item => exact .own (.item own)
      | record => exact (acted_of (owes.waits _ _ wakes.stands own) .record).2
      | owners => exact (acted_of (owes.hung _ _ wakes.stands own) .owners).2
      | scope _ _ lies =>
        rcases old _ lies with ⟨_, _, _, rfl, own⟩ | ⟨place, places, above⟩
        · exact .own (.scope own)
        · exact .placed places (carried.seats _ places) (.scope above)
      | binding _ _ lies named =>
        rcases old _ lies with ⟨_, _, _, rfl, own⟩ | ⟨place, places, above⟩
        · exact .own (.binding _ own)
        · exact .binding places (carried.seats _ places) above (wakes.reads _ named _)
    · obtain ⟨ids, element, site⟩ := gone_like like
      have host : before.attachedTo = i.attachedTo := congrArg ItemSite.host? site
      have lies' : ∀ y, Above i.id.occurrence.scope y ∨ Hosts t i y → Entered v y ∨ ∃ base, base ∈ s.scopeMap ∧ Above base y ∧ (Above before.id.occurrence.scope y ∨ Hosts s before y) := by
        rintro y (above | hosts)
        · refine .inr ⟨before.id.occurrence.scope, ?_, by rw [ids]; exact above, .inl (by rw [ids]; exact above)⟩
          obtain ⟨o, stands⟩ := waits_at formed wakes'.stands
          have member := mem_occurrenceList.mpr ⟨_, stands⟩
          have there := scopeMap_of_ids formed.distinct (formed.owned.occurrenceScopes o member)
          rw [← formed.owned.occurrenceKeys _ member, formed.distinct.occurrencesKeyed _ _ stands] at there
          exact there
        · obtain ⟨entry, found, owner⟩ := hosts.owned
          rcases carried.scope _ _ found with here | entered
          · exact .inr ⟨y, Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [here]; rfl), List.suffix_refl _, .inr ⟨by rw [ids]; exact hosts.parent, entry, here, by rw [host, ids]; exact owner⟩⟩
          · exact .inl entered
      cases around with
      | item => rw [← ids]; exact .woken wakes' .item
      | record => rw [← ids]; exact .woken wakes' .record
      | owners => rw [← ids, ← host]; exact .woken wakes' .owners
      | scope _ _ lies =>
        rcases lies' _ lies with ⟨_, _, _, rfl, own⟩ | ⟨base, stands, above, lies⟩
        · exact .own (.scope own)
        · exact .woken wakes' (.scope stands above lies)
      | binding _ _ lies named =>
        rcases lies' _ lies with ⟨_, _, _, rfl, own⟩ | ⟨base, stands, above, lies⟩
        · exact .own (.binding _ own)
        · exact .woken wakes' (.binding stands above lies (by rw [element]; exact named))
  | acted acting acted => exact (acted_of (owes.acting _ acting) acted).2
  | unhosting ends at_ =>
    rcases carried.unhosts_back formed untabled ends fun key i found own at_ => by have := owes.hung key i found own; rwa [at_] at this with mine | ends
    · cases at_ with
      | attached => exact mine.read .attached
      | owners => exact mine.read .owners
    · exact .unhosting ends at_
  | known known at_ =>
    subst at_
    rcases carried.known_back formed untabled known with own | known
    · exact .own (.record own)
    · exact .known known rfl
  | @releasing p reads meets =>
    refine .releasing reads fun id entry found hit => ?_
    by_cases same : t.slots.heldMap[id]? = s.slots.heldMap[id]?
    · rcases meets _ _ (same.trans found) hit with releases | cleared
      · obtain ⟨_, _, releases⟩ := owes.releases _ _ (same.trans found) releases; exact .inl releases
      · exact .inr (owes.cleared cleared)
    · have wrote := carried.told (.held id) same
      generalize is : Cell.held id = c at wrote
      have old : ¬ Of v id.ordinal := fun own => by rw [unissued_held formed untabled own] at found; cases found
      cases wrote with
      | own owned => subst is; cases owned with | held own => exact absurd own old
      | acted acting acted =>
        subst is
        cases acted
        exact .inl ⟨acting.placed, reads _ _ hit, fun key i there at_ => item_old formed untabled there (acting.free _ _ there (.inl at_))⟩
      | removed reaches ends _ _ clears => subst is; cases clears with | held within _ => exact .inr ⟨_, reaches, ends, above_of within⟩
      | taken _ _ held => subst is; cases held
      | closing _ closed => subst is; cases closed
      | counting _ counted => subst is; cases counted
      | solely _ _ at_ => obtain ⟨_, at_⟩ := at_; subst is; cases at_
      | marked _ _ _ at_ => subst is; cases at_
      | unhosted _ at_ => subst is; cases at_
      | gone _ at_ => subst is; cases at_
      | recorded _ at_ => cases is
      | ended _ _ _ _ final => subst is; cases final
      | _ => cases is
  | released found releases at_ => obtain ⟨_, found, releases⟩ := owes.releases _ _ found releases; exact .released found releases at_
  | @held i o c takes held =>
    obtain ⟨before, o', like, keys, takes'⟩ := owes.takes _ _ takes
    obtain ⟨ids, _, _⟩ := gone_like like
    refine .held takes' ?_
    cases held with
    | ref => rw [keys]; exact .ref
    | _ => rw [← ids]; constructor
  | gone ended at_ =>
    subst at_
    rcases carried.ended_back ended with own | ⟨before, _, like, ended'⟩
    · exact .own (.item own)
    · exact .gone ended' (by rw [(gone_like like).1])
  | removing reaches ends scan one two clears' =>
    rcases owes.clears _ _ reaches clears' with clears | told
    · by_cases same : c = .idled s.issuing ∨ c = .parkedBy s.issuing
      · exfalso; rcases same with same | same <;> cases clears' <;> first | exact one rfl | exact two rfl | cases same
      · exact .removing (owes.reaches _ reaches) (owes.ends _ reaches ends) scan (fun h => same (.inl h)) (fun h => same (.inr h)) clears
    · exact told.2 scan
  | named places _ above unheld at_ =>
    have stands := around_stands formed (carried.seats _ places) above
    exact .named places (carried.seats _ places) above (owes.runless.2 _) (owes.named carried formed untabled stands unheld at_)
  | marked places _ at_ is => exact .marked places (at_ ▸ carried.seats _ places) at_ is
  | ended removes all places stands final => exact .ended removes (owes.everything _ removes all) places (carried.seats _ places) final
  | closing closing closed => exact Owes.closed (names := names) .own (fun mine acted => mine.read acted) (fun told => told.2) owes carried formed untabled closing.toEnding ((owes.closing _ _ closing).imp_right fun closing => ⟨closing.toEnding, fun _ closed => .closing closing closed⟩) closed
  | counting counting counted => exact (owes.counted carried formed (owes.counting _ _ counting) counted).2
  | leaving ending idle closed => exact Owes.closed (names := names) .own (fun mine acted => mine.read acted) (fun told => told.2) owes carried formed untabled ending ((owes.ending _ _ ending).imp_right fun ending => ⟨ending, fun _ closed => .leaving ending idle closed⟩) closed

end Owes

end K5bCarried

#print axioms K5bCarried.Owes.wrote
#print axioms K5bCarried.Owes.read
