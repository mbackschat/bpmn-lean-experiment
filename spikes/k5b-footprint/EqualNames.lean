module

public import EqualRead
public import EqualUnit
public import Kernel.Laws.Work
public import Kernel.Laws.Data
public import Kernel.Laws.Registry
public import Kernel.Laws.State.Variables
public import Kernel.Laws.IL.Types
import all Kernel.State
import all Kernel.State.Slots
import all Kernel.State.Variables
import all Kernel.Hooks
import all Kernel.Feature.Data
import all Kernel.Feature.Work
import all Kernel.Feature.Work.Call
import all Kernel.Laws.IL.Reads

/-! # Spike: the registered write and entry are local at the names the IL accounts for

The footprints here are stated from name sets: `writeOutputs` at the targets it writes, `enterActivity` at
`Kernel.beginReads` of its element. Neither law names another feature. -/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Equal

open Kernel Kernel.Laws.State
open Kernel.Laws.IL (SameAt)
open Kernel.Laws.Hooks (Declared)

/-! ## Where a write lands -/

/-- The cells that decide where a write of one of `names` from `base` lands: the chain, its instance roots' records and the
bindings of the names along it. -/
inductive LandingReads (base : ScopeOccurrenceId) (names : NameSet) : Cell → Prop where
  | chain {c} : ReadsAt base names c → LandingReads base names c
  | calls {x} : Above base x → LandingReads base names (.calls x)

section Landing

variable {base : ScopeOccurrenceId} {names : NameSet} {s s' : State}

theorem found_of (agree : ∀ c, LandingReads base names c → c.Agree s s') : ∀ x, Above base x → s'.scopeOf? x = s.scopeOf? x :=
  fun x above => by
    have := agree _ (.chain (.scope above))
    simp only [Cell.Agree] at this
    simp only [State.scopeOf?, this]

theorem above_up {x : ScopeOccurrenceId} {segment : ScopeSegment} {rest : List ScopeSegment} (same : x.segments = segment :: rest)
    (above : Above base x) : Above base (x.up same) := List.IsSuffix.trans ⟨[segment], by simp [same]⟩ above

theorem above_root : Above base State.root := by simp [Above, State.root, ScopeOccurrenceId.ofSegments_segments]

theorem declaring_names (agree : ∀ c, LandingReads base names c → c.Agree s s') (element : ElementId) :
    s'.declaring? base element = s.declaring? base element ∧ ∀ x, s.declaring? base element = some x → Above base x := by
  have found := found_of agree
  have walk : ∀ segments (x : ScopeOccurrenceId) (same : x.segments = segments), Above base x →
      State.declaring?.go s' element segments x same = State.declaring?.go s element segments x same ∧
        ∀ y, State.declaring?.go s element segments x same = some y → Above base y := by
    intro segments
    induction segments with
    | nil =>
      intro x same above
      simp only [State.declaring?.go, found _ above_root, true_and]
      intro y hit
      split at hit
      · cases hit; exact above_root
      · cases hit
    | cons segment rest ih =>
      intro x same above
      have next := ih (x.up same) rfl (above_up same above)
      simp only [State.declaring?.go, State.calledRoot, State.stands, found x above, next.1]
      refine ⟨rfl, fun y hit => ?_⟩
      split at hit
      · cases hit; exact above
      · by_cases called : ((s.scopeOf? x).bind fun x => x.calledInstance).isSome = true
        · simp only [called, ite_true] at hit; cases hit
        · by_cases stands : (s.scopeOf? x).isSome = true
          · simp only [called, stands, ite_true, ite_false, Bool.false_eq_true] at hit; exact next.2 y hit
          · simp only [called, stands, ite_false, Bool.false_eq_true] at hit; cases hit
  exact walk _ _ rfl (List.suffix_refl _)

theorem owner_names (agree : ∀ c, LandingReads base names c → c.Agree s s') {name : String} (held : Laws.IL.Holds names name) :
    s'.owner? base name = s.owner? base name ∧ ∀ x, s.owner? base name = some x → Above base x := by
  have found := found_of agree
  have binds : ∀ x, Above base x → s'.bindsOwn x name = s.bindsOwn x name := fun x above => by
    have := agree _ (.chain (.binding above held))
    simp only [Cell.Agree] at this
    simp only [State.bindsOwn, contains_getD, this]
  have walk : ∀ segments (x : ScopeOccurrenceId) (same : x.segments = segments), Above base x →
      State.owner?.go s' name segments x same = State.owner?.go s name segments x same ∧
        ∀ y, State.owner?.go s name segments x same = some y → Above base y := by
    intro segments
    induction segments with
    | nil =>
      intro x same above
      simp only [State.owner?.go, binds _ above_root, true_and]
      intro y hit
      split at hit
      · cases hit; exact above_root
      · cases hit
    | cons segment rest ih =>
      intro x same above
      have next := ih (x.up same) rfl (above_up same above)
      simp only [State.owner?.go, State.calledRoot, State.stands, found x above, binds x above, next.1]
      refine ⟨rfl, fun y hit => ?_⟩
      split at hit
      · cases hit; exact above
      · by_cases called : ((s.scopeOf? x).bind fun x => x.calledInstance).isSome = true
        · simp only [called, ite_true] at hit; cases hit
        · by_cases stands : (s.scopeOf? x).isSome = true
          · simp only [called, stands, ite_true, ite_false, Bool.false_eq_true] at hit; exact next.2 y hit
          · simp only [called, stands, ite_false, Bool.false_eq_true] at hit; cases hit
  exact walk _ _ rfl (List.suffix_refl _)

theorem instanceRoot_names (agree : ∀ c, LandingReads base names c → c.Agree s s') :
    s'.instanceRoot base = s.instanceRoot base ∧ Above base (s.instanceRoot base) := by
  have found := found_of agree
  have walk : ∀ segments (x : ScopeOccurrenceId) (same : x.segments = segments), Above base x →
      State.instanceRoot.go s' segments x same = State.instanceRoot.go s segments x same ∧
        Above base (State.instanceRoot.go s segments x same) := by
    intro segments
    induction segments with
    | nil => intro x same above; exact ⟨by simp only [State.instanceRoot.go], by simp only [State.instanceRoot.go]; exact above_root⟩
    | cons segment rest ih =>
      intro x same above
      have next := ih (x.up same) rfl (above_up same above)
      simp only [State.instanceRoot.go, State.calledRoot, State.stands, found x above, next.1]
      refine ⟨rfl, ?_⟩
      by_cases called : ((s.scopeOf? x).bind fun x => x.calledInstance).isSome = true
      · simp only [called, ite_true]; exact above
      · by_cases stands : (s.scopeOf? x).isSome = true
        · simp only [called, stands, ite_true, ite_false, Bool.false_eq_true]; exact next.2
        · simp only [called, stands, ite_false, Bool.false_eq_true]; exact above_root
  exact walk _ _ rfl (List.suffix_refl _)

end Landing

/-- The scope occurrence an outward write of `name` from `base` lands in, or the refusal. -/
def landing (ctx : Ctx) (base : ScopeOccurrenceId) (name : String) (s : State) : Except Failure ScopeOccurrenceId :=
  match Feature.Data.itemOwner? ctx s base name <|> s.owner? base name with
  | some owner => .ok owner
  | none =>
    if ctx.program.declares (s.slots.instances[s.instanceRoot base]?.bind (·.definition)) name then .ok (s.instanceRoot base)
    else match ctx.program.options.undeclaredWrite with
      | .refused => .error (.semanticFailure .model "undeclared-write")
      | .atInstanceRoot => .ok (s.instanceRoot base)

/-- A registered output write: the outward rule, offered, setting nothing for its transaction alone. -/
structure Plain (writer : Writer) : Prop where
  rule : writer.rule = .outward
  durable : writer.transients = []
  offered : writer.offered = true

theorem write_landing (ctx : Ctx) {writer : Writer} (plain : Plain writer) (base : ScopeOccurrenceId) (s : State) (name : String)
    (value : Value) :
    Feature.Data.write ctx writer base s (name, value) =
      if !inValueDomain ctx.program.options.bounds value then .error (.unsupported "write.valueOutsideDomain") else
      (landing ctx base name s).bind fun target =>
        if s.transients.contains (target, name) then .error (.semanticFailure .model "variable-transience-changed")
        else .ok ((s.recordWrite target name (some value) writer.source).setVariable target name value) := by
  have lands : Feature.Data.landing ctx writer.rule base s name = landing ctx base name s := by
    rw [plain.rule]; unfold Feature.Data.landing landing; rfl
  unfold Feature.Data.write
  simp only [lands, plain.durable, List.contains_nil, plain.offered, State.setVariableAs, ite_true]
  split
  · rfl
  · cases landing ctx base name s with
    | error e => rfl
    | ok target =>
      simp only [bind, Except.bind]
      by_cases held : (target, name) ∈ s.transients <;> simp [held]

theorem landing_names {ctx : Ctx} {base : ScopeOccurrenceId} {names : NameSet} {s s' : State}
    (agree : ∀ c, LandingReads base names c → c.Agree s s') {name : String} (held : Laws.IL.Holds names name) :
    landing ctx base name s' = landing ctx base name s ∧ ∀ x, landing ctx base name s = .ok x → Above base x := by
  have owner := owner_names agree held
  have root := instanceRoot_names agree
  have definition := agree _ (.calls root.2)
  simp only [Cell.Agree] at definition
  have item : Feature.Data.itemOwner? ctx s' base name = Feature.Data.itemOwner? ctx s base name ∧
      ∀ x, Feature.Data.itemOwner? ctx s base name = some x → Above base x := by
    unfold Feature.Data.itemOwner?
    cases ctx.program.itemScope? name with
    | none => exact ⟨rfl, fun _ h => (nomatch h)⟩
    | some element => exact declaring_names agree element
  unfold landing
  rw [item.1, owner.1, root.1, definition]
  refine ⟨rfl, fun x hit => ?_⟩
  cases one : Feature.Data.itemOwner? ctx s base name with
  | some y => simp only [one, HOrElse.hOrElse, OrElse.orElse, Option.orElse] at hit; cases hit; exact item.2 _ one
  | none =>
    cases two : s.owner? base name with
    | some y => simp only [one, two, HOrElse.hOrElse, OrElse.orElse, Option.orElse] at hit; cases hit; exact owner.2 _ two
    | none =>
      simp only [one, two, HOrElse.hOrElse, OrElse.orElse, Option.orElse] at hit
      split at hit
      · cases hit; exact root.2
      · split at hit
        · cases hit
        · cases hit; exact root.2

/-! ## A write's journal names its scope occurrence -/

/-- What naming the scope occurrence `x` reads (`State.scopeName`, which a write's journal fact carries): its record and
chain, its owner's record and chain, the compensation run holding it, and a Multi-Instance instance's body. Its owner and
the run are read off `s`, so the footprint depends on the state. -/
def NamedReads (x : ScopeOccurrenceId) (s : State) (c : Cell) : Prop :=
  Chain x c ∨ c = .instanceId ∨ (∃ key, c = .holder x key) ∨
  (∃ sc id, s.scopeMap[x]? = some sc ∧ sc.occurrence = some id ∧
    (c = .record id ∨ ∃ o, s.occurrenceMap[id]? = some o ∧ Chain o.scope c)) ∨
  (∃ key, (s.slots.compensation.holders.getD x ∅).minKey? = some key ∧ c = .run key) ∨
  (∃ p sc body, x.parent? = some p ∧ s.scopeMap[p]? = some sc ∧ sc.occurrence = some body ∧
     (c = .seat body x ∨ c = .record body ∨ ∃ o, s.occurrenceMap[body]? = some o ∧ Chain o.scope c))

theorem keyOf_seen {o : Occurrence} {s s' : State} (agree : ∀ c, Chain o.scope c → c.Agree s s') (named : Cell.instanceId.Agree s s') :
    s'.keyOf o = s.keyOf o := by
  simp only [State.keyOf, instanceOf_seen agree named]

theorem occurrence?_seen {id : OccurrenceId} {s s' : State} (agree : (Cell.record id).Agree s s') : s'.occurrence? id = s.occurrence? id := by
  simp only [Cell.Agree] at agree; simp only [State.occurrence?, agree]

theorem scopeName_seen {x : ScopeOccurrenceId} {s s' : State} (agree : ∀ c, NamedReads x s c → c.Agree s s') :
    s'.scopeName x = s.scopeName x := by
  have named : Cell.instanceId.Agree s s' := agree _ (.inr (.inl rfl))
  have chain : ∀ c, Chain x c → c.Agree s s' := fun c h => agree c (.inl h)
  have inst : ∀ y, y = x → s'.instanceOf y = s.instanceOf y := fun y h => h ▸ instanceOf_seen chain named
  have here : s'.scopeMap[x]? = s.scopeMap[x]? := chain _ (.scope (List.suffix_refl _))
  have holderCell : s'.slots.compensation.holders.getD x ∅ = s.slots.compensation.holders.getD x ∅ :=
    Std.ExtTreeMap.ext_contains_unit fun key => agree _ (.inr (.inr (.inl ⟨key, rfl⟩)))
  unfold State.scopeName State.scopeOf?
  rw [here, inst x rfl]
  cases found : s.scopeMap[x]? with
  | none => rfl
  | some sc =>
    simp only [Option.filter_some]
    by_cases same : (sc.id == x) = true
    · have idx : sc.id = x := by simpa using same
      simp only [same, ite_true, Option.bind_some]
      unfold State.scopeName?
      rw [inst sc.id idx]
      split
      · rfl
      · cases owner : sc.occurrence with
        | some id =>
          have record : (Cell.record id).Agree s s' := agree _ (.inr (.inr (.inr (.inl ⟨sc, id, found, owner, .inl rfl⟩))))
          simp only [occurrence?_seen record]
          cases o? : s.occurrence? id with
          | none => rfl
          | some o =>
            have stored : s.occurrenceMap[id]? = some o := by
              simp only [State.occurrence?, Option.filter_eq_some_iff] at o?; exact o?.1
            simp only [Option.map_some, keyOf_seen (fun c h => agree c (.inr (.inr (.inr (.inl ⟨sc, id, found, owner, .inr ⟨o, stored, h⟩⟩))))) named]
        | none =>
          dsimp only
          have restored : s'.slots.compensation.restoredIn? sc.id = s.slots.compensation.restoredIn? sc.id := by
            unfold Compensations.restoredIn? Compensations.holder?
            rw [idx]
            simp only [holderCell]
            cases least : (s.slots.compensation.holders.getD x ∅).minKey? with
            | none => rfl
            | some key =>
              have run : (Cell.run key).Agree s s' := agree _ (.inr (.inr (.inr (.inr (.inl ⟨key, least, rfl⟩)))))
              simp only [Cell.Agree] at run
              simp only [Option.bind_some, run]
          rw [restored]
          cases s.slots.compensation.restoredIn? sc.id with
          | some _ => rfl
          | none =>
            dsimp only
            unfold State.instanceIndex?
            rw [idx]
            cases parent : x.parent? with
            | none => rfl
            | some p =>
              have up : s'.scopeMap[p]? = s.scopeMap[p]? := by
                have above : Above x p := by
                  obtain ⟨segment, h⟩ := Laws.State.ScopeOccurrenceId.parent?_eq_some.mp parent
                  exact ⟨[segment], by simp [h]⟩
                exact chain _ (.scope above)
              simp only [bind, Option.bind, State.scopeOf?, up]
              cases at_ : s.scopeMap[p]? with
              | none => rfl
              | some psc =>
                by_cases pid : (psc.id == p) = true
                · simp only [Option.filter_some, pid, ite_true]
                  cases powner : psc.occurrence with
                  | none => rfl
                  | some body =>
                    have seatCell : (Cell.seat body x).Agree s s' :=
                      agree _ (.inr (.inr (.inr (.inr (.inr ⟨p, psc, body, parent, at_, powner, .inl rfl⟩)))))
                    have bodyRecord : (Cell.record body).Agree s s' :=
                      agree _ (.inr (.inr (.inr (.inr (.inr ⟨p, psc, body, parent, at_, powner, .inr (.inl rfl)⟩)))))
                    simp only [Cell.Agree, seatIn] at seatCell
                    have ran : ∀ index o, (s.slots.multiInstanceMap[body]?).bind (fun run => (run.asRun body).activeIndex x) = some index → s.occurrence? body = some o →
                        s'.keyOf o = s.keyOf o := fun _ o _ o? => by
                      have stored : s.occurrenceMap[body]? = some o := by
                        simp only [State.occurrence?, Option.filter_eq_some_iff] at o?; exact o?.1
                      exact keyOf_seen (fun c h => agree c (.inr (.inr (.inr (.inr (.inr
                        ⟨p, psc, body, parent, at_, powner, .inr (.inr ⟨o, stored, h⟩)⟩)))))) named
                    simp only [occurrence?_seen bodyRecord]
                    cases mi' : s'.slots.multiInstanceMap[body]? <;> cases mi : s.slots.multiInstanceMap[body]? <;>
                      simp only [mi, mi', Option.bind_none, Option.bind_some] at seatCell ran ⊢ <;> try rfl
                    · rw [← seatCell]
                    · rw [seatCell]
                    · rw [seatCell]
                      cases ix : MultiInstanceRun.activeIndex _ x with
                      | none => rfl
                      | some index =>
                        cases o? : s.occurrence? body with
                        | none => rfl
                        | some o => simp only [pure, ran index o ix o?]
                · simp [Option.filter_some, pid]
    · simp [same]

/-! ## The registered write -/

/-- What an outward write of `names` from `base` may write: those names in the frames of the chain, and the write log. -/
inductive NameWrites (base : ScopeOccurrenceId) (names : NameSet) : Cell → Prop where
  | running : NameWrites base names .running
  | binding {x name} : Above base x → Laws.IL.Holds names name → NameWrites base names (.binding x name)

/-- What it reads: what it may write, and what decides where it lands. -/
inductive NameReads (base : ScopeOccurrenceId) (names : NameSet) (s : State) : Cell → Prop where
  | landing {c} : LandingReads base names c → NameReads base names s c
  | running : NameReads base names s .running
  /-- Whether the closure holds a name transient, which a durable write of it refuses (`Feature.Data.write`). -/
  | transients : NameReads base names s .transients
  /-- The name the journal gives the scope occurrence the write lands in (`State.recordWrite`). -/
  | named {x c} : Above base x → NamedReads x s c → NameReads base names s c

theorem NameWrites.read {base : ScopeOccurrenceId} {names : NameSet} {s : State} {c : Cell} (writes : NameWrites base names c) :
    NameReads base names s c := by
  cases writes with
  | running => exact .running
  | binding above held => exact .landing (.chain (.binding above held))

def writeCells (base : ScopeOccurrenceId) (names : NameSet) (s : State) : Footprint := ⟨NameReads base names s, NameWrites base names⟩

/-- What a write's landing needs of the scope occurrences and the bindings, which no other step of a Task's unit changes, so
it holds inside a micro-step wherever it held before it. -/
structure Sound (s : State) : Prop where
  keyed : ScopesKeyed s.scopeMap
  root : State.root ∈ scopeIds s
  variables : ∀ scope ∈ s.variables, scope ∈ scopeIds s
  bound : VarsBound s

theorem Sound.of {program : Program} {s : State} (formed : WellFormed program s) (bound : VarsBound s) : Sound s :=
  ⟨formed.distinct.scopesKeyed, formed.rooted.1, formed.owned.variableScopes, bound⟩

theorem Sound.congr {s t : State} (sound : Sound s) (scopes : t.scopeMap = s.scopeMap) (variables : t.variables = s.variables) :
    Sound t := by
  have ids : scopeIds t = scopeIds s := by simp only [scopeIds, scopes_eq, scopes]
  exact ⟨scopes ▸ sound.keyed, ids ▸ sound.root, by rw [variables, ids]; exact sound.variables, by
    unfold VarsBound; rw [variables, scopes]; exact sound.bound⟩

/-- A write lands in a standing scope occurrence of a sound state. -/
theorem landing_stands {ctx : Ctx} {base : ScopeOccurrenceId} {name : String} {s : State} (sound : Sound s)
    {x : ScopeOccurrenceId} (hit : landing ctx base name s = .ok x) : x ∈ s.scopeMap := by
  have keyed := sound.keyed
  have of_entry : (∃ entry ∈ s.scopes, entry.id = x) → x ∈ s.scopeMap := by
    rintro ⟨entry, member, rfl⟩
    rw [scopes_eq] at member
    obtain ⟨k, found⟩ := mem_scopeList.mp member
    rw [keyed k entry found]
    exact Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [found]; rfl)
  have root : x = State.root → x ∈ s.scopeMap := fun same => of_entry (same ▸ List.mem_map.mp sound.root)
  have base_ : x = s.instanceRoot base → x ∈ s.scopeMap := fun same =>
    (instanceRoot_stands s base).elim (fun at_ => root (same.trans at_)) fun at_ => of_entry (same ▸ at_)
  unfold landing at hit
  cases one : Feature.Data.itemOwner? ctx s base name with
  | some y =>
    simp only [one, HOrElse.hOrElse, OrElse.orElse, Option.orElse] at hit; cases hit
    unfold Feature.Data.itemOwner? at one
    obtain ⟨element, _, ran⟩ := Option.bind_eq_some_iff.mp one
    exact of_entry (declaring?_stands ran)
  | none =>
    cases two : s.owner? base name with
    | some y =>
      simp only [one, two, HOrElse.hOrElse, OrElse.orElse, Option.orElse] at hit; cases hit
      exact of_entry (List.mem_map.mp (sound.variables _ (owner?_holds two)))
    | none =>
      simp only [one, two, HOrElse.hOrElse, OrElse.orElse, Option.orElse] at hit
      split at hit
      · cases hit; exact base_ rfl
      · split at hit
        · cases hit
        · cases hit; exact base_ rfl

theorem setVariable_sound {s : State} (sound : Sound s) {target : ScopeOccurrenceId} (stands : target ∈ s.scopeMap)
    (name : String) (value : Value) : Sound (s.setVariable target name value) := by
  have ids : scopeIds (s.setVariable target name value) = scopeIds s := by simp only [scopeIds, scopes_eq, setVariable_eq]
  have scopes : (s.setVariable target name value).scopeMap = s.scopeMap := by simp only [setVariable_eq]
  obtain ⟨entry, found⟩ := Option.isSome_iff_exists.mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp stands)
  have here : target ∈ scopeIds s :=
    List.mem_map.mpr ⟨entry, by rw [scopes_eq]; exact mem_scopeList.mpr ⟨_, found⟩, sound.keyed _ _ found⟩
  refine ⟨scopes ▸ sound.keyed, ids ▸ sound.root, fun x inside => ?_, setVariable_bound sound.bound _ _ _⟩
  rw [setVariable_variables, Std.ExtTreeMap.mem_insert] at inside
  rw [ids]
  rcases inside with same | inside
  · cases Std.LawfulEqCmp.eq_of_compare same; exact here
  · exact sound.variables x inside

theorem recordWrites_other {s : State} {facts : List WriteFact} {c : Cell} (other : c ≠ .running) : c.Agree s (s.recordWrites facts) := by
  cases c <;> first | exact absurd rfl other | rfl

theorem write_local (ctx : Ctx) {writer : Writer} (plain : Plain writer) (base : ScopeOccurrenceId) {names : NameSet} {name : String}
    (held : Laws.IL.Holds names name) (value : Value) :
    Local (Sound) (lift fun s => Feature.Data.write ctx writer base s (name, value)) (writeCells base names) := by
  intro s s' atS atS' agree
  have same := landing_names (ctx := ctx) (fun c reads => agree c (.landing reads)) held
  have transients := agree _ .transients
  simp only [Cell.Agree] at transients
  simp only [lift, write_landing ctx plain, same.1, transients]
  split
  · exact ⟨fun _ _ => ⟨_, rfl⟩, fun _ _ ran => (nomatch ran)⟩
  cases lands : landing ctx base name s with
  | error e => exact ⟨fun _ _ => ⟨e, rfl⟩, fun _ _ ran => (nomatch ran)⟩
  | ok target =>
    have above := same.2 _ lands
    have stands := landing_stands atS lands
    by_cases transient : s.transients.contains (target, name) = true
    · simp only [Except.bind, transient, ite_true]; exact ⟨fun _ _ => ⟨_, rfl⟩, fun _ _ ran => (nomatch ran)⟩
    simp only [Except.bind, transient, Bool.false_eq_true, ite_false]
    have nameSame : s'.scopeName target = s.scopeName target := scopeName_seen fun c reads => agree c (.named above reads)
    have bindingSame := agree _ (.landing (.chain (.binding above held)))
    have binds : (s'.variables.getD target ∅).contains name = (s.variables.getD target ∅).contains name := by
      simp only [Cell.Agree] at bindingSame
      rw [Std.ExtTreeMap.contains_eq_isSome_getElem?, Std.ExtTreeMap.contains_eq_isSome_getElem?, binding_getD, binding_getD, bindingSame]
    have soundR : Sound (s.recordWrite target name (some value) writer.source) := Sound.congr atS rfl rfl
    have soundR' : Sound (s'.recordWrite target name (some value) writer.source) := Sound.congr atS' rfl rfl
    have runR : Cell.running.Agree (s.recordWrite target name (some value) writer.source) (s'.recordWrite target name (some value) writer.source) := by
      have run := agree _ .running
      simp only [Cell.Agree, runningOf, Prod.mk.injEq] at run ⊢
      obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := run
      simp only [State.recordWrite, State.recordWrites, r1, r2, r3, r4, r5, r6, r7, nameSame, binds, and_self]
    obtain ⟨-, runs⟩ := setVariable_local (fun _ => Sound.bound) target name value _ _ soundR soundR' fun c reads => by
      cases reads with
      | own writes => cases writes with
        | running => exact runR
        | binding => exact (recordWrites_other (by nofun)).symm.trans (bindingSame.trans (recordWrites_other (by nofun)))
        | bound gone => exact absurd stands gone
      | stands =>
        exact (recordWrites_other (by nofun)).symm.trans ((agree _ (.landing (.chain (.scope above)))).trans (recordWrites_other (by nofun)))
    refine ⟨fun _ failed => (nomatch failed), fun t a ran => ?_⟩
    cases ran
    obtain ⟨t', ran', cells⟩ := runs _ () rfl
    cases ran'
    refine ⟨_, rfl, fun c => ⟨fun written => ?_, fun unwritten => ?_⟩⟩
    · by_cases inside : SetWrites target name (s.recordWrite target name (some value) writer.source) c
      · exact (cells c).1 inside
      · have kept := (cells c).2 inside
        have other : c ≠ .running := fun h => inside (h ▸ .running)
        exact kept.1.symm.trans ((recordWrites_other other).symm.trans ((agree c written.read).trans ((recordWrites_other other).trans kept.2)))
    · have other : c ≠ .running := fun h => unwritten (h ▸ .running)
      have notSet : ¬ SetWrites target name (s.recordWrite target name (some value) writer.source) c := fun inside => unwritten (by
        cases inside with
        | running => exact .running
        | binding => exact .binding above held
        | bound gone => exact absurd stands gone)
      have kept := (cells c).2 notSet
      exact ⟨(recordWrites_other other).trans kept.1, (recordWrites_other other).trans kept.2⟩

/-- A fold of steps local at one footprint is local at it, where no step changes what the footprint reads. -/
theorem local_foldlM {α : Type} {Holds : State → Prop} {reads : State → Cell → Prop} {writes : Cell → Prop}
    (covers : ∀ s c, writes c → reads s c) {step : State → α → Outcome} {xs : List α}
    (each : ∀ x ∈ xs, Local Holds (lift fun s => step s x) fun s => ⟨reads s, writes⟩)
    (keeps : ∀ x ∈ xs, ∀ s t, Holds s → step s x = .ok t → Holds t)
    (stable : ∀ x ∈ xs, ∀ s t, step s x = .ok t → reads t = reads s) :
    Local Holds (lift fun s => xs.foldlM step s) fun s => ⟨reads s, writes⟩ := by
  induction xs with
  | nil =>
    intro s s' _ _ agree
    refine ⟨fun _ failed => (nomatch failed), fun t a ran => ?_⟩
    cases ran
    exact ⟨s', rfl, fun c => ⟨fun written => agree c (covers s c written), fun _ => ⟨.refl c _, .refl c _⟩⟩⟩
  | cons x rest ih =>
    have tail := ih (fun y inside => each y (.tail _ inside)) (fun y inside => keeps y (.tail _ inside))
      fun y inside => stable y (.tail _ inside)
    have same : (lift fun s => (x :: rest).foldlM step s) = andThen (lift fun s => step s x) fun _ => lift fun s => rest.foldlM step s := by
      funext s
      simp only [lift, andThen, List.foldlM_cons, bind, Except.bind]
      cases step s x <;> rfl
    rw [same]
    refine ((each x (.head _)).bind (Then := Holds) (fun _ => tail) fun s t a holds ran => keeps x (.head _) s t holds (lift_ok.mp ran)).widen
      (fun s c inside => ?_) (fun s c inside => ?_) fun s c written => .inl (.inl written)
    · rcases inside with one | ⟨_, t, _, ran, two⟩
      · exact one
      · exact (stable x (.head _) s t (lift_ok.mp ran)) ▸ two
    · rcases inside with one | ⟨_, _, _, two⟩
      · exact one
      · exact two

theorem write_sound {ctx : Ctx} {writer : Writer} (plain : Plain writer) {base : ScopeOccurrenceId} {s t : State}
    {binding : String × Value} (sound : Sound s) (ran : Feature.Data.write ctx writer base s binding = .ok t) : Sound t := by
  obtain ⟨name, value⟩ := binding
  rw [write_landing ctx plain] at ran
  split at ran
  · cases ran
  cases lands : landing ctx base name s with
  | error e => rw [lands] at ran; cases ran
  | ok target =>
    rw [lands] at ran
    simp only [bind, Except.bind] at ran
    split at ran
    · cases ran
    · cases ran
      exact setVariable_sound (s := s.recordWrite target name (some value) writer.source) (Sound.congr sound rfl rfl)
        (landing_stands sound lands) name value

/-- A write changes none of the records its scope name reads. -/
theorem write_records {ctx : Ctx} {writer : Writer} (plain : Plain writer) {base : ScopeOccurrenceId} {s t : State}
    {binding : String × Value} (ran : Feature.Data.write ctx writer base s binding = .ok t) :
    t.scopeMap = s.scopeMap ∧ t.occurrenceMap = s.occurrenceMap ∧ t.slots = s.slots := by
  obtain ⟨name, value⟩ := binding
  rw [write_landing ctx plain] at ran
  split at ran
  · cases ran
  cases lands : landing ctx base name s with
  | error e => rw [lands] at ran; cases ran
  | ok target =>
    rw [lands] at ran
    simp only [bind, Except.bind] at ran
    split at ran
    · cases ran
    · cases ran; exact ⟨rfl, rfl, rfl⟩

theorem writeCells_congr {base : ScopeOccurrenceId} {names : NameSet} {s t : State} (scopes : t.scopeMap = s.scopeMap)
    (records : t.occurrenceMap = s.occurrenceMap) (slots : t.slots = s.slots) : NameReads base names t = NameReads base names s := by
  have named : ∀ x, NamedReads x t = NamedReads x s := fun x => by
    funext c; simp only [NamedReads, scopes, records, slots]
  funext c
  apply propext
  constructor
  · intro reads
    cases reads with
    | landing r => exact .landing r
    | running => exact .running
    | transients => exact .transients
    | named above r => exact .named above (named _ ▸ r)
  · intro reads
    cases reads with
    | landing r => exact .landing r
    | running => exact .running
    | transients => exact .transients
    | named above r => exact .named above ((named _).symm ▸ r)

/-- **The registered write is a local step at the names it writes**: in every frame of the chain it may land in, at no
other name, whatever the values. -/
theorem writeOutputs_local (ctx : Ctx) (base : ScopeOccurrenceId) {writer : Writer} (plain : Plain writer) {names : NameSet}
    {writes : List (String × Value)} (held : ∀ entry ∈ writes, Laws.IL.Holds names entry.1) :
    Local (Sound) (lift (Registry.hooks.writeOutputs ctx base writes writer)) (writeCells base names) := by
  rw [Laws.Registry.hooks_writeOutputs]
  exact local_foldlM (reads := fun s => NameReads base names s) (fun _ _ => NameWrites.read)
    (fun entry inside => write_local ctx plain base (held entry inside) entry.2)
    (fun _ _ _ _ sound ran => write_sound plain sound ran)
    fun _ _ _ _ ran => by obtain ⟨a, b, c⟩ := write_records plain ran; exact writeCells_congr a b c

/-! ## The registered entry -/

end Kernel.Proofs.Concurrency.Equal
