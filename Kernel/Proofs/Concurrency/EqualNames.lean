module

public import Kernel.Proofs.Concurrency.EqualRead
public import Kernel.Proofs.Concurrency.EqualUnit
public import Kernel.Laws.Work
public import Kernel.Laws.Data
public import Kernel.Laws.Registry
public import Kernel.Laws.State.Variables
public import Kernel.Laws.IL.Types
import all Kernel.State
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

theorem write_landing (ctx : Ctx) (base : ScopeOccurrenceId) (s : State) (name : String) (value : Value) :
    Feature.Data.write ctx .outward base s (name, value) = (landing ctx base name s).map (s.setVariable · name value) := by
  unfold Feature.Data.write landing
  dsimp only
  generalize (Feature.Data.itemOwner? ctx s base name <|> s.owner? base name) = found
  cases found with
  | some owner => rfl
  | none =>
    dsimp only
    split
    · rfl
    · cases ctx.program.options.undeclaredWrite <;> rfl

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

/-! ## The registered write -/

/-- What an outward write of `names` from `base` may write: those names in the frames of the chain, and the write log. -/
inductive NameWrites (base : ScopeOccurrenceId) (names : NameSet) : Cell → Prop where
  | running : NameWrites base names .running
  | binding {x name} : Above base x → Laws.IL.Holds names name → NameWrites base names (.binding x name)

/-- What it reads: what it may write, and what decides where it lands. -/
inductive NameReads (base : ScopeOccurrenceId) (names : NameSet) : Cell → Prop where
  | landing {c} : LandingReads base names c → NameReads base names c
  | running : NameReads base names .running

theorem NameWrites.read {base : ScopeOccurrenceId} {names : NameSet} {c : Cell} (writes : NameWrites base names c) :
    NameReads base names c := by
  cases writes with
  | running => exact .running
  | binding above held => exact .landing (.chain (.binding above held))

def writeCells (base : ScopeOccurrenceId) (names : NameSet) (_ : State) : Footprint := ⟨NameReads base names, NameWrites base names⟩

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

theorem write_local (ctx : Ctx) (base : ScopeOccurrenceId) {names : NameSet} {name : String} (held : Laws.IL.Holds names name) (value : Value) :
    Local (Sound) (lift fun s => Feature.Data.write ctx .outward base s (name, value)) (writeCells base names) := by
  intro s s' atS atS' agree
  have same := landing_names (ctx := ctx) (fun c reads => agree c (.landing reads)) held
  simp only [lift, write_landing, same.1]
  cases lands : landing ctx base name s with
  | error e => exact ⟨fun _ _ => ⟨e, rfl⟩, fun _ _ ran => (nomatch ran)⟩
  | ok target =>
    have above := same.2 _ lands
    have stands := landing_stands atS lands
    obtain ⟨-, runs⟩ := setVariable_local (fun _ => Sound.bound) target name value s s' atS atS' fun c reads => by
      cases reads with
      | own writes => cases writes with
        | running => exact agree _ .running
        | binding => exact agree _ (.landing (.chain (.binding above held)))
        | bound gone => exact absurd stands gone
      | stands => exact agree _ (.landing (.chain (.scope above)))
    refine ⟨fun _ failed => (nomatch failed), fun t a ran => ?_⟩
    cases ran
    obtain ⟨t', ran', cells⟩ := runs _ () rfl
    cases ran'
    refine ⟨_, rfl, fun c => ⟨fun written => ?_, fun unwritten => (cells c).2 fun inside => unwritten ?_⟩⟩
    · by_cases inside : SetWrites target name s c
      · exact (cells c).1 inside
      · have kept := (cells c).2 inside
        exact kept.1.symm.trans ((agree c written.read).trans kept.2)
    · cases inside with
      | running => exact .running
      | binding => exact .binding above held
      | bound gone => exact absurd stands gone

/-- A fold of steps local at one footprint is local at it. -/
theorem local_foldlM {α : Type} {Holds : State → Prop} {reads writes : Cell → Prop} (covers : ∀ c, writes c → reads c)
    {step : State → α → Outcome} {xs : List α}
    (each : ∀ x ∈ xs, Local Holds (lift fun s => step s x) fun _ => ⟨reads, writes⟩)
    (keeps : ∀ x ∈ xs, ∀ s t, Holds s → step s x = .ok t → Holds t) :
    Local Holds (lift fun s => xs.foldlM step s) fun _ => ⟨reads, writes⟩ := by
  induction xs with
  | nil =>
    intro s s' _ _ agree
    refine ⟨fun _ failed => (nomatch failed), fun t a ran => ?_⟩
    cases ran
    exact ⟨s', rfl, fun c => ⟨fun written => agree c (covers c written), fun _ => ⟨.refl c _, .refl c _⟩⟩⟩
  | cons x rest ih =>
    have tail := ih (fun y inside => each y (.tail _ inside)) fun y inside => keeps y (.tail _ inside)
    have same : (lift fun s => (x :: rest).foldlM step s) = andThen (lift fun s => step s x) fun _ => lift fun s => rest.foldlM step s := by
      funext s
      simp only [lift, andThen, List.foldlM_cons, bind, Except.bind]
      cases step s x <;> rfl
    rw [same]
    refine ((each x (.head _)).bind (Then := Holds) (fun _ => tail) fun s t a holds ran => keeps x (.head _) s t holds (lift_ok.mp ran)).widen
      (fun s c inside => ?_) (fun s c inside => ?_) fun s c written => .inl (.inl written)
    · rcases inside with one | ⟨_, _, _, _, two⟩
      · exact one
      · exact two
    · rcases inside with one | ⟨_, _, _, two⟩
      · exact one
      · exact two

theorem write_sound {ctx : Ctx} {base : ScopeOccurrenceId} {s t : State} {binding : String × Value} (sound : Sound s)
    (ran : Feature.Data.write ctx .outward base s binding = .ok t) : Sound t := by
  obtain ⟨name, value⟩ := binding
  rw [write_landing] at ran
  cases lands : landing ctx base name s with
  | error e => rw [lands] at ran; cases ran
  | ok target => rw [lands] at ran; cases ran; exact setVariable_sound sound (landing_stands sound lands) name value

/-- **The registered write is a local step at the names it writes**: in every frame of the chain it may land in, at no
other name, whatever the values. -/
theorem writeOutputs_local (ctx : Ctx) (base : ScopeOccurrenceId) {names : NameSet} {writes : List (String × Value)}
    (held : ∀ entry ∈ writes, Laws.IL.Holds names entry.1) :
    Local (Sound) (lift (Registry.hooks.writeOutputs ctx base writes .outward)) (writeCells base names) := by
  rw [Laws.Registry.hooks_writeOutputs]
  exact local_foldlM (fun _ => NameWrites.read) (fun entry inside => write_local ctx base (held entry inside) entry.2)
    fun _ _ _ _ sound ran => write_sound sound ran

/-! ## The registered entry -/

end Kernel.Proofs.Concurrency.Equal
