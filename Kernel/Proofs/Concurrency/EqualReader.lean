module

public import Kernel.Proofs.Concurrency.EqualWriter
public import Kernel.Proofs.Concurrency.EqualScan
public import Kernel.Laws.Work
import all Kernel.State
import all Kernel.State.Busy
import all Kernel.State.Items
import all Kernel.Hooks
import all Kernel.IL.Types.Work
import all Kernel.Step
import all Kernel.Step.Begin
import all Kernel.Step.Jobs
import all Kernel.Step.Stale
import all Kernel.Feature.Work

/-! # Spike: the unit of a token that begins a User Task with inputs is local

Started, it enters its own frame, reads its fields there and opens its item; held, it waits for an input. Either way it
reads the names `Kernel.beginReads` counts and writes only what it owns, but for its own entry in each scan of the held
entries or of the open items. -/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Equal

open Kernel Kernel.Step Kernel.Laws.State Kernel.Laws.Step
open Kernel.Laws.IL (SameAt)
open Kernel.Laws.Hooks (Declared)

/-! ## Each stage keeps the unit running -/

/-- The unit runs, its occurrence stands and it batched no signal. -/
structure Begun (occurrence : Occurrence) (unit : UnitKey) (s : State) : Prop extends Standing occurrence unit s, Written s

theorem Begun.openItem {occurrence : Occurrence} {unit : UnitKey} {s : State} (begun : Begun occurrence unit s) (kind : OpenKind) :
    Begun occurrence unit (s.openItem kind occurrence) := by
  obtain ⟨⟨issuing, stands⟩, signals, intents, cancelled⟩ := begun
  constructor <;> constructor <;> simp [openItem_eq, putItem_eq, issuing, stands, signals, intents, cancelled]

/-! ## The unit is its stages -/

theorem openedTask_begun {program : Program} {s : State} (at_ : Resting program s) {u : UnitKey} {f : FlowId} {d : ElementId}
    {σ : ScopeOccurrenceId} {type_ : String} : Begun (begunTask u f d σ) u (openedTask u f d σ type_ s).1 := by
  have run := at_.running
  simp only [runningOf, Prod.mk.injEq] at run
  obtain ⟨_, _, _, signals, intents, _, draft⟩ := run
  obtain ⟨_, _, _, _, _, _, signals', intents', _, cancelled, entered, _, found⟩ :=
    openedTask_kept (u := u) (f := f) (d := d) (σ := σ) (type_ := type_) s
  exact { issuing := entered, stands := found, signals := signals'.trans signals, intents := intents'.trans intents
          cancelled := by rw [cancelled, draft] }

/-! ## Each stage is local -/

/-- What the unit reads: its own cells, the place it runs in and what its element reads as it begins. -/
inductive ReaderReads (v : UnitKey) (τ : ScopeOccurrenceId) (names : NameSet) (s : State) : Cell → Prop where
  | own {c} : Owns v c → ReaderReads v τ names s c
  | placed {c} : Placed s τ c → ReaderReads v τ names s c
  | source {c} : EvalAt τ names c → ReaderReads v τ names s c
  /-- The instance data on its chain, whose suspended job definitions an item it opens records (`OpenKind.created`). -/
  | suspension {x} : Above τ x → ReaderReads v τ names s (.calls x)

/-- What it writes: its own cells, and each scan its own held entry or its own item enters. -/
inductive ReaderWrites (v : UnitKey) (occurrence : OccurrenceId) : Cell → Prop where
  | own {c} : Owns v c → ReaderWrites v occurrence c
  | held {p} : p occurrence { scope := occurrence.scope } = true → ReaderWrites v occurrence (.heldWhere p)
  | scanned {p} {item : OpenItem} : item.id.occurrence = occurrence → p item = true → ReaderWrites v occurrence (.itemsWhere p)

theorem reader_covers {v : UnitKey} {τ : ScopeOccurrenceId} {names : NameSet} {s : State} {id : OccurrenceId} (c : Cell)
    (writes : ReaderWrites v id c) (keyed : ¬ c.Scan) : ReaderReads v τ names s c := by
  cases writes with
  | own owned => exact .own owned
  | held => exact absurd trivial keyed
  | scanned => exact absurd trivial keyed

section Stages

variable {v : UnitKey} {occurrence : Occurrence} {names : NameSet} {s : State}

/-- Holding writes, of what the unit does not own, only the scans of the held entries its own entry enters. -/
theorem hold_at (own : Of v occurrence.id.ordinal) (placed : occurrence.id.scope = occurrence.scope) {t : State} (at_ : Begun occurrence v t)
    (absent : t.slots.heldMap[occurrence.id]? = none) :
    LocalAt (Begun occurrence v) (fun t => .ok (t.hold occurrence, (none : Option (List (String × Value)))))
      ⟨ReaderReads v occurrence.scope names s, ReaderWrites v occurrence.id⟩ t := by
  refine LocalAt.step reader_covers fun t' at' agree => ⟨rfl, fun c => ?_⟩
  have run := agree _ (.own .running)
  simp only [Cell.Agree, runningOf, Prod.mk.injEq] at run
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := run
  have report := agree _ (.own .idled)
  have absent' := agree _ (.own (.held own))
  simp only [Cell.Agree] at report absent'
  have key : t'.keyOf occurrence = t.keyOf occurrence :=
    keyOf_seen (fun c seen => by cases seen with | scope above => exact agree _ (.placed (.scope above))) (agree _ (.placed .instanceId))
  rw [Laws.Hooks.hold_eq, Laws.Hooks.hold_eq, putHeld_eq, putHeld_eq, key, at_.issuing, at'.issuing]
  cases c
  case running => exact .inl ⟨.own .running, fun _ => by simp [Cell.Agree, runningOf, r1, r2, r3, r4, r5, r6, r7]⟩
  case held id =>
    by_cases same : occurrence.id = id
    · subst same; exact .inl ⟨.own (.held own), fun _ => by simp [Cell.Agree]⟩
    · refine .inr ⟨?_, ?_⟩ <;> simp [Cell.Agree, Std.ExtTreeMap.getElem?_insert, same]
  case heldWhere p =>
    cases hit : p occurrence.id { scope := occurrence.scope } with
    | true => exact .inl ⟨.held (placed ▸ hit), fun before => filter_insert_same _ _ (before trivial)⟩
    | false => exact .inr ⟨filter_insert_out _ _ hit fun o found => (by rw [absent] at found; cases found),
        filter_insert_out _ _ hit fun o found => by rw [absent', absent] at found; cases found⟩
  case idled unit =>
    by_cases same : v = unit
    · subst same; exact .inl ⟨.own .idled, fun _ => by simp only [Cell.Agree, absent']; exact idleReport_congr _ report⟩
    · exact .inr ⟨idleReport_other _ _ same, idleReport_other _ _ same⟩
  all_goals exact .inr ⟨rfl, rfl⟩

/-- What opening an item writes: the unit's own cells, and each scan an item of one of `kinds` waiting at the occurrence enters. -/
inductive ItemWrites (v : UnitKey) (occurrence : Occurrence) (kinds : OpenKind → Prop) : Cell → Prop where
  | own {c} : Owns v c → ItemWrites v occurrence kinds c
  /-- The item's kind is one of `kinds` as it is created, with the job definitions then suspended (`OpenKind.created`). -/
  | scanned {p} {item : OpenItem} : item.id.occurrence = occurrence.id → item.element = occurrence.element → item.site = .wait →
      (∃ kind suspended, kinds kind ∧ item.kind = kind.created suspended occurrence.element) →
      p item = true →
      ItemWrites v occurrence kinds (.itemsWhere p)

theorem item_covers {v : UnitKey} {occurrence : Occurrence} {kinds : OpenKind → Prop} {τ : ScopeOccurrenceId} {names : NameSet} {s : State}
    (c : Cell) (writes : ItemWrites v occurrence kinds c) (keyed : ¬ c.Scan) : ReaderReads v τ names s c := by
  cases writes with
  | own owned => exact .own owned
  | scanned => exact absurd trivial keyed

/-- Opening the unit's item writes, of what the unit does not own, only the scans of the open items that item enters. -/
theorem openItem_at (own : Of v occurrence.id.ordinal) (kind : OpenKind) {t : State} (at_ : Begun occurrence v t)
    {kinds : OpenKind → Prop} (opens : kinds kind)
    (absent : ∀ index, t.openItems[(⟨occurrence.id, .wait, .fresh v index⟩ : ItemKey)]? = none) :
    LocalAt (Begun occurrence v) (fun t => .ok (t.openItem kind occurrence, ()))
      ⟨ReaderReads v occurrence.scope names s, ItemWrites v occurrence kinds⟩ t := by
  refine LocalAt.step item_covers fun t' at' agree => ⟨rfl, fun c => ?_⟩
  have run := agree _ (.own .running)
  simp only [Cell.Agree, runningOf, Prod.mk.injEq] at run
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := run
  have report := agree _ (.own .idled)
  have absent' := agree (.item ⟨occurrence.id, .wait, .fresh v (t.issueNext + 1)⟩) (.own (.item ⟨_, rfl⟩))
  simp only [Cell.Agree] at report absent'
  have none_ := absent (t.issueNext + 1)
  rw [none_] at absent'
  have suspended : t'.definitionSuspended occurrence.scope = t.definitionSuspended occurrence.scope := funext <|
    definitionSuspended_seen (fun c seen => by cases seen with | scope above => exact agree _ (.placed (.scope above)))
      fun x above => agree _ (.suspension above)
  have key : t'.keyOf occurrence = t.keyOf occurrence :=
    keyOf_seen (fun c seen => by cases seen with | scope above => exact agree _ (.placed (.scope above))) (agree _ (.placed .instanceId))
  rw [openItem_eq, openItem_eq, putItem_eq, putItem_eq]
  simp only [at_.issuing, at'.issuing, r2, none_, absent', Option.bind_none, Option.toList_none, List.flatMap_nil, suspended,
    State.keyOf]
  simp (disch := rfl) only [instanceOf_congr (s := t'), instanceOf_congr (s := t)]
  simp only [State.keyOf, OccurrenceKey.mk.injEq, and_true, true_and] at key
  cases c
  case running =>
    exact .inl ⟨.own .running, fun _ => by simp [Cell.Agree, runningOf, r3, r4, r5, r6, r7, at_.issuing, at'.issuing, key, State.keyOf]⟩
  case issued issue =>
    by_cases one : Issue.fresh v (t.issueNext + 1) = issue
    · subst one; exact .inl ⟨.own (.issued ⟨_, rfl⟩), fun _ => by simp [Cell.Agree]⟩
    · by_cases two : Issue.fresh v t.issueNext = issue
      · subst two; exact .inl ⟨.own (.issued ⟨_, rfl⟩), fun _ => by simp only [Cell.Agree, Std.ExtTreeMap.getElem?_insert, Std.ReflCmp.compare_self, ite_true]⟩
      · refine .inr ⟨?_, ?_⟩ <;> simp [Cell.Agree, Std.ExtTreeMap.getElem?_insert, one, two]
  case item key =>
    by_cases same : (⟨occurrence.id, .wait, .fresh v (t.issueNext + 1)⟩ : ItemKey) = key
    · subst same; exact .inl ⟨.own (.item ⟨_, rfl⟩), fun _ => by simp [Cell.Agree]⟩
    · refine .inr ⟨?_, ?_⟩ <;> simp [Cell.Agree, Std.ExtTreeMap.getElem?_insert, same]
  case itemsWhere p =>
    generalize opened : (
      { id := ⟨occurrence.id, .wait, .fresh v (t.issueNext + 1)⟩
        position := .fresh v t.issueNext
        kind := kind.created (t.definitionSuspended occurrence.scope) occurrence.element
        element := occurrence.element
        scope := occurrence.scope } : OpenItem) = item
    have named : item.id = ⟨occurrence.id, .wait, .fresh v (t.issueNext + 1)⟩ := by rw [← opened]
    simp only [← named] at none_ absent' ⊢
    cases hit : p item with
    | true => exact .inl ⟨.scanned (item := item) (by rw [← opened]) (by rw [← opened]) (by rw [← opened]) ⟨kind, _, opens, by rw [← opened]⟩ hit, fun before => scan_insert item p (before trivial)⟩
    | false => exact .inr ⟨scan_other item p hit fun o found => (by rw [none_] at found; cases found),
        scan_other item p hit fun o found => by rw [absent'] at found; cases found⟩
  case attached host => exact .inr ⟨rfl, rfl⟩
  case idled unit =>
    by_cases same : v = unit
    · subst same; exact .inl ⟨.own .idled, fun _ => idleReport_congr _ report⟩
    · exact .inr ⟨idleReport_other _ _ same, idleReport_other _ _ same⟩
  all_goals exact .inr ⟨rfl, rfl⟩

/-- Entering the unit's own frame writes only what it owns. -/
theorem enterScope_at (own : Of v occurrence.id.ordinal) (name : ElementId) (inputs : List (String × Value)) {t : State} (at_ : Begun occurrence v t)
    (absent : ∀ index, t.scopeMap[occurrence.scope.child name (.fresh v index)]? = none) :
    LocalAt (Begun occurrence v) (fun t => .ok (t.enterScope name occurrence.scope inputs (some occurrence.id)))
      ⟨ReaderReads v occurrence.scope names s, ReaderWrites v occurrence.id⟩ t := by
  have owned : ∀ c, EnterWrites name occurrence.scope (some occurrence.id) t c → Owns v c := fun c writes => by
    have none_ := absent t.issueNext
    cases writes with
    | running => exact .running
    | scope => exact .scope ⟨_, by rw [at_.issuing]⟩
    | binding => exact .binding _ ⟨_, by rw [at_.issuing]⟩
    | bound => exact .bound ⟨_, by rw [at_.issuing]⟩
    | issue => exact .issued ⟨_, by rw [at_.issuing]⟩
    | position => exact .issued ⟨_, by rw [at_.issuing]⟩
    | idled => rw [at_.issuing]; exact .idled
    | owners moved =>
      rcases moved with old | new
      · simp [ownerIn, entered, at_.issuing, none_] at old
      · cases new; exact .owners own
    | left listed => simp [State.calledAt, entered, at_.issuing, none_] at listed
  exact ((enterScope_local name occurrence.scope inputs (some occurrence.id)).at at_).widen
    (fun c reads => .own (owned c reads)) (fun c writes => .own (owned c writes)) fun c writes keyed => .inr (reader_covers c writes keyed)

end Stages

/-! ## The frame the fields are read in -/

/-- The scope occurrences `occurrence` owns are frames its unit entered below its own, each under its key. -/
def Framing (occurrence : Occurrence) (v : UnitKey) (s : State) : Prop :=
  ∀ x ∈ s.owners.getD occurrence.id ∅, (∃ name index, x = occurrence.scope.child name (.fresh v index)) ∧
    ∀ entry, s.scopeMap[x]? = some entry → entry.id = x

theorem ownScope_framed {occurrence : Occurrence} {v : UnitKey} {s s' : State} (own : Of v occurrence.id.ordinal) (framing : Framing occurrence v s)
    (agree : ∀ c, Owns v c → c.Agree s s') :
    s'.ownScope occurrence.id occurrence.scope = s.ownScope occurrence.id occurrence.scope ∧
      (s.ownScope occurrence.id occurrence.scope = occurrence.scope ∨
        ∃ name index, s.ownScope occurrence.id occurrence.scope = occurrence.scope.child name (.fresh v index)) := by
  have index := agree _ (.owners own)
  simp only [Cell.Agree] at index
  have listed : s'.ownedBy occurrence.id = s.ownedBy occurrence.id := by
    unfold State.ownedBy ownedIn
    rw [Std.ExtTreeMap.getD_eq_getD_getElem?, Std.ExtTreeMap.getD_eq_getD_getElem?, index]
    refine filterMap_same _ fun x inside => ?_
    obtain ⟨⟨name, issue, rfl⟩, _⟩ := framing x (by rw [Std.ExtTreeMap.getD_eq_getD_getElem?]; exact Std.ExtTreeMap.mem_keys.mp inside)
    have := agree _ (.scope (parent := occurrence.scope) (element := name) ⟨issue, rfl⟩)
    simp only [Cell.Agree] at this
    rw [this]
  rw [ownScope_eq, ownScope_eq, listed]
  refine ⟨rfl, ?_⟩
  cases hit : (s.ownedBy occurrence.id).find? (·.calledInstance.isNone) with
  | none => exact .inl rfl
  | some entry =>
    right
    have member := List.mem_of_find?_eq_some hit
    unfold State.ownedBy ownedIn at member
    obtain ⟨x, inside, found⟩ := List.mem_filterMap.mp member
    obtain ⟨⟨name, issue, named⟩, keyed⟩ := framing x (Std.ExtTreeMap.mem_keys.mp inside)
    exact ⟨name, issue, (keyed _ (Option.filter_eq_some_iff.mp found).1).trans named⟩

theorem above_child {parent x : ScopeOccurrenceId} {name : ElementId} {issue : Issue} (above : Above (parent.child name issue) x) :
    x = parent.child name issue ∨ Above parent x := by
  unfold Above at above
  rw [ScopeOccurrenceId.child_segments, List.suffix_cons_iff] at above
  exact above.imp (fun same => ScopeOccurrenceId.ext (by rw [same, ScopeOccurrenceId.child_segments])) id

/-! ## The whole unit -/

theorem unissued_held {program : Program} {s : State} (formed : WellFormed program s) {unit : UnitKey} (untabled : Untabled unit s)
    {id : OccurrenceId} (own : Of unit id.ordinal) : s.slots.heldMap[id]? = none := by
  cases found : s.slots.heldMap[id]? with
  | none => rfl
  | some scope =>
    obtain ⟨index, same⟩ := own
    have := (formed.covered.held id scope found).2.2.2.2.2 unit index same
    rw [untabled index] at this
    cases this

/-- The end of a unit that wrote nothing scans nothing, so it reads and writes only what the unit owns. -/
theorem writeEnded_unwritten {ctx : Ctx} {u : UnitKey} {cause : Cause} {element : Option ElementId} {owner : ScopeOccurrenceId} {b : State}
    (issuing : b.issuing = u) (written : Written b) (unwritten : b.writes = []) :
    LocalAt Written (fun s => .ok (writeEnded ctx u cause element owner s, ())) ⟨Owns u, Owns u⟩ b := by
  intro b' written' agree t a ran
  have none_ : ∀ m : HeldMap, m.filter (releasable ctx []) = ∅ := fun m => Std.ExtTreeMap.ext_getElem? fun k => by
    simp [Std.ExtTreeMap.getElem?_filter, releasable, releasableAt]
  obtain ⟨t', ran', cells⟩ := (writeEnded_local (ctx := ctx) (unit := u) (cause := cause) (element := element) (owner := owner)).at written
    b' written' (fun c reads => by
      cases reads with
      | own writes => exact agree c (ended_owns issuing writes)
      | releases reads =>
        rw [unwritten] at reads
        cases reads with
        | held => simp only [Cell.Agree, none_]
        | record _ may => simp [releasableAt] at may
        | scope _ may _ => simp [releasableAt] at may) t a ran
  refine ⟨t', ran', fun c => ⟨fun owned before => ?_, fun unowned => (cells c).2 fun h => unowned (ended_owns issuing h)⟩⟩
  by_cases wrote : EndWrites u b c
  · exact (cells c).1 wrote before
  · have kept := (cells c).2 wrote
    exact kept.1.symm.trans ((agree c owned).trans kept.2)

end Kernel.Proofs.Concurrency.Equal
