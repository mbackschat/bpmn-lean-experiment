module

public import Started
import all Kernel.State
import all Kernel.State.Slots
import all Kernel.State.Busy
import all Kernel.State.Summarized
import all Kernel.State.Removal
import all Kernel.State.MultiInstanceRun
import all Kernel.IL.Reads
import all Kernel.IL.Footprint
import all Kernel.Laws.IL.Reads
import all Kernel.Hooks
import all Kernel.IL.Types
import all Kernel.Feature.Compensation
import all Kernel.Feature.Compensation.Kept

/-! Scratch (K5b Q3, second half): `completed`, which retains the compensation record of an occurrence that completes and moves the
records retained in the scope occurrence it owns outward. A stage-one program throws no compensation, but may declare handlers. -/

@[expose] public section

namespace K5bCompleted

open Kernel Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge K5bOffered K5bWaking K5bWrites K5bLeaves K5bOpens K5bHosted K5bJobs K5bBegins K5bEnters K5bDisarms K5bQueues K5bContests
open Kernel.Laws.State hiding ordered HangsOn
open Kernel.Feature.Compensation (placement ownedScope? isInstance cancelledInstances retainedBefore)

local instance : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t : State} {v : UnitKey}

/-! ## The question it asks, and the one write -/

/-- What a completion does to the retained records. -/
inductive Retention where
  | nothing
  | moves (taken : List Issue) (added : List Compensable)
  | keeps (taken : List Issue) (record : Issue → Compensable)

def plan (ctx : Ctx) (occurrence : Occurrence) (state : State) : Retention :=
  match placement ctx occurrence state with
  | none => .nothing
  | some (handler, target) =>
    let owned := ownedScope? ctx occurrence state
    let inner := ((owned.map fun scope => state.slots.compensation.retainedWithin [scope.id]).getD []).mergeSort (retainedBefore ctx)
    if handler.isNone && inner.isEmpty then .nothing else
    let body := ((ctx.program.element? occurrence.element).bind (·.envelope?)).any (·.multiInstance.isSome)
    let grouped := (ctx.program.options.implicitCompensation == .everySubProcess || body) && !inner.isEmpty
    let taken := inner.map (·.completion)
    if handler.isNone && !grouped then .moves taken (inner.map fun record => { record with scope := target })
    else
      let inside := handler.all fun handler => ((ctx.program.element? handler).bind (·.header.parent)) == some occurrence.element
      let locals (scope : ScopeOccurrenceId) := state.variables.getD scope ∅
      let own := (owned.map (locals ·.id)).getD ∅
      let iteration := if isInstance occurrence state then locals occurrence.scope else ∅
      let snapshot := if inside then iteration.foldl (fun kept name value => kept.insertIfNew name value) own else ∅
      .keeps taken fun completion =>
        { subject := occurrence.element, handler, scope := target, occurrence := state.keyOf occurrence, completion,
          closure := state.completionBase, rank := ctx.issueRank completion, snapshot, children := Feature.Compensation.childRecords (inner.flatMap Feature.Compensation.keptRecords) }

def carry : Retention → State → Outcome
  | .nothing, u => .ok u
  | .moves taken added, u => .ok (u.retain taken added)
  | .keeps taken record, u => .ok (u.issuePosition.1.retain taken [record u.issuePosition.2])

theorem completed_eq (occurrence : Occurrence) (u : State) : Feature.Compensation.completed ctx occurrence u = carry (plan ctx occurrence u) u := by
  unfold Feature.Compensation.completed plan
  cases placement ctx occurrence u with
  | none => rfl
  | some both =>
    obtain ⟨handler, target⟩ := both
    dsimp only
    split
    · rfl
    · split
      · rfl
      · have named : u.issuePosition.1.keyOf occurrence = u.keyOf occurrence := by
          rw [keyOf_eq_key, keyOf_eq_key]; rw [key_in, key_in]; rfl
        unfold carry
        rw [← named]
        rfl

/-! ## What it touches -/

/-- The scope occurrences `id` owns. -/
def Owning (s : State) (id : OccurrenceId) (x : ScopeOccurrenceId) : Prop := x ∈ s.owners.getD id ∅

inductive RetainReads (occurrence : Occurrence) (s : State) : Cell → Prop where
  | running : RetainReads occurrence s .running
  | completionBase : RetainReads occurrence s .completionBase
  | owners : RetainReads occurrence s (.owners occurrence.id)
  | closed {x c} : Owning s occurrence.id x → Closed s occurrence.id x c → RetainReads occurrence s c
  | named {c} : NamedReads occurrence.scope s c → RetainReads occurrence s c
  | item (name) : isInstance occurrence s = true → RetainReads occurrence s (.binding occurrence.scope name)
  | own {c} : Owns s.issuing c → RetainReads occurrence s c

inductive RetainWrites (occurrence : Occurrence) (s : State) : Cell → Prop where
  | running : RetainWrites occurrence s .running
  | issued : RetainWrites occurrence s (.issued (.fresh s.issuing s.issueNext))
  | retained : RetainWrites occurrence s (.retained (.fresh s.issuing s.issueNext))
  | touched : RetainWrites occurrence s (.touchedRecord (.fresh s.issuing s.issueNext))
  | moved {x issue record} : Owning s occurrence.id x → s.slots.compensation.retained[issue]? = some record → record.scope = x → RetainWrites occurrence s (.retained issue)
  | marked {x issue record} : Owning s occurrence.id x → s.slots.compensation.retained[issue]? = some record → record.scope = x → RetainWrites occurrence s (.touchedRecord issue)

def retainCells (occurrence : Occurrence) (s : State) : Kernel.Proofs.Concurrency.Equal.Footprint := ⟨RetainReads occurrence s, RetainWrites occurrence s⟩

theorem retain_covers {occurrence : Occurrence} (c : Cell) (written : (retainCells occurrence s).writes c) (_ : ¬ c.Scan) : (retainCells occurrence s).reads c := by
  cases written with
  | running => exact .running
  | issued => exact .own (.issued ⟨_, rfl⟩)
  | retained => exact .own (.retained ⟨_, rfl⟩)
  | touched => exact .own (.touchedRecord ⟨_, rfl⟩)
  | moved owns found lies => exact .closed owns (.retained found lies)
  | marked owns found lies => exact .closed owns (.touched found lies)

/-- What a state a completion retains in holds: a retained record is keyed by its own completion, and in the scope occurrences the completing
occurrence owns the records are those of `s`, since nothing runs there any more. -/
structure Retaining (ctx : Ctx) (occurrence : Occurrence) (s u : State) : Prop where
  formed : WellFormed ctx.program u
  keyed : ∀ (issue : Issue) (record : Compensable), u.slots.compensation.retained[issue]? = some record → record.completion = issue
  same : ∀ (issue : Issue) (record : Compensable), Owning s occurrence.id record.scope →
    (u.slots.compensation.retained[issue]? = some record ↔ s.slots.compensation.retained[issue]? = some record)

/-! ## The question reads its cells -/

theorem mapped_same {x : ScopeOccurrenceId} {s s' : State} (agree : ∀ name, (Cell.binding x name).Agree s s') : s'.variables.getD x ∅ = s.variables.getD x ∅ := by
  refine Std.ExtTreeMap.ext_getElem? fun name => ?_
  have := agree name
  simp only [Cell.Agree] at this
  simp only [Std.ExtTreeMap.getD_eq_getD_getElem?]
  cases one : s.variables[x]? <;> cases two : s'.variables[x]? <;> simpa [one, two] using this

theorem retainedWithin_same {ctx : Ctx} {occurrence : Occurrence} {s s' : State} (at_ : Retaining ctx occurrence s s) (at' : Retaining ctx occurrence s s') {x : ScopeOccurrenceId}
    (owns : Owning s occurrence.id x) : s'.slots.compensation.retainedWithin [x] = s.slots.compensation.retainedWithin [x] := by
  rw [retainedWithin_eq at_.formed.retainedIn, retainedWithin_eq at'.formed.retainedIn]
  rw [Keyed.values_eq, Keyed.values_eq, ← Keyed.values_filter_val, ← Keyed.values_filter_val]
  refine congrArg _ (Std.ExtTreeMap.ext_getElem? fun issue => ?_)
  refine Option.ext fun record => ?_
  simp only [Std.ExtTreeMap.getElem?_filter', Option.filter_eq_some_iff]
  constructor <;> rintro ⟨found, lies⟩ <;> refine ⟨?_, lies⟩ <;> have here : record.scope = x := by simpa using lies
  · exact (at'.same issue record (here ▸ owns)).mp found
  · exact (at'.same issue record (here ▸ owns)).mpr found

theorem owning_entry {occurrence : Occurrence} (formed : WellFormed ctx.program s) {entry : ScopeOccurrence} (member : entry ∈ s.ownedBy occurrence.id) :
    Owning s occurrence.id entry.id ∧ s.scopeMap[entry.id]? = some entry := by
  unfold State.ownedBy ownedIn at member
  obtain ⟨x, inside, found⟩ := List.mem_filterMap.mp member
  have stored := (Option.filter_eq_some_iff.mp found).1
  have keyed := formed.distinct.scopesKeyed _ _ stored
  rw [keyed]
  exact ⟨Std.ExtTreeMap.mem_keys.mp inside, stored⟩

/-- An instance runs in a scope occurrence where the loop's record seats one there. -/
theorem seated_any {program : Program} {u : State} (formed : WellFormed program u) {body : OccurrenceId} {x : ScopeOccurrenceId} :
    (u.slots.multiInstanceMap[body]?).any (·.active.contains x) = ((u.slots.multiInstanceMap[body]?).bind fun run => (run.asRun body).activeIndex x).isSome := by
  cases found : u.slots.multiInstanceMap[body]? with
  | none => rfl
  | some record =>
    have run : record.asRun body ∈ u.slots.multiInstances := by
      rw [multiInstances_eq]; exact mem_multiInstanceList.mpr (by simpa only [run_occurrence, record_run] using found)
    have compact := (formed.settled.coherent _ run).compact
    have active : (record.asRun body).active = record.active := rfl
    rw [active] at compact
    simp only [Option.any_some, Option.bind_some, activeIndex_def, active, Std.ExtTreeMap.getD_eq_getD_getElem?]
    rw [Std.ExtTreeMap.contains_eq_isSome_getElem?]
    cases inner : record.active[x]? with
    | none => simp
    | some items =>
      obtain ⟨item, full⟩ := compact x (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [inner]; rfl))
      rw [Std.ExtTreeMap.getD_eq_getD_getElem?, inner, Option.getD_some] at full
      cases least : items.minKey? with
      | none => rw [Std.ExtTreeMap.minKey?_eq_none_iff.mp least] at full; simp at full
      | some _ => simp [least]

/-- Whether a scope occurrence is an instance's reads what names it. -/
theorem role_seen {program : Program} {x : ScopeOccurrenceId} {s s' : State} (formed : WellFormed program s) (formed' : WellFormed program s') (agree : ∀ c, NamedReads x s c → c.Agree s s') : scopeRole s' x = scopeRole s x := by
  have here : s'.scopeMap[x]? = s.scopeMap[x]? := agree _ (.inl (.scope (List.suffix_refl _)))
  have holderCell : s'.slots.compensation.holders.getD x ∅ = s.slots.compensation.holders.getD x ∅ :=
    Std.ExtTreeMap.ext_contains_unit fun key => agree _ (.inr (.inr (.inl ⟨key, rfl⟩)))
  have held : s'.slots.compensation.held x = s.slots.compensation.held x := by
    unfold Compensations.held Compensations.holder?
    rw [holderCell]
    cases least : (s.slots.compensation.holders.getD x ∅).minKey? with
    | none => rfl
    | some key =>
      have run := agree _ (.inr (.inr (.inr (.inr (.inl ⟨key, least, rfl⟩)))))
      simp only [Cell.Agree] at run
      simp only [Option.bind_some, run]
  have inn : s'.scopeOf? x = s.scopeOf? x := by simp only [State.scopeOf?, here]
  have owner : ((s'.scopeOf? x).bind (·.occurrence)).bind s'.occurrence? = ((s.scopeOf? x).bind (·.occurrence)).bind s.occurrence? := by
    rw [inn]
    cases found : s.scopeOf? x with
    | none => rfl
    | some entry =>
      cases named : entry.occurrence with
      | none => simp [named]
      | some id =>
        simp only [Option.bind_some, named]
        exact occurrence?_seen (agree _ (.inr (.inr (.inr (.inl ⟨entry, id, (Option.filter_eq_some_iff.mp found).1, named, .inl rfl⟩)))))
  have running : instanceRunning (fun body => (s'.scopeOf? body).bind (·.occurrence)) s'.slots.multiInstanceMap x =
      instanceRunning (fun body => (s.scopeOf? body).bind (·.occurrence)) s.slots.multiInstanceMap x := by
    unfold instanceRunning
    cases parent : x.parent? with
    | none => rfl
    | some p =>
      have above : Above x p := by
        obtain ⟨segment, h⟩ := Laws.State.ScopeOccurrenceId.parent?_eq_some.mp parent
        exact ⟨[segment], by simp [h]⟩
      have up : s'.scopeOf? p = s.scopeOf? p := by
        have := agree _ (.inl (.scope above)); simp only [Cell.Agree] at this; simp only [State.scopeOf?, this]
      simp only [Option.bind_some, up]
      cases found : s.scopeOf? p with
      | none => rfl
      | some entry =>
        cases named : entry.occurrence with
        | none => simp [named]
        | some body =>
          simp only [Option.bind_some, named]
          have seat := agree _ (.inr (.inr (.inr (.inr (.inr ⟨p, entry, body, parent, (Option.filter_eq_some_iff.mp found).1, named, .inl rfl⟩)))))
          simp only [Cell.Agree, seatIn] at seat
          rw [seated_any formed, seated_any formed', seat]
  unfold scopeRole
  simp only [held, owner, running]

theorem plan_seen {occurrence : Occurrence} {s' : State} (at_ : Retaining ctx occurrence s s) (at' : Retaining ctx occurrence s s') (agree : ∀ c, RetainReads occurrence s c → c.Agree s s') :
    plan ctx occurrence s' = plan ctx occurrence s := by
  have named : ∀ c, NamedReads occurrence.scope s c → c.Agree s s' := fun c read => agree c (.named read)
  have entries : ∀ x, Owning s occurrence.id x → s'.scopeMap[x]? = s.scopeMap[x]? := fun x owns => agree _ (.closed owns .scope)
  have owned : s'.ownedBy occurrence.id = s.ownedBy occurrence.id :=
    ownedBy_seen (agree _ .owners) fun k inside => entries k (Std.ExtTreeMap.mem_keys.mp inside)
  have localized : s'.localScope? occurrence.id = s.localScope? occurrence.id := by simp only [State.localScope?, owned]
  have here : s'.scopeOf? occurrence.scope = s.scopeOf? occurrence.scope := by
    have := named _ (.inl (.scope (List.suffix_refl _))); simp only [Cell.Agree] at this; simp only [State.scopeOf?, this]
  have interrupted : s'.interruptedIn occurrence.id = s.interruptedIn occurrence.id := by
    simp only [State.interruptedIn, localized]
    cases found : s.localScope? occurrence.id with
    | none => rfl
    | some x =>
      obtain ⟨entry, inside, lies⟩ := localScope?_owned found
      have listed : entry ∈ s.ownedBy occurrence.id := by
        rw [ownedBy_eq at_.formed.owners]; simpa using ⟨inside.1, inside.2.1⟩
      have mark := agree _ (.closed (owning_entry at_.formed listed).1 .interrupted)
      simp only [Cell.Agree] at mark
      simp only [Option.any_some, ← lies, Std.ExtTreeMap.contains_eq_isSome_getElem?, mark]
  have instanced : isInstance occurrence s' = isInstance occurrence s := by
    unfold isInstance runsAsInstance; rw [here, role_seen at_.formed at'.formed named]
  have cancelled : cancelledInstances ctx occurrence s' = cancelledInstances ctx occurrence s := by
    unfold cancelledInstances
    cases ctx.program.options.cancelledInstanceCompensation with
    | compensable => rfl
    | notCompensable =>
      dsimp only
      have stands : ∀ {u : State}, WellFormed ctx.program u → ∀ run, u.slots.multiInstanceMap[occurrence.id]? = some run → Owning u occurrence.id run.scope := fun {u} formed run found => by
        obtain ⟨standing, owns⟩ := formed.covered.bodies _ _ found
        obtain ⟨entry, stored⟩ := Option.isSome_iff_exists.mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp (scopeMap_of_ids formed.distinct standing))
        exact (formed.owners.members _ _).mpr (by
          unfold ownerIn; rw [stored]
          exact (owns entry (by rw [scopes_eq]; exact mem_scopeList.mpr ⟨_, stored⟩) (formed.distinct.scopesKeyed _ _ stored)).2)
      have index := agree _ .owners
      simp only [Cell.Agree] at index
      suffices same : s'.slots.multiInstanceMap[occurrence.id]? = s.slots.multiInstanceMap[occurrence.id]? by rw [same]
      cases found : s.slots.multiInstanceMap[occurrence.id]? with
      | some run =>
        have := agree _ (.closed (stands at_.formed run found) (.body fun run' found' => by rw [Option.some.inj (found.symm.trans found')]))
        simp only [Cell.Agree] at this
        rw [this, found]
      | none =>
        cases found' : s'.slots.multiInstanceMap[occurrence.id]? with
        | none => rfl
        | some run' =>
          have owns := stands at'.formed run' found'
          unfold Owning at owns
          rw [Std.ExtTreeMap.getD_eq_getD_getElem?, index, ← Std.ExtTreeMap.getD_eq_getD_getElem?] at owns
          have := agree _ (.closed owns (.body fun _ is => by rw [found] at is; cases is))
          simp only [Cell.Agree, found, found'] at this
          cases this
  have placed : placement ctx occurrence s' = placement ctx occurrence s := by
    unfold placement; simp only [interrupted, instanced, cancelled, here]
  have inn : ownedScope? ctx occurrence s' = ownedScope? ctx occurrence s := by unfold ownedScope?; rw [owned]
  have keyed : s'.keyOf occurrence = s.keyOf occurrence := keyOf_seen (fun c chain => named c (.inl chain)) (named _ (.inr (.inl rfl)))
  have base := agree _ .completionBase
  simp only [Cell.Agree] at base
  have within : ((ownedScope? ctx occurrence s).map fun scope => s'.slots.compensation.retainedWithin [scope.id]) =
      (ownedScope? ctx occurrence s).map fun scope => s.slots.compensation.retainedWithin [scope.id] := by
    cases found : ownedScope? ctx occurrence s with
    | none => rfl
    | some entry =>
      unfold ownedScope? at found
      split at found
      · exact congrArg some (retainedWithin_same at_ at' (owning_entry at_.formed (List.mem_of_mem_head? found)).1)
      · cases found
  have locals : ((ownedScope? ctx occurrence s).map fun scope => s'.variables.getD scope.id ∅) = (ownedScope? ctx occurrence s).map fun scope => s.variables.getD scope.id ∅ := by
    cases found : ownedScope? ctx occurrence s with
    | none => rfl
    | some entry =>
      unfold ownedScope? at found
      split at found
      · exact congrArg some (mapped_same fun name => agree _ (.closed (owning_entry at_.formed (List.mem_of_mem_head? found)).1 (.binding name)))
      · cases found
  have iteration : (if isInstance occurrence s then s'.variables.getD occurrence.scope ∅ else ∅) = if isInstance occurrence s then s.variables.getD occurrence.scope ∅ else ∅ := by
    by_cases is : isInstance occurrence s = true
    · rw [ite_eq_left is, ite_eq_left is]; exact mapped_same fun name => agree _ (.item name is)
    · rw [ite_eq_right is, ite_eq_right is]
  unfold plan
  rw [placed]
  cases placement ctx occurrence s with
  | none => rfl
  | some both => simp only [inn, within, locals, instanced, iteration, keyed, base]

/-! ## The write -/

theorem adding_same {α β : Type} {records records' : Records α} (key : β → Issue) (value : β → α) {k : Issue} (same : records'[k]? = records[k]?) (added : List β) :
    (records'.adding key value added)[k]? = (records.adding key value added)[k]? := by
  unfold Records.adding
  induction added generalizing records records' with
  | nil => exact same
  | cons head rest ih => exact ih (by simp only [Std.ExtTreeMap.getElem?_insert, same])

/-- The keys a retention writes. -/
def Kept (taken : List Issue) (added : List Compensable) (k : Issue) : Prop := k ∈ taken ∨ ∃ record ∈ added, record.completion = k

theorem retain_cell {s s' : State} (taken : List Issue) (added : List Compensable) (k : Issue) :
    ((Cell.retained k).Agree s s' → (Cell.retained k).Agree (s.retain taken added) (s'.retain taken added)) ∧
    ((Cell.touchedRecord k).Agree s s' → (Cell.touchedRecord k).Agree (s.retain taken added) (s'.retain taken added)) ∧
    (¬ Kept taken added k → (Cell.retained k).Agree s (s.retain taken added) ∧ (Cell.touchedRecord k).Agree s (s.retain taken added)) := by
  simp only [Cell.Agree, retain_eq]
  refine ⟨fun same => adding_same _ _ (by rw [without_getElem?, without_getElem?, same]) _, fun same => adding_same _ _ (by rw [without_getElem?, without_getElem?, same]) _, fun apart => ?_⟩
  have outside : k ∉ taken := fun inside => apart (.inl inside)
  have absent : ∀ record ∈ added, record.completion ≠ k := fun record inside same => apart (.inr ⟨record, inside, same⟩)
  constructor <;> rw [adding_getElem?_of_absent _ _ _ _ absent, without_getElem?, ite_eq_right outside]

/-- What a plan writes: the records it takes, and those it adds under the position issued next. -/
def Planned (s : State) : Retention → Issue → Prop
  | .nothing, _ => False
  | .moves taken added, k => Kept taken added k
  | .keeps taken record, k => Kept taken [record (.fresh s.issuing s.issueNext)] k

theorem carry_runs {Holds : State → Prop} (r : Retention) {F : Kernel.Proofs.Concurrency.Equal.Footprint} (covers : ∀ c, F.writes c → ¬ c.Scan → F.reads c)
    (running : F.reads .running) (writing : F.writes .running) (issued : F.writes (.issued (.fresh s.issuing s.issueNext)))
    (kept : ∀ k, Planned s r k → F.writes (.retained k) ∧ F.writes (.touchedRecord k)) : Runs Holds (lift (carry r)) F s := by
  refine ⟨fun s' _ agree t a ran => ?_, fun s' _ _ e failed => by cases r <;> cases failed⟩
  have runs := agree _ running
  simp only [Cell.Agree, runningOf, Prod.mk.injEq] at runs
  obtain ⟨issuing, next, tokens, signals, intents, writes, draft⟩ := runs
  have own : ∀ {c}, F.writes c → (c.Scan → c.Agree s s') → c.Agree s s' := fun {c} written scan => by
    by_cases keyed : c.Scan
    · exact scan keyed
    · exact agree c (covers c written keyed)
  cases r with
  | nothing => cases ran; exact ⟨s', rfl, fun c => ⟨fun written scan => own written scan, fun _ => ⟨.refl c _, .refl c _⟩⟩⟩
  | moves taken added =>
    cases ran
    refine ⟨s'.retain taken added, rfl, fun c => ?_⟩
    have cells := retain_cell (s := s) (s' := s') taken added
    have cells' := retain_cell (s := s') (s' := s') taken added
    cases c
    case retained k => exact ⟨fun written scan => (cells k).1 (own written scan), fun unwritten => ⟨((cells k).2.2 fun is => unwritten (kept k is).1).1, ((cells' k).2.2 fun is => unwritten (kept k is).1).1⟩⟩
    case touchedRecord k => exact ⟨fun written scan => (cells k).2.1 (own written scan), fun unwritten => ⟨((cells k).2.2 fun is => unwritten (kept k is).2).2, ((cells' k).2.2 fun is => unwritten (kept k is).2).2⟩⟩
    all_goals exact ⟨fun written scan => own written scan, fun _ => ⟨rfl, rfl⟩⟩
  | keeps taken record =>
    cases ran
    have issue : s'.issuePosition.2 = s.issuePosition.2 := by simp only [State.issuePosition, State.issue, issuing, next]
    refine ⟨s'.issuePosition.1.retain taken [record s'.issuePosition.2], rfl, fun c => ?_⟩
    rw [issue]
    have cells := retain_cell (s := s.issuePosition.1) (s' := s'.issuePosition.1) taken [record s.issuePosition.2]
    have cells' := retain_cell (s := s'.issuePosition.1) (s' := s'.issuePosition.1) taken [record s.issuePosition.2]
    cases c
    case retained k => exact ⟨fun written scan => (cells k).1 (own written scan), fun unwritten => ⟨((cells k).2.2 fun is => unwritten (kept k is).1).1, ((cells' k).2.2 fun is => unwritten (kept k is).1).1⟩⟩
    case touchedRecord k => exact ⟨fun written scan => (cells k).2.1 (own written scan), fun unwritten => ⟨((cells k).2.2 fun is => unwritten (kept k is).2).2, ((cells' k).2.2 fun is => unwritten (kept k is).2).2⟩⟩
    case running => exact ⟨fun _ _ => by simp only [Cell.Agree, runningOf, State.issuePosition, State.issue, State.retain, issuing, next, tokens, signals, intents, writes, draft], fun unwritten => absurd writing unwritten⟩
    case issued k =>
      refine ⟨fun written scan => ?_, fun unwritten => ?_⟩
      · have same := own written scan
        simp only [Cell.Agree] at same
        simp only [Cell.Agree, State.issuePosition, State.issue, State.retain, issuing, next, Std.ExtTreeMap.getElem?_insert, same]
      · have apart : ¬ (compare (Issue.fresh s.issuing s.issueNext) k = .eq) := fun is => unwritten (Std.LawfulEqCmp.eq_of_compare is ▸ issued)
        constructor <;> simp only [Cell.Agree, State.issuePosition, State.issue, State.retain, issuing, next, Std.ExtTreeMap.getElem?_insert, ite_eq_right apart]
    all_goals exact ⟨fun written scan => own written scan, fun _ => ⟨rfl, rfl⟩⟩

/-- A completion takes the records retained in the scope occurrence its occurrence owns, and adds none but under those positions or its own. -/
theorem plan_kept {occurrence : Occurrence} (at_ : Retaining ctx occurrence s s) (k : Issue) (planned : Planned s (plan ctx occurrence s) k) :
    k = .fresh s.issuing s.issueNext ∨ ∃ x record, Owning s occurrence.id x ∧ s.slots.compensation.retained[k]? = some record ∧ record.scope = x := by
  have inner : ∀ record ∈ (((ownedScope? ctx occurrence s).map fun scope => s.slots.compensation.retainedWithin [scope.id]).getD []).mergeSort (retainedBefore ctx),
      ∃ x, Owning s occurrence.id x ∧ s.slots.compensation.retained[record.completion]? = some record ∧ record.scope = x := fun record inside => by
    have inside := List.mem_mergeSort.mp inside
    cases found : ownedScope? ctx occurrence s with
    | none => rw [found] at inside; cases inside
    | some entry =>
      rw [found, Option.map_some, Option.getD_some, retainedWithin_eq at_.formed.retainedIn] at inside
      obtain ⟨member, lies⟩ := List.mem_filter.mp inside
      obtain ⟨issue, stored⟩ := Keyed.mem_values_iff.mp member
      have lies : record.scope = entry.id := by simpa using lies
      unfold ownedScope? at found
      split at found
      · exact ⟨entry.id, (owning_entry at_.formed (List.mem_of_mem_head? found)).1, by rw [at_.keyed _ _ stored]; exact stored, lies⟩
      · cases found
  have of : ∀ record ∈ (((ownedScope? ctx occurrence s).map fun scope => s.slots.compensation.retainedWithin [scope.id]).getD []).mergeSort (retainedBefore ctx), record.completion = k →
      ∃ x record, Owning s occurrence.id x ∧ s.slots.compensation.retained[k]? = some record ∧ record.scope = x := fun record inside same => by
    obtain ⟨x, owns, found, lies⟩ := inner record inside
    exact ⟨x, record, owns, same ▸ found, lies⟩
  revert planned
  unfold plan
  cases placement ctx occurrence s with
  | none => exact False.elim
  | some both =>
    dsimp only
    by_cases idle : (both.1.isNone && ((((ownedScope? ctx occurrence s).map fun scope => s.slots.compensation.retainedWithin [scope.id]).getD []).mergeSort (retainedBefore ctx)).isEmpty) = true
    · rw [ite_eq_left idle]; exact False.elim
    · rw [ite_eq_right idle]
      split
      · rintro (taken | ⟨added, inside, same⟩)
        · obtain ⟨record, inside, same⟩ := List.mem_map.mp taken
          exact .inr (of record inside same)
        · obtain ⟨record, member, rfl⟩ := List.mem_map.mp inside
          exact .inr (of record member same)
      · rintro (taken | ⟨added, inside, same⟩)
        · obtain ⟨record, inside, same⟩ := List.mem_map.mp taken
          exact .inr (of record inside same)
        · rw [List.mem_singleton.mp inside] at same
          exact .inl same.symm

/-! ## The hook -/

/-- All that stands within `x`, its own element included: what a loop's body that ends early takes along. -/
def Beneath (s : State) (x : ScopeOccurrenceId) (place : Place) : Prop := place.scope ∈ s.scopeMap ∧ Above place.scope x

/-- What completing an occurrence of `owner` does: it ends what hangs on it, and an instance works alone in its scope occurrence. The body
of a loop that ends `early` takes the instances still in it along, with what the conditions there read (`Laws.Flow.EarlyEnd`). -/
def retiringEffect (ctx : Ctx) (owner : Element) (host : Occurrence) (early : Bool) (s : State) : Effect :=
  { completingEffect ctx owner host with
    sole := fun x => isInstance host s = true ∧ x = host.scope
    reads := fun cell => (completingEffect ctx owner host).reads cell ∨ early = true ∧ ∃ x, Owning s host.id x ∧
      ∃ (key : ItemKey) (item : OpenItem), s.openItems[key]? = some item ∧ Above key.occurrence.scope x ∧ conditionReads ctx item.element cell.2
    removes := fun removed => early = true ∧ ∃ x, Owning s host.id x ∧ removed = Beneath s x }

/-- What a loop's body that ends early owes: some visit of the unit withdraws each scope occurrence it owns. -/
def Charged (ctx : Ctx) (s : State) (bounded : Laws.Flow.Region → (Place → Prop) → Prop) (unit : Laws.Flow.WorkUnit) (host : OccurrenceId) : Prop :=
  ∀ x, Owning s host x → ∃ visit chain region, Laws.Flow.Walked ctx.program unit visit chain ∧ Laws.Flow.VisitWithdraws ctx.program unit.walk chain visit region ∧
    bounded region (Beneath s x) ∧ ∀ (key : ItemKey) item, s.openItems[key]? = some item → Above key.occurrence.scope x → K5bStarted.Removable ctx region item

theorem retiring_sound (edge : ctx.program.options.conditionalRetrigger = .edge) {owner : Element} {host : Occurrence} {bounded : Laws.Flow.Region → (Place → Prop) → Prop} {unit : Laws.Flow.WorkUnit}
    {early : Bool} (acts : Laws.Flow.Acts ctx.program unit owner) (charged : early = true → Charged ctx s bounded unit host.id) :
    Kernel.Proofs.Concurrency.Bridge.Sound ctx.program bounded (unit.account ctx.program) (retiringEffect ctx owner host early s) :=
  have sound := completing_sound (host := host) (bounded := bounded) edge acts
  { sound with
    reads := fun cell held => by
      rcases held with held | ⟨ends, x, owns, key, item, found, above, trigger, condition, holds⟩
      · exact sound.reads cell held
      · obtain ⟨visit, chain, region, walked, withdraws, _, lies⟩ := charged ends x owns
        exact ⟨_, ⟨_, _, walked, .inr ⟨_, .inl ((lies key item found above).lifetime withdraws condition), rfl⟩⟩, by rw [edge]; exact holds⟩
    withdraws := fun removed same => by
      obtain ⟨ends, x, owns, rfl⟩ := same
      obtain ⟨visit, chain, region, walked, withdraws, within, _⟩ := charged ends x owns
      exact ⟨region, ⟨visit, chain, walked, withdraws⟩, within⟩ }

/-- What `completed` touches, and that an effect that closes what the occurrence owns tells of it, whatever the occurrence is of. -/
theorem completed_told (wired : K5bAccuracy.Wired ctx) {occurrence : Occurrence} (at_ : Retaining ctx occurrence s s) (issuing : s.issuing = v)
    (stands : occurrence.scope ∈ s.scopeMap) :
    Runs (Retaining ctx occurrence s) (lift (Registry.hooks.completed ctx occurrence)) (retainCells occurrence s) s ∧
      (∀ effect, effect.places ⟨occurrence.scope, occurrence.element⟩ → s.slots.compensation.holders.getD occurrence.scope ∅ = ∅ →
        (Unhosts (conditionReads ctx) ctx.program s effect occurrence.id ∨ (∃ item held, Takes (conditionReads ctx) ctx.program s effect item held ∧ item.id.occurrence = occurrence.id) ∨
          ∃ x, Owning s occurrence.id x) →
        (∀ x, Owning s occurrence.id x → Closing (conditionReads ctx) ctx.program s effect occurrence.id x) →
        (isInstance occurrence s = true → Solely s effect occurrence.scope) → Told (conditionReads ctx) ctx.program v s effect (retainCells occurrence s)) := by
  refine ⟨?_, fun effect places free root closes sole => ⟨fun c written => ?_, fun c read => ?_⟩⟩
  · have one := carry_runs (Holds := Retaining ctx occurrence s) (plan ctx occurrence s) (F := retainCells occurrence s) retain_covers .running .running .issued fun k planned => by
      rcases plan_kept at_ k planned with rfl | ⟨x, record, owns, found, lies⟩
      · exact ⟨.retained, .touched⟩
      · exact ⟨.moved owns found lies, .marked owns found lies⟩
    have same : ∀ u, Registry.hooks.completed ctx occurrence u = carry (plan ctx occurrence u) u := fun u => by rw [Laws.Registry.hooks_completed]; exact completed_eq occurrence u
    refine ⟨fun s' holds agree t a ran => ?_, fun s' holds agree e failed => ?_⟩
    · have ran : lift (carry (plan ctx occurrence s)) s = .ok (t, a) := by rw [← ran]; simp only [lift, same]
      obtain ⟨t', ran', cells⟩ := one.located s' holds agree t a ran
      exact ⟨t', by rw [← ran']; simp only [lift, same, plan_seen at_ holds agree], cells⟩
    · have failed : lift (carry (plan ctx occurrence s)) s = .error e := by rw [← failed]; simp only [lift, same]
      obtain ⟨e', failed'⟩ := one.fails s' holds agree e failed
      exact ⟨e', by rw [← failed']; simp only [lift, same, plan_seen at_ holds agree]⟩
  · subst issuing
    cases written with
    | running => exact .own .running
    | issued => exact .own (.issued ⟨_, rfl⟩)
    | retained => exact .own (.retained ⟨_, rfl⟩)
    | touched => exact .own (.touchedRecord ⟨_, rfl⟩)
    | moved owns found lies => exact .closing (closes _ owns) (.retained found lies)
    | marked owns found lies => exact .closing (closes _ owns) (.touched found lies)
  · cases read with
    | running => exact .own .running
    | completionBase => exact .completionBase
    | owners =>
      rcases root with ends | ⟨item, held, takes, same⟩ | ⟨x, owns⟩
      · exact .unhosting ends .owners
      · exact .held takes (same ▸ .owners)
      · exact .closing (closes _ owns) .owners
    | closed owns closed => exact .closing (closes _ owns) closed
    | named named => exact .named places stands (List.suffix_refl _) free named
    | item name is => exact .solely (sole is) ⟨name, rfl⟩
    | own own => exact .own (issuing ▸ own)

/-- **The second half of Q3 for `completed`.** -/
theorem completed_held (wired : K5bAccuracy.Wired ctx) {occurrence : Occurrence} {owner : Element} (at_ : Retaining ctx occurrence s s) (issuing : s.issuing = v)
    (stands : occurrence.scope ∈ s.scopeMap) :
    Runs (Retaining ctx occurrence s) (lift (Registry.hooks.completed ctx occurrence)) (retainCells occurrence s) s ∧
      (∀ effect, effect.places ⟨occurrence.scope, occurrence.element⟩ → s.slots.compensation.holders.getD occurrence.scope ∅ = ∅ →
        (Unhosts (conditionReads ctx) ctx.program s effect occurrence.id ∨ (∃ item held, Takes (conditionReads ctx) ctx.program s effect item held ∧ item.id.occurrence = occurrence.id) ∨
          ∃ x, Owning s occurrence.id x) →
        (∀ x, Owning s occurrence.id x → Closing (conditionReads ctx) ctx.program s effect occurrence.id x) →
        (isInstance occurrence s = true → Solely s effect occurrence.scope) → Told (conditionReads ctx) ctx.program v s effect (retainCells occurrence s)) ∧
      ∀ bounded unit early, Laws.Flow.Acts ctx.program unit owner → (early = true → Charged ctx s bounded unit occurrence.id) →
        Kernel.Proofs.Concurrency.Bridge.Sound ctx.program bounded (unit.account ctx.program) (retiringEffect ctx owner occurrence early s) :=
  ⟨(completed_told wired at_ issuing stands).1, (completed_told wired at_ issuing stands).2, fun _ _ _ acts charged => retiring_sound wired.edge acts charged⟩

end K5bCompleted

#print axioms K5bCompleted.completed_held
