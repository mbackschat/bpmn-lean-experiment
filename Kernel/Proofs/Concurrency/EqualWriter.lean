module

public import Kernel.Proofs.Concurrency.EqualTask
public import Kernel.Proofs.Concurrency.EqualNames
import all Kernel.State
import all Kernel.State.Busy
import all Kernel.State.Reach
import all Kernel.State.Removal
import all Kernel.Hooks
import all Kernel.Feature.Work
import all Kernel.Feature.Data
import all Kernel.Laws.IL.Reads

/-! # Spike: the unit of a plain writing Task is local

Its footprint is what the unit owns and five shared reads: the place it runs in, the names its outputs read, where its
writes land, and the held entries its writes may release. It writes, of what it does not own, the names it writes in the
frames above it. Every clause is stated in State, IL and Step vocabulary. -/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Equal

open Kernel Kernel.Step Kernel.Laws.State Kernel.Laws.Step
open Kernel.Laws.IL (SameAt)
open Kernel.Laws.Hooks (Declared)

/-! ## The outputs -/

/-! ## The leave -/

/-- The unit runs and its occurrence stands. -/
structure Standing (occurrence : Occurrence) (unit : UnitKey) (s : State) : Prop where
  issuing : s.issuing = unit
  stands : s.occurrenceMap[occurrence.id]? = some occurrence

theorem leftTask_local {occurrence : Occurrence} {out : FlowId} {u : UnitKey} {s : State} (own : Of u occurrence.id.ordinal)
    (activated : Of u occurrence.activation) (at_ : Standing occurrence u s) :
    LocalAt (Standing occurrence u) (fun s => .ok (leftTask occurrence out s, ())) ⟨OpenReads u occurrence.scope s, Owns u⟩ s := by
  refine LocalAt.step (fun _ owned _ => .own owned) fun s' at' agree => ⟨rfl, fun c => ?_⟩
  have run := agree _ (.own .running)
  simp only [Cell.Agree, runningOf, Prod.mk.injEq] at run
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := run
  have report := agree _ (.own .idled)
  simp only [Cell.Agree] at report
  have place := instanceOf_seen (base := occurrence.scope) (fun c seen => by cases seen with | scope at_ => exact agree _ (.placed (.scope at_)))
    (agree _ (.placed .instanceId))
  have shape : ∀ t : State, Standing occurrence u t → leftTask occurrence out t = { t with
      occurrenceMap := t.occurrenceMap.erase occurrence.id
      refs := t.refs.erase (key t occurrence)
      itemOrdinals := t.itemOrdinals.erase occurrence.id
      endRaised := t.endRaised.erase occurrence.id
      batchTokens := t.batchTokens ++ [.flow out occurrence.scope (Feature.Flow.leaveSource occurrence)]
      idled := idleReport t.idled u occurrence.busy
      busyCount := (leftTask occurrence out t).busyCount, reachIn := (leftTask occurrence out t).reachIn
      reporting := (leftTask occurrence out t).reporting
      draft := { t.draft with ended := t.draft.ended ++ [(key t occurrence, .completed)] } } := by
    intro t at_
    simp only [leftTask, recordEnd_eq, emit_eq, withoutRecord_eq, State.refsErase, at_.stands, at_.issuing, keyOf_eq, Option.toList_some,
      List.flatMap_singleton, List.map_cons, List.map_nil]
  have keys : key s' occurrence = key s occurrence := by simp only [key, place]
  rw [shape s at_, shape s' at', keys]
  cases c
  case running => exact .inl ⟨.running, fun _ => by simp [Cell.Agree, runningOf, r1, r2, r3, r4, r5, r6, r7]⟩
  case record id =>
    by_cases same : occurrence.id = id
    · subst same; exact .inl ⟨.record own, fun _ => by simp [Cell.Agree]⟩
    · refine .inr ⟨?_, ?_⟩ <;> simp [Cell.Agree, Std.ExtTreeMap.getElem?_erase, same]
  case itemOrdinal id =>
    by_cases same : occurrence.id = id
    · subst same; exact .inl ⟨.itemOrdinal own, fun _ => by simp [Cell.Agree]⟩
    · refine .inr ⟨?_, ?_⟩ <;> simp [Cell.Agree, Std.ExtTreeMap.getElem?_erase, same]
  case endRaised id =>
    by_cases same : occurrence.id = id
    · subst same; exact .inl ⟨.endRaised own, fun _ => by simp [Cell.Agree]⟩
    · refine .inr ⟨?_, ?_⟩ <;> simp [Cell.Agree, Std.ExtTreeMap.getElem?_erase, same]
  case ref ref =>
    by_cases same : key s occurrence = ref
    · subst same; exact .inl ⟨.ref activated, fun _ => by simp [Cell.Agree]⟩
    · refine .inr ⟨?_, ?_⟩ <;> simp [Cell.Agree, Std.ExtTreeMap.getElem?_erase, same]
  case idled unit =>
    by_cases same : u = unit
    · subst same; exact .inl ⟨.idled, fun _ => idleReport_congr _ report⟩
    · exact .inr ⟨idleReport_other _ _ same, idleReport_other _ _ same⟩
  all_goals exact .inr ⟨by simp [Cell.Agree], by simp [Cell.Agree]⟩

/-! ## What is written -/

theorem lastWrites_mem {bindings : List (String × Value)} {entry : String × Value} (inside : entry ∈ lastWrites bindings) : entry ∈ bindings := by
  rw [Laws.Hooks.lastWrites_eq, List.mem_mergeSort] at inside
  revert inside
  unfold keyed
  induction bindings with
  | nil => exact id
  | cons first rest ih =>
    rw [List.foldr_cons]
    intro inside
    split at inside
    · exact .tail _ (ih inside)
    · rcases List.mem_cons.mp inside with rfl | inside
      · exact .head _
      · exact .tail _ (ih inside)

/-- A mapping list binds only its mappings' targets. -/
theorem evaluateMappingsWith_targets {ctx : Ctx} {reads : List (String × Value) → EvalContext} {mappings : List Mapping}
    {written : List (String × Value)} (made : ctx.evaluateMappingsWith reads mappings = .ok (some written)) :
    ∀ entry ∈ written, ∃ mapping ∈ mappings, mapping.target = entry.1 := by
  unfold Ctx.evaluateMappingsWith at made
  obtain ⟨⟨bound, available⟩, folded, made⟩ := Laws.Step.bind_ok made
  have all : ∀ (rest : List Mapping) (init last : List (String × Value) × Bool), (∀ mapping ∈ rest, mapping ∈ mappings) →
      (∀ entry ∈ init.1, ∃ mapping ∈ mappings, mapping.target = entry.1) →
      rest.foldlM (fun (made, available) mapping =>
        match ctx.evaluateSource (reads made) mapping.source with
        | .value value => .ok (made ++ [(mapping.target, value)], available)
        | .unsupported code => .error (.unsupported code)
        | .request request => .error (.request request)
        | .failure code =>
          match mapping.dialect with
          | .dataAssociation => .ok (made, false)
          | .ioParameter => .error (.rolledBack code)
          | .callVariable => .ok (made ++ [(mapping.target, .null .untyped)], available)) init = (.ok last : Except Failure _) →
      ∀ entry ∈ last.1, ∃ mapping ∈ mappings, mapping.target = entry.1 := by
    intro rest
    induction rest with
    | nil => intro init last _ start ran; cases ran; exact start
    | cons mapping rest ih =>
      intro init last listed start ran
      rw [List.foldlM_cons] at ran
      obtain ⟨next, one, ran⟩ := Laws.Step.bind_ok ran
      refine ih next last (fun m inside => listed m (.tail _ inside)) ?_ ran
      have grown : ∀ value, ∀ entry ∈ init.1 ++ [(mapping.target, value)], ∃ mapping ∈ mappings, mapping.target = entry.1 := by
        intro value entry inside
        rcases List.mem_append.mp inside with inside | inside
        · exact start entry inside
        · cases List.mem_singleton.mp inside; exact ⟨mapping, listed _ (.head _), rfl⟩
      dsimp only at one
      split at one
      · cases one; exact grown _
      · cases one
      · cases one
      · split at one
        · cases one; exact start
        · cases one
        · cases one; exact grown _
  have found := all mappings ([], true) (bound, available) (fun _ h => h) (fun _ h => (nomatch h)) folded
  dsimp only at made
  split at made
  · cases made; exact fun entry inside => found entry (lastWrites_mem inside)
  · cases made

/-- The names the outputs write. -/
def targetsOf (outputs : List Mapping) : NameSet := { names := outputs.map (·.target) }

/-- Each write of the log landed at or above `base` under one of `names`. -/
def Logged (base : ScopeOccurrenceId) (names : NameSet) (log : List WriteEvent) : Prop :=
  ∀ write ∈ log, Above base write.scope ∧ Laws.IL.Holds names write.name

theorem writeOutputs_logged {ctx : Ctx} {base : ScopeOccurrenceId} {writer : Writer} (plain : Plain writer) {names : NameSet}
    {writes : List (String × Value)} {s t : State}
    (held : ∀ entry ∈ writes, Laws.IL.Holds names entry.1) (logged : Logged base names s.writes)
    (ran : Registry.hooks.writeOutputs ctx base writes writer s = .ok t) : Logged base names t.writes := by
  rw [Laws.Registry.hooks_writeOutputs] at ran
  unfold Feature.Data.writeOutputs at ran
  induction writes generalizing s with
  | nil => cases ran; exact logged
  | cons entry rest ih =>
    rw [List.foldlM_cons] at ran
    obtain ⟨mid, one, ran⟩ := Laws.Step.bind_ok ran
    refine ih (fun entry inside => held entry (.tail _ inside)) ?_ ran
    obtain ⟨name, value⟩ := entry
    rw [write_landing ctx plain] at one
    split at one
    · cases one
    cases lands : landing ctx base name s with
    | error e => rw [lands] at one; cases one
    | ok target =>
      rw [lands] at one
      simp only [Except.bind] at one
      split at one
      · cases one
      cases one
      intro write inside
      rw [setVariable_eq] at inside
      rcases List.mem_append.mp inside with inside | inside
      · exact logged write inside
      · cases List.mem_singleton.mp inside
        exact ⟨(landing_names (s' := s) (fun c _ => .refl c s) (held _ (.head _))).2 _ lands, held _ (.head _)⟩

theorem writeOutputs_sound {ctx : Ctx} {base : ScopeOccurrenceId} {writer : Writer} (plain : Plain writer) {writes : List (String × Value)}
    {s t : State} (sound : Sound s) (ran : Registry.hooks.writeOutputs ctx base writes writer s = .ok t) : Sound t := by
  rw [Laws.Registry.hooks_writeOutputs] at ran
  unfold Feature.Data.writeOutputs at ran
  induction writes generalizing s with
  | nil => cases ran; exact sound
  | cons entry rest ih =>
    rw [List.foldlM_cons] at ran
    obtain ⟨mid, one, ran⟩ := Laws.Step.bind_ok ran
    exact ih (write_sound plain sound one) ran

/-! ## The whole unit -/

/-- Between two units: well-formed, its indexes compact, nothing reported, the running parts at rest and a map for every
scope occurrence. -/
structure Resting (program : Program) (s : State) : Prop extends Rested program s where
  bound : VarsBound s

/-- What a writing unit reads: its own cells, the place it runs in, what its outputs read, where its writes land, and what
a write of those names from there may release. -/
inductive WriterReads (ctx : Ctx) (u : UnitKey) (σ : ScopeOccurrenceId) (outputs : List Mapping) (s : State) : Cell → Prop where
  | own {c} : Owns u c → WriterReads ctx u σ outputs s c
  | placed {c} : Placed s σ c → WriterReads ctx u σ outputs s c
  | source {c} : EvalAt σ (mappingReads outputs) c → WriterReads ctx u σ outputs s c
  | landing {c} : NameReads σ (targetsOf outputs) s c → WriterReads ctx u σ outputs s c
  | releases {log c} : Logged σ (targetsOf outputs) log → ReleaseReads ctx log s c → WriterReads ctx u σ outputs s c

/-- What it writes: its own cells and the names its outputs write, in the frames above it. -/
inductive WriterWrites (u : UnitKey) (σ : ScopeOccurrenceId) (outputs : List Mapping) : Cell → Prop where
  | own {c} : Owns u c → WriterWrites u σ outputs c
  | binding {x name} : Above σ x → Laws.IL.Holds (targetsOf outputs) name → WriterWrites u σ outputs (.binding x name)

/-- Inside the unit, once its occurrence began. -/
structure Midway (occurrence : Occurrence) (u : UnitKey) (s : State) : Prop extends Standing occurrence u s, Written s where
  sound : Sound s

theorem writeOutputs_midway {ctx : Ctx} {occurrence : Occurrence} {u : UnitKey} {base : ScopeOccurrenceId} {writer : Writer}
    (plain : Plain writer) {writes : List (String × Value)}
    {s t : State} (mid : Midway occurrence u s) (ran : Registry.hooks.writeOutputs ctx base writes writer s = .ok t) :
    Midway occurrence u t := by
  have sound := writeOutputs_sound plain mid.sound ran
  obtain ⟨_, _, _, rfl⟩ := writeOutputs_shape plain ran
  exact { issuing := mid.issuing, stands := mid.stands, signals := mid.signals, intents := mid.intents, cancelled := mid.cancelled, sound }

theorem leftTask_kept {occurrence : Occurrence} {out : FlowId} (s : State) :
    (leftTask occurrence out s).slots = s.slots ∧ (leftTask occurrence out s).writes = s.writes ∧
      (leftTask occurrence out s).issuing = s.issuing := by
  simp [leftTask, recordEnd_eq, emit_eq, withoutRecord_eq]

theorem leftTask_written {occurrence : Occurrence} {out : FlowId} {s : State} (written : Written s) : Written (leftTask occurrence out s) := by
  obtain ⟨signals, intents, cancelled⟩ := written
  constructor <;> simp [leftTask, recordEnd_eq, emit_eq, withoutRecord_eq, signals, intents, cancelled]

/-- The end of a unit writes its own cells. -/
theorem ended_owns {u : UnitKey} {s : State} {c : Cell} (issuing : s.issuing = u) (written : EndWrites u s c) : Owns u c := by
  cases written with
  | running => exact .running
  | transition => exact .transition
  | release index => rw [batchKey_none rfl]; exact .signal _
  | token index => exact .token index
  | idled => rw [issuing]; exact .idled

/-- Emptying the reach reports touches no cell. -/
theorem reported_local {s : State} :
    LocalAt (fun _ => True) (fun s : State => .ok (({ s with reporting := [] } : State), ())) ⟨fun _ => False, fun _ => False⟩ s :=
  LocalAt.step (w := fun s : State => (({ s with reporting := [] } : State), ())) (fun _ h _ => h) fun _ _ _ =>
    ⟨rfl, fun c => .inr ⟨by cases c <;> rfl, by cases c <;> rfl⟩⟩

end Kernel.Proofs.Concurrency.Equal
