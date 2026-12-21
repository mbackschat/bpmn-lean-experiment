module

public import Kernel.Proofs.Concurrency.EqualScan
public import Kernel.Proofs.Concurrency.EqualIndex
public import Kernel.Laws.Step.Jobs
import all Kernel.State
import all Kernel.State.Busy
import all Kernel.Step
import all Kernel.Step.Commit
import all Kernel.Step.Release
import all Kernel.Step.Stale

/-! # Spike: a unit is a local step where its hooks are

`microStep` composes its body, the absorbed completion and `conclude`; each is local where the hooks it runs are. The
lemmas here are `Step`'s, once for every unit; what a feature adds is its own hooks' locality. -/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Equal

open Kernel Kernel.Laws.State Kernel.Step

/-- An outcome as a step with no result. -/
def lift (f : State → Outcome) (s : State) : Except Failure (State × Unit) := (f s).map (·, ())

abbrev Any : State → Prop := fun _ => True

theorem lift_ok {f : State → Outcome} {s t : State} {a : Unit} : lift f s = .ok (t, a) ↔ f s = .ok t := by
  unfold lift
  cases f s with
  | error e => exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩
  | ok x => exact ⟨fun h => congrArg Except.ok (congrArg Prod.fst (Except.ok.inj h)), fun h => by cases h; rfl⟩

/-! ## The stages -/

/-- What `microStep` does before its body. -/
def opening (unit : UnitKey) (s : State) : Except Failure (State × Nat) :=
  if s.transitions.contains unit || unit == .ofRoot .seed then .error (.semanticFailure .invariant "unit-key-reused")
  else .ok ({ s with issuing := unit, issueNext := 0 }, s.batchSignals.length)

/-- The opening reads whether the unit ran and the running parts, and writes those. -/
def openingCells (unit : UnitKey) (_ : State) : Footprint := ⟨fun c => c = .transition unit ∨ c = .running, (· = .running)⟩

theorem opening_local {Holds : State → Prop} (unit : UnitKey) : Local Holds (opening unit) (openingCells unit) := by
  intro s s' _ _ agree
  have ran := agree (.transition unit) (.inl rfl)
  have run := agree .running (.inr rfl)
  simp only [Cell.Agree, runningOf, Prod.mk.injEq] at ran run
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := run
  have same : s'.transitions.contains unit = s.transitions.contains unit := by
    rw [Std.ExtTreeMap.contains_eq_isSome_getElem?, Std.ExtTreeMap.contains_eq_isSome_getElem?, ran]
  unfold opening
  rw [same]
  split
  · exact ⟨fun _ _ => ⟨_, rfl⟩, fun _ _ ran => (nomatch ran)⟩
  · refine ⟨fun _ failed => (nomatch failed), fun t a ran => ?_⟩
    cases ran
    refine ⟨_, by rw [r4], fun c => ?_⟩
    by_cases own : c = .running
    · subst own; exact ⟨fun _ => by simp [Cell.Agree, runningOf, r3, r4, r5, r6, r7], fun h => absurd rfl h⟩
    · refine ⟨fun h => absurd h own, fun _ => ?_⟩
      cases c <;> first | exact absurd rfl own | exact ⟨rfl, rfl⟩

theorem local_bind {α β : Type} {Holds : State → Prop} {f : State → Except Failure (State × α)} {g : α → State → Except Failure (State × β)}
    {F : State → Footprint} {G : α → State → Footprint} (localF : Local Holds f F) (localG : ∀ a, Local Any (g a) (G a)) :
    Local Holds (andThen f g) (Footprint.then F f G) := localF.bind localG fun _ _ _ _ _ => trivial

/-- A located failure is a failure: what succeeds after `mapError` succeeded before it. -/
theorem mapError_ok' {α : Type} {x : Except Failure α} {h : Failure → Failure} {v : α} (ok : x.mapError h = .ok v) : x = .ok v := by
  cases x with
  | error e => cases ok
  | ok w => cases ok; rfl

/-- A step whose failures are relabelled is local where the step is: `Local` asks only that a failure stays one. -/
theorem Local.mapErr {α : Type} {Holds : State → Prop} {f : State → Except Failure (State × α)} {F : State → Footprint}
    (g : State → Failure → Failure) (localF : Local Holds f F) : Local Holds (fun s => (f s).mapError (g s)) F := by
  intro s s' hs hs' agree
  obtain ⟨err, ok⟩ := localF s s' hs hs' agree
  refine ⟨fun e ran => ?_, fun t a ran => ?_⟩
  · cases hf : f s with
    | error e0 => obtain ⟨e', h'⟩ := err e0 hf; exact ⟨g s' e', by simp [h', Except.mapError]⟩
    | ok v => simp [hf, Except.mapError] at ran
  · cases hf : f s with
    | error e0 => simp [hf, Except.mapError] at ran
    | ok v =>
      simp only [hf, Except.mapError] at ran
      cases ran
      obtain ⟨t', h', w⟩ := ok t a hf
      exact ⟨t', by simp [h', Except.mapError], w⟩

/-- The cells of a micro-step, off its stages'. -/
def unitCells (hooks : Hooks) (ctx : Ctx) (unit : UnitKey) (body : State → Outcome) (B : State → Footprint)
    (A : Nat → State → Footprint) (C : State → Footprint) : State → Footprint :=
  Footprint.then (openingCells unit) (opening unit) fun before =>
    Footprint.then B (lift body) fun _ => Footprint.then (A before) (lift (absorb hooks ctx before)) fun _ => C

/-- **A unit is local where its stages are**, in a program that crosses no mark. -/
theorem microStep_local {Holds : State → Prop} {hooks : Hooks} {ctx : Ctx} (unmarked : Unmarked ctx.program) {unit : UnitKey}
    {cause : Cause} {element : Option ElementId} {owner : ScopeOccurrenceId} {body : State → Outcome} {B C : State → Footprint}
    {A : Nat → State → Footprint} (ofBody : Local Any (lift body) B) (ofAbsorb : ∀ before, Local Any (lift (absorb hooks ctx before)) (A before))
    (ofConclude : Local Any (lift (conclude hooks ctx unit cause element owner)) C) :
    Local Holds (lift (microStep hooks ctx unit cause element owner body)) (unitCells hooks ctx unit body B A C) := by
  have same : lift (microStep hooks ctx unit cause element owner body) = fun s =>
      (andThen (opening unit) (fun before => andThen (lift body) fun _ => andThen (lift (absorb hooks ctx before)) fun _ =>
        lift (conclude hooks ctx unit cause element owner)) s).mapError
          (locate (element <|> unit.parent?.bind fun (parent, _) => s.transitions[parent]?.bind (·.element))) := by
    funext s
    simp only [lift, microStep, andThen, opening, Laws.Step.deferred_unmarked unmarked, bind, Except.bind]
    split
    · rfl
    · dsimp only
      cases body { s with issuing := unit, issueNext := 0 } with
      | error e => rfl
      | ok next =>
        simp only [Except.map]
        cases absorb hooks ctx s.batchSignals.length next with
        | error e => rfl
        | ok absorbed =>
          dsimp only
          cases conclude hooks ctx unit cause element owner absorbed <;> rfl
  rw [same]
  exact Local.mapErr _ (local_bind (opening_local unit) fun before => local_bind ofBody fun _ => local_bind (ofAbsorb before) fun _ => ofConclude)

/-! ## Conclude -/

/-- What `conclude` reads off the draft before it journals it: the writes, and the cancelled occurrences. -/
def journal (unit : UnitKey) (cause : Cause) (element : Option ElementId) (owner : ScopeOccurrenceId) (s : State) :
    Except Failure (State × (List WriteEvent × Nat × List Occurrence)) :=
  .ok (journalDraft unit cause element owner s, (s.writes, s.draft.offered, s.draft.cancelled))

def journalCells (unit : UnitKey) (_ : State) : Footprint := ⟨(· = .running), fun c => c = .running ∨ c = .transition unit⟩

theorem journal_local {Holds : State → Prop} (unit : UnitKey) (cause : Cause) (element : Option ElementId) (owner : ScopeOccurrenceId) :
    Local Holds (journal unit cause element owner) (journalCells unit) := by
  refine Local.write (w := fun s => (journalDraft unit cause element owner s, (s.writes, s.draft.offered, s.draft.cancelled)))
    fun s s' _ _ agree => ?_
  have run := agree .running rfl
  simp only [Cell.Agree, runningOf, Prod.mk.injEq] at run
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := run
  refine ⟨by simp only [r6, r7], fun c => ?_⟩
  cases c
  case running => exact ⟨fun _ => by simp [Cell.Agree, runningOf, journalDraft, r1, r2, r3, r4, r5], fun h => absurd (.inl rfl) h⟩
  case transition key =>
    by_cases same : unit = key
    · subst same; exact ⟨fun _ => by simp [Cell.Agree, journalDraft, r7], fun h => absurd (.inr rfl) h⟩
    · refine ⟨fun h => ?_, fun _ => ⟨?_, ?_⟩⟩
      · rcases h with h | h
        · cases h
        · cases h; exact absurd rfl same
      all_goals simp [Cell.Agree, journalDraft, Std.ExtTreeMap.getElem?_insert, same]
  all_goals exact ⟨fun h => (by rcases h with h | h <;> cases h), fun _ => ⟨rfl, rfl⟩⟩

/-- The group roots of the batch, refused when one is taken. -/
def grouping (hooks : Hooks) (ctx : Ctx) (s : State) : Except Failure (List (Option UnitKey)) :=
  match s.batchSignals.mapM fun signal => groupKey? ctx s (signalWork hooks ctx signal) with
  | .error e => .error e
  | .ok groups => if !groupsFresh s groups then .error (.semanticFailure .invariant "group-key-collision") else .ok groups

/-- The batch refused when it queues a variable change ahead of a raise or a loop instance's completion
(`writeAheadOfEnd`). -/
def guarding (hooks : Hooks) (ctx : Ctx) (s : State) : Except Failure Unit :=
  if writeAheadOfEnd s (s.batchSignals.map (signalWork hooks ctx)) then .error (.semanticFailure .invariant "queued-write-ahead-of-end")
  else .ok ()

/-- What the guard reads: the batch, and the record of each occurrence a queued completion names (`SignalWork.ends`). -/
inductive GuardReads (s : State) : Cell → Prop where
  | running : GuardReads s .running
  | record {occurrence : OccurrenceId} {leave : Leave} {outputs : Outputs} {rule : WriteRule} :
      Signal.complete occurrence leave outputs rule ∈ s.batchSignals → GuardReads s (.record occurrence)

/-- A queued signal's `ends` reads at most the record of the occurrence a completion names; no hook is consulted. -/
theorem signalWork_ends_congr (hooks : Hooks) (ctx : Ctx) {s s' : State} (signal : Signal)
    (record : ∀ occurrence leave outputs rule, signal = .complete occurrence leave outputs rule → (Cell.record occurrence).Agree s s') :
    (signalWork hooks ctx signal).ends s' = (signalWork hooks ctx signal).ends s := by
  cases signal with
  | complete occurrence leave outputs rule =>
    have agree := record occurrence leave outputs rule rfl
    simp only [Cell.Agree] at agree
    simp only [signalWork, State.occurrence?, agree]
  | _ => rfl

theorem writeAheadOfEnd_congr {s s' : State} : ∀ {works : List SignalWork}, (∀ work ∈ works, work.ends s' = work.ends s) →
    writeAheadOfEnd s' works = writeAheadOfEnd s works
  | [], _ => rfl
  | work :: rest, same => by
    have tail : ∀ x ∈ rest, x.ends s' = x.ends s := fun x inside => same x (.tail _ inside)
    have any : rest.any (·.ends s') = rest.any (·.ends s) := by
      clear same
      induction rest with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.any_cons, tail x (.head _), ih fun y inside => tail y (.tail _ inside)]
    simp only [writeAheadOfEnd, any, writeAheadOfEnd_congr tail]

/-- **The guard is a read of `Step`'s own**, determined by the batch and the records its completions name. -/
theorem guarding_read (hooks : Hooks) (ctx : Ctx) (s s' : State) (agree : ∀ c, GuardReads s c → c.Agree s s') :
    guarding hooks ctx s' = guarding hooks ctx s := by
  have run := agree .running .running
  simp only [Cell.Agree, runningOf, Prod.mk.injEq] at run
  obtain ⟨-, -, -, batch, -, -, -⟩ := run
  have ends : ∀ work ∈ s.batchSignals.map (signalWork hooks ctx), work.ends s' = work.ends s := by
    intro work inside
    obtain ⟨signal, queued, rfl⟩ := List.mem_map.1 inside
    exact signalWork_ends_congr hooks ctx signal fun occurrence leave outputs rule eq => agree _ (.record (eq ▸ queued))
  simp only [guarding, batch, writeAheadOfEnd_congr ends]

/-- The batches moved under the unit, and the unit closed. -/
def closing (unit : UnitKey) (groups : List (Option UnitKey)) (s : State) : State :=
  { s.queueBatch unit (fun index => groups[index]?.join) with issuing := .ofRoot .seed, issueNext := 0 }

/-- What closing writes: each batch's keys, the outbox, its report and the running parts. -/
inductive ClosingWrites (unit : UnitKey) (groups : List (Option UnitKey)) (s : State) : Cell → Prop where
  | running : ClosingWrites unit groups s .running
  | idled : ClosingWrites unit groups s (.idled s.issuing)
  | outbox : ClosingWrites unit groups s (.outbox unit)
  | token (index) : ClosingWrites unit groups s (.token (unit.tokenUnit index))
  | signal (index) : ClosingWrites unit groups s (.signal (batchKey unit (fun index => groups[index]?.join) index))

theorem inserted_getElem? {κ β α : Type} [Ord κ] [Std.TransOrd κ] [Std.LawfulEqOrd κ] (key : α → κ) (value : α → β) (xs : List α)
    {m m' : TreeMap κ β compare} {k : κ} :
    (m'[k]? = m[k]? → (xs.foldl (fun q x => q.insert (key x) (value x)) m')[k]? = (xs.foldl (fun q x => q.insert (key x) (value x)) m)[k]?) ∧
    ((∀ x ∈ xs, key x ≠ k) → (xs.foldl (fun q x => q.insert (key x) (value x)) m)[k]? = m[k]?) := by
  induction xs generalizing m m' with
  | nil => exact ⟨id, fun _ => rfl⟩
  | cons x rest ih =>
    refine ⟨fun same => ?_, fun other => ?_⟩
    · refine (ih (m := m.insert (key x) (value x)) (m' := m'.insert (key x) (value x))).1 ?_
      simp only [Std.ExtTreeMap.getElem?_insert, same]
    · refine ((ih (m := m.insert (key x) (value x)) (m' := m)).2 fun y inside => other y (.tail _ inside)).trans ?_
      have : ¬ compare (key x) k = .eq := fun h => other x (.head _) (Std.LawfulEqCmp.eq_of_compare h)
      simp [Std.ExtTreeMap.getElem?_insert, this]

theorem closing_local {Holds : State → Prop} (unit : UnitKey) (groups : List (Option UnitKey)) :
    Local Holds (fun s => .ok (closing unit groups s, ())) fun s => ⟨ClosingWrites unit groups s, ClosingWrites unit groups s⟩ := by
  refine Local.write fun s s' _ _ agree => ?_
  have run := agree _ .running
  simp only [Cell.Agree, runningOf, Prod.mk.injEq] at run
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := run
  have report := agree _ .idled
  have out := agree _ .outbox
  have tokens : ∀ index, s'.queuedTokens[unit.tokenUnit index]? = s.queuedTokens[unit.tokenUnit index]? := fun index => agree _ (.token index)
  simp only [Cell.Agree] at report out
  simp only [closing, queueBatch_grouped_eq, r1, r3, r4, r5, tokens]
  refine ⟨trivial, fun c => ?_⟩
  cases c
  case running => exact ⟨fun _ => by simp [Cell.Agree, runningOf, r6, r7], fun h => absurd .running h⟩
  case idled key =>
    by_cases same : s.issuing = key
    · subst same; exact ⟨fun _ => idleReport_congr _ report, fun h => absurd .idled h⟩
    · exact ⟨fun h => (by cases h; exact absurd rfl same), fun _ => ⟨idleReport_other _ _ same, idleReport_other _ _ same⟩⟩
  case outbox key =>
    by_cases same : unit = key
    · subst same
      refine ⟨fun _ => ?_, fun h => absurd .outbox h⟩
      simp only [Cell.Agree]; split <;> simp [out]
    · refine ⟨fun h => (by cases h; exact absurd rfl same), fun _ => ⟨?_, ?_⟩⟩ <;>
        (simp only [Cell.Agree]; split <;> simp [Std.ExtTreeMap.getElem?_insert, same])
  case token key =>
    refine ⟨fun written => (inserted_getElem? _ _ _).1 (agree _ written), fun unwritten => ?_⟩
    have apart : ∀ x ∈ s.batchTokens.zipIdx, unit.tokenUnit x.2 ≠ key := fun x _ same => unwritten (same ▸ .token x.2)
    exact ⟨(inserted_getElem? (m' := s.queuedTokens) _ _ _).2 apart, (inserted_getElem? (m' := s.queuedTokens) _ _ _).2 apart⟩
  case signal key =>
    refine ⟨fun written => (inserted_getElem? _ _ _).1 (agree _ written), fun unwritten => ?_⟩
    have apart : ∀ x ∈ s.batchSignals.zipIdx, batchKey unit (fun index => groups[index]?.join) x.2 ≠ key :=
      fun x _ same => unwritten (same ▸ .signal x.2)
    exact ⟨(inserted_getElem? (m' := s.queuedSignals) _ _ _).2 apart, (inserted_getElem? (m' := s.queuedSignals) _ _ _).2 apart⟩
  all_goals exact ⟨fun h => (nomatch h), fun _ => ⟨rfl, rfl⟩⟩

/-- A read of `Step`'s own, with the cells it depends on. -/
def ReadOf {α : Type} (r : State → Except Failure α) (reads : State → Cell → Prop) : Prop :=
  Local Any (fun s => (r s).map (s, ·)) fun s => ⟨reads s, fun _ => False⟩

/-- Queue the releases of `writes`. -/
def releasing (ctx : Ctx) (writes : List WriteEvent) (s : State) : State := queueReleases ctx writes s

def concludeCells (hooks : Hooks) (ctx : Ctx) (unit : UnitKey) (cause : Cause) (element : Option ElementId)
    (owner : ScopeOccurrenceId) (W : List WriteEvent → State → Footprint) (R : List WriteEvent → State → Cell → Prop)
    (G : State → Cell → Prop) : State → Footprint :=
  Footprint.then (journalCells unit) (journal unit cause element owner) fun draft =>
    Footprint.then (W (draft.1.drop draft.2.1)) (lift (hooks.written ctx (draft.1.drop draft.2.1))) fun _ =>
      Footprint.then (fun s => ⟨fun c => R draft.1 s c ∨ c = .running, (· = .running)⟩) (fun s => .ok (releasing ctx draft.1 s, ())) fun _ =>
        Footprint.then (fun s => ⟨G s, fun _ => False⟩) (fun s => (grouping hooks ctx s).map (s, ·)) fun groups =>
          Footprint.then (fun s => ⟨GuardReads s, fun _ => False⟩) (fun s => (guarding hooks ctx s).map (s, ·)) fun _ =>
            fun s => ⟨ClosingWrites unit groups s, ClosingWrites unit groups s⟩

/-- **`conclude` is local where the `written` hook is**, the hook that is told of a cancelled occurrence doing nothing, as
the registry keeps it (`Laws.Registry.hooks_cancelled`). `R` and `G` are the cells two reads of `Step`'s own depend on; the third, the
write-ahead-of-end guard, reads only the batch and its completions' records (`guarding_read`). -/
theorem conclude_local {Holds : State → Prop} {hooks : Hooks} {ctx : Ctx} {unit : UnitKey} {cause : Cause} {element : Option ElementId}
    {owner : ScopeOccurrenceId} {W : List WriteEvent → State → Footprint} {R : List WriteEvent → State → Cell → Prop}
    {G : State → Cell → Prop} (uncancelled : ∀ occurrence s, hooks.cancelled ctx occurrence s = .ok s)
    (unended : ∀ s, processEnd hooks ctx s = .ok s)
    (ofWritten : ∀ writes, Local Any (lift (hooks.written ctx writes)) (W writes))
    (ofReleases : ∀ writes s s', (∀ c, R writes s c → c.Agree s s') → releases ctx writes s' = releases ctx writes s)
    (ofGroups : ∀ s s', (∀ c, G s c → c.Agree s s') → grouping hooks ctx s' = grouping hooks ctx s) :
    Local Holds (lift (conclude hooks ctx unit cause element owner)) (concludeCells hooks ctx unit cause element owner W R G) := by
  have quiet : ∀ (gone : List Occurrence) (s : State), gone.foldlM (fun state occurrence => hooks.cancelled ctx occurrence state) s = .ok s := by
    intro gone
    induction gone with
    | nil => intro s; rfl
    | cons first rest ih => intro s; rw [List.foldlM_cons, uncancelled]; exact ih s
  have same : lift (conclude hooks ctx unit cause element owner) =
      andThen (journal unit cause element owner) fun draft => andThen (lift (hooks.written ctx (draft.1.drop draft.2.1))) fun _ =>
        andThen (fun s => .ok (releasing ctx draft.1 s, ())) fun _ =>
          andThen (fun s => (grouping hooks ctx s).map (s, ·)) fun groups =>
            andThen (fun s => (guarding hooks ctx s).map (s, ·)) fun _ => fun s => .ok (closing unit groups s, ()) := by
    funext s
    simp only [lift, conclude, andThen, journal, quiet, unended, bind, Except.bind]
    cases hooks.written ctx (s.writes.drop s.draft.offered) (journalDraft unit cause element owner s) with
    | error e => rfl
    | ok offered =>
      simp only [Except.map, grouping, releasing]
      cases List.mapM (fun signal => groupKey? ctx (queueReleases ctx s.writes offered)
        (signalWork hooks ctx signal)) (queueReleases ctx s.writes offered).batchSignals with
      | error e => rfl
      | ok groups =>
        by_cases fresh : groupsFresh (queueReleases ctx s.writes offered) groups = true
        · simp only [fresh, Bool.not_true, Bool.false_eq_true, ite_false, guarding]
          by_cases ahead : writeAheadOfEnd (queueReleases ctx s.writes offered)
              ((queueReleases ctx s.writes offered).batchSignals.map (signalWork hooks ctx)) = true
          · simp only [ahead, ite_true]
          · simp only [ahead, Bool.false_eq_true, ite_false]; rfl
        · simp only [fresh, Bool.not_false, ite_true]
  rw [same]
  refine local_bind (journal_local unit cause element owner) fun draft => local_bind (ofWritten _) fun _ => local_bind ?_ fun _ =>
    local_bind (Local.read fun s s' _ _ agree => ofGroups s s' agree) fun groups =>
      local_bind (Local.read fun s s' _ _ agree => guarding_read hooks ctx s s' agree) fun _ => closing_local unit groups
  refine Local.write fun s s' _ _ agree => ?_
  have run := agree .running (.inr rfl)
  simp only [Cell.Agree, runningOf, Prod.mk.injEq] at run
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := run
  have fold : ∀ (found : List Occurrence) (s : State), found.foldl (fun state occurrence => state.signal (.release occurrence.id)) s =
      { s with batchSignals := s.batchSignals ++ found.map fun occurrence => .release occurrence.id } := by
    intro found
    induction found with
    | nil => intro s; simp
    | cons first rest ih => intro s; rw [List.foldl_cons, ih, signal_eq]; simp only [List.map_cons, List.append_assoc, List.singleton_append]
  simp only [releasing, queueReleases, fold, ofReleases draft.1 s s' fun c reads => agree c (.inl reads)]
  refine ⟨trivial, fun c => ?_⟩
  by_cases own : c = .running
  · subst own; exact ⟨fun _ => by simp [Cell.Agree, runningOf, r1, r2, r3, r4, r5, r6, r7], fun h => absurd rfl h⟩
  · refine ⟨fun h => absurd h own, fun _ => ?_⟩
    cases c <;> first | exact absurd rfl own | exact ⟨rfl, rfl⟩

end Kernel.Proofs.Concurrency.Equal
