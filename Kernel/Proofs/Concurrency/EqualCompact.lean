module

public import Kernel.Proofs.Concurrency.EqualIndex
public import Kernel.Proofs.Concurrency.EqualReader
import all Kernel.State
import all Kernel.State.Busy
import all Kernel.State.Reach
import all Kernel.State.Map
import all Kernel.State.Slots
import all Kernel.State.Items
import all Kernel.State.Summarized
import all Kernel.Step.Commit
import all Kernel.Feature.Work

/-! # Spike: no operation leaves a zero count or an empty bucket in an index

`Compact` is a property of the index operations alone: each mark and unmark keeps it, so every State operation built of
them does, whichever feature calls it. -/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Equal

open Kernel Kernel.Step Kernel.Laws.State Kernel.Laws.Step

abbrev NoZero {κ : Type} [Ord κ] [Std.TransOrd κ] (m : TreeMap κ Nat compare) : Prop := ∀ k : κ, m[k]? ≠ some 0

abbrev NoEmpty {κ ι β : Type} [Ord κ] [Std.TransOrd κ] [Ord ι] [Std.TransOrd ι] (m : TreeMap κ (TreeMap ι β compare) compare) : Prop :=
  ∀ (k : κ) inner, m[k]? = some inner → inner ≠ ∅

section Marks

variable {κ ι β : Type} [Ord κ] [Std.TransOrd κ] [Std.LawfulEqOrd κ] [Ord ι] [Std.TransOrd ι] [Std.LawfulEqOrd ι]

theorem NoZero.insert {m : TreeMap κ Nat compare} (full : NoZero m) (k : κ) {n : Nat} (positive : n ≠ 0) : NoZero (m.insert k n) := by
  intro x found
  rw [Std.ExtTreeMap.getElem?_insert] at found
  split at found
  · exact positive (Option.some.inj found)
  · exact full x found

theorem NoZero.erase {m : TreeMap κ Nat compare} (full : NoZero m) (k : κ) : NoZero (m.erase k) := by
  intro x found
  rw [Std.ExtTreeMap.getElem?_erase] at found
  split at found
  · cases found
  · exact full x found

theorem NoZero.mark {keys : List κ} {m : TreeMap κ Nat compare} (full : NoZero m) : NoZero (countMark m keys) := by
  unfold countMark
  induction keys generalizing m with
  | nil => exact full
  | cons key rest ih => exact ih (full.insert key (Nat.succ_ne_zero _))

theorem NoZero.unmark {keys : List κ} {m : TreeMap κ Nat compare} (full : NoZero m) : NoZero (countUnmark m keys) := by
  unfold countUnmark
  induction keys generalizing m with
  | nil => exact full
  | cons key rest ih =>
    refine ih ?_
    dsimp only
    split
    · exact full.erase key
    · exact full.insert key (by omega)

theorem NoEmpty.insert {m : TreeMap κ (TreeMap ι β compare) compare} (full : NoEmpty m) (k : κ) {inner : TreeMap ι β compare}
    (some_ : inner ≠ ∅) : NoEmpty (m.insert k inner) := by
  intro x found at_
  rw [Std.ExtTreeMap.getElem?_insert] at at_
  split at at_
  · exact Option.some.inj at_ ▸ some_
  · exact full x _ at_

theorem NoEmpty.erase {m : TreeMap κ (TreeMap ι β compare) compare} (full : NoEmpty m) (k : κ) : NoEmpty (m.erase k) := by
  intro x found at_
  rw [Std.ExtTreeMap.getElem?_erase] at at_
  split at at_
  · cases at_
  · exact full x _ at_

theorem insert_some (m : TreeMap ι β compare) (k : ι) (v : β) : m.insert k v ≠ ∅ := fun none_ => by
  have : (m.insert k v)[k]? = some v := Std.ExtTreeMap.getElem?_insert_self
  rw [none_] at this; simp at this

theorem NoEmpty.rest {m : TreeMap κ (TreeMap ι β compare) compare} (full : NoEmpty m) (k : κ) (inner : TreeMap ι β compare) :
    NoEmpty (if inner.isEmpty then m.erase k else m.insert k inner) := by
  split
  · exact full.erase k
  · rename_i some_
    exact full.insert k fun none_ => some_ (by rw [none_]; simp)

end Marks

theorem NoEmpty.reachMark {entries : List (ScopeOccurrenceId × ReachKey)} {m : ReachIndex} (full : NoEmpty m) : NoEmpty (reachMark m entries) := by
  unfold Kernel.reachMark
  induction entries generalizing m with
  | nil => exact full
  | cons entry rest ih => exact ih (full.insert _ (insert_some _ _ _))

theorem NoEmpty.reachUnmark {entries : List (ScopeOccurrenceId × ReachKey)} {m : ReachIndex} (full : NoEmpty m) : NoEmpty (reachUnmark m entries) := by
  unfold Kernel.reachUnmark
  induction entries generalizing m with
  | nil => exact full
  | cons entry rest ih => exact ih (full.rest _ _)

theorem NoEmpty.tokensAdd {m : TokenIndex} (full : NoEmpty m) {scope : ScopeOccurrenceId} {unit : UnitKey} : NoEmpty (tokensAdd m scope unit) :=
  full.insert _ (insert_some _ _ _)

theorem NoEmpty.tokensDrop {m : TokenIndex} (full : NoEmpty m) {scope : ScopeOccurrenceId} {unit : UnitKey} : NoEmpty (tokensDrop m scope unit) :=
  full.rest _ _

theorem NoEmpty.tokensReplaced {m : TokenIndex} (full : NoEmpty m) {old : Option ScopeOccurrenceId} {unit : UnitKey} :
    NoEmpty (tokensReplaced m old unit) := by
  cases old with
  | none => exact full
  | some => exact full.tokensDrop

theorem NoEmpty.foldl {α : Type} {f : TokenIndex → α → TokenIndex} (step : ∀ m a, NoEmpty m → NoEmpty (f m a)) :
    ∀ (xs : List α) {m : TokenIndex}, NoEmpty m → NoEmpty (xs.foldl f m)
  | [], _, full => full
  | x :: xs, _, full => NoEmpty.foldl step xs (step _ x full)

theorem NoEmpty.fold {κ ι β α : Type} [Ord κ] [Std.TransOrd κ] [Ord ι] [Std.TransOrd ι] {f : TreeMap κ (TreeMap ι β compare) compare → α → TreeMap κ (TreeMap ι β compare) compare}
    (step : ∀ m a, NoEmpty m → NoEmpty (f m a)) : ∀ (xs : List α) {m : TreeMap κ (TreeMap ι β compare) compare}, NoEmpty m → NoEmpty (xs.foldl f m)
  | [], _, full => full
  | x :: xs, _, full => NoEmpty.fold step xs (step _ x full)

theorem removeRun_compact {c : Compensations} (at_ : CompactRegistry c) (key : RunKey) : CompactRegistry (c.removeRun key) := by
  rw [removeRun_def]
  exact ⟨by dsimp only; unfold holdersUnmark; exact NoEmpty.fold (fun _ _ full => NoEmpty.rest full _ _) _ at_.holders, NoEmpty.reachUnmark at_.resumes, NoZero.unmark at_.triggers, at_.retainedIn⟩

theorem dropScopes_compact {c : Compensations} (at_ : CompactRegistry c) (inside : List ScopeOccurrenceId) : CompactRegistry (c.dropScopes inside) :=
  dropScopes_induct CompactRegistry (fun _ key at_ => removeRun_compact at_ key) inside c at_

theorem dropRetained_compact {c : Compensations} (full : NoEmpty c.retainedIn) (scopes : List ScopeOccurrenceId) : NoEmpty (c.dropRetainedIn scopes).retainedIn := by
  rw [dropRetainedIn_eq]
  simp only [retainedReindex_def]
  refine NoEmpty.fold (fun m key full => ?_) _ (NoEmpty.fold (fun m key full => ?_) _ full)
  · generalize ((scopes.flatMap fun scope => (c.retainedIn.getD scope ∅).keys).foldl (·.erase ·) c.retained)[key]? = found
    cases found <;> dsimp only [Option.elim]
    · exact full
    · unfold retainedMark; exact NoEmpty.insert full _ (insert_some _ _ _)
  · cases found : c.retained[key]? <;> dsimp only [Option.elim]
    · exact full
    · unfold retainedUnmark; exact NoEmpty.rest full _ _

/-- Closes a field of `Compact` of an operation's own equation: marks over the state's index. -/
macro "compacts" at_:ident : tactic => `(tactic| (
  constructor <;> (try dsimp only) <;>
    (repeat first
      | exact Compact.registry $at_ | exact Compact.busyCount $at_ | exact Compact.calledIn $at_ | exact Compact.offerRounds $at_ | exact Compact.tokensIn $at_ | exact Compact.reachIn $at_
      | with_reducible apply NoZero.mark | with_reducible apply NoZero.unmark | with_reducible apply NoEmpty.reachMark
      | with_reducible apply NoEmpty.reachUnmark | with_reducible apply NoEmpty.tokensAdd | with_reducible apply NoEmpty.tokensDrop
      | with_reducible apply NoEmpty.tokensReplaced)))

section Operations

variable {s : State}

theorem takeToken_compact (at_ : Compact s) (unit : UnitKey) : Compact (s.takeToken unit) := by
  rw [takeToken_eq]; compacts at_

theorem beginOccurrence_compact (at_ : Compact s) {r : BeginRequest} (fresh : r.reserved = none) (role : ActivationRole) (type_ : String) :
    Compact (s.beginOccurrence r role type_).1 := by
  rw [beginOccurrence_eq fresh]; dsimp only [State.busyPut]; compacts at_

theorem openedTask_compact (at_ : Compact s) (u : UnitKey) (f : FlowId) (d : ElementId) (σ : ScopeOccurrenceId) (type_ : String) :
    Compact (openedTask u f d σ type_ s).1 := by
  have taken := takeToken_compact at_ u
  exact beginOccurrence_compact (s := { s.takeToken u with issuing := u, issueNext := 0 })
    ⟨taken.busyCount, taken.calledIn, taken.offerRounds, taken.tokensIn, taken.reachIn, taken.registry⟩ rfl _ _

theorem enterScope_compact (at_ : Compact s) (element : ElementId) (parent : ScopeOccurrenceId) (locals : List (String × Value))
    (occurrence : Option OccurrenceId) : Compact (s.enterScope element parent locals occurrence).1 := by
  rw [enterScope_eq]; compacts at_

theorem openItem_compact (at_ : Compact s) (kind : OpenKind) (occurrence : Occurrence) : Compact (s.openItem kind occurrence) := by
  rw [openItem_eq, putItem_eq]; compacts at_

theorem hold_compact (at_ : Compact s) (occurrence : Occurrence) : Compact (s.hold occurrence) := by
  rw [Laws.Hooks.hold_eq, putHeld_eq]; compacts at_

theorem emit_compact (at_ : Compact s) (flows : List FlowId) (scope : ScopeOccurrenceId) (source : Option FlowSource) :
    Compact (s.emit flows scope source) := by
  rw [emit_eq]; compacts at_

theorem withoutRecord_compact (at_ : Compact s) (id : OccurrenceId) : Compact (s.withoutRecord id) := by
  rw [withoutRecord_eq]; compacts at_

theorem recordEnd_compact (at_ : Compact s) (key : OccurrenceKey) (terminal : Terminal) : Compact (s.recordEnd key terminal) := by
  rw [recordEnd_eq]; compacts at_

theorem journalDraft_compact (at_ : Compact s) (unit : UnitKey) (cause : Cause) (element : Option ElementId) (owner : ScopeOccurrenceId) :
    Compact (journalDraft unit cause element owner s) := by
  rw [journalDraft_eq]
  constructor <;> dsimp only
  · exact at_.busyCount
  · exact at_.calledIn
  · unfold State.offerCounted
    split
    · split
      · exact at_.offerRounds
      · exact NoZero.insert at_.offerRounds _ (Nat.succ_ne_zero _)
    · exact at_.offerRounds
  · exact at_.tokensIn
  · exact at_.reachIn
  · exact at_.registry

theorem queueBatch_compact (at_ : Compact s) (unit : UnitKey) (grouped : Nat → Option UnitKey) : Compact (s.queueBatch unit grouped) := by
  rw [queueBatch_grouped_eq]
  constructor <;> dsimp only
  · exact NoZero.unmark at_.busyCount
  · exact at_.calledIn
  · exact at_.offerRounds
  · exact NoEmpty.foldl (fun _ _ full => full.tokensReplaced.tokensAdd) _ at_.tokensIn
  · exact NoEmpty.reachUnmark at_.reachIn
  · exact at_.registry

theorem writeEnded_compact (at_ : Compact s) (ctx : Ctx) (unit : UnitKey) (cause : Cause) (element : Option ElementId)
    (owner : ScopeOccurrenceId) : Compact (writeEnded ctx unit cause element owner s) := by
  have ended := queueBatch_compact (s := { journalDraft unit cause element owner s with
    batchSignals := (releases ctx s.writes s).map (.release ·.id) }) (by
      have made := journalDraft_compact at_ unit cause element owner
      exact ⟨made.busyCount, made.calledIn, made.offerRounds, made.tokensIn, made.reachIn, made.registry⟩) unit fun _ => none
  exact ⟨ended.busyCount, ended.calledIn, ended.offerRounds, ended.tokensIn, ended.reachIn, ended.registry⟩

end Operations

end Kernel.Proofs.Concurrency.Equal
