module

public import Completed
import all Kernel.State
import all Kernel.State.Slots
import all Kernel.Feature.Compensation

/-! Scratch (K5b, checkpoint, second part; sentence 1). Two completions of one closure, in either order, leave one state, so whatever throw reads the
records after them selects the same ones; and which records a throw selects does not change under the renaming a commit makes. The program may throw
compensation: nothing here asks `StageOne`. -/

@[expose] public section

namespace K5bSelects

open Kernel Kernel.Proofs.Concurrency.Equal K5bCompleted K5bOffered
open Kernel.Laws.State hiding ordered HangsOn
open Kernel.Feature.Compensation (coveredScopes)

/-! ## The hook alone, without the stage's restriction -/

/-- `K5bCompleted.completed_told`'s first half, whose proof never needed the wiring it assumes. -/
theorem completed_runs {ctx : Ctx} {s : State} {occurrence : Occurrence} (at_ : Retaining ctx occurrence s s) :
    Runs (Retaining ctx occurrence s) (lift (Registry.hooks.completed ctx occurrence)) (retainCells occurrence s) s := by
  have one := carry_runs (Holds := Retaining ctx occurrence s) (plan ctx occurrence s) (F := retainCells occurrence s) retain_covers .running .running .issued fun k planned => by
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

/-! ## The hook as its unit runs it -/

/-- `s` with the running micro-step's own parts those of `base`. -/
def under (base s : State) : State :=
  { s with issuing := base.issuing, issueNext := base.issueNext, batchTokens := base.batchTokens, batchSignals := base.batchSignals,
           batchIntents := base.batchIntents, writes := base.writes, draft := base.draft }

/-- `s` as the unit `v` meets it having issued `n` things. -/
def inside (v : UnitKey) (n : Nat) (s : State) : State := { s with issuing := v, issueNext := n }

theorem under_runs (base s : State) : runningOf (under base s) = runningOf base := rfl

theorem under_agrees (base s : State) {c : Cell} (other : c ≠ .running) : c.Agree s (under base s) := by cases c <;> first | rfl | exact absurd rfl other

theorem inside_agrees (v : UnitKey) (n : Nat) (s : State) {c : Cell} (other : c ≠ .running) : c.Agree s (inside v n s) := by
  cases c <;> first | rfl | exact absurd rfl other

/-- The completion of `occurrence` in the unit `v`, between two states at rest. -/
def completing (ctx : Ctx) (v : UnitKey) (n : Nat) (occurrence : Occurrence) (s : State) : Except Failure (State × Unit) :=
  (lift (Registry.hooks.completed ctx occurrence) (inside v n s)).map fun made => (under s made.1, ())

/-- What the completion of `occurrence` needs of a state it runs in, beside `s`. -/
def Before (ctx : Ctx) (v : UnitKey) (n : Nat) (occurrence : Occurrence) (s u : State) : Prop :=
  Retaining ctx occurrence (inside v n s) (inside v n u) ∧ runningOf u = runningOf s

theorem completing_local {ctx : Ctx} {v : UnitKey} {n : Nat} {occurrence : Occurrence} {s : State} (at_ : Before ctx v n occurrence s s) :
    LocalAt (Before ctx v n occurrence s) (completing ctx v n occurrence) (retainCells occurrence (inside v n s)) s := by
  intro s' holds agree t a ran
  unfold completing at ran ⊢
  cases first : lift (Registry.hooks.completed ctx occurrence) (inside v n s) with
  | error => rw [first] at ran; cases ran
  | ok made =>
    obtain ⟨t₀, one⟩ := made
    rw [first] at ran; cases ran
    have resting := holds.2
    have started : ∀ c, (retainCells occurrence (inside v n s)).reads c → c.Agree (inside v n s) (inside v n s') := fun c reads => by
      by_cases own : c = .running
      · subst own
        simp only [runningOf, Prod.mk.injEq] at resting
        simp only [Cell.Agree, runningOf, inside, resting]
      · exact ((inside_agrees v n s own).symm.trans (agree c reads)).trans (inside_agrees v n s' own)
    obtain ⟨t', ran', cells⟩ := (completed_runs at_.1).located _ holds.1 started _ _ first
    refine ⟨under s' t', by rw [ran']; rfl, fun c => ⟨fun written scan => ?_, fun unwritten => ?_⟩⟩
    · by_cases own : c = .running
      · subst own; simp only [Cell.Agree, under_runs]; exact resting
      · exact ((under_agrees s t₀ own).symm.trans ((cells c).1 written fun is =>
          ((inside_agrees v n s own).symm.trans (scan is)).trans (inside_agrees v n s' own))).trans (under_agrees s' t' own)
    · by_cases own : c = .running
      · exact absurd (own ▸ RetainWrites.running) unwritten
      · have both := (cells c).2 unwritten
        exact ⟨((inside_agrees v n s own).trans both.1).trans (under_agrees s t₀ own), ((inside_agrees v n s' own).trans both.2).trans (under_agrees s' t' own)⟩

/-! ## Two completions -/

/-- No record is keyed by an issue of a unit that has not run. -/
def Unmade (v : UnitKey) (s : State) : Prop := ∀ n, s.slots.compensation.retained[Issue.fresh v n]? = none

theorem apart {u v : UnitKey} {n m : Nat} {one other : Occurrence} {s : State} (units : u ≠ v) (freshU : Unmade u s) (freshV : Unmade v s)
    (disjoint : ∀ x, Owning s one.id x → ¬ Owning s other.id x) (c : Cell) (writes : (retainCells one (inside u n s)).writes c) (rest : c ≠ .running) :
    ¬ (retainCells other (inside v m s)).reads c := by
  have named : ∀ {issue}, ¬ NamedReads other.scope (inside v m s) (.retained issue) ∧ ¬ NamedReads other.scope (inside v m s) (.touchedRecord issue) ∧
      ¬ NamedReads other.scope (inside v m s) (.issued issue) := by
    intro issue
    refine ⟨?_, ?_, ?_⟩ <;>
      · rintro (h | h | ⟨_, h⟩ | ⟨_, _, _, _, (h | ⟨_, _, h⟩)⟩ | ⟨_, _, h⟩ | ⟨_, _, _, _, _, _, (h | h | ⟨_, _, h⟩)⟩) <;> cases h
  have mine : ∀ {k : Nat}, ¬ Of v (.fresh u k) := fun ⟨_, same⟩ => by cases same; exact units rfl
  have theirs : ∀ {issue : Issue} {record : Compensable}, s.slots.compensation.retained[issue]? = some record → ¬ Of v issue := fun found ⟨k, same⟩ => by
    rw [same, freshV k] at found; cases found
  have none_ : ∀ {k : Nat} {record : Compensable}, s.slots.compensation.retained[Issue.fresh u k]? ≠ some record := fun found => by rw [freshU] at found; cases found
  intro reads
  cases writes with
  | running => exact rest rfl
  | issued =>
    cases reads with
    | closed _ closed => cases closed
    | named h => exact named.2.2 h
    | own h => cases h with | issued h => exact mine h
  | retained =>
    cases reads with
    | closed _ closed => cases closed with | retained found => exact none_ found
    | named h => exact named.1 h
    | own h => cases h with | retained h => exact mine h
  | touched =>
    cases reads with
    | closed _ closed => cases closed with | touched found => exact none_ found
    | named h => exact named.2.1 h
    | own h => cases h with | touchedRecord h => exact mine h
  | moved owns found lies =>
    cases reads with
    | closed owns' closed => cases closed with | retained found' lies' =>
      cases found.symm.trans found'; exact disjoint _ owns (lies ▸ lies' ▸ owns')
    | named h => exact named.1 h
    | own h => cases h with | retained h => exact theirs found h
  | marked owns found lies =>
    cases reads with
    | closed owns' closed => cases closed with | touched found' lies' =>
      cases found.symm.trans found'; exact disjoint _ owns (lies ▸ lies' ▸ owns')
    | named h => exact named.2.1 h
    | own h => cases h with | touchedRecord h => exact theirs found h

/-- **Two compensable subjects complete in one closure, in either order: one state.** The premises name what the exchange of two units owes: both
completions run from `s`, each still meets what it needs after the other, no unit's issue is used before it runs, and neither subject owns what the other
owns. -/
theorem completions_meet {ctx : Ctx} {u v : UnitKey} {n m : Nat} {one other : Occurrence} {s t w : State} (units : u ≠ v)
    (freshU : Unmade u s) (freshV : Unmade v s) (disjoint : ∀ x, Owning s one.id x → ¬ Owning s other.id x)
    (first : Before ctx u n one s s) (second : Before ctx v m other s s) (still : Before ctx v m other s t) (still' : Before ctx u n one s w)
    (rest : Rested ctx.program s) (restT : Rested ctx.program t) (restW : Rested ctx.program w)
    (ends : ∀ x b, completing ctx v m other t = .ok (x, b) → Rested ctx.program x) (ends' : ∀ x a, completing ctx u n one w = .ok (x, a) → Rested ctx.program x)
    (ran : completing ctx u n one s = .ok (t, ())) (ran' : completing ctx v m other s = .ok (w, ())) :
    ∃ x, completing ctx v m other t = .ok (x, ()) ∧ completing ctx u n one w = .ok (x, ()) :=
  units_commute_beside (completing_local first) (completing_local second) first second still still' rest restT restW ends ends' ran ran'
    (fun c writes own => have no := apart units freshU freshV disjoint c writes own; ⟨no, fun keyed back => no (retain_covers c back keyed)⟩)
    (fun c writes own => apart (Ne.symm units) freshV freshU (fun x a b => disjoint x b a) c writes own)

/-! ## What a throw selects -/

/-- The records a throw takes: those in a scope occurrence it covers, the named Activity's only where it names one. -/
def taken (ctx : Ctx) (scope : ScopeOccurrenceId) (activity : Option ElementId) (trigger : OccurrenceName) (s : State) : List Compensable :=
  s.slots.compensation.retained.values.filter fun record =>
    (coveredScopes ctx.program s scope trigger).contains record.scope && activity.all (· == record.subject)

/-- What a record says to do, whatever numbers its keys carry. -/
def handles (record : Compensable) : ElementId × Option ElementId := (record.subject, record.handler)

/-- **Selection is blind to a commit's renaming**: a throw that covers the renamed scope occurrences takes the renamed records, whose subjects and
handlers are the same. The renaming keeps apart the scope occurrences the records lie in and those the throw covers. -/
theorem taken_renamed {ctx ctx' : Ctx} {scope scope' : ScopeOccurrenceId} {activity : Option ElementId} {trigger trigger' : OccurrenceName} {s s' : State}
    (r : Issue → Issue) (records : s'.slots.compensation.retained.values.Perm (s.slots.compensation.retained.values.map (renameCompensable r)))
    (covered : coveredScopes ctx'.program s' scope' trigger' = (coveredScopes ctx.program s scope trigger).map (renameScope r))
    (parted : ∀ record ∈ s.slots.compensation.retained.values, ∀ x ∈ coveredScopes ctx.program s scope trigger,
      renameScope r record.scope = renameScope r x → record.scope = x) :
    (taken ctx' scope' activity trigger' s').Perm ((taken ctx scope activity trigger s).map (renameCompensable r)) ∧
      ((taken ctx' scope' activity trigger' s').map handles).Perm ((taken ctx scope activity trigger s).map handles) := by
  have same : (taken ctx' scope' activity trigger' s').Perm ((taken ctx scope activity trigger s).map (renameCompensable r)) := by
    refine (records.filter _).trans (.of_eq ?_)
    rw [List.filter_map]
    refine congrArg _ (List.filter_congr fun record inside => ?_)
    rw [covered, Function.comp, renameCompensable_eq]
    dsimp only
    refine congrArg (· && _) (Bool.eq_iff_iff.mpr ?_)
    rw [List.contains_iff_mem, List.contains_iff_mem, List.mem_map]
    exact ⟨fun ⟨x, among, same⟩ => parted record inside x among same.symm ▸ among, fun among => ⟨_, among, rfl⟩⟩
  refine ⟨same, (same.map handles).trans (.of_eq ?_)⟩
  rw [List.map_map]
  exact List.map_congr_left fun record _ => by rw [Function.comp, renameCompensable_eq]; rfl

/-- **Sentence 1 for the pair**: whichever subject completes first, the throw takes the same records. -/
theorem selects_same {ctx : Ctx} {v u : UnitKey} {n m : Nat} {one other : Occurrence} {t w x y : State}
    (ran : completing ctx v m other t = .ok (x, ())) (ran' : completing ctx u n one w = .ok (y, ()))
    (meets : ∃ z, completing ctx v m other t = .ok (z, ()) ∧ completing ctx u n one w = .ok (z, ()))
    (scope : ScopeOccurrenceId) (activity : Option ElementId) (trigger : OccurrenceName) :
    taken ctx scope activity trigger x = taken ctx scope activity trigger y := by
  obtain ⟨z, a, b⟩ := meets
  cases ran.symm.trans a; cases ran'.symm.trans b; rfl

end K5bSelects
