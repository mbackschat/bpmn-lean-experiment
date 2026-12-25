module

public import Counts
public import Stretch
import all Kernel.State
import all Kernel.State.Items
import all Kernel.State.Slots
import all Kernel.State.Map
import all Kernel.State.Tree
import all Kernel.State.Range
import all Kernel.State.Busy
import all Kernel.State.Removal
import all Kernel.State.MultiInstanceRun
import all Kernel.Hooks
import all Kernel.Registry
import all Kernel.IL.Types
import all Kernel.Feature.MultiInstance
import all Kernel.Feature.MultiInstance.Opening

/-! # Spike (K5b, second trial): two instances of one loop are counted in either order

Counting an instance writes the loop's record, so two counts of one loop never lie apart (`claimed`). They commute all the same: what a
count does to the record adds to it, and nothing else it does depends on what the record counts. The second half is one equation of a
unit, `Even`: put another record in, and the unit does the same and leaves that record counted. No notion of a cell or of a footprint
changes for it. -/

@[expose] public section

namespace K5bSiblings

open Kernel Kernel.Step Kernel.Laws.State Kernel.Laws.Step Kernel.Feature.MultiInstance Kernel.Proofs.Concurrency.Equal K5bOffered K5bCounts K5bInstances
open K5bAccuracy (Wired)

local instance : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t : State} {body : OccurrenceId} {x y : ScopeOccurrenceId} {loop : MultiInstance} {index : Nat} {record : MultiInstanceRecord} {kept : List (String × Value)} {strings : Bool} {element : ElementId} {output : Option Value}

/-! ## Maps -/

section
variable {κ β : Type} [Ord κ] [Std.TransOrd κ] [Std.LawfulEqOrd κ]

theorem inserts_apart (m : TreeMap κ β compare) {i j : κ} (apart : i ≠ j) (a b : β) : (m.insert i a).insert j b = (m.insert j b).insert i a := by
  refine Std.ExtTreeMap.ext_getElem? fun k => ?_
  by_cases one : i = k <;> by_cases two : j = k
  · exact absurd (one.trans two.symm) apart
  all_goals simp only [Std.ExtTreeMap.getElem?_insert]; simp [one, two]

theorem erases_apart (m : TreeMap κ β compare) (i j : κ) : (m.erase i).erase j = (m.erase j).erase i := by
  refine Std.ExtTreeMap.ext_getElem? fun k => ?_
  by_cases one : i = k <;> by_cases two : j = k <;> simp_all [Std.ExtTreeMap.getElem?_erase]

theorem inserted_twice (m : TreeMap κ β compare) (i : κ) (a b : β) : (m.insert i a).insert i b = m.insert i b := by
  refine Std.ExtTreeMap.ext_getElem? fun k => ?_
  by_cases one : i = k <;> simp [Std.ExtTreeMap.getElem?_insert, one]

theorem erased_inserted (m : TreeMap κ β compare) (i : κ) (a : β) : (m.insert i a).erase i = m.erase i := by
  refine Std.ExtTreeMap.ext_getElem? fun k => ?_
  by_cases one : i = k <;> simp [Std.ExtTreeMap.getElem?_insert, Std.ExtTreeMap.getElem?_erase, one]

theorem inserted_erased (m : TreeMap κ β compare) (i : κ) (a : β) : (m.erase i).insert i a = m.insert i a := by
  refine Std.ExtTreeMap.ext_getElem? fun k => ?_
  by_cases one : i = k <;> simp [Std.ExtTreeMap.getElem?_insert, Std.ExtTreeMap.getElem?_erase, one]

theorem erased_twice (m : TreeMap κ β compare) (i : κ) : (m.erase i).erase i = m.erase i := by
  refine Std.ExtTreeMap.ext_getElem? fun k => ?_
  by_cases one : i = k <;> simp [Std.ExtTreeMap.getElem?_erase, one]

theorem inserted_same {m : TreeMap κ β compare} {i : κ} {a : β} (stands : m[i]? = some a) : m.insert i a = m := by
  refine Std.ExtTreeMap.ext_getElem? fun k => ?_
  by_cases one : i = k
  · subst one; simp [stands]
  · simp [Std.ExtTreeMap.getElem?_insert, one]

theorem erased_none {m : TreeMap κ β compare} {i : κ} (gone : m[i]? = none) : m.erase i = m := by
  refine Std.ExtTreeMap.ext_getElem? fun k => ?_
  by_cases one : i = k
  · subst one; simp [gone]
  · simp [Std.ExtTreeMap.getElem?_erase, one]
end

/-! ## The record -/

/-- How an instance ended. -/
inductive Ending where
  | completed (output : Option Value)
  | terminated

/-- `MultiInstanceRun.endSlot`, on the record. -/
def endSlot (record : MultiInstanceRecord) (index : Nat) (slot : Iteration) : MultiInstanceRecord :=
  { record with
    iterations := record.iterations.insert index slot
    active := match record.iterations[index]? with
      | some (.active scope) => activeDrop record.active scope index
      | some .waiting | some (.completed _) | some .terminated | none => record.active
    awaiting := record.awaiting.erase index }

/-- The parallel loop's record once the instance `index` ended so. -/
def Ending.on : Ending → Nat → MultiInstanceRecord → MultiInstanceRecord
  | .completed output, index, record => { endSlot record index (.completed output) with completed := record.completed + 1, results := [] }
  | .terminated, index, record => { endSlot record index .terminated with terminated := record.terminated + 1 }

theorem activeDrop_comm (active : ActiveIndex) (apart : x ≠ y) (i j : Nat) : activeDrop (activeDrop active x i) y j = activeDrop (activeDrop active y j) x i := by
  have apart' : ¬ y = x := fun same => apart same.symm
  refine Std.ExtTreeMap.ext_getElem? fun k => ?_
  have other : ∀ (index : ActiveIndex) {z w : ScopeOccurrenceId} (n : Nat), ¬ z = w → (activeDrop index z n)[w]? = index[w]? := fun index z w n other => by
    rw [activeDrop_def]; dsimp only
    split
    · rw [Std.ExtTreeMap.getElem?_erase, ite_eq_right (by simpa using other)]
    · rw [Std.ExtTreeMap.getElem?_insert, ite_eq_right (by simpa using other)]
  have same : ∀ (index index' : ActiveIndex) (z : ScopeOccurrenceId) (n : Nat), index[z]? = index'[z]? → (activeDrop index z n)[z]? = (activeDrop index' z n)[z]? := fun index index' z n agree => by
    simp only [activeDrop_def, Std.ExtTreeMap.getD_eq_getD_getElem?, agree]
    split <;> simp
  by_cases one : x = k
  · subst one; rw [other _ _ apart', same _ _ _ _ (other active j apart')]
  · by_cases two : y = k
    · subst two; rw [other _ i one, ← same _ _ _ _ (other active i one)]
    · rw [other _ _ two, other _ _ one, other _ _ one, other _ _ two]

/-- **Two instances that run apart end in either order.** -/
theorem endings_meet (e f : Ending) {i j : Nat} {record : MultiInstanceRecord} (apart : i ≠ j) (scopes : x ≠ y) (one : record.iterations[i]? = some (.active x))
    (two : record.iterations[j]? = some (.active y)) : f.on j (e.on i record) = e.on i (f.on j record) := by
  have apart' : ¬ j = i := fun same => apart same.symm
  cases e <;> cases f <;>
    simp [Ending.on, endSlot, Std.ExtTreeMap.getElem?_insert,
      one, two, apart, apart', activeDrop_comm _ scopes, inserts_apart _ apart, erases_apart _ i j]

/-! ## Another record put in -/

/-- The loop's record is `record`, and its mark `touched`. -/
def put (body : OccurrenceId) (record : MultiInstanceRecord) (touched : Option Unit) (u : State) : State :=
  { u with slots := { u.slots with
      multiInstanceMap := u.slots.multiInstanceMap.insert body record
      touchedBodies := match touched with
        | some _ => u.slots.touchedBodies.insert body ()
        | none => u.slots.touchedBodies.erase body } }

/-- The cells of the loop's record. -/
inductive OfLoop (body : OccurrenceId) : Cell → Prop
  | body : OfLoop body (.body body)
  | touched : OfLoop body (.touchedBody body)
  | seat (z : ScopeOccurrenceId) : OfLoop body (.seat body z)

/-- The unit does the same whatever the loop's record counts, and counts one more in it. -/
def Even {α : Type} (body : OccurrenceId) (Fits : MultiInstanceRecord → Prop) (count : MultiInstanceRecord → MultiInstanceRecord) (f : State → Except Failure (State × α)) (u : State) : Prop :=
  ∀ record touched, Fits record → f (put body record touched u) = (f u).map fun made => (put body (count record) (some ()) made.1, made.2)

theorem put_agrees {record : MultiInstanceRecord} {touched : Option Unit} {c : Cell} (other : ¬ OfLoop body c) (u : State) : c.Agree u (put body record touched u) := by
  cases c <;> try exact Eq.refl _
  case body id =>
    have : ¬ body = id := fun same => other (same ▸ .body)
    simp [Cell.Agree, put, Std.ExtTreeMap.getElem?_insert, this]
  case touchedBody id =>
    have : ¬ body = id := fun same => other (same ▸ .touched)
    cases touched <;> simp [Cell.Agree, put, Std.ExtTreeMap.getElem?_insert, Std.ExtTreeMap.getElem?_erase, this]
  case seat id x =>
    have : ¬ body = id := fun same => other (same ▸ .seat x)
    simp [Cell.Agree, seatIn, put, Std.ExtTreeMap.getElem?_insert, this]

theorem put_put (record record' : MultiInstanceRecord) (touched touched' : Option Unit) (u : State) : put body record touched (put body record' touched' u) = put body record touched u := by
  cases touched <;> cases touched' <;> simp [put, inserted_twice, erased_inserted, inserted_erased, erased_twice]

/-- What stands put in again changes nothing. -/
theorem put_self {record : MultiInstanceRecord} (stands : s.slots.multiInstanceMap[body]? = some record) : put body record (s.slots.touchedBodies[body]?) s = s := by
  unfold put
  rw [inserted_same stands]
  cases marked : s.slots.touchedBodies[body]? with
  | none => simp only [erased_none marked]
  | some _ => simp only [inserted_same marked]

theorem put_loop {record : MultiInstanceRecord} {c : Cell} (own : OfLoop body c) {touched : Option Unit} (u w : State) : c.Agree (put body record touched u) (put body record touched w) := by
  cases own <;> cases touched <;> simp [Cell.Agree, put, seatIn]

/-! ## The exchange -/

/-- **Two units that count in one loop, and lie apart but for its record, agree in either order.** `Runs` is asked of each as it stands, with
the record among its cells; `Even` is all that counting adds. Of the states passed it asks only that nothing of a micro-step is left. -/
theorem countings_agree {α β : Type} {HoldsF HoldsG : State → Prop} {f : State → Except Failure (State × α)} {g : State → Except Failure (State × β)}
    {F G : Kernel.Proofs.Concurrency.Equal.Footprint} {t z : State} {a : α} {b : β} {record : MultiInstanceRecord} {FitsF FitsG : MultiInstanceRecord → Prop} {countF countG : MultiInstanceRecord → MultiInstanceRecord}
    (stands : s.slots.multiInstanceMap[body]? = some record) (ranF : f s = .ok (t, a)) (ranG : g t = .ok (z, b))
    (runsF : Runs HoldsF f F s) (runsG : Runs HoldsG g G s) (holdsF : HoldsF s) (holdsG : HoldsG s)
    (atT : HoldsG (put body record (s.slots.touchedBodies[body]?) t)) (atU : ∀ u b, g s = .ok (u, b) → HoldsF (put body record (s.slots.touchedBodies[body]?) u))
    (evenF : Even body FitsF countF f s) (evenF' : ∀ u b, g s = .ok (u, b) → Even body FitsF countF f (put body record (s.slots.touchedBodies[body]?) u))
    (evenG : Even body FitsG countG g s) (evenG' : Even body FitsG countG g (put body record (s.slots.touchedBodies[body]?) t))
    (fitsF : FitsF record) (fitsG : FitsG record) (fitsF' : FitsF (countG record)) (fitsG' : FitsG (countF record)) (meets : countG (countF record) = countF (countG record))
    (restT : Cell.running.Agree s t) (restU : ∀ u b, g s = .ok (u, b) → Cell.running.Agree s u) (restZ : ∀ u b y a, g s = .ok (u, b) → f u = .ok (y, a) → Cell.running.Agree z y)
    (apart : ∀ c, ¬ OfLoop body c → F.writes c → c ≠ .running → ¬ G.reads c ∧ (¬ c.Scan → ¬ G.writes c)) (apart' : ∀ c, ¬ OfLoop body c → G.writes c → c ≠ .running → ¬ F.reads c) :
    ∃ u, g s = .ok (u, b) ∧ ∃ y, f u = .ok (y, a) ∧ ∀ c : Cell, c.Agree z y := by
  generalize marked : s.slots.touchedBodies[body]? = touched at *
  have self : put body record touched s = s := marked ▸ put_self stands
  -- what the first leaves is the record counted
  have leaves : ∀ {γ : Type} {h : State → Except Failure (State × γ)} {Fits count} {w : State} {c : γ}, Even body Fits count h s → Fits record → h s = .ok (w, c) → w = put body (count record) (some ()) w := by
    intro γ h Fits count w c even fits ran
    have := even record touched fits
    rw [self, ran] at this
    simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at this
    exact this.1
  have leftT := leaves evenF fitsF ranF
  obtain ⟨_, _, keptF⟩ := runsF.located s holdsF (fun c _ => .refl c s) t a ranF
  -- the second, run on what the first leaves but its count
  have agreeT : ∀ c, G.reads c → c.Agree s (put body record touched t) := fun c reads => by
    by_cases own : OfLoop body c
    · exact self ▸ put_loop own s t
    · refine .trans ?_ (put_agrees own t)
      by_cases run : c = .running
      · subst run; exact restT
      · exact ((keptF c).2 fun writes => (apart c own writes run).1 reads).1
  have asT : ∀ out, g (put body record touched t) = out → g t = out.map fun made => (put body (countG (countF record)) (some ()) made.1, made.2) := fun out ran => by
    rw [leftT, ← put_put (body := body) (countF record) record (some ()) touched t, evenG' _ _ fitsG', ran]
  cases made : g s with
  | error e =>
    obtain ⟨e', failed⟩ := runsG.fails _ atT agreeT e made
    have := asT _ failed
    rw [this] at ranG; cases ranG
  | ok out =>
    obtain ⟨u, b'⟩ := out
    obtain ⟨_, _, keptG⟩ := runsG.located s holdsG (fun c _ => .refl c s) u b' made
    have leftU := leaves evenG fitsG made
    have agreeU : ∀ c, F.reads c → c.Agree s (put body record touched u) := fun c reads => by
      by_cases own : OfLoop body c
      · exact self ▸ put_loop own s u
      · refine .trans ?_ (put_agrees own u)
        by_cases run : c = .running
        · subst run; exact restU u b' made
        · exact ((keptG c).2 fun writes => apart' c own writes run reads).1
    obtain ⟨z', ranZ, atZ⟩ := runsG.located _ atT agreeT u b' made
    obtain ⟨y', ranY, atY⟩ := runsF.located _ (atU u b' made) agreeU t a ranF
    have isZ := asT _ ranZ
    rw [ranG] at isZ
    simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at isZ
    obtain ⟨rfl, rfl⟩ := isZ
    have isY : f u = .ok (put body (countF (countG record)) (some ()) y', a) := by
      rw [leftU, ← put_put (body := body) (countG record) record (some ()) touched u, evenF' u b made _ _ fitsF', ranY]; rfl
    have restY' := restZ u b _ _ made isY
    have agree : ∀ c : Cell, c.Agree (put body (countG (countF record)) (some ()) z') (put body (countF (countG record)) (some ()) y') := Cell.Agree.keyed fun c keyed => by
      by_cases own : OfLoop body c
      · rw [meets]; exact put_loop own z' y'
      by_cases run : c = .running
      · subst run; exact restY'
      refine .trans (.symm (put_agrees own z')) (.trans ?_ (put_agrees own y'))
      by_cases byF : F.writes c
      · have notG := (apart c own byF run).2 keyed
        exact ((atZ c).2 notG).2.symm.trans ((put_agrees own t).symm.trans ((atY c).1 byF fun scan => absurd scan keyed))
      · by_cases byG : G.writes c
        · exact ((atZ c).1 byG fun scan => absurd scan keyed).symm.trans ((put_agrees own u).trans ((atY c).2 byF).2)
        · exact ((atZ c).2 byG).2.symm.trans ((put_agrees own t).symm.trans (((keptF c).2 byF).1.symm.trans (((keptG c).2 byG).1.trans ((put_agrees own u).trans ((atY c).2 byF).2))))
    exact ⟨u, rfl, _, isY, agree⟩

/-- **Two units that count in one loop, and lie apart but for its record, run in either order.** `Runs` is asked of each as it stands, with
the record among its cells; `Even` is all that counting adds. -/
theorem countings_meet {α β : Type} {program : Program} {HoldsF HoldsG : State → Prop} {f : State → Except Failure (State × α)} {g : State → Except Failure (State × β)}
    {F G : Kernel.Proofs.Concurrency.Equal.Footprint} {t z : State} {a : α} {b : β} {record : MultiInstanceRecord} {FitsF FitsG : MultiInstanceRecord → Prop} {countF countG : MultiInstanceRecord → MultiInstanceRecord}
    (stands : s.slots.multiInstanceMap[body]? = some record) (ranF : f s = .ok (t, a)) (ranG : g t = .ok (z, b))
    (runsF : Runs HoldsF f F s) (runsG : Runs HoldsG g G s) (holdsF : HoldsF s) (holdsG : HoldsG s)
    (atT : HoldsG (put body record (s.slots.touchedBodies[body]?) t)) (atU : ∀ u b, g s = .ok (u, b) → HoldsF (put body record (s.slots.touchedBodies[body]?) u))
    (evenF : Even body FitsF countF f s) (evenF' : ∀ u b, g s = .ok (u, b) → Even body FitsF countF f (put body record (s.slots.touchedBodies[body]?) u))
    (evenG : Even body FitsG countG g s) (evenG' : Even body FitsG countG g (put body record (s.slots.touchedBodies[body]?) t))
    (fitsF : FitsF record) (fitsG : FitsG record) (fitsF' : FitsF (countG record)) (fitsG' : FitsG (countF record)) (meets : countG (countF record) = countF (countG record))
    (rest : Rested program s) (restT : Rested program t) (restU : ∀ u b, g s = .ok (u, b) → Rested program u) (restZ : Rested program z)
    (restY : ∀ u b y a, g s = .ok (u, b) → f u = .ok (y, a) → Rested program y)
    (apart : ∀ c, ¬ OfLoop body c → F.writes c → c ≠ .running → ¬ G.reads c ∧ (¬ c.Scan → ¬ G.writes c)) (apart' : ∀ c, ¬ OfLoop body c → G.writes c → c ≠ .running → ¬ F.reads c) :
    ∃ u, g s = .ok (u, b) ∧ f u = .ok (z, a) := by
  have still : ∀ {s t : State}, Rested program s → Rested program t → Cell.running.Agree s t := fun a b => b.running.trans a.running.symm
  obtain ⟨u, one, y, two, agree⟩ := countings_agree stands ranF ranG runsF runsG holdsF holdsG atT atU evenF evenF' evenG evenG' fitsF fitsG fitsF' fitsG' meets (still rest restT)
    (fun u b ran => still rest (restU u b ran)) (fun u b y a ran ran' => still restZ (restY u b y a ran ran')) apart apart'
  have restY' := restY u _ _ _ one two
  exact ⟨u, one, Cell.ext agree (gathered_of restZ.formed restY'.formed restZ.compact restY'.compact agree restZ.quiet restY'.quiet) ▸ two⟩

/-! ## The kernel's counts -/

theorem clearRun_at (owner : ScopeOccurrenceId → Option OccurrenceId) (runs : MultiInstanceMap) (z : ScopeOccurrenceId) (k : OccurrenceId) :
    (clearRun owner runs z)[k]? = if owner z = some k ∧ (runs[k]?).any (·.scope == z) = true then none else runs[k]? := by
  unfold clearRun
  cases owned : owner z with
  | none => simp
  | some b =>
    dsimp only
    by_cases same : b = k
    · subst same
      by_cases runs_ : (runs[b]?).any (·.scope == z) = true
      · simp [runs_]
      · simp [runs_]
    · split <;> simp [Std.ExtTreeMap.getElem?_erase, same]

theorem clearRuns_apart (owner : ScopeOccurrenceId → Option OccurrenceId) (inside : List ScopeOccurrenceId) : ∀ {runs runs' : MultiInstanceMap}, (∀ k, k ≠ body → runs[k]? = runs'[k]?) →
    ∀ k, k ≠ body → (clearRuns owner runs inside)[k]? = (clearRuns owner runs' inside)[k]? := by
  induction inside with
  | nil => exact fun agree => agree
  | cons z rest ih =>
    intro runs runs' agree
    refine ih (runs := clearRun owner runs z) (runs' := clearRun owner runs' z) fun k other => ?_
    rw [clearRun_at, clearRun_at, agree k other]

/-- The state with other loops' records and marks. -/
abbrev swap (runs : MultiInstanceMap) (marks : TreeMap OccurrenceId Unit compare) (u : State) : State := { u with slots := { u.slots with multiInstanceMap := runs, touchedBodies := marks } }

/-- The two differ in the loop's record and its mark alone. -/
def Same (body : OccurrenceId) (u w : State) : Prop := ∃ runs marks, u = swap runs marks w ∧ (∀ k, k ≠ body → runs[k]? = w.slots.multiInstanceMap[k]?) ∧ ∀ k, k ≠ body → marks[k]? = w.slots.touchedBodies[k]?

theorem put_same (record : MultiInstanceRecord) (touched : Option Unit) (u : State) : Same body (put body record touched u) u := by
  refine ⟨_, _, rfl, fun k other => ?_, fun k other => ?_⟩
  · rw [Std.ExtTreeMap.getElem?_insert]; simp [Ne.symm other]
  · cases touched <;> simp [Std.ExtTreeMap.getElem?_insert, Std.ExtTreeMap.getElem?_erase, Ne.symm other]

/-- What differs in it alone is one once it is put in. -/
theorem Same.puts {u w : State} (same : Same body u w) (after : MultiInstanceRecord) : put body after (some ()) u = put body after (some ()) w := by
  obtain ⟨runs, marks, rfl, one, two⟩ := same
  have maps : runs.insert body after = w.slots.multiInstanceMap.insert body after := Std.ExtTreeMap.ext_getElem? fun k => by
    rw [Std.ExtTreeMap.getElem?_insert, Std.ExtTreeMap.getElem?_insert]
    by_cases at_ : body = k
    · subst at_; simp
    · simp only [at_, Std.compare_eq_iff_eq, ite_false]; exact one k (Ne.symm at_)
  have marked : marks.insert body () = w.slots.touchedBodies.insert body () := Std.ExtTreeMap.ext_getElem? fun k => by
    rw [Std.ExtTreeMap.getElem?_insert, Std.ExtTreeMap.getElem?_insert]
    by_cases at_ : body = k
    · subst at_; simp
    · simp only [at_, Std.compare_eq_iff_eq, ite_false]; exact two k (Ne.symm at_)
  simp only [put, maps, marked]

theorem swap_agrees (runs : MultiInstanceMap) (marks : TreeMap OccurrenceId Unit compare) (u : State) {c : Cell} (chain : Chain x c ∨ c = .instanceId) : c.Agree u (swap runs marks u) := by
  rcases chain with chain | rfl
  · cases chain <;> exact Eq.refl _
  · exact Eq.refl _

theorem swap_key (runs : MultiInstanceMap) (marks : TreeMap OccurrenceId Unit compare) (u : State) (o : Occurrence) : (swap runs marks u).keyOf o = u.keyOf o :=
  keyOf_seen (s := u) (fun _ chain => swap_agrees runs marks u (.inl chain)) (swap_agrees (x := o.scope) runs marks u (.inr rfl))

theorem swap_refs (runs : MultiInstanceMap) (marks : TreeMap OccurrenceId Unit compare) (u : State) (index : RefIndex) (id : OccurrenceId) : (swap runs marks u).refsErase index id = u.refsErase index id := by
  simp only [State.refsErase, swap_key]

/-- Leaving a scope occurrence reads no loop's record but to clear it. -/
theorem swap_leave {le : Issue → Issue → Bool} (runs : MultiInstanceMap) (marks : TreeMap OccurrenceId Unit compare) (u : State) :
    (swap runs marks u).leaveScope le x = swap (clearRuns (fun body => (u.scopeOf? body).bind (·.occurrence)) runs (u.subtree le x)) marks (u.leaveScope le x) := by
  have ranked : ∀ outer inner, (swap runs marks u).ranks outer inner = u.ranks outer inner := fun outer inner => by
    induction inner with
    | nil => rfl
    | cons segment rest ih => unfold State.ranks; rw [ih]; rfl
  have nested : (swap runs marks u).nestedKeys x = u.nestedKeys x := rfl
  have inside : (swap runs marks u).subtree le x = u.subtree le x := by simp only [State.subtree, ranked, nested]
  have cut : (swap runs marks u).clearedOccurrences le x [] = u.clearedOccurrences le x [] := by simp only [State.clearedOccurrences, inside]; rfl
  have closed : (swap runs marks u).clearedItems x [] = u.clearedItems x [] := rfl
  have journal : ∀ ended removed, State.recordCancelled (swap runs marks u) ended removed = { swap runs marks u with draft := (State.recordCancelled u ended removed).draft } := fun ended removed => by
    simp only [State.recordCancelled, swap_key]
  have journal' : ∀ ended removed, State.recordCancelled u ended removed = { u with draft := (State.recordCancelled u ended removed).draft } := fun _ _ => rfl
  have reach : ∀ taken, (swap runs marks u).clearedReach x (u.clearedItems x []) taken = u.clearedReach x (u.clearedItems x []) taken := fun _ => rfl
  simp only [State.leaveScope, State.clearInside, inside, cut, closed, journal, reach, swap_refs]
  rw [journal' u.endRaised]
  rfl

theorem Same.leave {u w : State} (same : Same body u w) (le : Issue → Issue → Bool) (x : ScopeOccurrenceId) : Same body (u.leaveScope le x) (w.leaveScope le x) := by
  obtain ⟨runs, marks, rfl, one, two⟩ := same
  exact ⟨_, _, swap_leave runs marks w, fun k other => clearRuns_apart _ _ one k other, two⟩

theorem Same.forgets {u w : State} (same : Same body u w) (id : OccurrenceId) : Same body (u.withoutRecord id) (w.withoutRecord id) := by
  obtain ⟨runs, marks, rfl, one, two⟩ := same
  refine ⟨runs, marks, ?_, one, two⟩
  simp only [State.withoutRecord, swap_refs]

/-- Leaving a scope occurrence does the same whatever the loop's record is, but to that record. -/
theorem put_leave {le : Issue → Issue → Bool} (after record : MultiInstanceRecord) (touched : Option Unit) (u : State) :
    put body after (some ()) ((put body record touched u).leaveScope le x) = put body after (some ()) (u.leaveScope le x) :=
  ((put_same record touched u).leave le x).puts after

/-- What the loop's record says of the instance in `x`, which ends and leaves others running, all being begun. -/
structure Counting (ctx : Ctx) (body : OccurrenceId) (x : ScopeOccurrenceId) (loop : MultiInstance) (index : Nat) (record : MultiInstanceRecord) : Prop where
  looped : loopOf? ctx (record.asRun body) = some loop
  parallel : loop.mode = .parallel
  seated : (record.asRun body).activeIndex x = some index
  begun : record.begun = record.iterations.size
  inside : record.iterations[index]? = some (.active x)
  others : record.completed + record.terminated + 1 < record.iterations.size

theorem Counting.found (counting : Counting ctx body x loop index record) {u : State} (stands : u.slots.multiInstanceMap[body]? = some record) : located ctx body x u = .ok (record.asRun body, loop, index) := by
  simp only [located, runOf?, stands, Option.map_some, counting.looped, counting.seated]

/-- With every instance begun, a loop that goes on only stands. -/
theorem begins_none (wired : Wired ctx) (loop : MultiInstance) (items : Array Value) (run : MultiInstanceRun) (occurrence : run.occurrence = body) (parallel : loop.mode = .parallel) (begun : run.begun = run.iterations.size) (u : State) :
    act ctx x (.begins loop items run) u = put body run.asRecord (some ()) (u.leaveScope ctx.positionLe x) := by
  subst occurrence
  have none_ : Kernel.Feature.MultiInstance.opening loop.mode run = [] := by simp [Kernel.Feature.MultiInstance.opening, parallel, begun]
  have facts : ∀ w, openingFacts ctx loop items run w = [] := fun w => by unfold openingFacts; rw [none_]; cases w.occurrence? run.occurrence <;> rfl
  have quiet : ∀ w : State, w.recordWrites [] = w := fun w => by simp [State.recordWrites]
  have twice : ∀ w : State, setRun (setRun w run) run = setRun w run := fun w => by simp [setRun, inserted_twice]
  have once : ∀ w : State, setRun w run = put run.occurrence run.asRecord (some ()) w := fun _ => rfl
  have queue : ∀ w : State, queueInstances ctx loop.mode [] w = w := fun w => by simp only [queueInstances, wired.stage.invariant, List.foldl_nil]
  simp only [act, facts, quiet, generate, beginInstances, enterInstances, none_, List.foldl_nil, List.reverse_nil, stageRequests]
  split
  · exact (twice _).trans (once _)
  · rw [queue]; exact (twice _).trans (once _)

/-- **An instance raised away is counted**: its scope occurrence is left and the record says so. -/
theorem ended_counts (wired : Wired ctx) {occurrence : Occurrence} (counting : Counting ctx body occurrence.scope loop index record) {u : State} (stands : u.slots.multiInstanceMap[body]? = some record) :
    Registry.hooks.instanceEnded ctx body occurrence u = .ok (put body (Ending.terminated.on index record) (some ()) (u.leaveScope ctx.positionLe occurrence.scope)) := by
  rw [Laws.Registry.hooks_instanceEnded, instanceEnded_eq wired]
  have open_ : ((record.asRun body).terminate index).allEnded = false := by
    have := counting.others
    simp [MultiInstanceRun.allEnded, MultiInstanceRun.terminate, MultiInstanceRun.endSlot, MultiInstanceRecord.asRun, Std.ExtTreeMap.size_insert, Std.ExtTreeMap.mem_iff_isSome_getElem?, counting.inside]
    omega
  simp only [leaving, counting.found stands, Except.bind, open_, Bool.false_eq_true, ite_false, nextItems_eq wired]
  rw [begins_none wired _ _ _ rfl counting.parallel (by simp [MultiInstanceRun.terminate, MultiInstanceRun.endSlot, MultiInstanceRecord.asRun, Std.ExtTreeMap.size_insert, Std.ExtTreeMap.mem_iff_isSome_getElem?, counting.inside, counting.begun])]
  rfl

/-- **An instance that completed is counted.** `kept` is what it brought: its own writes, or those its own job kept. -/
theorem completed_counts (wired : Wired ctx) {occurrence : Occurrence} {writes : List (String × Value)} (counting : Counting ctx body occurrence.scope loop index record) (unconditional : loop.completionCondition = none)
    (brings : (occurrence.role.isJob = true ∧ record.awaiting[index]? = some kept) ∨ (occurrence.role.isJob = false ∧ loop.asyncAfter = false ∧ writes = kept))
    {u : State} (stands : u.slots.multiInstanceMap[body]? = some record) :
    Registry.hooks.instanceCompleted ctx body occurrence writes .counted u =
      (checkInstance ctx loop (record.asRun body) index occurrence.scope kept (resultNames ctx loop (record.asRun body) kept) u).map fun output =>
        put body (Ending.on (.completed output) index record) (some ()) (u.leaveScope ctx.positionLe occurrence.scope) := by
  rw [Laws.Registry.hooks_instanceCompleted, instanceCompleted_eq wired]
  have counts : completing ctx body occurrence writes .counted u = counted ctx loop (record.asRun body) index occurrence.scope kept u := by
    unfold completing
    rw [counting.found stands]
    rcases brings with ⟨job, kept_⟩ | ⟨job, plain, rfl⟩
    · have : (record.asRun body).awaiting[index]? = some kept := kept_
      simp only [Except.bind, job, ite_true, this, countedOr]
    · simp only [Except.bind, job, plain, Bool.false_eq_true, ite_false, countedOr]
  rw [counts]
  unfold counted
  cases checkInstance ctx loop (record.asRun body) index occurrence.scope kept (resultNames ctx loop (record.asRun body) kept) u with
  | error => rfl
  | ok output =>
    have open_ : ((record.asRun body).fill index output).allEnded = false := by
      have := counting.others
      simp [MultiInstanceRun.allEnded, MultiInstanceRun.fill, MultiInstanceRun.endSlot, MultiInstanceRecord.asRun, Std.ExtTreeMap.size_insert, Std.ExtTreeMap.mem_iff_isSome_getElem?, counting.inside]
      omega
    have sequential : (loop.mode == MultiInstanceMode.sequential) = false := by rw [counting.parallel]; rfl
    simp only [Except.bind, open_, Bool.false_and, Bool.false_eq_true, ite_false, stops, unconditional, Bool.or_false, nextItems_eq wired, sequential, Except.map]
    rw [begins_none wired _ _ _ rfl counting.parallel (by simp [MultiInstanceRun.fill, MultiInstanceRun.endSlot, MultiInstanceRecord.asRun, Std.ExtTreeMap.size_insert, Std.ExtTreeMap.mem_iff_isSome_getElem?, counting.inside, counting.begun])]
    rfl

/-- What a count checks reads the loop and how its values are kept, never what it counts. -/
theorem check_same (wired : Wired ctx) (loop : MultiInstance) (record record' : MultiInstanceRecord) (strings : record.strings = record'.strings) (element : record.element = record'.element) (index : Nat) (kept : List (String × Value)) (u u' : State) :
    checkInstance ctx loop (record.asRun body) index x kept (resultNames ctx loop (record.asRun body) kept) u = checkInstance ctx loop (record'.asRun body) index x kept (resultNames ctx loop (record'.asRun body) kept) u' := by
  simp only [checkInstance, holdsCounts, uncounted wired, List.all_nil, submitted, resultNames, MultiInstanceRecord.asRun, strings, element]
  rfl

/-- **The hook that counts an instance raised away is even.** -/
theorem ended_even (wired : Wired ctx) {occurrence : Occurrence} {u : State} (stands : u.slots.multiInstanceMap[body]? = some record) (counting : Counting ctx body occurrence.scope loop index record) :
    Even body (Counting ctx body occurrence.scope loop index) (Ending.terminated.on index) (lift (Registry.hooks.instanceEnded ctx body occurrence)) u := by
  intro record' touched fits
  unfold lift
  rw [ended_counts wired counting stands, ended_counts wired fits (u := put body record' touched u) (by simp [put])]
  simp only [Except.map, put_put, put_leave]

/-- What must stay the same for a completion to count so. -/
structure Completing (ctx : Ctx) (body : OccurrenceId) (occurrence : Occurrence) (loop : MultiInstance) (index : Nat) (kept writes : List (String × Value)) (strings : Bool) (element : ElementId) (record : MultiInstanceRecord) : Prop where
  counting : Counting ctx body occurrence.scope loop index record
  strings : record.strings = strings
  element : record.element = element
  brings : (occurrence.role.isJob = true ∧ record.awaiting[index]? = some kept) ∨ (occurrence.role.isJob = false ∧ loop.asyncAfter = false ∧ writes = kept)

/-- **The hook that counts a completed instance is even**, where the loop has no completion condition. `output` is what it brings the loop. -/
theorem completed_even (wired : Wired ctx) {occurrence : Occurrence} {writes : List (String × Value)} {u : State} (stands : u.slots.multiInstanceMap[body]? = some record)
    (completing : Completing ctx body occurrence loop index kept writes strings element record) (unconditional : loop.completionCondition = none)
    (checked : checkInstance ctx loop (record.asRun body) index occurrence.scope kept (resultNames ctx loop (record.asRun body) kept) u = .ok output) :
    Even body (Completing ctx body occurrence loop index kept writes strings element) ((Ending.completed output).on index) (lift (Registry.hooks.instanceCompleted ctx body occurrence writes .counted)) u := by
  intro record' touched fits
  unfold lift
  rw [completed_counts wired completing.counting unconditional completing.brings stands, completed_counts wired fits.counting unconditional fits.brings (u := put body record' touched u) (by simp [put]),
    check_same wired loop record' record (fits.strings.trans completing.strings.symm) (fits.element.trans completing.element.symm) index kept _ u, checked]
  simp only [Except.map, put_put, put_leave]

/-- **What one count needs of the record, the other leaves**, while a third instance runs. -/
theorem Counting.after (counting : Counting ctx body x loop index record) (e : Ending) {j : Nat} (apart : j ≠ index) (scopes : y ≠ x) (two : record.iterations[j]? = some (.active y))
    (third : record.completed + record.terminated + 2 < record.iterations.size) : Counting ctx body x loop index (e.on j record) := by
  have size : (record.iterations.insert j (.completed none)).size = record.iterations.size := by simp [Std.ExtTreeMap.size_insert, Std.ExtTreeMap.mem_iff_isSome_getElem?, two]
  have sized : ∀ slot, (record.iterations.insert j slot).size = record.iterations.size := fun slot => by simp [Std.ExtTreeMap.size_insert, Std.ExtTreeMap.mem_iff_isSome_getElem?, two]
  have seats : ∀ {active}, (activeDrop active y j)[x]? = active[x]? := fun {active} => by rw [activeDrop_def]; dsimp only; split <;> simp [Std.ExtTreeMap.getElem?_erase, Std.ExtTreeMap.getElem?_insert, scopes]
  have seated := counting.seated
  simp only [MultiInstanceRun.activeIndex, MultiInstanceRecord.asRun, Std.ExtTreeMap.getD_eq_getD_getElem?] at seated
  cases e <;> refine ⟨counting.looped, counting.parallel, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Ending.on, endSlot, two, MultiInstanceRun.activeIndex, MultiInstanceRecord.asRun, Std.ExtTreeMap.getD_eq_getD_getElem?, seats, seated, sized, counting.begun, Std.ExtTreeMap.getElem?_insert] <;>
    first | (simp [apart, counting.inside]; done) | omega

end K5bSiblings
