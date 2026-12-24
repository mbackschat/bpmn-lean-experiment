module

public import Counts
public import Stretch
import all Kernel.State
import all Kernel.State.Items
import all Kernel.State.Slots
import all Kernel.State.Map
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

open Kernel Kernel.Step Kernel.Laws.State Kernel.Laws.Step Kernel.Feature.MultiInstance Kernel.Proofs.Concurrency.Equal K5bOffered K5bCounts

variable {ctx : Ctx} {s t : State} {body : OccurrenceId} {x y : ScopeOccurrenceId}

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

/-- The loop's record once the instance `index` ended so. -/
def Ending.on : Ending → Nat → MultiInstanceRecord → MultiInstanceRecord
  | .completed output, index, record => { endSlot record index (.completed output) with completed := record.completed + 1 }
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
      · subst run; exact still rest restT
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
        · subst run; exact still rest (restU u b' made)
        · exact ((keptG c).2 fun writes => apart' c own writes run reads).1
    obtain ⟨z', ranZ, atZ⟩ := runsG.located _ atT agreeT u b' made
    obtain ⟨y', ranY, atY⟩ := runsF.located _ (atU u b' made) agreeU t a ranF
    have isZ := asT _ ranZ
    rw [ranG] at isZ
    simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at isZ
    obtain ⟨rfl, rfl⟩ := isZ
    have isY : f u = .ok (put body (countF (countG record)) (some ()) y', a) := by
      rw [leftU, ← put_put (body := body) (countG record) record (some ()) touched u, evenF' u b made _ _ fitsF', ranY]; rfl
    have restY' := restY u b _ _ made isY
    have agree : ∀ c : Cell, c.Agree (put body (countG (countF record)) (some ()) z') (put body (countF (countG record)) (some ()) y') := Cell.Agree.keyed fun c keyed => by
      by_cases own : OfLoop body c
      · rw [meets]; exact put_loop own z' y'
      by_cases run : c = .running
      · subst run; exact still restZ restY'
      refine .trans (.symm (put_agrees own z')) (.trans ?_ (put_agrees own y'))
      by_cases byF : F.writes c
      · have notG := (apart c own byF run).2 keyed
        exact ((atZ c).2 notG).2.symm.trans ((put_agrees own t).symm.trans ((atY c).1 byF fun scan => absurd scan keyed))
      · by_cases byG : G.writes c
        · exact ((atZ c).1 byG fun scan => absurd scan keyed).symm.trans ((put_agrees own u).trans ((atY c).2 byF).2)
        · exact ((atZ c).2 byG).2.symm.trans ((put_agrees own t).symm.trans (((keptF c).2 byF).1.symm.trans (((keptG c).2 byG).1.trans ((put_agrees own u).trans ((atY c).2 byF).2))))
    have same := Cell.ext agree (gathered_of restZ.formed restY'.formed restZ.compact restY'.compact agree restZ.quiet restY'.quiet)
    exact ⟨u, rfl, same ▸ isY⟩

end K5bSiblings
