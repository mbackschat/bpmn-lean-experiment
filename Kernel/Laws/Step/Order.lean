module

public import Kernel.Step.Order
public import Kernel.Laws.State.Key
public import Kernel.Laws.State.Parked
import all Kernel.Step.Order

/-! # Laws of the step function: the closure's order

What `Kernel.Step.Order` does, read from its bodies: the run log records a unit at the next position and keeps every
other unit's (`runPosition_record`, `mem_record`, `size_record`), and each choice of a closure's next unit picks an entry of the map it scans and picks
one whenever the map has one (`firstBreadth_mem`, `earliest_mem`, `latest_mem` and their `none` forms), whatever order
the map lists its entries in. This is the one module that sees `Kernel.Step.Order`'s bodies; `Kernel.Laws.Step`
composes these facts with `Kernel.Step`'s bodies. Nothing executable imports this module.
-/

public section

namespace Kernel.Laws.Step

open Kernel Kernel.Step

/-! ## The closure's order and settle record as equations -/

theorem issuerOrder_orderInvariant (log : RunLog) : issuerOrder .orderInvariant log = UnitKey.breadth.val := by
  unfold issuerOrder; rfl

theorem issuerOrder_declarationDepthFirst (log : RunLog) :
    issuerOrder .declarationDepthFirst log = compareLex (compareOn fun unit => (orderKey log unit 0).1) compare := by
  unfold issuerOrder; rfl

theorem issueRanks_orderInvariant (log : RunLog) : issueRanks .orderInvariant log = fun _ => (0, 0) := by
  unfold issueRanks; rfl

theorem scheduledRuns_orderInvariant (runs : ParkedIndex) : scheduledRuns .orderInvariant runs = ∅ := by
  unfold scheduledRuns; rfl

theorem scheduledRuns_declarationDepthFirst (runs : ParkedIndex) : scheduledRuns .declarationDepthFirst runs = runs := by
  unfold scheduledRuns; rfl

/-! ## The run log -/

/-- A unit just recorded ran at the next position; every other unit the log recorded keeps its own. (An unrecorded one
reads the log's size, which recording grows.) -/
theorem runPosition_record (log : RunLog) (unit other : UnitKey) (logged : other = unit ∨ other ∈ log.positions) :
    (log.record unit).runPosition other = if other = unit then log.positions.size else log.runPosition other := by
  simp only [RunLog.record, RunLog.runPosition, Std.ExtTreeMap.get?_eq_getElem?, Std.ExtTreeMap.getElem?_insert]
  by_cases same : other = unit
  · subst same; simp
  · have : compare unit other ≠ .eq := fun eq => same (Std.LawfulEqOrd.eq_of_compare eq).symm
    have inside : other ∈ log.positions := logged.resolve_left same
    obtain ⟨n, found⟩ := Option.isSome_iff_exists.mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp inside)
    simp [same, this, found]

/-- A unit the log has not recorded reads the log's size. -/
theorem runPosition_unlogged {log : RunLog} {unit : UnitKey} (unlogged : unit ∉ log.positions) :
    log.runPosition unit = log.positions.size := by
  simp only [RunLog.runPosition, Std.ExtTreeMap.get?_eq_getElem?, Std.ExtTreeMap.getElem?_eq_none unlogged,
    Option.getD_none]

theorem orderKey_fst (log : RunLog) (unit : UnitKey) (index : Nat) : (orderKey log unit index).1 = log.runPosition unit := by
  simp only [orderKey]

/-- A run log records, after `record unit`, `unit` and the units it recorded before. -/
theorem mem_record {log : RunLog} {unit other : UnitKey} :
    other ∈ (log.record unit).positions ↔ other = unit ∨ other ∈ log.positions := by
  simp only [RunLog.record, Std.ExtTreeMap.mem_insert]
  constructor
  · rintro (same | inside)
    · exact .inl (Std.LawfulEqOrd.eq_of_compare same).symm
    · exact .inr inside
  · rintro (same | inside)
    · exact .inl (same ▸ Std.ReflCmp.compare_self)
    · exact .inr inside

/-- Recording a unit the log has not recorded adds one position. -/
theorem size_record {log : RunLog} {unit : UnitKey} (fresh : unit ∉ log.positions) :
    (log.record unit).positions.size = log.positions.size + 1 := by
  simp only [RunLog.record]
  rw [Std.ExtTreeMap.size_insert, ite_eq_right fun found => fresh (Std.ExtTreeMap.mem_iff_contains.mpr found)]

/-! ## The choice of the next unit -/

private theorem least_go {α : Type} (before : UnitKey → UnitKey → Bool) :
    ∀ (entries : List (UnitKey × α)) (init : Option (UnitKey × α)) (found : UnitKey × α),
      entries.foldl (leastStep before) init = some found → init = some found ∨ found ∈ entries
  | [], _, _, ran => .inl ran
  | entry :: rest, init, found, ran => by
    rcases least_go before rest _ found ran with first | later
    · cases init with
      | none => exact .inr (Option.some.inj first ▸ List.mem_cons_self ..)
      | some best =>
        simp only [leastStep] at first
        split at first
        · exact .inr (Option.some.inj first ▸ List.mem_cons_self ..)
        · exact .inl first
    · exact .inr (List.mem_cons_of_mem _ later)

/-- The least entry under any order is an entry. -/
theorem least_mem {α : Type} {before : UnitKey → UnitKey → Bool} {entries : List (UnitKey × α)} {found : UnitKey × α}
    (chosen : least before entries = some found) : found ∈ entries := by
  rcases least_go before entries none found chosen with absent | inside
  · cases absent
  · exact inside

private theorem least_some {α : Type} (before : UnitKey → UnitKey → Bool) :
    ∀ (entries : List (UnitKey × α)) (init : UnitKey × α), entries.foldl (leastStep before) (some init) ≠ none
  | [], _ => by simp
  | entry :: rest, init => by
    simp only [List.foldl_cons, leastStep]
    split
    · exact least_some before rest entry
    · exact least_some before rest init

/-- There is a least entry whenever there is an entry. -/
theorem least_eq_none {α : Type} {before : UnitKey → UnitKey → Bool} {entries : List (UnitKey × α)} :
    least before entries = none ↔ entries = [] := by
  unfold least
  cases entries with
  | nil => simp
  | cons entry rest => simpa [leastStep] using least_some before rest entry

private theorem least_min_go {α : Type} {before : UnitKey → UnitKey → Bool}
    (trans : ∀ a b c, before a b = true → before b c = true → before a c = true)
    (total : ∀ a b, a ≠ b → before a b = true ∨ before b a = true) :
    ∀ (rest done : List (UnitKey × α)) (init : Option (UnitKey × α)),
      (∀ best, init = some best → ∀ entry ∈ done, entry.1 ≠ best.1 → before best.1 entry.1 = true) →
      (init = none → done = []) → ∀ found, rest.foldl (leastStep before) init = some found →
      ∀ entry ∈ done ++ rest, entry.1 ≠ found.1 → before found.1 entry.1 = true
  | [], done, init, least, _, found, ran, entry, inside, apart => by
    simp only [List.foldl_nil, List.append_nil] at ran inside
    exact least found ran entry inside apart
  | next :: rest, done, init, least, empty, found, ran, entry, inside, apart => by
    refine least_min_go trans total rest (done ++ [next]) (leastStep before init next) ?_ ?_ found ran entry
      (by simpa using inside) apart
    · intro best chosen other member differs
      rcases List.mem_append.mp member with old | new
      · cases init with
        | none => simp [empty rfl] at old
        | some prior =>
          simp only [leastStep] at chosen
          split at chosen
          · next first =>
            cases chosen
            by_cases same : other.1 = prior.1
            · rw [same]; exact first
            · exact trans _ _ _ first (least prior rfl other old same)
          · cases chosen; exact least _ rfl other old differs
      · obtain rfl := List.mem_singleton.mp new
        cases init with
        | none => cases chosen; exact absurd rfl differs
        | some prior =>
          simp only [leastStep] at chosen
          split at chosen
          · cases chosen; exact absurd rfl differs
          · next later =>
            cases chosen
            exact (total _ _ (Ne.symm differs)).resolve_right (by simpa using later)
    · intro none
      cases init with
      | none => cases none
      | some prior =>
        simp only [leastStep] at none
        split at none <;> cases none

/-- The least entry under a strict total order comes before every other entry. -/
theorem least_min {α : Type} {before : UnitKey → UnitKey → Bool}
    (trans : ∀ a b c, before a b = true → before b c = true → before a c = true)
    (total : ∀ a b, a ≠ b → before a b = true ∨ before b a = true) {entries : List (UnitKey × α)}
    {found : UnitKey × α} (chosen : least before entries = some found) :
    ∀ entry ∈ entries, entry.1 ≠ found.1 → before found.1 entry.1 = true :=
  least_min_go trans total entries [] none (fun _ none => by cases none) (fun _ => rfl) found chosen

theorem mem_of_toList {α : Type} {map : TreeMap UnitKey α compare} {unit : UnitKey} {value : α}
    (inside : (unit, value) ∈ map.toList) : map[unit]? = some value :=
  Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp inside

/-- The signal the closure runs next is a queued one, and there is one whenever a signal is queued. -/
theorem firstBreadth_mem {queued : TreeMap UnitKey Signal compare} {unit : UnitKey} {signal : Signal}
    (next : firstBreadth queued = some (unit, signal)) : queued[unit]? = some signal :=
  mem_of_toList (least_mem next)

theorem firstBreadth_eq_none {queued : TreeMap UnitKey Signal compare} :
    firstBreadth queued = none ↔ queued.toList = [] := least_eq_none

/-- The token the closure moves next is a queued one, under either schedule. -/
theorem earliest_mem {log : RunLog} {queued : TreeMap UnitKey Token compare} {unit : UnitKey} {token : Token}
    (next : earliest log queued = some (unit, token)) : queued[unit]? = some token :=
  mem_of_toList (least_mem next)

theorem latest_mem {log : RunLog} {queued : TreeMap UnitKey Token compare} {unit : UnitKey} {token : Token}
    (next : latest log queued = some (unit, token)) : queued[unit]? = some token :=
  mem_of_toList (least_mem next)

/-- The signal the closure runs next comes before every other queued signal in breadth-first order. -/
theorem firstBreadth_least {queued : TreeMap UnitKey Signal compare} {unit other : UnitKey} {signal signal' : Signal}
    (next : firstBreadth queued = some (unit, signal)) (inside : queued[other]? = some signal') (apart : other ≠ unit) :
    UnitKey.breadth.val unit other = .lt := by
  have := least_min (before := fun a b => UnitKey.breadth.val a b == .lt)
    (fun _ _ _ one two => by simp only [beq_iff_eq] at one two ⊢; exact Laws.State.UnitKey.breadth_lt_trans one two)
    (fun _ _ apart => by simpa using Laws.State.UnitKey.breadth_total apart) next (other, signal')
    (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr inside) apart
  simpa using this

/-- Token order is a strict total order: by run position, then batch index, then the key. -/
theorem tokenBefore_trans (log : RunLog) (a b c : UnitKey) (one : tokenBefore log a b = true)
    (two : tokenBefore log b c = true) : tokenBefore log a c = true := by
  unfold tokenBefore at *
  have keys : compare a b = .lt → compare b c = .lt → compare a c = .lt := Std.TransCmp.lt_trans
  revert one two keys
  generalize queuedKey log a = ka
  generalize queuedKey log b = kb
  generalize queuedKey log c = kc
  obtain ⟨pa, ia⟩ := ka
  obtain ⟨pb, ib⟩ := kb
  obtain ⟨pc, ic⟩ := kc
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]
  intro one two keys
  rcases one with h1 | ⟨e1, h1 | ⟨e1', c1⟩⟩ <;> rcases two with h2 | ⟨e2, h2 | ⟨e2', c2⟩⟩ <;>
    first
    | exact .inl (by omega)
    | exact .inr ⟨by omega, .inl (by omega)⟩
    | exact .inr ⟨by omega, .inr ⟨by omega, keys c1 c2⟩⟩

theorem tokenBefore_total (log : RunLog) (a b : UnitKey) (apart : a ≠ b) :
    tokenBefore log a b = true ∨ tokenBefore log b a = true := by
  unfold tokenBefore
  have keys : compare a b = .lt ∨ compare b a = .lt := by
    cases order : compare a b with
    | lt => exact .inl rfl
    | eq => exact absurd (Std.LawfulEqOrd.eq_of_compare order) apart
    | gt => exact .inr (Std.OrientedCmp.gt_iff_lt.mp order)
  revert keys
  generalize queuedKey log a = ka
  generalize queuedKey log b = kb
  obtain ⟨pa, ia⟩ := ka
  obtain ⟨pb, ib⟩ := kb
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]
  intro keys
  rcases Nat.lt_trichotomy pa pb with h | h | h <;> rcases Nat.lt_trichotomy ia ib with g | g | g <;>
    rcases keys with k | k <;>
    first
    | exact .inl (.inl h)
    | exact .inr (.inl h)
    | exact .inl (.inr ⟨h, .inl g⟩)
    | exact .inr (.inr ⟨h.symm, .inl g⟩)
    | exact .inl (.inr ⟨h, .inr ⟨g, k⟩⟩)
    | exact .inr (.inr ⟨h.symm, .inr ⟨g.symm, k⟩⟩)

/-- The token the closure moves last-queued-first comes after every other queued token in token order. -/
theorem latest_greatest {log : RunLog} {queued : TreeMap UnitKey Token compare} {unit other : UnitKey} {token token' : Token}
    (next : latest log queued = some (unit, token)) (inside : queued[other]? = some token') (apart : other ≠ unit) :
    tokenBefore log other unit = true :=
  least_min (before := fun a b => tokenBefore log b a)
    (fun a b c one two => tokenBefore_trans log c b a two one)
    (fun a b apart => (tokenBefore_total log a b apart).symm) next (other, token')
    (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr inside) apart

/-- A queued entry's place in token order is the position its parent ran at and its index in that unit's batch. -/
theorem queuedKey_push (log : RunLog) (unit : UnitKey) (step : UnitStep) :
    queuedKey log (unit.push step) = (log.runPosition unit, step.batchIndex) := by
  unfold queuedKey
  rw [Laws.State.UnitKey.parent?_push]
  rfl

/-- Two tokens one unit queued run, in token order, by their indexes in its batch. -/
theorem tokenBefore_siblings {log : RunLog} {unit : UnitKey} {a b : Nat}
    (before : tokenBefore log (unit.tokenUnit a) (unit.tokenUnit b) = true) (apart : a ≠ b) : a < b := by
  simp only [tokenBefore, queuedKey_push, Laws.State.UnitKey.batchIndex_token, Nat.lt_irrefl, decide_false,
    Bool.false_or, beq_self_eq_true, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true,
    beq_iff_eq] at before
  omega

theorem earliest_eq_none {log : RunLog} {queued : TreeMap UnitKey Token compare} :
    earliest log queued = none ↔ queued.toList = [] := least_eq_none

theorem latest_eq_none {log : RunLog} {queued : TreeMap UnitKey Token compare} :
    latest log queued = none ↔ queued.toList = [] := least_eq_none

/-! ## The token schedule index (DC21)

`TokenQueue` keys each queued token by its place in token order (`tokenPlace`), so its least place is the earliest
token and its greatest the latest (`first_eq`) while it covers the queue (`Covers`): every place is its unit's under the
log, and every queued token's place is there. A place whose token is gone is skipped and dropped. -/

instance : Std.LawfulEqOrd TokenPlace where
  eq_of_compare {a b} h := by
    have h : compareLex (compareOn (·.position)) (compareLex (compareOn (·.index)) (compareOn (·.unit))) a b = .eq := h
    rw [compareLex_eq_eq, compareLex_eq_eq] at h
    obtain ⟨pa, ia, ua⟩ := a
    obtain ⟨pb, ib, ub⟩ := b
    obtain ⟨p, i, u⟩ := h
    simp only [compareOn] at p i u
    rw [Std.LawfulEqOrd.eq_of_compare p, Std.LawfulEqOrd.eq_of_compare i, Std.LawfulEqOrd.eq_of_compare u]

/-- Token order is the order of places. -/
theorem tokenPlace_lt {log : RunLog} {a b : UnitKey} :
    compare (tokenPlace log a) (tokenPlace log b) = .lt ↔ tokenBefore log a b = true := by
  show compareLex (compareOn (·.position)) (compareLex (compareOn (·.index)) (compareOn (·.unit)))
    (tokenPlace log a) (tokenPlace log b) = .lt ↔ _
  unfold tokenBefore tokenPlace
  generalize queuedKey log a = ka
  generalize queuedKey log b = kb
  obtain ⟨pa, ia⟩ := ka
  obtain ⟨pb, ib⟩ := kb
  simp only [compareLex, compareOn, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]
  rcases Nat.lt_trichotomy pa pb with h | rfl | h
  · simp [Nat.compare_eq_lt.mpr h, Ordering.then, h]
  · rcases Nat.lt_trichotomy ia ib with g | rfl | g
    · simp [Nat.compare_eq_lt.mpr g, g, Ordering.then]
    · simp [Ordering.then]
    · simp [Nat.compare_eq_gt.mpr g, Ordering.then, Nat.lt_asymm g, Nat.ne_of_gt g]
  · simp [Nat.compare_eq_gt.mpr h, Ordering.then, Nat.lt_asymm h, Nat.ne_of_gt h]

theorem tokenBefore_irrefl (log : RunLog) (a : UnitKey) : tokenBefore log a a = false := by
  cases before : tokenBefore log a a with
  | false => rfl
  | true =>
    have lt := tokenPlace_lt.mpr before
    have eq : compare (tokenPlace log a) (tokenPlace log a) = .eq := Std.ReflCmp.compare_self
    rw [eq] at lt
    cases lt

theorem tokenPlace_unit (log : RunLog) (key : UnitKey) : (tokenPlace log key).unit = key := by
  simp only [tokenPlace]

/-- The earliest queued token is the one before every other in token order. -/
theorem earliest_eq_of_first {log : RunLog} {queued : TreeMap UnitKey Token compare} {unit : UnitKey} {token : Token}
    (found : queued[unit]? = some token) (first : ∀ other ∈ queued, other ≠ unit → tokenBefore log unit other = true) :
    earliest log queued = some (unit, token) := by
  cases chosen : earliest log queued with
  | none =>
    have empty : queued.toList = [] := earliest_eq_none.mp chosen
    have := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr found
    simp [empty] at this
  | some best =>
    have member := earliest_mem chosen
    by_cases same : best.1 = unit
    · obtain ⟨key, value⟩ := best
      simp only at same member
      subst same
      rw [found] at member
      cases member
      rfl
    · have one := first best.1 (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by simp [member])) same
      have two := least_min (tokenBefore_trans log) (tokenBefore_total log) chosen (unit, token)
        (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr found) (Ne.symm same)
      have := tokenBefore_trans log _ _ _ one two
      rw [tokenBefore_irrefl] at this
      cases this

/-- The latest queued token is the one after every other in token order. -/
theorem latest_eq_of_last {log : RunLog} {queued : TreeMap UnitKey Token compare} {unit : UnitKey} {token : Token}
    (found : queued[unit]? = some token) (last : ∀ other ∈ queued, other ≠ unit → tokenBefore log other unit = true) :
    latest log queued = some (unit, token) := by
  cases chosen : latest log queued with
  | none =>
    have empty : queued.toList = [] := latest_eq_none.mp chosen
    have := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr found
    simp [empty] at this
  | some best =>
    have member := latest_mem chosen
    by_cases same : best.1 = unit
    · obtain ⟨key, value⟩ := best
      simp only at same member
      subst same
      rw [found] at member
      cases member
      rfl
    · have one := last best.1 (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by simp [member])) same
      have two := latest_greatest chosen found (Ne.symm same)
      have := tokenBefore_trans log _ _ _ one two
      rw [tokenBefore_irrefl] at this
      cases this

/-- The places `places` hold of the tokens `queued` holds under `log`: each place is its unit's, and each queued token's
place is there. -/
structure Covers (log : RunLog) (places : TreeMap TokenPlace Unit compare) (queued : TreeMap UnitKey Token compare) :
    Prop where
  placed : ∀ place ∈ places, place = tokenPlace log place.unit
  covers : ∀ unit ∈ queued, tokenPlace log unit ∈ places

/-- An empty index covers only an empty queue. -/
private theorem Covers.toList_nil {log : RunLog} {places : TreeMap TokenPlace Unit compare}
    {queued : TreeMap UnitKey Token compare} (covered : Covers log places queued) (empty : places = ∅) :
    queued.toList = [] := by
  cases list : queued.toList with
  | nil => rfl
  | cons entry rest =>
    have inside : entry ∈ queued.toList := by rw [list]; exact List.mem_cons_self ..
    have := covered.covers entry.1 (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr
      (by rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp inside]; rfl))
    rw [empty] at this
    simp at this

/-- Dropping the place of a token gone keeps the queue covered. -/
private theorem Covers.erase {log : RunLog} {places : TreeMap TokenPlace Unit compare}
    {queued : TreeMap UnitKey Token compare} (covered : Covers log places queued) {place : TokenPlace}
    (placed : place = tokenPlace log place.unit) (gone : queued[place.unit]? = none) :
    Covers log (places.erase place) queued :=
  ⟨fun other inside => covered.placed other (Std.ExtTreeMap.mem_of_mem_erase inside), fun unit inside => by
    refine Std.ExtTreeMap.mem_erase.mpr ⟨fun same => ?_, covered.covers unit inside⟩
    have same := Std.LawfulEqOrd.eq_of_compare same
    rw [placed] at same
    have : place.unit = unit := by rw [← tokenPlace_unit log place.unit, same, tokenPlace_unit]
    rw [this] at gone
    have := Std.ExtTreeMap.mem_iff_isSome_getElem?.mp inside
    rw [gone] at this
    cases this⟩

/-- Read off an index that covers the queue, the first live place is the earliest token, the last the latest, and the
index left keeps covering the queue with fewer places. -/
theorem first_eq (log : RunLog) (queued : TreeMap UnitKey Token compare) (newest : Bool) :
    ∀ (fuel : Nat) (places : TreeMap TokenPlace Unit compare), places.size ≤ fuel → Covers log places queued →
      (TokenQueue.first queued newest fuel places).1 = (bif newest then latest log queued else earliest log queued) ∧
      Covers log (TokenQueue.first queued newest fuel places).2 queued ∧
      ∀ place ∈ (TokenQueue.first queued newest fuel places).2, place ∈ places := by
  have none_case : ∀ places : TreeMap TokenPlace Unit compare, Covers log places queued → places = ∅ →
      none = (bif newest then latest log queued else earliest log queued) := fun places covered empty => by
    have nil := covered.toList_nil empty
    cases newest
    · exact (earliest_eq_none.mpr nil).symm
    · exact (latest_eq_none.mpr nil).symm
  intro fuel
  induction fuel with
  | zero =>
    intro places size covered
    exact ⟨none_case places covered (Std.ExtTreeMap.eq_empty_iff_size_eq_zero.mpr (by omega)), covered, fun _ inside => inside⟩
  | succ fuel ih =>
    intro places size covered
    unfold TokenQueue.first
    split
    · next empty =>
      have empty : places = ∅ := by
        cases newest
        · exact Std.ExtTreeMap.minKey?_eq_none_iff.mp empty
        · exact Std.ExtTreeMap.maxKey?_eq_none_iff.mp empty
      exact ⟨none_case places covered empty, covered, fun _ inside => inside⟩
    · next place chosen =>
      have member : place ∈ places := by
        cases newest
        · exact (Std.ExtTreeMap.minKey?_eq_some_iff_mem_and_forall.mp chosen).1
        · exact (Std.ExtTreeMap.maxKey?_eq_some_iff_mem_and_forall.mp chosen).1
      have placed := covered.placed place member
      split
      · next token found =>
        refine ⟨?_, covered, fun _ inside => inside⟩
        have apart : ∀ other, other ≠ place.unit → compare (tokenPlace log other) place ≠ .eq := fun other ne same => by
          have := Std.LawfulEqOrd.eq_of_compare same
          exact ne (by rw [← tokenPlace_unit log other, this])
        cases newest
        · have least := (Std.ExtTreeMap.minKey?_eq_some_iff_mem_and_forall.mp chosen).2
          refine (earliest_eq_of_first found fun other inside ne => ?_).symm
          have le := least _ (covered.covers other inside)
          have ne' : compare place (tokenPlace log other) ≠ .eq := fun same =>
            apart other ne (Std.OrientedCmp.eq_symm same)
          rw [placed] at le ne'
          exact tokenPlace_lt.mp (by revert le ne'; cases compare (tokenPlace log place.unit) (tokenPlace log other) <;> simp)
        · have greatest := (Std.ExtTreeMap.maxKey?_eq_some_iff_mem_and_forall.mp chosen).2
          refine (latest_eq_of_last found fun other inside ne => ?_).symm
          have le := greatest _ (covered.covers other inside)
          have ne' := apart other ne
          rw [placed] at le ne'
          exact tokenPlace_lt.mp (by revert le ne'; cases compare (tokenPlace log other) (tokenPlace log place.unit) <;> simp)
      · next gone =>
        have fewer : (places.erase place).size ≤ fuel := by
          simp only [Std.ExtTreeMap.size_erase, Std.ExtTreeMap.mem_iff_contains.mp member, ↓reduceIte]
          omega
        obtain ⟨same, covers, within⟩ := ih (places.erase place) fewer (covered.erase placed gone)
        exact ⟨same, covers, fun other inside => Std.ExtTreeMap.mem_of_mem_erase (within other inside)⟩

/-- `TokenQueue.next` from an index that covers the queue: the next token in token order, and an index that still
covers it. -/
theorem next_eq {log : RunLog} {queue : TokenQueue} {queued : TreeMap UnitKey Token compare} (newest : Bool)
    (covered : Covers log queue.places queued) :
    (queue.next queued newest).1 = (bif newest then latest log queued else earliest log queued) ∧
      Covers log (queue.next queued newest).2.places queued ∧
      ∀ place ∈ (queue.next queued newest).2.places, place ∈ queue.places :=
  first_eq log queued newest queue.places.size queue.places (Nat.le_refl _) covered

/-- The places a batch read adds are the places of tokens `queued` holds under the reading unit. -/
theorem batch_mem (log : RunLog) (unit : UnitKey) (queued : TreeMap UnitKey Token compare) :
    ∀ (fuel index : Nat) (places : TreeMap TokenPlace Unit compare) (place : TokenPlace),
      place ∈ TokenQueue.batch log unit queued fuel index places →
      place ∈ places ∨ ∃ i, queued.contains (unit.tokenUnit i) = true ∧ place = tokenPlace log (unit.tokenUnit i) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ inside; exact .inl inside
  | succ fuel ih =>
    intro index places place inside
    unfold TokenQueue.batch at inside
    split at inside
    · next present =>
      rcases ih _ _ place inside with old | made
      · rcases Std.ExtTreeMap.mem_insert.mp old with same | old
        · exact .inr ⟨index, present, (Std.LawfulEqOrd.eq_of_compare same).symm⟩
        · exact .inl old
      · exact .inr made
    · exact .inl inside

/-- A batch read keeps every place and adds the place of each of the first `count` tokens the unit queued, when it may
read that far. -/
theorem batch_covers (log : RunLog) (unit : UnitKey) (queued : TreeMap UnitKey Token compare) (count : Nat)
    (present : ∀ i < count, queued.contains (unit.tokenUnit i) = true) :
    ∀ (fuel index : Nat) (places : TreeMap TokenPlace Unit compare), count ≤ index + fuel →
      (∀ place ∈ places, place ∈ TokenQueue.batch log unit queued fuel index places) ∧
      ∀ i, index ≤ i → i < count → tokenPlace log (unit.tokenUnit i) ∈ TokenQueue.batch log unit queued fuel index places := by
  intro fuel
  induction fuel with
  | zero => intro index places reach; exact ⟨fun _ inside => inside, fun i low high => by omega⟩
  | succ fuel ih =>
    intro index places reach
    unfold TokenQueue.batch
    split
    · next contained =>
      obtain ⟨kept, added⟩ := ih (index + 1) (places.insert (tokenPlace log (unit.tokenUnit index)) ()) (by omega)
      refine ⟨fun place inside => kept place (Std.ExtTreeMap.mem_insert.mpr (.inr inside)), fun i low high => ?_⟩
      rcases Nat.eq_or_lt_of_le low with same | later
      · subst same
        exact kept _ (Std.ExtTreeMap.mem_insert.mpr (.inl Std.ReflCmp.compare_self))
      · exact added i later high
    · next absent =>
      refine ⟨fun _ inside => inside, fun i low high => ?_⟩
      rcases Nat.eq_or_lt_of_le low with same | later
      · subst same; exact absurd (present _ high) absent
      · have := present index (by omega)
        exact absurd this absent

/-- The unit whose run position a queued entry's place reads (`queuedKey`): the unit that queued it, a root key its own. -/
@[expose] def orderUnit (key : UnitKey) : UnitKey :=
  match key.parent? with
  | none => key
  | some (parent, _) => parent

theorem orderUnit_tokenUnit (unit : UnitKey) (index : Nat) : orderUnit (unit.tokenUnit index) = unit := by
  show orderUnit (unit.push _) = unit
  unfold orderUnit
  rw [Laws.State.UnitKey.parent?_push]

/-- Recording a unit moves no place whose order unit the log recorded before it. -/
theorem tokenPlace_record {log : RunLog} {unit key : UnitKey} (logged : orderUnit key ∈ log.positions)
    (apart : orderUnit key ≠ unit) : tokenPlace (log.record unit) key = tokenPlace log key := by
  unfold tokenPlace queuedKey orderKey
  unfold orderUnit at logged apart
  split <;> rename_i found <;> simp only [found] at logged apart <;>
    simp only [runPosition_record log unit _ (.inr logged), apart, ↓reduceIte]

/-- The index of a queue holds the places of exactly its tokens. -/
theorem ofQueued_mem {log : RunLog} {queued : TreeMap UnitKey Token compare} {place : TokenPlace} :
    place ∈ (TokenQueue.ofQueued log queued).places ↔ ∃ unit ∈ queued, place = tokenPlace log unit := by
  have go : ∀ (entries : List (UnitKey × Token)) (places : TreeMap TokenPlace Unit compare),
      place ∈ entries.foldl (fun places entry => places.insert (tokenPlace log entry.1) ()) places ↔
        place ∈ places ∨ ∃ entry ∈ entries, place = tokenPlace log entry.1 := by
    intro entries
    induction entries with
    | nil => intro places; simp
    | cons entry rest ih =>
      intro places
      rw [List.foldl_cons, ih, Std.ExtTreeMap.mem_insert]
      constructor
      · rintro ((same | old) | ⟨other, inside, rfl⟩)
        · exact .inr ⟨entry, List.mem_cons_self .., (Std.LawfulEqOrd.eq_of_compare same).symm⟩
        · exact .inl old
        · exact .inr ⟨other, List.mem_cons_of_mem _ inside, rfl⟩
      · rintro (old | ⟨other, inside, rfl⟩)
        · exact .inl (.inr old)
        · rcases List.mem_cons.mp inside with rfl | later
          · exact .inl (.inl Std.ReflCmp.compare_self)
          · exact .inr ⟨other, later, rfl⟩
  unfold TokenQueue.ofQueued
  simp only [Std.ExtTreeMap.foldl_eq_foldl_toList]
  rw [go]
  constructor
  · rintro (empty | ⟨entry, inside, rfl⟩)
    · simp at empty
    · exact ⟨entry.1, Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr
        (by rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp inside]; rfl), rfl⟩
  · rintro ⟨unit, inside, rfl⟩
    obtain ⟨token, found⟩ := Option.isSome_iff_exists.mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp inside)
    exact .inr ⟨(unit, token), Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr found, rfl⟩

theorem ran_places (queue : TokenQueue) (log : RunLog) (unit : UnitKey) (queued : TreeMap UnitKey Token compare) :
    (queue.ran log unit queued).places = TokenQueue.batch log unit queued queued.size 0
      (if queued.contains unit then queue.places else queue.places.erase (tokenPlace log unit)) := by
  unfold TokenQueue.ran; rfl

/-- What `TokenQueue.ran` keeps of the places before it: a subset, which holds the place of every key but `unit`, and
of `unit` while `queued` holds it. -/
theorem ran_kept {places : TreeMap TokenPlace Unit compare} {log : RunLog} {unit : UnitKey}
    {queued : TreeMap UnitKey Token compare} :
    (∀ place, place ∈ (if queued.contains unit then places else places.erase (tokenPlace log unit)) → place ∈ places) ∧
    ∀ key, key ∈ queued → tokenPlace log key ∈ places →
      tokenPlace log key ∈ (if queued.contains unit then places else places.erase (tokenPlace log unit)) := by
  refine ⟨fun place inside => ?_, fun key inside placed => ?_⟩
  · split at inside
    · exact inside
    · exact Std.ExtTreeMap.mem_of_mem_erase inside
  · split
    · exact placed
    · next gone =>
      refine Std.ExtTreeMap.mem_erase.mpr ⟨fun same => gone ?_, placed⟩
      have units := congrArg TokenPlace.unit (Std.LawfulEqCmp.eq_of_compare same)
      rw [tokenPlace_unit, tokenPlace_unit] at units
      exact Std.ExtTreeMap.mem_iff_contains.mp (units ▸ inside)

/-- A unit queues no more tokens than the queue holds. -/
theorem batch_count_le {unit : UnitKey} {queued : TreeMap UnitKey Token compare} {count : Nat}
    (present : ∀ i < count, queued.contains (unit.tokenUnit i) = true) : count ≤ queued.size := by
  have nodup : ((List.range count).map unit.tokenUnit).Nodup :=
    List.pairwise_map.mpr (List.nodup_range.imp fun ne same => ne (Laws.State.UnitKey.tokenUnit_inj.mp same).2)
  have := nodup.length_le_of_subset (l₂ := queued.keys) fun key inside => by
    obtain ⟨i, below, rfl⟩ := List.mem_map.mp inside
    exact Std.ExtTreeMap.mem_keys.mpr (Std.ExtTreeMap.mem_iff_contains.mpr (present i (List.mem_range.mp below)))
  simpa using this

/-- A closure unit's context differs from the closure's only in its order of units (DC13) and its settle record. -/
@[simp] theorem unitCtx_program (ctx : Ctx) (log : RunLog) (runs : ParkedIndex) :
    (unitCtx ctx log runs).program = ctx.program :=
  rfl

/-- The closure's order of units is a total order under either schedule (DC13): the sort `Step.issueOrder` makes is a
total preorder of positions. -/
instance issuerOrder_transCmp (schedule : BranchSchedule) (log : RunLog) : Std.TransCmp (issuerOrder schedule log) := by
  cases schedule with
  | orderInvariant =>
    show Std.TransCmp UnitKey.breadth.val
    rw [UnitKey.breadth.property]
    exact inferInstanceAs <| Std.TransCmp (compareLex _ _)
  | declarationDepthFirst =>
    show Std.TransCmp (compareLex (compareOn fun unit => (orderKey log unit 0).1) compare)
    exact inferInstanceAs <| Std.TransCmp (compareLex _ _)

/-- Under `declarationDepthFirst` a unit that ran later comes after one that ran earlier. -/
theorem issuerOrder_ran {log : RunLog} {a b : UnitKey} (earlier : log.runPosition a < log.runPosition b) :
    issuerOrder .declarationDepthFirst log b a = .gt := by
  simp only [issuerOrder, compareLex, compareOn, orderKey, Ordering.then]
  rw [Nat.compare_eq_gt.mpr earlier]

/-- The closure's order of units ties only equal keys under either schedule. -/
theorem issuerOrder_tied (schedule : BranchSchedule) (log : RunLog) (a b : UnitKey)
    (tie : issuerOrder schedule log a b = .eq) : a = b := by
  cases schedule with
  | orderInvariant => exact Laws.State.breadth_tied tie
  | declarationDepthFirst =>
    simp only [issuerOrder] at tie
    exact Std.LawfulEqOrd.eq_of_compare (compareLex_eq_eq.mp tie).2

/-- The batch signals `Step.conclude` keys under a root of their own rather than under its unit (`State.queueBatch`'s
`grouped`) are completions and compensation readinesses only: a Multi-Instance body's finish, under a finish root, and a
compensation run's readiness work, under the readiness root its run's anchor gives the work's ordinal (DC30), which
the law that no readiness root is taken twice reads (#196 L2). -/
@[expose] def GroupsRoots (state : State) (grouped : Nat → Option UnitKey) : Prop :=
  ∀ index key, grouped index = some key → ((∃ occurrence leave writes rule,
    state.batchSignals[index]? = some (.complete occurrence leave writes rule)) ∧
      ∃ scope element ordinal, UnitKey.finishUnit? scope element ordinal = some key) ∨
    ∃ scope trigger ordinal, state.batchSignals[index]? = some (.compensationReady scope trigger ordinal) ∧
      ∃ record, state.slots.compensation.runMap.get? { scope, trigger } = some record ∧
        UnitKey.readyUnit? scope (record.toRun { scope, trigger }).anchor? ordinal = some key

/-- Keying every batch signal under its unit groups none. -/
theorem groupsRoots_none (state : State) : GroupsRoots state fun _ => none :=
  fun _ _ grouped => by cases grouped

/-- The group roots `Step.conclude` keys batch signals under are no unit's signal step (`groupKey_rooted`), so a grouped
signal never lands where an ungrouped one of any unit goes (`Laws.State.QueuesKeyed`, K0.14). -/
@[expose] def GroupsApart (grouped : Nat → Option UnitKey) : Prop :=
  ∀ index root, grouped index = some root → ∀ (other : UnitKey) step, root ≠ other.signalUnit step

/-- The group roots `Step.conclude` keys batch signals under are fresh (`Step.groupsFresh`): none is queued, and no two
share a key, so `State.queueBatch` overwrites no queued signal (K0.14). -/
@[expose] def GroupsFresh (state : State) (grouped : Nat → Option UnitKey) : Prop :=
  (∀ index root, grouped index = some root → root ∉ state.queuedSignals) ∧
    ∀ i j root, grouped i = some root → grouped j = some root → i = j

/-- A compensation run's readiness in the batch is keyed under its run's readiness root (`Step.readyKey?`): the converse
of `GroupsRoots`' readiness half. -/
@[expose] def GroupsReadied (state : State) (grouped : Nat → Option UnitKey) : Prop :=
  ∀ index scope trigger ordinal record key, state.batchSignals[index]? = some (.compensationReady scope trigger ordinal) →
    state.slots.compensation.runMap.get? { scope, trigger } = some record →
    UnitKey.readyUnit? scope (record.toRun { scope, trigger }).anchor? ordinal = some key → grouped index = some key

/-- What `Step.conclude`'s grouping gives `State.queueBatch` beside `GroupsRoots`: the group roots are apart from every
signal unit, fresh, and every readiness is grouped under its root. -/
structure GroupsQueued (state : State) (grouped : Nat → Option UnitKey) : Prop where
  apart : GroupsApart grouped
  fresh : GroupsFresh state grouped
  readied : GroupsReadied state grouped

/-- Keying every batch signal under its unit groups none apart. -/
theorem groupsApart_none : GroupsApart fun _ => none :=
  fun _ _ grouped => by cases grouped

/-- Keying every batch signal under its unit, when the batch holds no readiness work, is all `GroupsQueued` asks. -/
theorem groupsQueued_none {state : State}
    (quiet : ∀ (index : Nat) scope trigger ordinal,
      state.batchSignals[index]? ≠ some (Signal.compensationReady scope trigger ordinal)) :
    GroupsQueued state fun _ => none where
  apart := groupsApart_none
  fresh := ⟨fun (_ : Nat) (_ : UnitKey) grouped => (nomatch grouped), fun (_ _ : Nat) (_ : UnitKey) grouped => (nomatch grouped)⟩
  readied := fun index _ _ _ _ _ found => absurd found (quiet index _ _ _)

/-- A begin in the batch keys under its unit (`GroupsRoots`). -/
theorem GroupsRoots.begin {state : State} {grouped : Nat → Option UnitKey} (groups : GroupsRoots state grouped)
    {index : Nat} {request : BeginRequest} (found : state.batchSignals[index]? = some (.begin request)) :
    grouped index = none := by
  cases keyed : grouped index with
  | none => rfl
  | some key =>
    have completes := groups index key keyed
    simp [found] at completes

/-! ## The settle record of fresh arrivals (DC14, DC21) -/

/-- The record of fresh arrivals reads only the slots, so no reach report. -/
theorem runsOf_slots (log : RunLog) {s t : State} (slots : t.slots = s.slots) : runsOf log t = runsOf log s := by
  unfold runsOf; rw [slots]

/-- A body's context reads no reach report. -/
theorem settleCtx_unreport (ctx : Ctx) (log : RunLog) (s : State) :
    settleCtx ctx log { s with reporting := [] } = settleCtx ctx log s := by
  unfold settleCtx
  exact congrArg (unitCtx ctx log) (runsOf_slots log rfl)

/-- The places of the record `runsOf` builds: the fresh arrivals parked, each at its issue's rank. -/
theorem mem_runsOf {log : RunLog} {s : State} {p : ParkedPlace} :
    ((runsOf log s)[p]?).isSome ↔ ∃ w ∈ s.slots.parked, w.occurrence.ordinal.isFresh = true ∧
      p = w.placeAt (parkedRank log w.occurrence.ordinal) := by
  unfold runsOf
  rw [Std.ExtTreeMap.foldl_eq_foldl_toList]
  suffices step : ∀ (entries : List (OccurrenceId × FlowId)) (acc : ParkedIndex),
      ((entries.foldl (fun runs entry => if entry.1.ordinal.isFresh then
        runs.insert (.ofArrival (parkedRank log entry.1.ordinal) entry.1 entry.2) () else runs) acc)[p]?).isSome ↔
        (acc[p]?).isSome ∨ ∃ entry ∈ entries, entry.1.ordinal.isFresh = true ∧
          p = .ofArrival (parkedRank log entry.1.ordinal) entry.1 entry.2 by
    rw [step]
    simp only [Std.ExtTreeMap.getElem?_empty, Option.isSome_none, Bool.false_eq_true, false_or, FeatureSlots.parked,
      Laws.State.parkedList_def, List.mem_map, Parked.placeAt]
    constructor
    · rintro ⟨entry, inside, fresh, rfl⟩
      exact ⟨_, ⟨entry, inside, rfl⟩, fresh, rfl⟩
    · rintro ⟨_, ⟨entry, inside, rfl⟩, fresh, rfl⟩
      exact ⟨entry, inside, fresh, rfl⟩
  intro entries
  induction entries with
  | nil => intro acc; simp
  | cons entry rest ih =>
    intro acc
    rw [List.foldl_cons, ih]
    split
    · rename_i fresh
      rw [Std.ExtTreeMap.getElem?_insert]
      constructor
      · rintro (inserted | ⟨other, inside, rest⟩)
        · split at inserted
          · rename_i same
            exact .inr ⟨entry, List.mem_cons_self .., fresh, (Std.LawfulEqOrd.eq_of_compare same).symm⟩
          · exact .inl inserted
        · exact .inr ⟨other, List.mem_cons_of_mem _ inside, rest⟩
      · rintro (old | ⟨other, inside, isFresh, rfl⟩)
        · left; split <;> simp_all
        · rcases List.mem_cons.mp inside with rfl | later
          · left; simp [Std.ReflCmp.compare_self]
          · exact .inr ⟨other, later, isFresh, rfl⟩
    · rename_i stale
      constructor
      · rintro (old | ⟨other, inside, rest⟩)
        · exact .inl old
        · exact .inr ⟨other, List.mem_cons_of_mem _ inside, rest⟩
      · rintro (old | ⟨other, inside, isFresh, rfl⟩)
        · exact .inl old
        · rcases List.mem_cons.mp inside with rfl | later
          · exact absurd isFresh stale
          · exact .inr ⟨other, later, isFresh, rfl⟩

/-- An arrival's place names it. -/
theorem placeAt_inj {v w : Parked} {r q : Nat} (same : v.placeAt r = w.placeAt q) : v = w := by
  have occurrences : v.occurrence = w.occurrence := by
    simpa only [Laws.State.ofArrival_occurrence] using congrArg ParkedPlace.occurrence same
  have flows : v.flow = w.flow := by simpa only [Laws.State.ofArrival_flow] using congrArg ParkedPlace.flow same
  cases v; cases w; simp_all

/-- A place names the arrival it is the place of. -/
theorem placeAt_names {v : Parked} {r : Nat} {p : ParkedPlace} (placed : v.placeAt r = p) :
    v = ⟨p.occurrence, p.flow⟩ := by
  subst placed; simp only [Laws.State.ofArrival_occurrence, Laws.State.ofArrival_flow]

/-- Re-reading arrivals leaves every place that is none of theirs as it was. -/
theorem rereadOne_other {log : RunLog} {s : State} {p : ParkedPlace} :
    ∀ (touched : List Parked) (runs : ParkedIndex), (∀ v ∈ touched, v.placeAt (parkedRank log v.occurrence.ordinal) ≠ p) →
      (touched.foldl (rereadOne log s) runs)[p]? = runs[p]?
  | [], _, _ => rfl
  | v :: rest, runs, apart => by
    rw [List.foldl_cons, rereadOne_other rest _ fun u inside => apart u (List.mem_cons_of_mem _ inside)]
    have ne : compare (v.placeAt (parkedRank log v.occurrence.ordinal)) p ≠ .eq := fun eq =>
      apart v (List.mem_cons_self ..) (Std.LawfulEqOrd.eq_of_compare eq)
    unfold rereadOne
    split
    · rw [Std.ExtTreeMap.getElem?_insert]; simp [ne]
    · rw [Std.ExtTreeMap.getElem?_erase]; simp [ne]

/-- Re-reading arrivals leaves each one's place as the state says: there when it parks it with a fresh issue. -/
theorem rereadOne_touched {log : RunLog} {s : State} (w : Parked) :
    ∀ (touched : List Parked) (runs : ParkedIndex), w ∈ touched →
      ((touched.foldl (rereadOne log s) runs)[w.placeAt (parkedRank log w.occurrence.ordinal)]?).isSome =
        (s.slots.parkedMap[w.occurrence]? == some w.flow && w.occurrence.ordinal.isFresh)
  | [], _, inside => by cases inside
  | v :: rest, runs, inside => by
    rw [List.foldl_cons]
    by_cases later : w ∈ rest
    · exact rereadOne_touched w rest _ later
    · have here : v = w := by
        rcases List.mem_cons.mp inside with same | old
        · exact same.symm
        · exact absurd old later
      subst here
      rw [rereadOne_other (p := v.placeAt (parkedRank log v.occurrence.ordinal)) rest _
        fun u member same => later (placeAt_inj same ▸ member)]
      unfold rereadOne
      split
      · rename_i parked; rw [Std.ExtTreeMap.getElem?_insert_self]; simp [parked]
      · rename_i stale; rw [Std.ExtTreeMap.getElem?_erase_self]; simp_all

/-- A fresh issue of a unit the log recorded keeps its rank once the log records another unit. -/
theorem parkedRank_record {log : RunLog} {unit : UnitKey} (unlogged : unit ∉ log.positions) {issue : Issue}
    (logged : ∀ u i, issue = .fresh u i → u ∈ log.positions) :
    parkedRank (log.record unit) issue = parkedRank log issue := by
  cases issue with
  | committed _ => rfl
  | fresh u i =>
    have inside := logged u i rfl
    have apart : u ≠ unit := fun same => unlogged (same ▸ inside)
    simp only [parkedRank, orderKey]
    rw [runPosition_record log unit u (.inr inside), ite_eq_right_iff.mpr fun same => absurd same apart]

/-- **The re-read record is the record the state builds** (DC21): from the record of a state whose fresh arrivals' units
the log recorded, re-reading the arrivals a micro-step of an unrecorded unit reported, when every arrival it parked or
took off is reported, gives the record of the state it left under the log that records it. -/
theorem rereadRuns_eq {log : RunLog} {unit : UnitKey} {before after : State} (unlogged : unit ∉ log.positions)
    (logged : ∀ w ∈ before.slots.parked, ∀ u i, w.occurrence.ordinal = .fresh u i → u ∈ log.positions)
    (reported : ∀ w : Parked, (w ∈ after.slots.parked ↔ w ∈ before.slots.parked) ∨
      w ∈ after.slots.parkedBy.getD unit []) :
    rereadRuns .declarationDepthFirst (runsOf log before) (log.record unit) unit after =
      runsOf (log.record unit) after := by
  simp only [rereadRuns]
  refine Std.ExtTreeMap.ext_getElem? fun p => ?_
  generalize touchedIs : after.slots.parkedBy.getD unit [] = touched at reported
  have same : ((touched.foldl (rereadOne (log.record unit) after) (runsOf log before))[p]?).isSome =
      ((runsOf (log.record unit) after)[p]?).isSome := by
    obtain ⟨w, named⟩ : ∃ w : Parked, w = ⟨p.occurrence, p.flow⟩ := ⟨_, rfl⟩
    have names : ∀ v : Parked, ∀ r, v.placeAt r = p → v = w := fun v _ eq => (placeAt_names eq).trans named.symm
    by_cases hit : w ∈ touched
    · by_cases canonical : p = w.placeAt (parkedRank (log.record unit) w.occurrence.ordinal)
      · rw [canonical, rereadOne_touched w touched _ hit]
        apply Bool.eq_iff_iff.mpr
        rw [mem_runsOf]
        simp only [Bool.and_eq_true, beq_iff_eq]
        constructor
        · rintro ⟨parked, fresh⟩
          exact ⟨w, Laws.State.mem_parkedList.mpr parked, fresh, rfl⟩
        · rintro ⟨v, member, fresh, placed⟩
          obtain rfl := placeAt_inj placed
          exact ⟨Laws.State.mem_parkedList.mp member, fresh⟩
      · rw [rereadOne_other touched _ fun v _ eq => canonical (by
          rw [← eq, names v _ eq])]
        apply Bool.eq_iff_iff.mpr
        rw [mem_runsOf, mem_runsOf]
        constructor
        · rintro ⟨v, member, fresh, placed⟩
          exfalso
          apply canonical
          obtain rfl := names v _ placed.symm
          rw [placed, parkedRank_record unlogged (logged _ member)]
        · rintro ⟨v, _, _, placed⟩
          exfalso
          apply canonical
          rw [placed, names v _ placed.symm]
    · rw [rereadOne_other touched _ fun v member eq => hit (names v _ eq ▸ member)]
      apply Bool.eq_iff_iff.mpr
      rw [mem_runsOf, mem_runsOf]
      have kept := (reported w).resolve_right hit
      constructor
      · rintro ⟨v, member, fresh, placed⟩
        obtain rfl := names v _ placed.symm
        exact ⟨_, kept.mpr member, fresh, by rw [parkedRank_record unlogged (logged _ member)]; exact placed⟩
      · rintro ⟨v, member, fresh, placed⟩
        obtain rfl := names v _ placed.symm
        have old := kept.mp member
        exact ⟨_, old, fresh, by rw [← parkedRank_record unlogged (logged _ old)]; exact placed⟩
  cases left : (touched.foldl (rereadOne (log.record unit) after) (runsOf log before))[p]? <;>
    cases right : (runsOf (log.record unit) after)[p]? <;> simp_all

theorem seededRuns_declarationDepthFirst (log : RunLog) (s : State) :
    seededRuns .declarationDepthFirst log s = (parkedReported s.slots.parkedBy).foldl (rereadOne log s) ∅ := by
  simp only [seededRuns]

/-- Re-reading from an empty record every arrival the state parks with a fresh issue gives the record it builds. -/
theorem rereadOne_seeded {log : RunLog} {s : State} {touched : List Parked}
    (covers : ∀ w ∈ s.slots.parked, w.occurrence.ordinal.isFresh = true → w ∈ touched) :
    touched.foldl (rereadOne log s) ∅ = runsOf log s := by
  refine Std.ExtTreeMap.ext_getElem? fun p => ?_
  have same : ((touched.foldl (rereadOne log s) ∅)[p]?).isSome = ((runsOf log s)[p]?).isSome := by
    obtain ⟨w, named⟩ : ∃ w : Parked, w = ⟨p.occurrence, p.flow⟩ := ⟨_, rfl⟩
    have names : ∀ v : Parked, ∀ r, v.placeAt r = p → v = w := fun v _ eq => (placeAt_names eq).trans named.symm
    by_cases hit : w ∈ touched
    · by_cases canonical : p = w.placeAt (parkedRank log w.occurrence.ordinal)
      · rw [canonical, rereadOne_touched w touched _ hit]
        apply Bool.eq_iff_iff.mpr
        rw [mem_runsOf]
        simp only [Bool.and_eq_true, beq_iff_eq]
        constructor
        · rintro ⟨parked, fresh⟩
          exact ⟨w, Laws.State.mem_parkedList.mpr parked, fresh, rfl⟩
        · rintro ⟨v, member, fresh, placed⟩
          obtain rfl := placeAt_inj placed
          exact ⟨Laws.State.mem_parkedList.mp member, fresh⟩
      · rw [rereadOne_other touched _ fun v _ eq => canonical (by rw [← eq, names v _ eq])]
        apply Bool.eq_iff_iff.mpr
        rw [mem_runsOf]
        constructor
        · intro none; simp at none
        · rintro ⟨v, _, _, placed⟩
          exfalso
          apply canonical
          rw [placed, names v _ placed.symm]
    · rw [rereadOne_other touched _ fun v member eq => hit (names v _ eq ▸ member)]
      apply Bool.eq_iff_iff.mpr
      rw [mem_runsOf]
      constructor
      · intro none; simp at none
      · rintro ⟨v, member, fresh, placed⟩
        obtain rfl := names v _ placed.symm
        exact absurd (covers _ member fresh) hit
  cases left : (touched.foldl (rereadOne log s) ∅)[p]? <;> cases right : (runsOf log s)[p]? <;> simp_all

/-- The default schedule chooses no unit: the closure runs in `Step.settle`'s order (`Laws.Step.settleUnder_default`). -/
theorem chosenUnit_default {branches : BranchSchedule} {round : Nat} {batch : Option UnitKey} {state : State}
    {idleScopes : List ScopeOccurrence} : chosenUnit branches .default round batch state idleScopes = none := by
  unfold chosenUnit
  rfl

/-- The default schedule leaves a round in its own order. -/
theorem drawnRound_default {fuel : Nat} {round : List SlotKey} : drawnRound .default fuel round = round := by
  unfold drawnRound
  rfl

/-- `Step.idleChecks` restated, for the laws that read the idle check's filter. -/
theorem idleChecks_eq (state : State) :
    idleChecks state = state.scopes.filter fun scope =>
      scope.id != State.root && state.idle scope.id && !scope.frame := by
  simp only [idleChecks]

/-! ## The units `Step.enabledUnits` lists

Its signal units are the heads of the queued batches, one per batch, least in breadth order (`HeadsOf`); while a signal
is queued it lists only signal units, and while a batch holding a signal drains, only that batch's (`enabled_heads`). -/

/-- What the head fold of `Step.enabledUnits` keeps of the entries it has seen. -/
structure HeadsOf (heads seen : List (UnitKey × Signal)) : Prop where
  within : ∀ p ∈ heads, p ∈ seen
  least : ∀ p ∈ heads, ∀ q ∈ seen, batchOf q.1 = batchOf p.1 → UnitKey.breadth.val q.1 p.1 ≠ .lt
  covers : ∀ q ∈ seen, ∃ p ∈ heads, batchOf p.1 = batchOf q.1

/-- One step of `Step.enabledUnits`'s head fold. -/
@[expose] def headStep (heads : List (UnitKey × Signal)) (pair : UnitKey × Signal) : List (UnitKey × Signal) :=
  if heads.any (fun p => batchOf p.1 == batchOf pair.1) then
    heads.map fun p => if batchOf p.1 == batchOf pair.1 && UnitKey.breadth.val pair.1 p.1 == .lt then pair else p
  else heads ++ [pair]

theorem breadth_irrefl (a : UnitKey) : UnitKey.breadth.val a a ≠ .lt := by
  rw [Std.ReflCmp.compare_self (cmp := UnitKey.breadth.val)]; exact nofun

theorem breadth_asymm {a b : UnitKey} (lt : UnitKey.breadth.val a b = .lt) : UnitKey.breadth.val b a ≠ .lt :=
  fun back => breadth_irrefl a (Laws.State.UnitKey.breadth_lt_trans lt back)

/-- A fold step keeps the heads' facts when the new entry's batch has a head. -/
theorem headStep_present {heads seen : List (UnitKey × Signal)} {e found : UnitKey × Signal} (h : HeadsOf heads seen)
    (foundIn : found ∈ heads) (foundBatch : batchOf found.1 = batchOf e.1) :
    HeadsOf (heads.map fun p => if batchOf p.1 == batchOf e.1 && UnitKey.breadth.val e.1 p.1 == .lt then e else p)
      (seen ++ [e]) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p inside
    obtain ⟨old, member, rfl⟩ := List.mem_map.mp inside
    by_cases r : (batchOf old.1 == batchOf e.1 && UnitKey.breadth.val e.1 old.1 == .lt) = true
    · rw [ite_eq_left r]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
    · rw [ite_eq_right r]; exact List.mem_append_left _ (h.within _ member)
  · intro p inside q qIn same
    obtain ⟨old, member, rfl⟩ := List.mem_map.mp inside
    by_cases r : (batchOf old.1 == batchOf e.1 && UnitKey.breadth.val e.1 old.1 == .lt) = true
    · rw [ite_eq_left r] at same ⊢
      simp only [Bool.and_eq_true, beq_iff_eq] at r
      rcases List.mem_append.mp qIn with qold | qnew
      · intro lt
        exact h.least _ member q qold (by rw [same, r.1]) (Laws.State.UnitKey.breadth_lt_trans lt r.2)
      · rw [List.mem_singleton.mp qnew]; exact breadth_irrefl _
    · rw [ite_eq_right r] at same ⊢
      rcases List.mem_append.mp qIn with qold | qnew
      · exact h.least _ member q qold same
      · rw [List.mem_singleton.mp qnew] at same ⊢
        intro lt
        exact r (by simp only [same, BEq.rfl, lt, Bool.and_self])
  · intro q qIn
    have image : ∀ p ∈ heads, ∃ p' ∈ heads.map (fun p => if batchOf p.1 == batchOf e.1 &&
        UnitKey.breadth.val e.1 p.1 == .lt then e else p), batchOf p'.1 = batchOf p.1 := by
      intro p pIn
      refine ⟨_, List.mem_map.mpr ⟨p, pIn, rfl⟩, ?_⟩
      by_cases r : (batchOf p.1 == batchOf e.1 && UnitKey.breadth.val e.1 p.1 == .lt) = true
      · rw [ite_eq_left r]; simp only [Bool.and_eq_true, beq_iff_eq] at r; exact r.1.symm
      · rw [ite_eq_right r]
    rcases List.mem_append.mp qIn with old | new
    · obtain ⟨p, pIn, pb⟩ := h.covers q old
      obtain ⟨p', p'In, p'b⟩ := image p pIn
      exact ⟨p', p'In, p'b.trans pb⟩
    · rw [List.mem_singleton.mp new]
      obtain ⟨p', p'In, p'b⟩ := image found foundIn
      exact ⟨p', p'In, p'b.trans foundBatch⟩

/-- A fold step keeps the heads' facts when the new entry's batch has none: it becomes its batch's head. -/
theorem headStep_absent {heads seen : List (UnitKey × Signal)} {e : UnitKey × Signal} (h : HeadsOf heads seen)
    (none_ : ∀ p ∈ heads, batchOf p.1 ≠ batchOf e.1) : HeadsOf (heads ++ [e]) (seen ++ [e]) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p inside
    rcases List.mem_append.mp inside with old | new
    · exact List.mem_append_left _ (h.within _ old)
    · exact List.mem_append_right _ new
  · intro p inside q qIn same
    rcases List.mem_append.mp inside with old | new
    · rcases List.mem_append.mp qIn with qold | qnew
      · exact h.least _ old q qold same
      · rw [List.mem_singleton.mp qnew] at same
        exact absurd same.symm (none_ p old)
    · rw [List.mem_singleton.mp new] at same ⊢
      rcases List.mem_append.mp qIn with qold | qnew
      · obtain ⟨p', p'In, p'b⟩ := h.covers q qold
        exact absurd (p'b.trans same) (none_ p' p'In)
      · rw [List.mem_singleton.mp qnew]; exact breadth_irrefl _
  · intro q qIn
    rcases List.mem_append.mp qIn with old | new
    · obtain ⟨p, pIn, pb⟩ := h.covers q old
      exact ⟨p, List.mem_append_left _ pIn, pb⟩
    · exact ⟨e, List.mem_append_right _ (List.mem_singleton.mpr rfl), by rw [List.mem_singleton.mp new]⟩

theorem heads_fold (l : List (UnitKey × Signal)) :
    ∀ (heads seen : List (UnitKey × Signal)), HeadsOf heads seen → HeadsOf (l.foldl headStep heads) (seen ++ l) := by
  induction l with
  | nil => intro heads seen h; simpa using h
  | cons e rest ih =>
    intro heads seen h
    rw [List.foldl_cons, show seen ++ e :: rest = (seen ++ [e]) ++ rest by simp]
    apply ih
    unfold headStep
    split
    · rename_i present
      obtain ⟨found, foundIn, foundBatch⟩ := List.any_eq_true.mp present
      exact headStep_present h foundIn (beq_iff_eq.mp foundBatch)
    · rename_i absent
      exact headStep_absent h fun p pIn same => absent (List.any_eq_true.mpr ⟨p, pIn, by simp [same]⟩)

/-- The heads `Step.enabledUnits` takes of the queue. -/
@[expose] def headsOf (s : State) : List (UnitKey × Signal) :=
  s.queuedSignals.toList.foldl headStep []

theorem headsOf_spec (s : State) : HeadsOf (headsOf s) s.queuedSignals.toList := by
  have := heads_fold s.queuedSignals.toList [] [] ⟨by simp, by simp, by simp⟩
  simpa [headsOf] using this

/-- The signal units `Step.enabledUnits` lists of the heads, in breadth order. -/
@[expose] def signalsOf (heads : List (UnitKey × Signal)) : List Enabled :=
  (heads.mergeSort fun (a, _) (b, _) =>
    (match UnitKey.breadth.val a b with | .eq => compare a b | order => order) != .gt).map
      fun (unit, signal) => Enabled.signal unit signal (batchOf unit)

/-- `Step.enabledUnits` once its signal units are listed. -/
@[expose] def enabledTail (s : State) (batch : Option UnitKey) (idleScopes : List ScopeOccurrence) (signals : List Enabled) :
    List Enabled :=
  match batch.bind fun running => signals.find? (·.batch? == some running) with
  | some next => [next]
  | none =>
    if !signals.isEmpty then signals
    else s.queuedTokens.toList.map (fun (unit, token) => Enabled.token unit token) ++ idleScopes.map .idle

theorem enabledUnits_eq (s : State) (batch : Option UnitKey) (idleScopes : List ScopeOccurrence) :
    enabledUnits s batch idleScopes = enabledTail s batch idleScopes (signalsOf (headsOf s)) := by
  unfold enabledUnits; rfl

theorem mem_signalsOf {heads : List (UnitKey × Signal)} {e : Enabled} :
    e ∈ signalsOf heads ↔ ∃ p ∈ heads, e = .signal p.1 p.2 (batchOf p.1) := by
  unfold signalsOf
  rw [List.mem_map]
  constructor
  · rintro ⟨p, pIn, rfl⟩; exact ⟨p, List.mem_mergeSort.mp pIn, rfl⟩
  · rintro ⟨p, pIn, rfl⟩; exact ⟨p, List.mem_mergeSort.mpr pIn, rfl⟩

/-- **While a signal is queued, every unit `Step.enabledUnits` lists is a queued signal's head under its batch**, at
least one is listed, and while the batch of a queued signal drains, each lies in that batch. -/
theorem enabled_heads {s : State} {d : Option UnitKey} {idle : List ScopeOccurrence} {k : UnitKey} {sig : Signal}
    (queued : s.queuedSignals[k]? = some sig) :
    (∀ e ∈ enabledUnits s d idle, ∃ p ∈ headsOf s, e = .signal p.1 p.2 (batchOf p.1)) ∧
    (enabledUnits s d idle ≠ []) ∧
    (d = some (batchOf k) → ∀ e ∈ enabledUnits s d idle, ∃ p ∈ headsOf s, e = .signal p.1 p.2 (batchOf p.1) ∧
      batchOf p.1 = batchOf k) := by
  have spec := headsOf_spec s
  have kIn : (k, sig) ∈ s.queuedSignals.toList := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr queued
  obtain ⟨hk, hkIn, hkb⟩ := spec.covers _ kIn
  rw [enabledUnits_eq]
  have memSig : ∀ e, e ∈ signalsOf (headsOf s) ↔ ∃ p ∈ headsOf s, e = .signal p.1 p.2 (batchOf p.1) :=
    fun _ => mem_signalsOf
  generalize signalsOf (headsOf s) = signals at memSig ⊢
  unfold enabledTail
  have hkSig : Enabled.signal hk.1 hk.2 (batchOf hk.1) ∈ signals := (memSig _).mpr ⟨hk, hkIn, rfl⟩
  split
  · rename_i next found
    obtain ⟨running, _, foundNext⟩ := Option.bind_eq_some_iff.mp found
    have nextIn := List.mem_of_find?_eq_some foundNext
    refine ⟨fun e eIn => (memSig e).mp (List.mem_singleton.mp eIn ▸ nextIn), List.cons_ne_nil _ _, ?_⟩
    intro dk e eIn
    rw [List.mem_singleton.mp eIn]
    obtain ⟨p, pIn, rfl⟩ := (memSig _).mp nextIn
    refine ⟨p, pIn, rfl, ?_⟩
    rw [dk] at found
    simp only [Option.bind_some] at found
    have := List.find?_some found
    simp only [Enabled.batch?, beq_iff_eq, Option.some.injEq] at this
    exact this
  · rename_i none_
    have nonempty : signals ≠ [] := List.ne_nil_of_mem hkSig
    have notEmpty : (!signals.isEmpty) = true := by
      cases signals with
      | nil => exact absurd rfl nonempty
      | cons => rfl
    rw [ite_eq_left notEmpty]
    refine ⟨fun e eIn => (memSig e).mp eIn, nonempty, ?_⟩
    intro dk
    rw [dk] at none_
    simp only [Option.bind_some, List.find?_eq_none] at none_
    have := none_ _ hkSig
    simp only [Enabled.batch?, hkb, beq_self_eq_true, not_true_eq_false] at this

/-- Nothing is enabled only once no signal is queued. -/
theorem unsignalled_of_empty {s : State} {d : Option UnitKey} {idle : List ScopeOccurrence}
    (empty : (enabledUnits s d idle).isEmpty = true) (k : UnitKey) : s.queuedSignals[k]? = none := by
  cases queued : s.queuedSignals[k]? with
  | none => rfl
  | some sig =>
    have := (enabled_heads (d := d) (idle := idle) queued).2.1
    cases listed : enabledUnits s d idle with
    | nil => exact absurd listed this
    | cons => rw [listed] at empty; cases empty

/-- What a unit `Step.enabledUnits` lists names, whichever it is: a signal unit a queued signal, a token unit a queued
token while no signal is queued, and an idle check one of the scope occurrences it was handed. None reads breadth
order or token age, so a walk over these facts covers every pick of the closure relation. -/
theorem mem_enabledUnits {s : State} {d : Option UnitKey} {idle : List ScopeOccurrence} {e : Enabled}
    (member : e ∈ enabledUnits s d idle) :
    match e with
    | .signal unit next _ => s.queuedSignals[unit]? = some next
    | .token unit token => s.queuedTokens[unit]? = some token ∧ firstBreadth s.queuedSignals = none
    | .idle scope => scope ∈ idle := by
  have listed : e ∈ signalsOf (headsOf s) ∨
      e ∈ s.queuedTokens.toList.map (fun (unit, token) => Enabled.token unit token) ++ idle.map .idle := by
    have member := member
    rw [enabledUnits_eq] at member
    unfold enabledTail at member
    split at member
    · obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.mp (by assumption)
      exact .inl (List.mem_singleton.mp member ▸ List.mem_of_find?_eq_some found)
    · split at member
      · exact .inl member
      · exact .inr member
  rcases listed with signal | rest
  · obtain ⟨p, inside, rfl⟩ := mem_signalsOf.mp signal
    exact mem_of_toList ((headsOf_spec s).within _ inside)
  · simp only [List.mem_append, List.mem_map] at rest
    cases e with
    | signal => rcases rest with ⟨_, _, same⟩ | ⟨_, _, same⟩ <;> cases same
    | token =>
      refine ⟨?_, ?_⟩
      · rcases rest with ⟨⟨_, _⟩, inside, same⟩ | ⟨_, _, same⟩ <;> cases same
        exact mem_of_toList inside
      · cases first : firstBreadth s.queuedSignals with
        | none => rfl
        | some p =>
          obtain ⟨_, _, same⟩ := (enabled_heads (d := d) (idle := idle) (firstBreadth_mem first)).1 _ member
          cases same
    | idle =>
      rcases rest with ⟨_, _, same⟩ | ⟨_, inside, same⟩ <;> cases same
      exact inside

/-- A signal unit's batch is the unit that queued it. -/
theorem batchOf_signalUnit (unit : UnitKey) (index : Nat) : batchOf (unit.signalUnit index) = unit := by
  unfold batchOf
  rw [Laws.State.UnitKey.parent?_push]

/-- A pushed key's batch is the key it was pushed on. -/
theorem batchOf_push (unit : UnitKey) (step : UnitStep) : batchOf (unit.push step) = unit := by
  unfold batchOf
  rw [Laws.State.UnitKey.parent?_push]

/-- A key is its batch's root, or one step below its batch. -/
theorem batchOf_cases (key : UnitKey) : (key.path = [] ∧ batchOf key = key) ∨ ∃ step, key = (batchOf key).push step := by
  cases same : key.path with
  | nil =>
    have root : key = .ofRoot key.root := Laws.State.UnitKey.ext (by simp) (by simp [same])
    refine .inl ⟨rfl, ?_⟩
    rw [root]
    unfold batchOf
    rw [Laws.State.UnitKey.parent?_ofRoot]
  | cons step rest =>
    let parent : UnitKey := ⟨key.root, rest, _, rfl⟩
    have pushed : key = parent.push step := Laws.State.UnitKey.ext rfl same
    refine .inr ⟨step, ?_⟩
    rw [pushed, batchOf_push]

theorem batch?_signal (unit : UnitKey) (signal : Signal) (batch : UnitKey) :
    (Enabled.signal unit signal batch).batch? = some batch := by unfold Enabled.batch?; rfl

/-- A shallower key comes first in breadth order. -/
theorem breadth_shallower {a x : UnitKey} (shallower : a.path.length < x.path.length) : UnitKey.breadth.val a x = .lt := by
  rw [Laws.State.UnitKey.breadth_eq]
  have : compare a.path.length x.path.length = .lt := Nat.compare_eq_lt.mpr shallower
  simp [compareLex, compareOn, this, Ordering.then]

end Kernel.Laws.Step
