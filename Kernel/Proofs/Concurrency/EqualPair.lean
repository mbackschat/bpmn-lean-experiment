module

public import Kernel.Proofs.Concurrency.Join
public import Kernel.Proofs.Concurrency.Closure
public import Kernel.Laws.Registry
public import Kernel.Laws.Subscriptions
public import Kernel.Laws.State.Chain
import all Kernel.Step
import all Kernel.State.Busy
import all Kernel.State.Reach
import all Kernel.State.Items
import all Kernel.State.Wait
import all Kernel.State.Token
import all Kernel.Step.Begin
import all Kernel.Step.Stale
import all Kernel.Feature.Work
import all Kernel.State
import all Kernel.State.Occurrence
import all Kernel.IL.Types
import all Kernel.Hooks
import all Kernel.IL.Types.Work
import all Kernel.Step.Jobs

/-! # Spike: two User Tasks begun by two tokens commute on the registered hooks -/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Equal

open Kernel Kernel.Step Kernel.Laws.State Kernel.Laws.Step

/-! ## The counting indexes -/

/-- A unit that unmarks `a` and marks `m` and one that unmarks `b` and marks `n` leave one busy index in either order,
wherever the index counts all they unmark. -/
theorem busy_moves_comm (count : TreeMap ScopeOccurrenceId Nat compare) (a b m n : List ScopeOccurrenceId)
    (within : ∀ x, a.count x + b.count x ≤ count.getD x 0) :
    busyMark (busyUnmark (busyMark (busyUnmark count a) m) b) n =
      busyMark (busyUnmark (busyMark (busyUnmark count b) n) a) m :=
  Std.ExtTreeMap.ext_getElem? fun x => by
    have := within x
    simp only [busyMark_getElem?, busyMark_getD, busyUnmark_getElem?, countUnmark_getD, busyUnmark_getD]
    by_cases ha : a.count x = 0 <;> by_cases hb : b.count x = 0 <;> by_cases hm : m.count x = 0 <;>
      by_cases hn : n.count x = 0 <;> simp [ha, hb, hm, hn] <;> (try split) <;> (try split) <;> (try simp) <;> omega

section Nested

variable {κ ι β : Type} [Ord κ] [Std.TransOrd κ] [Std.LawfulEqOrd κ] [Ord ι] [Std.TransOrd ι] [Std.LawfulEqOrd ι]

/-- A nested index with `rest` under `k`, no key keeping an empty entry. -/
def settled (index : TreeMap κ (TreeMap ι β compare) compare) (k : κ) (rest : TreeMap ι β compare) :
    TreeMap κ (TreeMap ι β compare) compare :=
  if rest.isEmpty then index.erase k else index.insert k rest

theorem settled_getElem? (index : TreeMap κ (TreeMap ι β compare) compare) (k x : κ) (rest : TreeMap ι β compare) :
    (settled index k rest)[x]? = if compare k x = .eq then (if rest.isEmpty then none else some rest) else index[x]? := by
  unfold settled
  split <;> simp only [Std.ExtTreeMap.getElem?_erase, Std.ExtTreeMap.getElem?_insert] <;> split <;> rfl

theorem settled_getD (index : TreeMap κ (TreeMap ι β compare) compare) (k x : κ) (rest : TreeMap ι β compare) :
    (settled index k rest).getD x ∅ = if compare k x = .eq then rest else index.getD x ∅ := by
  rw [Std.ExtTreeMap.getD_eq_getD_getElem?, settled_getElem?]
  split
  · split
    · rename_i empty; exact (Std.ExtTreeMap.isEmpty_iff.mp empty).symm
    · rfl
  · rw [Std.ExtTreeMap.getD_eq_getD_getElem?]

theorem settled_twice (index : TreeMap κ (TreeMap ι β compare) compare) (k : κ) (r rest : TreeMap ι β compare) :
    settled (settled index k r) k rest = settled index k rest :=
  Std.ExtTreeMap.ext_getElem? fun x => by simp only [settled_getElem?]; split <;> rfl

theorem settled_comm (index : TreeMap κ (TreeMap ι β compare) compare) {k k' : κ} (apart : k ≠ k') (r r' : TreeMap ι β compare) :
    settled (settled index k r) k' r' = settled (settled index k' r') k r :=
  Std.ExtTreeMap.ext_getElem? fun x => by
    simp only [settled_getElem?]
    by_cases h : compare k x = .eq <;> by_cases h' : compare k' x = .eq <;> simp only [h, h', ite_true, ite_false]
    exact absurd ((Std.LawfulEqCmp.eq_of_compare h).trans (Std.LawfulEqCmp.eq_of_compare h').symm) apart

theorem insert_settled (index : TreeMap κ (TreeMap ι β compare) compare) (k : κ) (inner : TreeMap ι β compare) (i : ι) (b : β) :
    index.insert k (inner.insert i b) = settled index k (inner.insert i b) := by
  have held : (inner.insert i b).isEmpty = false := by
    cases empty : (inner.insert i b).isEmpty with
    | false => rfl
    | true =>
      have inside : i ∈ inner.insert i b := by simp
      rw [Std.ExtTreeMap.isEmpty_iff.mp empty] at inside
      exact absurd inside Std.ExtTreeMap.not_mem_empty
  simp [settled, held]

/-- Two writers of a nested index, each replacing the entry under its own key by a function of it, commute where their
functions do. -/
theorem settled_moves (index : TreeMap κ (TreeMap ι β compare) compare) (k k' : κ)
    (f g : TreeMap ι β compare → TreeMap ι β compare) (moves : k = k' → f (g (index.getD k ∅)) = g (f (index.getD k ∅))) :
    settled (settled index k' (g (index.getD k' ∅))) k (f ((settled index k' (g (index.getD k' ∅))).getD k ∅)) =
      settled (settled index k (f (index.getD k ∅))) k' (g ((settled index k (f (index.getD k ∅))).getD k' ∅)) := by
  by_cases same : k = k'
  · subst same
    simp only [settled_getD, Std.ReflCmp.compare_self, ite_true, settled_twice, moves rfl]
  · have one : ¬ compare k k' = .eq := fun h => same (Std.LawfulEqCmp.eq_of_compare h)
    have two : ¬ compare k' k = .eq := fun h => same (Std.LawfulEqCmp.eq_of_compare h).symm
    simp only [settled_getD, one, two, ite_false]
    exact (settled_comm index same _ _).symm

end Nested

/-- What one unmark makes of a scope occurrence's counts. -/
def lessOne (key : ReachKey) (inner : TreeMap ReachKey Nat compare) : TreeMap ReachKey Nat compare :=
  if inner.getD key 0 ≤ 1 then inner.erase key else inner.insert key (inner.getD key 0 - 1)

def moreOne (key : ReachKey) (inner : TreeMap ReachKey Nat compare) : TreeMap ReachKey Nat compare :=
  inner.insert key (inner.getD key 0 + 1)

theorem lessOne_moreOne (k k' : ReachKey) (inner : TreeMap ReachKey Nat compare) (counted : k = k' → 1 ≤ inner.getD k 0) :
    lessOne k (moreOne k' inner) = moreOne k' (lessOne k inner) := by
  apply Std.ExtTreeMap.ext_getElem?
  intro x
  unfold lessOne moreOne
  by_cases same : k = k'
  · subst same
    have := counted rfl
    by_cases small : inner.getD k 0 ≤ 1
    · have one : inner.getD k 0 = 1 := by omega
      by_cases hx : k = x
      · subst hx; simp [one]
      · simp [one, hx, Std.ExtTreeMap.getElem?_insert, Std.ExtTreeMap.getElem?_erase]
    · have : ¬ inner.getD k 0 + 1 ≤ 1 := by omega
      simp only [Std.ExtTreeMap.getD_insert_self, this, small, ite_false, Std.ExtTreeMap.getElem?_insert]
      split
      · congr 1; omega
      · rfl
  · have one : ¬ compare k k' = .eq := fun h => same (Std.LawfulEqCmp.eq_of_compare h)
    have two : ¬ compare k' k = .eq := fun h => same (Std.LawfulEqCmp.eq_of_compare h).symm
    simp only [Std.ExtTreeMap.getD_insert, two, ite_false]
    by_cases small : inner.getD k 0 ≤ 1 <;>
      simp only [small, ite_true, ite_false, Std.ExtTreeMap.getElem?_insert, Std.ExtTreeMap.getElem?_erase,
        Std.ExtTreeMap.getD_erase, Std.ExtTreeMap.getD_insert, one] <;>
      by_cases hx : compare k x = .eq <;> by_cases hx' : compare k' x = .eq <;> simp only [hx, hx', ite_true, ite_false]
    all_goals exact absurd ((Std.LawfulEqCmp.eq_of_compare hx).trans (Std.LawfulEqCmp.eq_of_compare hx').symm) same

/-- One unmark moves past one mark wherever the index counts what it unmarks. -/
theorem reach_one_moves (index : ReachIndex) (p q : ScopeOccurrenceId × ReachKey) (counted : p = q → 1 ≤ reachCount index p.1 p.2) :
    reachUnmark (reachMark index [q]) [p] = reachMark (reachUnmark index [p]) [q] := by
  obtain ⟨y, k⟩ := p
  obtain ⟨y', k'⟩ := q
  have mark : ∀ i : ReachIndex, reachMark i [(y', k')] = settled i y' (moreOne k' (i.getD y' ∅)) := fun i => by
    simp only [reachMark, List.foldl_cons, List.foldl_nil, moreOne, insert_settled]
  have unmark : ∀ i : ReachIndex, reachUnmark i [(y, k)] = settled i y (lessOne k (i.getD y ∅)) := fun i => by
    simp only [reachUnmark, List.foldl_cons, List.foldl_nil, lessOne, settled]
    rfl
  rw [mark, unmark, unmark, mark]
  refine settled_moves index y y' (lessOne k) (moreOne k') fun same => lessOne_moreOne k k' _ fun same' => ?_
  subst same same'
  exact counted rfl

theorem lessOne_comm (k k' : ReachKey) (inner : TreeMap ReachKey Nat compare) :
    lessOne k (lessOne k' inner) = lessOne k' (lessOne k inner) := by
  by_cases same : k = k'
  · rw [same]
  have one : ¬ compare k k' = .eq := fun h => same (Std.LawfulEqCmp.eq_of_compare h)
  have two : ¬ compare k' k = .eq := fun h => same (Std.LawfulEqCmp.eq_of_compare h).symm
  have kept : (lessOne k' inner).getD k 0 = inner.getD k 0 := by
    unfold lessOne; split <;> simp only [Std.ExtTreeMap.getD_erase, Std.ExtTreeMap.getD_insert, two, ite_false]
  have kept' : (lessOne k inner).getD k' 0 = inner.getD k' 0 := by
    unfold lessOne; split <;> simp only [Std.ExtTreeMap.getD_erase, Std.ExtTreeMap.getD_insert, one, ite_false]
  rw [lessOne, kept, lessOne.eq_def k' (lessOne k inner), kept', lessOne, lessOne]
  apply Std.ExtTreeMap.ext_getElem?
  intro x
  by_cases a : inner.getD k 0 ≤ 1 <;> by_cases b : inner.getD k' 0 ≤ 1 <;>
    simp only [a, b, ite_true, ite_false, Std.ExtTreeMap.getElem?_insert, Std.ExtTreeMap.getElem?_erase] <;>
    by_cases hx : compare k x = .eq <;> by_cases hx' : compare k' x = .eq <;> simp only [hx, hx', ite_true, ite_false]
  all_goals exact absurd ((Std.LawfulEqCmp.eq_of_compare hx).trans (Std.LawfulEqCmp.eq_of_compare hx').symm) same

theorem reach_unmarks_comm (index : ReachIndex) (p q : ScopeOccurrenceId × ReachKey) :
    reachUnmark (reachUnmark index [q]) [p] = reachUnmark (reachUnmark index [p]) [q] := by
  have unmark : ∀ (p : ScopeOccurrenceId × ReachKey) (i : ReachIndex),
      reachUnmark i [p] = settled i p.1 (lessOne p.2 (i.getD p.1 ∅)) := fun p i => by
    simp only [reachUnmark, List.foldl_cons, List.foldl_nil, lessOne, settled]
    rfl
  simp only [unmark]
  exact settled_moves index p.1 q.1 (lessOne p.2) (lessOne q.2) fun _ => lessOne_comm _ _ _

/-- A unit that unmarks `p` and marks `q` and one that unmarks `p'` and marks `q'` leave one reach index in either order,
where neither marks what the other unmarks. -/
theorem reach_moves_comm (index : ReachIndex) (p p' q q' : ScopeOccurrenceId × ReachKey) (one : p' ≠ q) (two : p ≠ q') :
    reachMark (reachUnmark (reachMark (reachUnmark index [p]) [q]) [p']) [q'] =
      reachMark (reachUnmark (reachMark (reachUnmark index [p']) [q']) [p]) [q] := by
  rw [reach_one_moves _ p' q fun same => absurd same one, reach_one_moves _ p q' fun same => absurd same two,
    reach_unmarks_comm, reachMark_swap]

/-- Two keys leave the token index in either order. -/
theorem tokensDrop_comm (index : TokenIndex) (a b : ScopeOccurrenceId) (u v : UnitKey) :
    tokensDrop (tokensDrop index a u) b v = tokensDrop (tokensDrop index b v) a u := by
  have drop : ∀ (i : TokenIndex) c w, tokensDrop i c w = settled i c ((i.getD c ∅).erase w) := fun i c w => by
    rw [tokensDrop_def]; rfl
  simp only [drop]
  exact settled_moves index b a (·.erase v) (·.erase u) fun _ => Std.ExtTreeMap.ext_mem_unit fun x => by
    simp only [Std.ExtTreeMap.mem_erase]; constructor <;> (rintro ⟨a, b, c⟩; exact ⟨b, a, c⟩)

theorem itemsPut_comm {κ : Type} [Ord κ] [Std.TransOrd κ] [Std.LawfulEqOrd κ] (index : ItemIndex κ) (x y : ItemKey) (a b : Option κ) :
    itemsPut (itemsPut index x a) y b = itemsPut (itemsPut index y b) x a := by
  have put : ∀ (i : ItemIndex κ) c w, itemsPut i w (some c) = settled i c ((i.getD c ∅).insert w ()) := fun i c w => by
    simp only [itemsPut, insert_settled]
  cases a <;> cases b <;> try rfl
  simp only [put]
  refine settled_moves index _ _ (·.insert y ()) (·.insert x ()) fun same => Std.ExtTreeMap.ext_mem_unit fun z => ?_
  simp only [Std.ExtTreeMap.mem_insert]
  exact or_left_comm

theorem busyMark_append (count : TreeMap ScopeOccurrenceId Nat compare) (first second : List ScopeOccurrenceId) :
    busyMark (busyMark count first) second = busyMark count (first ++ second) := by
  simp only [busyMark, countMark_def, List.foldl_append]

/-- The busy index counts the scope occurrences of any two queued tokens. -/
theorem two_queued {s : State} (counted : BusyCounted s) {u v : UnitKey} (distinct : u ≠ v) {a b : Token}
    (atU : s.queuedTokens[u]? = some a) (atV : s.queuedTokens[v]? = some b) (x : ScopeOccurrenceId) :
    [a.busyScope].count x + [b.busyScope].count x ≤ s.busyCount.getD x 0 := by
  have atV' : (s.queuedTokens.erase u)[v]? = some b := by
    rw [Std.ExtTreeMap.getElem?_erase]; simp [distinct, atV]
  have listed := (toList_erase_perm atU).trans ((toList_erase_perm atV').cons _)
  have := (listed.map (·.2.busyScope)).count_eq x
  rw [counted x, busyScopes_eq]
  simp only [allQueuedTokens, List.map_append, List.map_map, List.count_append]
  simp only [List.map_cons, List.count_cons, Function.comp_def] at this ⊢
  simp only [List.count_nil]
  omega

theorem erase_comm {κ β : Type} [Ord κ] [Std.TransOrd κ] [Std.LawfulEqOrd κ] (m : TreeMap κ β compare) (a b : κ) :
    (m.erase a).erase b = (m.erase b).erase a :=
  Std.ExtTreeMap.ext_getElem? fun x => by
    simp only [Std.ExtTreeMap.getElem?_erase]; split <;> split <;> rfl

/-- Two blocks of inserts under keys apart across the blocks commute as blocks. -/
theorem inserts_comm {κ β : Type} [Ord κ] [Std.TransOrd κ] [Std.LawfulEqOrd κ] (m : TreeMap κ β compare) (xs ys : List (κ × β))
    (apart : ∀ x ∈ xs, ∀ y ∈ ys, x.1 ≠ y.1) :
    ys.foldl (fun m p => m.insert p.1 p.2) (xs.foldl (fun m p => m.insert p.1 p.2) m) =
      xs.foldl (fun m p => m.insert p.1 p.2) (ys.foldl (fun m p => m.insert p.1 p.2) m) := by
  have one : ∀ (ys : List (κ × β)) (m : TreeMap κ β compare) (x : κ × β), (∀ y ∈ ys, x.1 ≠ y.1) →
      ys.foldl (fun m p => m.insert p.1 p.2) (m.insert x.1 x.2) = (ys.foldl (fun m p => m.insert p.1 p.2) m).insert x.1 x.2 := by
    intro ys
    induction ys with
    | nil => intros; rfl
    | cons y rest ih =>
      intro m x apart
      simp only [List.foldl_cons]
      rw [Keyed.insert_comm_ne _ _ _ (apart y (.head _)), ih _ _ fun z inside => apart z (.tail _ inside)]
  induction xs generalizing m with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.foldl_cons]
    rw [ih _ fun z inside => apart z (.tail _ inside), one ys m x (apart x (.head _))]

/-- Two units' four issues each enter the issue table in either order. -/
theorem issued_comm {β : Type} (m : TreeMap Issue β compare) {u v : UnitKey} (distinct : u ≠ v) (a b c d a' b' c' d' : β) :
    (((((((m.insert (.fresh u 0) a).insert (.fresh u 1) b).insert (.fresh u 2) c).insert (.fresh u 3) d).insert
      (.fresh v 0) a').insert (.fresh v 1) b').insert (.fresh v 2) c').insert (.fresh v 3) d' =
    (((((((m.insert (.fresh v 0) a').insert (.fresh v 1) b').insert (.fresh v 2) c').insert (.fresh v 3) d').insert
      (.fresh u 0) a).insert (.fresh u 1) b).insert (.fresh u 2) c).insert (.fresh u 3) d := by
  refine inserts_comm m [(.fresh u 0, a), (.fresh u 1, b), (.fresh u 2, c), (.fresh u 3, d)]
    [(.fresh v 0, a'), (.fresh v 1, b'), (.fresh v 2, c'), (.fresh v 3, d')] ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro _ (rfl | rfl | rfl | rfl) _ (rfl | rfl | rfl | rfl) <;> exact fun same => distinct (Issue.fresh.inj same).1

/-! ## The plain User Task -/

/-- The begin a token on `flow` makes. -/
abbrev request (element : ElementId) (scope : ScopeOccurrenceId) (flow : FlowId) : BeginRequest :=
  { element, scope, incoming := some flow }

/-- No record stands under a key the unit `unit` has yet to issue. -/
theorem unissued_occurrence {program : Program} {s : State} (formed : WellFormed program s) (idle : s.issuing = .ofRoot .seed)
    {unit : UnitKey} (fresh : s.transitions.contains unit = false) (unseeded : unit ≠ .ofRoot .seed)
    (scope : ScopeOccurrenceId) (element : ElementId) (index : Nat) :
    s.occurrenceMap[(⟨scope, element, .fresh unit index⟩ : OccurrenceId)]? = none := by
  cases found : s.occurrenceMap[(⟨scope, element, .fresh unit index⟩ : OccurrenceId)]? with
  | none => rfl
  | some occurrence =>
    have keyed := formed.distinct.occurrencesKeyed _ _ found
    have tabled := (formed.issued.occurrences occurrence (mem_occurrenceList.mpr ⟨_, found⟩)).2.2.2 unit index (by rw [keyed])
    rcases formed.issuer.ran unit index _ tabled with ran | same
    · rw [fresh] at ran; cases ran
    · exact absurd (same.trans idle) unseeded

theorem unissued_item {program : Program} {s : State} (formed : WellFormed program s) (idle : s.issuing = .ofRoot .seed)
    {unit : UnitKey} (fresh : s.transitions.contains unit = false) (unseeded : unit ≠ .ofRoot .seed)
    (host : OccurrenceId) (kind : ItemRole) (index : Nat) :
    s.openItems[(⟨host, kind, .fresh unit index⟩ : ItemKey)]? = none := by
  cases found : s.openItems[(⟨host, kind, .fresh unit index⟩ : ItemKey)]? with
  | none => rfl
  | some item =>
    have keyed := formed.distinct.items _ _ found
    have tabled := (formed.issued.items item (mem_itemList.mpr ⟨_, found⟩)).2.2 unit index (by rw [keyed])
    rcases formed.issuer.ran unit index _ tabled with ran | same
    · rw [fresh] at ran; cases ran
    · exact absurd (same.trans idle) unseeded

/-- An occurrence that leaves by its flows is published where it begins. -/
theorem home?_flow : Continuation.flow.home? = none := by rfl

/-- A key no unit has issued owns no scope occurrence. -/
theorem unowned {program : Program} {s : State} (formed : WellFormed program s) {id : OccurrenceId}
    (absent : s.occurrenceMap[id]? = none) : s.ownedBy id = [] := by
  rw [ownedBy_eq formed.owners, List.filter_eq_nil_iff]
  intro entry member named
  exact ownerless formed absent entry member (by simpa using named)

/-- An occurrence just begun under such a key has no frame: it reads where it stands. -/
theorem begun_frameless {program : Program} {s t : State} (formed : WellFormed program s) {id : OccurrenceId} {σ : ScopeOccurrenceId}
    (absent : s.occurrenceMap[id]? = none) (owners : t.owners = s.owners) (scopes : t.scopeMap = s.scopeMap) : t.ownScope id σ = σ := by
  have none_ : t.ownedBy id = [] := by rw [← unowned formed absent]; simp [State.ownedBy, owners, scopes]
  simp [State.ownScope, State.localScope?, none_]

/-- The unit of the closure that takes the token queued under `unit` and moves it, its reach reports emptied. -/
def tokenUnit (hooks : Hooks) (ctx : Ctx) (unit : UnitKey) (token : Token) (s : State) : Outcome :=
  (moveToken hooks ctx unit token (s.takeToken unit)).map ({ · with reporting := [] })

end Kernel.Proofs.Concurrency.Equal
