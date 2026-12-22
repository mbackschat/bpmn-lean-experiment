module

public import Kernel.Proofs.Concurrency.EqualRead
public import Kernel.Proofs.Concurrency.EqualClimb
public import Kernel.Proofs.Concurrency.EqualWrite
public import Kernel.Proofs.Concurrency.EqualAt
public import Kernel.Proofs.Concurrency.EqualUnit
public import Kernel.Laws.Subscriptions
public import Kernel.Laws.Registry
import all Kernel.State
import all Kernel.State.Busy
import all Kernel.State.Items
import all Kernel.State.Tree
import all Init.Data.List.Sort.Basic
import all Kernel.State.Summarized
import all Kernel.Feature.Subscriptions.Conditions

/-! Scratch (K5b F1, from `spikes/k5b-q3/Offer.lean` at 996d0b01): the Q3 offer footprint with one change, the edge
evaluation's item write gated on `Unchanged` (an evaluation that records the value the item already holds writes nothing).
Q3's text follows: the `written` clause's locality half filled for the registered offer
(`Feature.Subscriptions.offerWrites`), in Subscriptions' own vocabulary: what one write's offer reads of the state and the
evaluator (`Laws.Hooks.Declared`, which `Laws.Data.evaluate_reads` discharges for the registered evaluator). -/

namespace K5bF1.Offer

open Kernel Kernel.Laws.State Kernel.Proofs.Concurrency.Equal Kernel.Feature.Subscriptions
open Kernel.Laws.Hooks (Declared)

/-! ## The predicate: the evaluator frame law suffices -/

/-- **A Conditional's predicate reads the names its condition declares at its home scope, and the clock**: through
`Declared`, the evaluator frame law (`Laws.Data.evaluate_reads` for the registered evaluator). -/
theorem predicateHolds_reads {ctx : Ctx} (declared : Declared ctx) {scope : ScopeOccurrenceId} {condition : Expression} {s s' : State}
    (agree : ∀ c, EvalAt scope (expressionReads condition) c → c.Agree s s') :
    predicateHolds ctx s' scope condition = predicateHolds ctx s scope condition := by
  obtain ⟨variables, context, alike⟩ := evalContext_sameAt (program := ctx.program) agree
  unfold predicateHolds
  rw [context, declared.expression alike]

/-! ## Where an item's condition reads from -/

/-- What an item's home scope reads: its owner's entry of the owner index and the scope occurrences listed there. -/
inductive HomeReads (s : State) (item : OpenItem) : Cell → Prop where
  | owners : HomeReads s item (.owners (homeOwner item))
  | scope {k} : k ∈ (s.owners.getD (homeOwner item) ∅).keys → HomeReads s item (.scope k)

theorem homeScope_seen {s s' : State} {item : OpenItem} (agree : ∀ c, HomeReads s item c → c.Agree s s') :
    homeScope s' item = homeScope s item := by
  have index := agree _ .owners
  simp only [Cell.Agree] at index
  have inner : s'.owners.getD (homeOwner item) ∅ = s.owners.getD (homeOwner item) ∅ := by
    simp only [Std.ExtTreeMap.getD_eq_getD_getElem?, index]
  have owned : s'.ownedBy (homeOwner item) = s.ownedBy (homeOwner item) := by
    simp only [State.ownedBy, ownedIn, inner]
    refine filterMap_same _ fun k inside => ?_
    have := agree _ (.scope inside)
    simp only [Cell.Agree] at this
    rw [this]
  simp only [homeScope, State.ownScope, State.localScope?, owned]

/-! ## How deep an item sits -/

theorem depthGo_step {s : State} : ∀ (fuel : Nat) (x : ScopeOccurrenceId) (behind : List ScopeOccurrenceId) (levels : Nat),
    behind.Nodup → (∀ y ∈ behind, y ∈ s.scopeMap ∧ x.segments.length < y.segments.length) → s.scopeMap.size ≤ fuel + behind.length →
    depth.go s (fuel + 1) x levels = depth.go s fuel x levels
  | 0, x, behind, levels, distinct, standing, enough => by
    cases found : (s.scopeOf? x).bind (·.parent) with
    | none => simp only [depth.go, found]
    | some parent =>
      obtain ⟨stands, -⟩ := climbs_parent found
      have := (List.nodup_cons.mpr ⟨fun inside => absurd (standing x inside).2 (Nat.lt_irrefl _), distinct⟩).length_le_of_subset
        (l₂ := s.scopeMap.keys) fun y inside => by
          rcases List.mem_cons.mp inside with rfl | later
          · exact Std.ExtTreeMap.mem_keys.mpr stands
          · exact Std.ExtTreeMap.mem_keys.mpr (standing y later).1
      rw [Std.ExtTreeMap.length_keys] at this
      simp only [List.length_cons] at this
      omega
  | fuel + 1, x, behind, levels, distinct, standing, enough => by
    cases found : (s.scopeOf? x).bind (·.parent) with
    | none => simp only [depth.go, found]
    | some parent =>
      obtain ⟨stands, segment, longer⟩ := climbs_parent found
      have next := depthGo_step (s := s) fuel parent (x :: behind) (levels + 1)
        (List.nodup_cons.mpr ⟨fun inside => absurd (standing x inside).2 (Nat.lt_irrefl _), distinct⟩)
        (fun y inside => by
          rcases List.mem_cons.mp inside with rfl | later
          · exact ⟨stands, by rw [longer]; simp⟩
          · have := standing y later
            rw [longer] at this
            exact ⟨this.1, by have := this.2; simp only [List.length_cons] at this; omega⟩)
        (by simp only [List.length_cons]; omega)
      rw [depth.go.eq_def, depth.go.eq_def (fuel := fuel + 1)]
      simp only [found]
      exact next

theorem depthGo_enough (s : State) (x : ScopeOccurrenceId) (levels more : Nat) :
    depth.go s (s.scopeMap.size + more) x levels = depth.go s s.scopeMap.size x levels := by
  induction more with
  | zero => rfl
  | succ more ih =>
    rw [← ih, ← Nat.add_assoc]
    exact depthGo_step _ x [] levels .nil (fun _ h => (nomatch h)) (by simp only [List.length_nil]; omega)

/-- **An item's depth reads the scope occurrences above its scope**, and no count of the others. -/
theorem depth_seen {s s' : State} {item : OpenItem} (agree : ∀ y, Above item.scope y → (Cell.scope y).Agree s s') :
    depth s' item = depth s item := by
  have walk : ∀ fuel y levels, Above item.scope y → depth.go s' fuel y levels = depth.go s fuel y levels := by
    intro fuel
    induction fuel with
    | zero => intro y levels _; cases s'.scopeOf? y <;> cases s.scopeOf? y <;> rfl
    | succ fuel ih =>
      intro y levels above
      have same : s'.scopeOf? y = s.scopeOf? y := by
        have := agree y above
        simp only [Cell.Agree] at this
        simp only [State.scopeOf?, this]
      cases found : (s.scopeOf? y).bind (·.parent) with
      | none => simp only [depth.go, same, found]
      | some parent =>
        obtain ⟨_, segment, longer⟩ := climbs_parent found
        rw [depth.go.eq_def, depth.go.eq_def (state := s)]
        simp only [same, found]
        exact ih parent (levels + 1) (List.IsSuffix.trans ⟨[segment], by simp [longer]⟩ above)
  unfold depth
  rw [← depthGo_enough s' item.scope _ s.scopeMap.size, ← depthGo_enough s item.scope _ s'.scopeMap.size, Nat.add_comm s.scopeMap.size,
    walk _ _ _ (List.suffix_refl _)]

/-! ## The candidates one write is offered to -/

/-- The items a write of `write` may be offered to, as far as the item itself says: a Conditional whose filters pass it. -/
def passing (ctx : Ctx) (write : WriteEvent) (item : OpenItem) : Bool :=
  (itemCondition? ctx item).any (passes · write)

/-- What finding the candidates reads: the scan of the passing items, and for each, where its condition reads from and
the scope occurrences above that and above its own scope. -/
inductive CandidateReads (ctx : Ctx) (write : WriteEvent) (s : State) : Cell → Prop where
  | scan : CandidateReads ctx write s (.itemsWhere (passing ctx write))
  | home {key : ItemKey} {item c} : s.openItems[key]? = some item → passing ctx write item = true → HomeReads s item c →
      CandidateReads ctx write s c
  | above {key : ItemKey} {item y} : s.openItems[key]? = some item → passing ctx write item = true → Above (homeScope s item) y →
      CandidateReads ctx write s (.scope y)
  | deep {key : ItemKey} {item y} : s.openItems[key]? = some item → passing ctx write item = true → Above item.scope y →
      CandidateReads ctx write s (.scope y)

theorem itemList_filter (m : OpenItems) (p : OpenItem → Bool) :
    itemList (m.filter fun _ item => p item) = (itemList m).filter p := by
  simp only [itemList, Std.ExtTreeMap.toList_filter, List.filter_map]; rfl

theorem offer_passing {ctx : Ctx} {s : State} {write : WriteEvent} {item : OpenItem} (unpassed : passing ctx write item = false) :
    offer ctx s write item = none := by
  unfold offer
  unfold passing at unpassed
  cases c : itemCondition? ctx item with
  | none => rfl
  | some trigger =>
    rw [c] at unpassed
    simp only [Option.any_some] at unpassed
    simp [unpassed]

theorem offer_seen {ctx : Ctx} {s s' : State} {write : WriteEvent} {item : OpenItem}
    (home : ∀ c, HomeReads s item c → c.Agree s s') (above : ∀ y, Above (homeScope s item) y → (Cell.scope y).Agree s s') :
    offer ctx s' write item = offer ctx s write item := by
  unfold offer
  rw [homeScope_seen home, inSubtree_seen above]

/-- **The candidates of one write read `CandidateReads`**, from two well-formed states: the element index the kernel reads
them off agrees with the items (`Laws.Subscriptions.offered_eq`, which needs `WellFormed`'s compactness). -/
theorem writeCandidates_seen {program : Program} {ctx : Ctx} {write : WriteEvent} {s s' : State} (formed : WellFormed program s)
    (formed' : WellFormed program s') (agree : ∀ c, CandidateReads ctx write s c → c.Agree s s') :
    writeCandidates ctx s' write = writeCandidates ctx s write := by
  rw [Laws.Subscriptions.offered_eq ctx formed, Laws.Subscriptions.offered_eq ctx formed']
  have only : ∀ (t : State) (m : OpenItems), (itemList m).filterMap (offer ctx t write) =
      (itemList (m.filter fun _ item => passing ctx write item)).filterMap (offer ctx t write) := by
    intro t m
    rw [itemList_filter, List.filterMap_filter]
    refine filterMap_same _ fun item _ => ?_
    cases p : passing ctx write item
    · simp [offer_passing p]
    · simp
  have scan := agree _ .scan
  simp only [Cell.Agree] at scan
  rw [only s', only s, scan]
  refine filterMap_same _ fun item inside => ?_
  rw [itemList_filter] at inside
  obtain ⟨listed, p⟩ := List.mem_filter.mp inside
  obtain ⟨key, found⟩ := mem_itemList.mp listed
  exact offer_seen (fun c home => agree c (.home found p home)) fun y above => agree _ (.above found p above)

/-! ## Composition from one state, the later footprint read off the run -/

/-- The footprint `G` gives the state and result `f` leaves from `s`. -/
def after {α : Type} (f : State → Except Failure (State × α)) (G : α → State → Kernel.Proofs.Concurrency.Equal.Footprint) (s : State) : Kernel.Proofs.Concurrency.Equal.Footprint :=
  match f s with
  | .ok (t, a) => G a t
  | .error _ => ⟨fun _ => False, fun _ => False⟩

theorem LocalAt.bind' {α β : Type} {Holds Then : State → Prop} {f : State → Except Failure (State × α)}
    {g : α → State → Except Failure (State × β)} {F : Kernel.Proofs.Concurrency.Equal.Footprint} {G : α → State → Kernel.Proofs.Concurrency.Equal.Footprint} {s : State}
    (localF : LocalAt Holds f F s) (holds : Holds s) (localG : ∀ t a, f s = .ok (t, a) → LocalAt Then (g a) (G a t) t)
    (keeps : ∀ s' t a, Holds s' → (∀ c, F.reads c → c.Agree s s') → f s' = .ok (t, a) → Then t) :
    LocalAt Holds (andThen f g) (F.seq (after f G s)) s :=
  localF.bind holds (fun t a ran => by unfold after; rw [ran]; exact localG t a ran) keeps

/-! ## One item's evaluation -/

/-- The kind an edge evaluation records for `item`, read `value`. -/
def recorded (detail : ConditionalWaitDetail) (value : Bool) : OpenKind := .conditional { detail with lastValue := some value }

/-- What evaluating `item` reads: where its condition reads from, the names it declares there and the clock; under
`edge` also the item's own entry, which it records the value in. -/
inductive EvalReads (ctx : Ctx) (item : OpenItem) (trigger : ConditionTrigger) (s : State) : Cell → Prop where
  | home {c} : HomeReads s item c → EvalReads ctx item trigger s c
  | eval {c} : EvalAt (homeScope s item) (expressionReads trigger.condition) c → EvalReads ctx item trigger s c
  | own : ctx.program.options.conditionalRetrigger = .edge → EvalReads ctx item trigger s (.item item.id)

/-- **An edge evaluation of `item` at `s` records what its entry holds already**: the stored entry's kind is the
offered item's detail with the value the predicate reads now. The F1 gate: Subscriptions-owned, read off the state. -/
def Unchanged (ctx : Ctx) (item : OpenItem) (trigger : ConditionTrigger) (s : State) : Prop :=
  ∀ stored, s.openItems[item.id]? = some stored → ∃ detail v, item.kind.view.conditional = some detail ∧
    predicateHolds ctx s (homeScope s item) trigger.condition = .ok v ∧ stored.kind = recorded detail v

/-- What it writes under `edge` unless the evaluation is `Unchanged`: the item's entry, and every scan the entry before or
after satisfies. -/
inductive EvalWrites (ctx : Ctx) (item : OpenItem) (trigger : ConditionTrigger) (s : State) : Cell → Prop where
  | own : ctx.program.options.conditionalRetrigger = .edge → ¬ Unchanged ctx item trigger s → EvalWrites ctx item trigger s (.item item.id)
  | scan {p detail} : ctx.program.options.conditionalRetrigger = .edge → ¬ Unchanged ctx item trigger s → item.kind.view.conditional = some detail →
      ((s.openItems[item.id]?).any p ∨ ∃ value, (s.openItems[item.id]?).any fun stored => p { stored with kind := recorded detail value }) →
      EvalWrites ctx item trigger s (.itemsWhere p)

/-- A rekind to the kind every stored entry at `id` holds already leaves the items as they were. -/
theorem rekind_fixed {s : State} {id : ItemKey} {kind : OpenKind}
    (fixed : ∀ stored, s.openItems[id]? = some stored → stored.kind = kind) :
    (s.rekindItem id kind).openItems = s.openItems := by
  refine Std.ExtTreeMap.ext_getElem? fun k => ?_
  simp only [State.rekindItem, Std.ExtTreeMap.getElem?_modify]
  split
  · rename_i same
    obtain rfl := Std.LawfulEqCmp.eq_of_compare same
    cases found : s.openItems[id]? with
    | none => rfl
    | some stored => simp only [Option.map_some, Option.some.injEq]; rw [← fixed stored found]
  · rfl

/-- A rekind of `id` to `kind`, in two states that hold one entry at `id`, keeps every scan they agreed on. -/
theorem rekind_scan {s s' : State} {id : ItemKey} {kind : OpenKind} {p : OpenItem → Bool}
    (own : s'.openItems[id]? = s.openItems[id]?) (scan : (s'.openItems.filter fun _ item => p item) = s.openItems.filter fun _ item => p item) :
    ((s'.rekindItem id kind).openItems.filter fun _ item => p item) = (s.rekindItem id kind).openItems.filter fun _ item => p item := by
  refine Std.ExtTreeMap.ext_getElem? fun k => ?_
  have at_ := congrArg (·[k]?) scan
  simp only [Std.ExtTreeMap.getElem?_filter'] at at_
  simp only [State.rekindItem, Std.ExtTreeMap.getElem?_filter', Std.ExtTreeMap.getElem?_modify]
  split
  · rename_i same
    rw [Std.LawfulEqCmp.eq_of_compare same] at own ⊢
    rw [own]
  · exact at_

/-- A rekind leaves a scan neither the entry before nor after satisfies. -/
theorem rekind_unscanned {s : State} {id : ItemKey} {kind : OpenKind} {p : OpenItem → Bool}
    (before : (s.openItems[id]?).any p = false) (after : (s.openItems[id]?).any (fun stored => p { stored with kind }) = false) :
    ((s.rekindItem id kind).openItems.filter fun _ item => p item) = s.openItems.filter fun _ item => p item := by
  refine Std.ExtTreeMap.ext_getElem? fun k => ?_
  simp only [State.rekindItem, Std.ExtTreeMap.getElem?_filter', Std.ExtTreeMap.getElem?_modify]
  split
  · rename_i same
    obtain rfl := Std.LawfulEqCmp.eq_of_compare same
    cases found : s.openItems[id]? with
    | none => rfl
    | some stored =>
      rw [found] at before after
      simp only [Option.any_some] at before after
      simp [Option.filter, before, after]
  · rfl

theorem rekind_cell {s : State} {id : ItemKey} {kind : OpenKind} {c : Cell} (notItem : ∀ k, c ≠ .item k) (notScan : ¬ c.Scan) :
    c.Agree s (s.rekindItem id kind) := by
  cases c <;> first | rfl | exact absurd rfl (notItem _) | exact (notScan trivial).elim

theorem rekind_item {s : State} {id k : ItemKey} {kind : OpenKind} (other : id ≠ k) :
    (Cell.item k).Agree s (s.rekindItem id kind) := by
  simp only [Cell.Agree, State.rekindItem, Std.ExtTreeMap.getElem?_modify]
  split
  · rename_i same; exact absurd (Std.LawfulEqCmp.eq_of_compare same) other
  · rfl

/-- **One item's evaluation is local**, in either retrigger mode, from any state. -/
theorem evaluateItem_local {ctx : Ctx} (declared : Declared ctx) (item : OpenItem) (trigger : ConditionTrigger) {Holds : State → Prop}
    (s : State) :
    LocalAt Holds (evaluateItem ctx item trigger) ⟨EvalReads ctx item trigger s, EvalWrites ctx item trigger s⟩ s := by
  intro s' _ agree t a ran
  have home := homeScope_seen (s := s) (s' := s') fun c h => agree c (.home h)
  have value := predicateHolds_reads (s := s) (s' := s') declared (scope := homeScope s item) (condition := trigger.condition)
    fun c h => agree c (.eval h)
  unfold evaluateItem at ran ⊢
  cases conditional : item.kind.view.conditional with
  | none =>
    simp only [conditional] at ran ⊢
    cases ran
    refine ⟨s', rfl, fun c => ⟨fun w _ => ?_, fun _ => ⟨.refl c _, .refl c _⟩⟩⟩
    cases w with
    | own mode _ => exact agree _ (.own mode)
    | scan _ _ some _ => rw [conditional] at some; cases some
  | some detail =>
    simp only [conditional, bind, Except.bind] at ran ⊢
    rw [home, value]
    cases holds : predicateHolds ctx s (homeScope s item) trigger.condition with
    | error e => rw [holds] at ran; cases ran
    | ok v =>
      rw [holds] at ran
      dsimp only at ran ⊢
      cases mode : ctx.program.options.conditionalRetrigger with
      | eachWrite =>
        rw [mode] at ran; cases ran
        refine ⟨s', rfl, fun c => ⟨fun w => ?_, fun _ => ⟨.refl c _, .refl c _⟩⟩⟩
        cases w with
        | own edge => rw [mode] at edge; cases edge
        | scan edge => rw [mode] at edge; cases edge
      | edge =>
        rw [mode] at ran; cases ran
        by_cases unchanged : Unchanged ctx item trigger s
        · -- The F1 case: both runs record what their entries hold, so neither changes an item or a scan.
          have own := agree _ (.own mode)
          simp only [Cell.Agree] at own
          have fixed : ∀ stored, s.openItems[item.id]? = some stored → stored.kind = recorded detail v := by
            intro stored found
            obtain ⟨detail', v', some', holds', kind'⟩ := unchanged stored found
            rw [conditional] at some'; cases some'
            rw [holds] at holds'; cases holds'
            exact kind'
          have fixed' : ∀ stored, s'.openItems[item.id]? = some stored → stored.kind = recorded detail v :=
            fun stored found => fixed stored (own ▸ found)
          have same := rekind_fixed (kind := recorded detail v) fixed
          have same' := rekind_fixed (kind := recorded detail v) fixed'
          refine ⟨_, rfl, fun c => ⟨fun w => ?_, fun _ => ⟨?_, ?_⟩⟩⟩
          · cases w with
            | own _ ch => exact absurd unchanged ch
            | scan _ ch _ _ => exact absurd unchanged ch
          · cases c with
            | item k => exact congrArg (fun m => m[k]?) same
            | itemsWhere p => exact congrArg (fun m => m.filter fun _ item => p item) same
            | _ => rfl
          · cases c with
            | item k => exact congrArg (fun m => m[k]?) same'
            | itemsWhere p => exact congrArg (fun m => m.filter fun _ item => p item) same'
            | _ => rfl
        refine ⟨_, rfl, fun c => ⟨fun w scanned => ?_, fun unwritten => ?_⟩⟩
        · have own := agree _ (.own mode)
          simp only [Cell.Agree] at own
          cases w with
          | own _ _ => simp only [Cell.Agree, State.rekindItem, Std.ExtTreeMap.getElem?_modify_self, own]
          | scan _ _ _ _ => exact rekind_scan own (scanned trivial)
        · refine ⟨?_, ?_⟩
          · cases c with
            | item k =>
              by_cases same : item.id = k
              · subst same; exact absurd (.own mode unchanged) unwritten
              · exact rekind_item same
            | itemsWhere p =>
              have before : (s.openItems[item.id]?).any p = false := by
                cases h : (s.openItems[item.id]?).any p
                · rfl
                · exact absurd (.scan mode unchanged conditional (.inl h)) unwritten
              have after : (s.openItems[item.id]?).any (fun stored => p { stored with kind := recorded detail v }) = false := by
                cases h : (s.openItems[item.id]?).any (fun stored => p { stored with kind := recorded detail v })
                · rfl
                · exact absurd (.scan mode unchanged conditional (.inr ⟨v, h⟩)) unwritten
              simp only [Cell.Agree]
              exact rekind_unscanned before after
            | _ => rfl
          · have own := agree _ (.own mode)
            simp only [Cell.Agree] at own
            cases c with
            | item k =>
              by_cases same : item.id = k
              · subst same; exact absurd (.own mode unchanged) unwritten
              · exact rekind_item same
            | itemsWhere p =>
              have before : (s'.openItems[item.id]?).any p = false := by
                rw [own]
                cases h : (s.openItems[item.id]?).any p
                · rfl
                · exact absurd (.scan mode unchanged conditional (.inl h)) unwritten
              have after : (s'.openItems[item.id]?).any (fun stored => p { stored with kind := recorded detail v }) = false := by
                rw [own]
                cases h : (s.openItems[item.id]?).any (fun stored => p { stored with kind := recorded detail v })
                · rfl
                · exact absurd (.scan mode unchanged conditional (.inr ⟨v, h⟩)) unwritten
              simp only [Cell.Agree]
              exact rekind_unscanned before after
            | _ => rfl

/-! ## A sort whose order agrees on its members -/

theorem merge_congr {α : Type} {le le' : α → α → Bool} : ∀ (xs ys : List α),
    (∀ a ∈ xs ++ ys, ∀ b ∈ xs ++ ys, le a b = le' a b) → List.merge xs ys le = List.merge xs ys le'
  | [], ys, _ => by simp
  | x :: xs, [], _ => by simp
  | x :: xs, y :: ys, same => by
    have here : le x y = le' x y := same x (by simp) y (by simp)
    have left : ∀ a, a ∈ xs ++ y :: ys → a ∈ x :: xs ++ y :: ys := fun a inside => List.mem_cons_of_mem x inside
    have right : ∀ a, a ∈ x :: xs ++ ys → a ∈ x :: xs ++ y :: ys := fun a inside => by
      rcases List.mem_append.mp inside with l | r
      · exact List.mem_append_left _ l
      · exact List.mem_append_right _ (List.mem_cons_of_mem y r)
    rw [List.cons_merge_cons, List.cons_merge_cons, here]
    split
    · rw [merge_congr xs (y :: ys) fun a inside b inside' => same a (left a inside) b (left b inside')]
    · rw [merge_congr (x :: xs) ys fun a inside b inside' => same a (right a inside) b (right b inside')]
termination_by xs ys => xs.length + ys.length

open List.MergeSort.Internal in
theorem mergeSort_congr {α : Type} {le le' : α → α → Bool} : ∀ (l : List α),
    (∀ a ∈ l, ∀ b ∈ l, le a b = le' a b) → l.mergeSort le = l.mergeSort le'
  | [], _ => by simp
  | [a], _ => by simp
  | a :: b :: xs, same => by
    have : (splitInTwo ⟨a :: b :: xs, rfl⟩).1.1.length < xs.length + 1 + 1 := by simp [List.MergeSort.Internal.splitInTwo_fst]; omega
    have : (splitInTwo ⟨a :: b :: xs, rfl⟩).2.1.length < xs.length + 1 + 1 := by simp [List.MergeSort.Internal.splitInTwo_snd]; omega
    have whole := List.MergeSort.Internal.splitInTwo_fst_append_splitInTwo_snd (⟨a :: b :: xs, rfl⟩ : { l : List α // l.length = xs.length + 2 })
    have inFirst : ∀ c ∈ (splitInTwo (⟨a :: b :: xs, rfl⟩ : { l : List α // l.length = xs.length + 2 })).1.1, c ∈ a :: b :: xs :=
      fun c inside => by have m := List.mem_append_left (splitInTwo (⟨a :: b :: xs, rfl⟩ : { l : List α // l.length = xs.length + 2 })).2.1 inside; rw [whole] at m; exact m
    have inSecond : ∀ c ∈ (splitInTwo (⟨a :: b :: xs, rfl⟩ : { l : List α // l.length = xs.length + 2 })).2.1, c ∈ a :: b :: xs :=
      fun c inside => by have m := List.mem_append_right (splitInTwo (⟨a :: b :: xs, rfl⟩ : { l : List α // l.length = xs.length + 2 })).1.1 inside; rw [whole] at m; exact m
    unfold List.mergeSort
    dsimp only
    rw [mergeSort_congr _ fun c inside d inside' => same c (inFirst c inside) d (inFirst d inside'),
      mergeSort_congr _ fun c inside d inside' => same c (inSecond c inside) d (inSecond d inside')]
    refine merge_congr _ _ fun c inside d inside' => same c ?_ d ?_
    · rcases List.mem_append.mp inside with l | r
      · exact inFirst c (List.mem_mergeSort.mp l)
      · exact inSecond c (List.mem_mergeSort.mp r)
    · rcases List.mem_append.mp inside' with l | r
      · exact inFirst d (List.mem_mergeSort.mp l)
      · exact inSecond d (List.mem_mergeSort.mp r)
termination_by l => l.length

/-! ## One write's offer -/

abbrev Foot := Kernel.Proofs.Concurrency.Equal.Footprint

def nothing : Foot := ⟨fun _ => False, fun _ => False⟩

theorem LocalAt.select {α β : Type} {Holds : State → Prop} {sel : State → β} {g : β → State → Except Failure (State × α)}
    {F : Foot} {R : Cell → Prop} {s : State} (localG : LocalAt Holds (g (sel s)) F s)
    (seen : ∀ s', Holds s' → (∀ c, R c → c.Agree s s') → sel s' = sel s) :
    LocalAt Holds (fun s => g (sel s) s) ⟨fun c => R c ∨ F.reads c, F.writes⟩ s := by
  intro s' holds agree t a ran
  dsimp only at ran ⊢
  rw [seen s' holds fun c r => agree c (.inl r)]
  exact localG s' holds (fun c r => agree c (.inr r)) t a ran

/-- Each item of `l`, evaluated in order from the state the one before leaves; answers those that fire after `fired`. -/
def chain (ctx : Ctx) (fired : List OpenItem) : List (OpenItem × ConditionTrigger) → State → Except Failure (State × List OpenItem)
  | [] => fun s => .ok (s, fired)
  | (item, trigger) :: rest => andThen (evaluateItem ctx item trigger) fun fires => chain ctx (if fires then fired ++ [item] else fired) rest

def chainCells (ctx : Ctx) (fired : List OpenItem) : List (OpenItem × ConditionTrigger) → State → Foot
  | [], _ => nothing
  | (item, trigger) :: rest, s => (⟨EvalReads ctx item trigger s, EvalWrites ctx item trigger s⟩ : Foot).seq
      (after (evaluateItem ctx item trigger) (fun fires t => chainCells ctx (if fires then fired ++ [item] else fired) rest t) s)

theorem chain_eq (ctx : Ctx) : ∀ (l : List (OpenItem × ConditionTrigger)) (s : State) (fired : List OpenItem),
    l.foldlM (m := Except Failure) (fun (state, fired) (item, trigger) => do
      let (state, fires) ← evaluateItem ctx item trigger state
      pure (state, if fires then fired ++ [item] else fired)) (s, fired) = chain ctx fired l s
  | [], s, fired => rfl
  | (item, trigger) :: rest, s, fired => by
    simp only [List.foldlM_cons, chain, andThen, bind, Except.bind]
    cases evaluateItem ctx item trigger s with
    | error e => rfl
    | ok r => obtain ⟨t, fires⟩ := r; exact chain_eq ctx rest t _

theorem chain_local {ctx : Ctx} (declared : Declared ctx) :
    ∀ (l : List (OpenItem × ConditionTrigger)) (fired : List OpenItem) (s : State),
      LocalAt (fun _ => True) (chain ctx fired l) (chainCells ctx fired l s) s
  | [], fired, s => by
    intro s' _ _ t a ran
    simp only [chain] at ran ⊢
    cases ran
    exact ⟨s', rfl, fun c => ⟨False.elim, fun _ => ⟨.refl c _, .refl c _⟩⟩⟩
  | (item, trigger) :: rest, fired, s => by
    simp only [chain, chainCells]
    exact LocalAt.bind' (evaluateItem_local declared item trigger s) trivial (fun t fires _ => chain_local declared rest _ t)
      fun _ _ _ _ _ _ => trivial

/-- The offered items of `write` in the order they are evaluated. -/
def ordered (skip : OpenItem → Bool) (ctx : Ctx) (write : WriteEvent) (s : State) : List (OpenItem × ConditionTrigger) :=
  ((writeCandidates ctx s write).filter fun offer => !skip offer.1).mergeSort fun (left, _) (right, _) =>
    depth s left < depth s right || (depth s left == depth s right && ctx.positionLe left.position right.position)

/-- What ordering reads: the candidates and each candidate's chain of scope occurrences. -/
inductive OrderReads (ctx : Ctx) (write : WriteEvent) (s : State) : Cell → Prop where
  | candidates {c} : CandidateReads ctx write s c → OrderReads ctx write s c
  | depth {offer y} : offer ∈ writeCandidates ctx s write → Above offer.1.scope y → OrderReads ctx write s (.scope y)

theorem ordered_seen {program : Program} {skip : OpenItem → Bool} {ctx : Ctx} {write : WriteEvent} {s s' : State}
    (formed : WellFormed program s) (formed' : WellFormed program s') (agree : ∀ c, OrderReads ctx write s c → c.Agree s s') :
    ordered skip ctx write s' = ordered skip ctx write s := by
  unfold ordered
  rw [writeCandidates_seen formed formed' fun c r => agree c (.candidates r)]
  apply mergeSort_congr
  intro a ina b inb
  obtain ⟨l, lt⟩ := a
  obtain ⟨r, rt⟩ := b
  have dl := depth_seen (s := s) (s' := s') (item := l) fun y above => agree _ (.depth (List.mem_filter.mp ina).1 above)
  have dr := depth_seen (s := s) (s' := s') (item := r) fun y above => agree _ (.depth (List.mem_filter.mp inb).1 above)
  simp only [dl, dr]

/-- The contests `fired` resolves to after `earlier`, read at the state the evaluations left. -/
def contested (ctx : Ctx) (earlier fired : List OpenItem) (t : State) :
    Except Failure (State × (List OpenItem × List DroppedFact)) :=
  match resolveContests ctx t earlier fired with
  | .error e => .error e
  | .ok r => .ok (t, r)

/-- What resolving contests reads is `R earlier fired t`: the Subscriptions-owned fill this spike leaves as a premise. -/
def ContestsSeen (ctx : Ctx) (R : List OpenItem → List OpenItem → State → Cell → Prop) : Prop :=
  ∀ earlier fired t t', (∀ c, R earlier fired t c → c.Agree t t') → resolveContests ctx t' earlier fired = resolveContests ctx t earlier fired

theorem contested_local {ctx : Ctx} {R : List OpenItem → List OpenItem → State → Cell → Prop} (contests : ContestsSeen ctx R)
    (earlier fired : List OpenItem) (t : State) :
    LocalAt (fun _ => True) (contested ctx earlier fired) ⟨R earlier fired t, fun _ => False⟩ t := by
  intro t' _ agree u r ran
  unfold contested at ran ⊢
  rw [contests earlier fired t t' agree]
  cases h : resolveContests ctx t earlier fired with
  | error e => rw [h] at ran; cases ran
  | ok r' =>
    rw [h] at ran; cases ran
    exact ⟨t', rfl, fun c => ⟨False.elim, fun _ => ⟨.refl c _, .refl c _⟩⟩⟩

theorem fireAll_eq (w : Option WriteEvent) (items : List OpenItem) (s : State) :
    fireAll w items s = { s with batchSignals := s.batchSignals ++ items.map fun item => Signal.fire item.id (.condition w) } := by
  unfold fireAll
  induction items generalizing s with
  | nil => simp
  | cons item rest ih => rw [List.foldl_cons, ih]; simp [State.signal]

/-- The firings queued and the dropped facts drafted. -/
def finish (write : WriteEvent) (earlier : List OpenItem) (r : List OpenItem × List DroppedFact) (t : State) :
    Except Failure (State × List OpenItem) :=
  .ok (fireAll (some write) r.1 (t.recordDropped r.2), earlier ++ r.1)

def runningCells : Foot := ⟨(· = .running), (· = .running)⟩

theorem finish_local (write : WriteEvent) (earlier : List OpenItem) (r : List OpenItem × List DroppedFact) (t : State) :
    LocalAt (fun _ => True) (finish write earlier r) runningCells t := by
  intro t' _ agree u b ran
  unfold finish at ran ⊢
  cases ran
  have running := agree _ rfl
  refine ⟨_, rfl, fun c => ⟨fun w _ => ?_, fun nw => ⟨?_, ?_⟩⟩⟩
  · cases w
    simp only [Cell.Agree, runningOf, Prod.mk.injEq] at running ⊢
    simp only [fireAll_eq, State.recordDropped]
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := running
    simp only [h1, h2, h3, h4, h5, h6, h7, and_self]
  · cases c <;> first | exact absurd rfl nw | simp [Cell.Agree, runningOf, fireAll_eq, State.recordDropped]
  · cases c <;> first | exact absurd rfl nw | simp [Cell.Agree, runningOf, fireAll_eq, State.recordDropped]

/-- One write's offer after `earlier` fired. -/
def offerStep (skip : OpenItem → Bool) (ctx : Ctx) (earlier : List OpenItem) (write : WriteEvent) :
    State → Except Failure (State × List OpenItem) :=
  andThen (fun s => chain ctx [] (ordered skip ctx write s) s) fun fired =>
    andThen (contested ctx earlier fired) (finish write earlier)

def stepCells (skip : OpenItem → Bool) (ctx : Ctx) (R : List OpenItem → List OpenItem → State → Cell → Prop)
    (earlier : List OpenItem) (write : WriteEvent) (s : State) : Foot :=
  (⟨fun c => OrderReads ctx write s c ∨ (chainCells ctx [] (ordered skip ctx write s) s).reads c,
      (chainCells ctx [] (ordered skip ctx write s) s).writes⟩ : Foot).seq
    (after (fun s' => chain ctx [] (ordered skip ctx write s) s')
      (fun fired t => (⟨R earlier fired t, fun _ => False⟩ : Foot).seq (after (contested ctx earlier fired) (fun _ _ => runningCells) t)) s)

/-- **One write's offer is local** from a well-formed state, given what resolving its contests reads. -/
theorem offerStep_local {program : Program} {ctx : Ctx} (declared : Declared ctx) {R : List OpenItem → List OpenItem → State → Cell → Prop}
    (contests : ContestsSeen ctx R) (skip : OpenItem → Bool) (earlier : List OpenItem) (write : WriteEvent) {s : State}
    (formed : WellFormed program s) :
    LocalAt (WellFormed program) (offerStep skip ctx earlier write) (stepCells skip ctx R earlier write s) s := by
  have first : LocalAt (WellFormed program) (fun s => chain ctx [] (ordered skip ctx write s) s)
      ⟨fun c => OrderReads ctx write s c ∨ (chainCells ctx [] (ordered skip ctx write s) s).reads c,
        (chainCells ctx [] (ordered skip ctx write s) s).writes⟩ s :=
    LocalAt.select (sel := ordered skip ctx write) (g := chain ctx [])
      ((chain_local declared _ [] s).weaken fun _ _ => trivial) fun s' formed' agree => ordered_seen formed formed' agree
  have whole := LocalAt.bind' first formed
    (Then := fun _ => True) (g := fun fired => andThen (contested ctx earlier fired) (finish write earlier))
    (G := fun fired t => (⟨R earlier fired t, fun _ => False⟩ : Foot).seq (after (contested ctx earlier fired) (fun _ _ => runningCells) t))
    (fun t fired _ => LocalAt.bind' (contested_local contests earlier fired t) trivial
      (fun u r _ => finish_local write earlier r u) fun _ _ _ _ _ _ => trivial) fun _ _ _ _ _ _ => trivial
  exact whole

/-! ## The offer of every write -/

def offerFold (skip : OpenItem → Bool) (ctx : Ctx) : List WriteEvent → List OpenItem → State → Except Failure (State × List OpenItem)
  | [], earlier => fun s => .ok (s, earlier)
  | w :: ws, earlier => andThen (offerStep skip ctx earlier w) fun earlier' => offerFold skip ctx ws earlier'

def foldCells (skip : OpenItem → Bool) (ctx : Ctx) (R : List OpenItem → List OpenItem → State → Cell → Prop) :
    List WriteEvent → List OpenItem → State → Foot
  | [], _, _ => nothing
  | w :: ws, earlier, s => (stepCells skip ctx R earlier w s).seq
      (after (offerStep skip ctx earlier w) (fun e t => foldCells skip ctx R ws e t) s)

theorem fold_eq (skip : OpenItem → Bool) (ctx : Ctx) : ∀ (ws : List WriteEvent) (s : State) (earlier : List OpenItem),
    ws.foldlM (m := Except Failure) (fun (state, earlier) write => do
      let offered := (writeCandidates ctx state write).filter fun offer => !skip offer.1
      let ordered := offered.mergeSort fun (left, _) (right, _) =>
        depth state left < depth state right || (depth state left == depth state right && ctx.positionLe left.position right.position)
      let (state, fired) ← ordered.foldlM (fun (state, fired) (item, trigger) => do
        let (state, fires) ← evaluateItem ctx item trigger state
        pure (state, if fires then fired ++ [item] else fired)) (state, [])
      let (firings, dropped) ← resolveContests ctx state earlier fired
      pure (fireAll (some write) firings (state.recordDropped dropped), earlier ++ firings)) (s, earlier) =
      offerFold skip ctx ws earlier s
  | [], s, earlier => rfl
  | w :: ws, s, earlier => by
    simp only [List.foldlM_cons, offerFold, offerStep, andThen, ordered, contested, finish]
    rw [chain_eq]
    simp only [bind, Except.bind, pure, Except.pure]
    cases chain ctx [] _ s with
    | error e => rfl
    | ok r =>
      obtain ⟨t, fired⟩ := r
      dsimp only
      cases resolveContests ctx t earlier fired with
      | error e => rfl
      | ok r => obtain ⟨firings, dropped⟩ := r; exact fold_eq skip ctx ws _ _

theorem offerBeside_eq (skip : OpenItem → Bool) (ctx : Ctx) (writes : List WriteEvent) (s : State) :
    offerBeside skip ctx writes s = offerFold skip ctx writes [] s := by
  unfold offerBeside
  exact fold_eq skip ctx writes s []

/-- What one write's offer keeps: the inner step of `Laws.Subscriptions.offerBeside_keeps`, which states it only for the
whole fold. -/
def StepKeeps (program : Program) (skip : OpenItem → Bool) (ctx : Ctx) : Prop :=
  ∀ earlier write s t e, WellFormed program s → offerStep skip ctx earlier write s = .ok (t, e) → WellFormed program t

theorem offerFold_local {program : Program} {ctx : Ctx} (declared : Declared ctx) {R : List OpenItem → List OpenItem → State → Cell → Prop}
    (contests : ContestsSeen ctx R) {skip : OpenItem → Bool} (keeps : StepKeeps program skip ctx) :
    ∀ (ws : List WriteEvent) (earlier : List OpenItem) (s : State), WellFormed program s →
      LocalAt (WellFormed program) (offerFold skip ctx ws earlier) (foldCells skip ctx R ws earlier s) s
  | [], earlier, s, _ => by
    intro s' _ _ t a ran
    simp only [offerFold] at ran ⊢
    cases ran
    exact ⟨s', rfl, fun c => ⟨False.elim, fun _ => ⟨.refl c _, .refl c _⟩⟩⟩
  | w :: ws, earlier, s, formed => by
    simp only [offerFold, foldCells]
    exact LocalAt.bind' (offerStep_local declared contests skip earlier w formed) formed
      (fun t e ran => offerFold_local declared contests keeps ws e t (keeps _ _ _ _ _ formed ran))
      fun s' t a h _ ran => keeps _ _ _ _ _ h ran

/-- **The registered `written` hook is local from every well-formed state, in either retrigger mode**, given what
resolving contests reads and that one write's offer keeps well-formedness. No `Unoffered`. -/
theorem offerWrites_local {program : Program} {ctx : Ctx} (declared : Declared ctx) {R : List OpenItem → List OpenItem → State → Cell → Prop}
    (contests : ContestsSeen ctx R) (keeps : StepKeeps program (fun _ => false) ctx) (writes : List WriteEvent) {s : State}
    (formed : WellFormed program s) :
    LocalAt (WellFormed program) (lift (offerWrites ctx writes)) (foldCells (fun _ => false) ctx R writes [] s) s := by
  have folded := offerFold_local declared contests keeps writes [] s formed
  intro s' formed' agree t a ran
  have unfolded : ∀ u, lift (offerWrites ctx writes) u = (offerFold (fun _ => false) ctx writes [] u).map fun p => (p.1, ()) := by
    intro u
    unfold lift offerWrites
    rw [offerBeside_eq]
    cases offerFold (fun _ => false) ctx writes [] u <;> rfl
  rw [unfolded] at ran ⊢
  cases h : offerFold (fun _ => false) ctx writes [] s with
  | error e => rw [h] at ran; cases ran
  | ok r =>
    rw [h] at ran
    obtain ⟨u, e⟩ := r
    cases ran
    obtain ⟨u', ran', cells⟩ := folded s' formed' agree u e h
    exact ⟨u', by rw [ran']; rfl, cells⟩

/-! ## The failure half, and the step to `Local` -/

/-- A run that fails from `s` fails from every state of `Holds` that agrees with `s` on what it reads. -/
def FailsAt {α : Type} (Holds : State → Prop) (f : State → Except Failure (State × α)) (F : Foot) (s : State) : Prop :=
  ∀ s', Holds s' → (∀ c, F.reads c → c.Agree s s') → ∀ e, f s = .error e → ∃ e', f s' = .error e'

theorem FailsAt.bind' {α β : Type} {Holds Then : State → Prop} {f : State → Except Failure (State × α)}
    {g : α → State → Except Failure (State × β)} {F : Foot} {G : α → State → Foot} {s : State}
    (localF : LocalAt Holds f F s) (failsF : FailsAt Holds f F s) (failsG : ∀ t a, f s = .ok (t, a) → FailsAt Then (g a) (G a t) t)
    (keeps : ∀ s' t a, Holds s' → (∀ c, F.reads c → c.Agree s s') → f s' = .ok (t, a) → Then t) :
    FailsAt Holds (andThen f g) (F.seq (after f G s)) s := by
  intro s' holds agree e ran
  have agreeF : ∀ c, F.reads c → c.Agree s s' := fun c r => agree c (.inl r)
  unfold andThen at ran ⊢
  cases ranF : f s with
  | error e0 =>
    obtain ⟨e', failed⟩ := failsF s' holds agreeF e0 ranF
    rw [failed]; exact ⟨e', rfl⟩
  | ok made =>
    obtain ⟨t, a⟩ := made
    rw [ranF] at ran
    obtain ⟨t', ranF', cells⟩ := localF s' holds agreeF t a ranF
    rw [ranF']
    refine failsG t a ranF t' (keeps s' t' a holds agreeF ranF') (fun c reads => ?_) e ran
    have later : (after f G s).reads c := by unfold after; rw [ranF]; exact reads
    by_cases written : F.writes c
    · exact (cells c).1 written fun scan => agree c (.inr ⟨.inr scan, later⟩)
    · have kept := (cells c).2 written
      exact kept.1.symm.trans ((agree c (.inr ⟨.inl written, later⟩)).trans kept.2)

theorem FailsAt.select {α β : Type} {Holds : State → Prop} {sel : State → β} {g : β → State → Except Failure (State × α)}
    {F : Foot} {R : Cell → Prop} {s : State} (failsG : FailsAt Holds (g (sel s)) F s)
    (seen : ∀ s', Holds s' → (∀ c, R c → c.Agree s s') → sel s' = sel s) :
    FailsAt Holds (fun s => g (sel s) s) ⟨fun c => R c ∨ F.reads c, F.writes⟩ s := by
  intro s' holds agree e ran
  dsimp only at ran ⊢
  rw [seen s' holds fun c r => agree c (.inl r)]
  exact failsG s' holds (fun c r => agree c (.inr r)) e ran

theorem FailsAt.never {α : Type} {Holds : State → Prop} {f : State → Except Failure (State × α)} {F : Foot} {s : State}
    (ok : ∀ e, f s ≠ .error e) : FailsAt Holds f F s := fun _ _ _ e ran => absurd ran (ok e)

theorem FailsAt.weaken {α : Type} {Holds Fewer : State → Prop} {f : State → Except Failure (State × α)} {F : Foot} {s : State}
    (fails : FailsAt Holds f F s) (implies : ∀ s, Fewer s → Holds s) : FailsAt Fewer f F s :=
  fun s' atS' => fails s' (implies s' atS')

theorem evaluateItem_fails {ctx : Ctx} (declared : Declared ctx) (item : OpenItem) (trigger : ConditionTrigger) {Holds : State → Prop}
    (s : State) : FailsAt Holds (evaluateItem ctx item trigger) ⟨EvalReads ctx item trigger s, EvalWrites ctx item trigger s⟩ s := by
  intro s' _ agree e ran
  have home := homeScope_seen (s := s) (s' := s') fun c h => agree c (.home h)
  have value := predicateHolds_reads (s := s) (s' := s') declared (scope := homeScope s item) (condition := trigger.condition)
    fun c h => agree c (.eval h)
  unfold evaluateItem at ran ⊢
  cases conditional : item.kind.view.conditional with
  | none => simp only [conditional] at ran; cases ran
  | some detail =>
    simp only [conditional, bind, Except.bind] at ran ⊢
    rw [home, value]
    cases holds : predicateHolds ctx s (homeScope s item) trigger.condition with
    | error e => exact ⟨e, rfl⟩
    | ok v =>
      rw [holds] at ran
      dsimp only at ran
      cases mode : ctx.program.options.conditionalRetrigger <;> rw [mode] at ran <;> cases ran

theorem chain_fails {ctx : Ctx} (declared : Declared ctx) :
    ∀ (l : List (OpenItem × ConditionTrigger)) (fired : List OpenItem) (s : State),
      FailsAt (fun _ => True) (chain ctx fired l) (chainCells ctx fired l s) s
  | [], fired, s => FailsAt.never fun e ran => by simp only [chain] at ran; cases ran
  | (item, trigger) :: rest, fired, s => by
    simp only [chain, chainCells]
    exact FailsAt.bind' (evaluateItem_local declared item trigger s) (evaluateItem_fails declared item trigger s)
      (fun t fires _ => chain_fails declared rest _ t) fun _ _ _ _ _ _ => trivial

theorem contested_fails {ctx : Ctx} {R : List OpenItem → List OpenItem → State → Cell → Prop} (contests : ContestsSeen ctx R)
    (earlier fired : List OpenItem) (t : State) :
    FailsAt (fun _ => True) (contested ctx earlier fired) ⟨R earlier fired t, fun _ => False⟩ t := by
  intro t' _ agree e ran
  unfold contested at ran ⊢
  rw [contests earlier fired t t' agree]
  cases h : resolveContests ctx t earlier fired with
  | error e => exact ⟨e, rfl⟩
  | ok r => rw [h] at ran; cases ran

theorem offerStep_fails {program : Program} {ctx : Ctx} (declared : Declared ctx) {R : List OpenItem → List OpenItem → State → Cell → Prop}
    (contests : ContestsSeen ctx R) (skip : OpenItem → Bool) (earlier : List OpenItem) (write : WriteEvent) {s : State}
    (formed : WellFormed program s) :
    FailsAt (WellFormed program) (offerStep skip ctx earlier write) (stepCells skip ctx R earlier write s) s := by
  have first := LocalAt.select (Holds := WellFormed program) (sel := ordered skip ctx write) (g := chain ctx [])
    ((chain_local declared _ [] s).weaken fun _ _ => trivial) fun s' formed' agree => ordered_seen formed formed' agree
  have firstFails := FailsAt.select (Holds := WellFormed program) (sel := ordered skip ctx write) (g := chain ctx [])
    ((chain_fails declared _ [] s).weaken fun _ _ => trivial) fun s' formed' agree => ordered_seen formed formed' agree
  exact FailsAt.bind' first firstFails (Then := fun _ => True) (g := fun fired => andThen (contested ctx earlier fired) (finish write earlier))
    (G := fun fired t => (⟨R earlier fired t, fun _ => False⟩ : Foot).seq (after (contested ctx earlier fired) (fun _ _ => runningCells) t))
    (fun t fired _ => FailsAt.bind' (contested_local contests earlier fired t) (contested_fails contests earlier fired t)
      (fun u r _ => FailsAt.never fun e ran => by unfold finish at ran; cases ran) fun _ _ _ _ _ _ => trivial)
    fun _ _ _ _ _ _ => trivial

theorem offerFold_fails {program : Program} {ctx : Ctx} (declared : Declared ctx) {R : List OpenItem → List OpenItem → State → Cell → Prop}
    (contests : ContestsSeen ctx R) {skip : OpenItem → Bool} (keeps : StepKeeps program skip ctx) :
    ∀ (ws : List WriteEvent) (earlier : List OpenItem) (s : State), WellFormed program s →
      FailsAt (WellFormed program) (offerFold skip ctx ws earlier) (foldCells skip ctx R ws earlier s) s
  | [], earlier, s, _ => FailsAt.never fun e ran => by simp only [offerFold] at ran; cases ran
  | w :: ws, earlier, s, formed => by
    simp only [offerFold, foldCells]
    exact FailsAt.bind' (offerStep_local declared contests skip earlier w formed) (offerStep_fails declared contests skip earlier w formed)
      (fun t e ran => offerFold_fails declared contests keeps ws e t (keeps _ _ _ _ _ formed ran))
      fun s' t a h _ ran => keeps _ _ _ _ _ h ran

/-- A footprint with every scan it writes also read: what `Local`, which has no scan relaxation, asks of a writer. -/
def withScans (F : Foot) : Foot := ⟨fun c => F.reads c ∨ (F.writes c ∧ c.Scan), F.writes⟩

theorem Local.of_at {α : Type} {Holds : State → Prop} {f : State → Except Failure (State × α)} {F : State → Foot}
    (localAt : ∀ s, Holds s → LocalAt Holds f (F s) s) (failsAt : ∀ s, Holds s → FailsAt Holds f (F s) s) :
    Local Holds f fun s => withScans (F s) := by
  intro s s' holds holds' agree
  refine ⟨fun e ran => failsAt s holds s' holds' (fun c r => agree c (.inl r)) e ran, fun t a ran => ?_⟩
  obtain ⟨t', ran', cells⟩ := localAt s holds s' holds' (fun c r => agree c (.inl r)) t a ran
  exact ⟨t', ran', fun c => ⟨fun w => (cells c).1 w fun scan => agree c (.inr ⟨w, scan⟩), (cells c).2⟩⟩

theorem offerWrites_fails {program : Program} {ctx : Ctx} (declared : Declared ctx) {R : List OpenItem → List OpenItem → State → Cell → Prop}
    (contests : ContestsSeen ctx R) (keeps : StepKeeps program (fun _ => false) ctx) (writes : List WriteEvent) {s : State}
    (formed : WellFormed program s) :
    FailsAt (WellFormed program) (lift (offerWrites ctx writes)) (foldCells (fun _ => false) ctx R writes [] s) s := by
  have folded := offerFold_fails declared contests keeps writes [] s formed
  intro s' formed' agree e ran
  have unfolded : ∀ u, lift (offerWrites ctx writes) u = (offerFold (fun _ => false) ctx writes [] u).map fun p => (p.1, ()) := by
    intro u
    unfold lift offerWrites
    rw [offerBeside_eq]
    cases offerFold (fun _ => false) ctx writes [] u <;> rfl
  rw [unfolded] at ran ⊢
  cases h : offerFold (fun _ => false) ctx writes [] s with
  | ok r => rw [h] at ran; cases ran
  | error e0 =>
    obtain ⟨e', failed⟩ := folded s' formed' agree e0 h
    rw [failed]; exact ⟨e', rfl⟩

/-- **The registered offer as a `Local` stage**, both halves, from well-formed states: the `ofWritten` clause
`Arrival.conclude_local'` asks for, filled without `Unoffered`. -/
theorem offerWrites_Local {program : Program} {ctx : Ctx} (declared : Declared ctx) {R : List OpenItem → List OpenItem → State → Cell → Prop}
    (contests : ContestsSeen ctx R) (keeps : StepKeeps program (fun _ => false) ctx) (writes : List WriteEvent) :
    Local (WellFormed program) (lift (offerWrites ctx writes)) fun s => withScans (foldCells (fun _ => false) ctx R writes [] s) :=
  Local.of_at (fun _ formed => offerWrites_local declared contests keeps writes formed)
    fun _ formed => offerWrites_fails declared contests keeps writes formed

theorem offerFold_keeps {program : Program} {ctx : Ctx} {skip : OpenItem → Bool} (keeps : StepKeeps program skip ctx) :
    ∀ (ws : List WriteEvent) (earlier : List OpenItem) (s t : State) (e : List OpenItem), WellFormed program s →
      offerFold skip ctx ws earlier s = .ok (t, e) → WellFormed program t
  | [], earlier, s, t, e, formed, ran => by simp only [offerFold] at ran; cases ran; exact formed
  | w :: ws, earlier, s, t, e, formed, ran => by
    simp only [offerFold, andThen] at ran
    cases h : offerStep skip ctx earlier w s with
    | error e0 => rw [h] at ran; cases ran
    | ok r =>
      rw [h] at ran
      exact offerFold_keeps keeps ws r.2 r.1 t e (keeps _ _ _ _ _ formed h) ran

/-- **The `ofWritten` clause of `Arrival.conclude_local'` for the registered hooks**, both fields: `Local` from
`offerWrites_Local`, preservation from one write's (`StepKeeps`, the inner step of `Laws.Subscriptions.offerBeside_keeps`). -/
theorem written_clause {program : Program} {ctx : Ctx} (declared : Declared ctx) {R : List OpenItem → List OpenItem → State → Cell → Prop}
    (contests : ContestsSeen ctx R) (keeps : StepKeeps program (fun _ => false) ctx) (writes : List WriteEvent) :
    Local (WellFormed program) (lift (Registry.hooks.written ctx writes)) (fun s => withScans (foldCells (fun _ => false) ctx R writes [] s)) ∧
      ∀ s t a, WellFormed program s → lift (Registry.hooks.written ctx writes) s = .ok (t, a) → WellFormed program t := by
  rw [Laws.Registry.hooks_written]
  refine ⟨offerWrites_Local declared contests keeps writes, fun s t a formed ran => ?_⟩
  unfold lift offerWrites at ran
  rw [offerBeside_eq] at ran
  cases h : offerFold (fun _ => false) ctx writes [] s with
  | error e => rw [h] at ran; cases ran
  | ok r => rw [h] at ran; cases ran; exact offerFold_keeps keeps writes [] s r.1 r.2 formed h

end K5bF1.Offer
