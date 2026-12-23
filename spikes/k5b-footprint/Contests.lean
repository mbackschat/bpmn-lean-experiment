module

public import Accuracy
public import EqualNames
public import EqualUnit
public import EqualWrite
public import Kernel.Laws.Subscriptions
import all Kernel.State
import all Kernel.State.Busy
import all Kernel.State.Items
import all Kernel.State.Tree
import all Kernel.State.Removal
import all Kernel.Feature.Subscriptions.Conditions

/-! Scratch (K5b Q3, second half): what resolving the contests of one evaluation reads. `resolveContests` asks a state three
things: whether the firing of one item withdraws another that is stored, whether it interrupts the scope occurrence another
lies in, and the occurrence of one whose firing is dropped. Each is a few entries: the withdrawing item's host and the scope
occurrences that host owns, the scope occurrences around both items, and the records of the items' own occurrences. -/

@[expose] public section

namespace K5bContests

open Kernel Kernel.Laws.State Kernel.Proofs.Concurrency.Equal Kernel.Feature.Subscriptions

variable {ctx : Ctx} {program : Program} {s s' : State}

/-- The accuracy facts used here hold in whichever mode a stage waits. -/
local instance : K5bAccuracy.Waits := .all

/-! ## Which items a withdrawal takes -/

/-- The occurrence whose boundaries the interruption of the scope occurrence `x` withdraws (`State.withdrawHost`). -/
def hostOf (s : State) (x : ScopeOccurrenceId) : Option OccurrenceId :=
  if s.calledRoot x then none else (s.scopeOf? x).bind (·.occurrence)

/-- Whether the withdrawal takes the stored `item`. -/
def lost (s : State) (item : OpenItem) : Withdrawal → Bool
  | .host h => item.id.occurrence == h || (item.attachedTo == some h || (s.ownedBy h).any fun entry => (s.inside entry.id).contains item.scope)
  | .arms g => item.attachedTo == some g
  | .inside x => (hostOf s x).any (fun h => item.attachedTo == some h) || (s.inside x).contains item.scope

theorem disarm_stored (ready : RangeKeyed s) (indexed : AttachedIndexed s) (host : OccurrenceId) (key : ItemKey) :
    (s.disarm host).openItems[key]? = (s.openItems[key]?).filter fun item => !(item.attachedTo == some host) := by
  rw [disarm_eq ready indexed]
  simp only [Std.ExtTreeMap.getElem?_filter']
  rfl

theorem withdrawInside_stored (ready : RangeKeyed s) (scope : ScopeOccurrenceId) (key : ItemKey) :
    (s.withdrawInside scope).openItems[key]? = (s.openItems[key]?).filter fun item => !(s.inside scope).contains item.scope := by
  rw [withdrawInside_eq_of ready]
  simp only [Std.ExtTreeMap.getElem?_filter']

theorem filter_filter {α : Type} (o : Option α) (p q : α → Bool) : (o.filter p).filter q = o.filter fun a => p a && q a := by
  cases o with
  | none => rfl
  | some a => cases first : p a <;> cases second : q a <;> simp [Option.filter, first, second]

theorem withdrawAll_stored (key : ItemKey) : ∀ (scopes : List ScopeOccurrence) (t : State), RangeKeyed t →
    (scopes.foldl (fun t entry => t.withdrawInside entry.id) t).openItems[key]? =
      (t.openItems[key]?).filter fun item => !scopes.any fun entry => (t.inside entry.id).contains item.scope
  | [], t, _ => by
    simp only [List.foldl_nil, List.any_nil, Bool.not_false]
    cases t.openItems[key]? <;> rfl
  | entry :: rest, t, ready => by
    rw [List.foldl_cons, withdrawAll_stored key rest _ (K5bAccuracy.ranged_withdrawInside ready _), withdrawInside_stored ready, filter_filter]
    have same : ∀ x, (t.withdrawInside entry.id).inside x = t.inside x := inside_congr (by rw [withdrawInside_eq])
    congr 1
    funext item
    simp only [same, List.any_cons, Bool.not_or]

/-- **What a withdrawal leaves of an entry**: the item stored there unless `lost` says it takes it. -/
theorem withdraw_stored (ready : RangeKeyed s) (indexed : AttachedIndexed s) (withdraw : Withdrawal) {key : ItemKey} :
    (withdraw.withdrawFrom s).openItems[key]? = (s.openItems[key]?).filter fun item => !lost s item withdraw := by
  cases withdraw with
  | arms gateway => exact disarm_stored ready indexed gateway key
  | host id =>
    unfold Withdrawal.withdrawFrom
    dsimp only
    have closed := Laws.Subscriptions.rangeKeyed_closeOwnItems ready id
    have attached := closeOwnItems_attached ready.items indexed id
    have scopes : ((s.closeOwnItems id).disarm id).scopeMap = s.scopeMap := by rw [disarm_eq closed attached, closeOwnItems_eq _ _ ready.items]
    have inner : ∀ x, ((s.closeOwnItems id).disarm id).inside x = s.inside x := inside_congr scopes
    have own : (s.closeOwnItems id).openItems[key]? = (s.openItems[key]?).filter fun item => item.id.occurrence != id := by
      rw [closeOwnItems_eq _ _ ready.items]
      simp only [Std.ExtTreeMap.getElem?_filter']
    rw [withdrawOccurrence_def, withdrawAll_stored key _ _ (K5bAccuracy.ranged_disarm closed attached id), disarm_stored closed attached, own,
      filter_filter, filter_filter]
    simp only [inner, lost, Bool.not_or, bne, Bool.and_assoc]
  | inside scope =>
    unfold Withdrawal.withdrawFrom
    dsimp only
    have kept : ∀ host, hostOf s scope = host → (match host with
        | some host => (s.disarm host).withdrawInside scope
        | none => s.withdrawInside scope).openItems[key]? = (s.openItems[key]?).filter fun item => !lost s item (.inside scope) := by
      intro host found
      simp only [lost, found]
      cases host with
      | none => dsimp only; rw [withdrawInside_stored ready]; simp only [Option.any_none, Bool.false_or]
      | some host =>
        have same : (s.disarm host).inside scope = s.inside scope := inside_congr (by rw [disarm_eq ready indexed]) scope
        dsimp only
        rw [withdrawInside_stored (K5bAccuracy.ranged_disarm ready indexed host), disarm_stored ready indexed, filter_filter, same]
        simp only [Option.any_some, Bool.not_or]
    rw [← kept _ rfl]
    unfold State.withdrawHost hostOf
    cases s.calledRoot scope with
    | true => rfl
    | false => cases (s.scopeOf? scope).bind (·.occurrence) <;> rfl

theorem withdrawnBy_contains (formed : WellFormed program s) (item : OpenItem) (key : ItemKey) :
    (withdrawnBy ctx s item).contains key =
      (withdrawal ctx item).any fun withdraw => key != item.id && (s.openItems[key]?).any fun stored => lost s stored withdraw := by
  unfold withdrawnBy
  cases withdrawal ctx item with
  | none => rfl
  | some withdraw =>
    rw [Option.any_some, Bool.eq_iff_iff, List.contains_iff_mem, List.mem_map]
    simp only [List.mem_filter, mem_itemsInOrder, mem_itemList_keyed formed.distinct.items, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true',
      Option.any_eq_true]
    constructor
    · rintro ⟨open_, ⟨stored, apart, gone⟩, rfl⟩
      refine ⟨apart, open_, stored, ?_⟩
      rw [Std.ExtTreeMap.contains_eq_isSome_getElem?, withdraw_stored formed.rangeKeyed formed.attached, stored] at gone
      cases taken : lost s open_ withdraw with
      | true => rfl
      | false => rw [Option.filter_some, taken] at gone; cases gone
    · rintro ⟨apart, open_, stored, taken⟩
      obtain rfl := formed.distinct.items _ _ stored
      refine ⟨open_, ⟨stored, apart, ?_⟩, rfl⟩
      rw [Std.ExtTreeMap.contains_eq_isSome_getElem?, withdraw_stored formed.rangeKeyed formed.attached, stored, Option.filter_some, taken]
      rfl

/-! ## The entries that decides -/

/-- What asks whether a withdrawal takes an item in `scope`, or interrupts the scope occurrence `scope`. -/
inductive LostReads (s : State) (scope : ScopeOccurrenceId) : Withdrawal → Cell → Prop where
  | owners {h} : LostReads s scope (.host h) (.owners h)
  | owned {h k} : k ∈ (s.owners.getD h ∅).keys → LostReads s scope (.host h) (.scope k)
  | around {x} : LostReads s scope (.inside x) (.scope x)
  | own {w} : LostReads s scope w (.scope scope)

theorem contains_seen {x y : ScopeOccurrenceId} (agree : (Cell.scope y).Agree s s') : (s'.inside x).contains y = (s.inside x).contains y := by
  simp only [Cell.Agree] at agree
  rw [← insideHas_inside, ← insideHas_inside]
  simp only [insideHas_def, Std.ExtTreeMap.contains_eq_isSome_getElem?, agree]

theorem ownedBy_seen {h : OccurrenceId} (index : (Cell.owners h).Agree s s') (agree : ∀ k ∈ (s.owners.getD h ∅).keys, (Cell.scope k).Agree s s') :
    s'.ownedBy h = s.ownedBy h := by
  simp only [Cell.Agree] at index
  have inner : s'.owners.getD h ∅ = s.owners.getD h ∅ := by simp only [Std.ExtTreeMap.getD_eq_getD_getElem?, index]
  simp only [State.ownedBy, ownedIn, inner]
  refine filterMap_same _ fun k inside => ?_
  have := agree k inside
  simp only [Cell.Agree] at this
  rw [this]

theorem lost_seen {item : OpenItem} {withdraw : Withdrawal} (agree : ∀ c, LostReads s item.scope withdraw c → c.Agree s s') :
    lost s' item withdraw = lost s item withdraw := by
  cases withdraw with
  | arms => rfl
  | host h => simp only [lost, ownedBy_seen (agree _ .owners) fun k inside => agree _ (.owned inside), contains_seen (agree _ .own)]
  | inside x =>
    have at_ := agree _ .around
    simp only [Cell.Agree] at at_
    have found : s'.scopeOf? x = s.scopeOf? x := by simp only [State.scopeOf?, at_]
    have hosts : hostOf s' x = hostOf s x := by unfold hostOf State.calledRoot; rw [found]
    simp only [lost, contains_seen (agree _ .own), hosts]

theorem region_contains (withdraw : Withdrawal) (y : ScopeOccurrenceId) : (withdraw.region s).contains y =
    match withdraw with
    | .host h => (s.ownedBy h).any fun entry => (s.inside entry.id).contains y
    | .arms _ => false
    | .inside x => (s.inside x).contains y := by
  cases withdraw with
  | arms => rfl
  | inside => rfl
  | host h =>
    unfold Withdrawal.region
    dsimp only
    rw [Bool.eq_iff_iff, List.contains_iff_mem, List.mem_flatMap, List.any_eq_true]
    simp only [List.contains_iff_mem]

theorem region_seen {y : ScopeOccurrenceId} {withdraw : Withdrawal} (agree : ∀ c, LostReads s y withdraw c → c.Agree s s') :
    (withdraw.region s').contains y = (withdraw.region s).contains y := by
  rw [region_contains, region_contains]
  cases withdraw with
  | arms => rfl
  | host h => simp only [ownedBy_seen (agree _ .owners) fun k inside => agree _ (.owned inside), contains_seen (agree _ .own)]
  | inside x => exact contains_seen (agree _ .own)

/-! ## Resolving a contest reads no more -/

/-- What resolving the contests of `items` reads: the entry of each, what decides whether one's firing takes another or
interrupts the scope occurrence it lies in, and what names the occurrence of one that is dropped. -/
inductive ContestReads (ctx : Ctx) (items : List OpenItem) (s : State) : Cell → Prop where
  | entry {a} : a ∈ items → ContestReads ctx items s (.item a.id)
  | taken {a b stored withdraw c} : a ∈ items → b ∈ items → withdrawal ctx a = some withdraw → s.openItems[b.id]? = some stored →
      LostReads s stored.scope withdraw c → ContestReads ctx items s c
  | around {a b withdraw c} : a ∈ items → b ∈ items → withdrawal ctx a = some withdraw → LostReads s b.scope withdraw c → ContestReads ctx items s c
  | record {a} : a ∈ items → ContestReads ctx items s (.record a.id.occurrence)
  | named {a occurrence c} : a ∈ items → s.occurrenceMap[a.id.occurrence]? = some occurrence → Chain occurrence.scope c → ContestReads ctx items s c
  | instanceId : ContestReads ctx items s .instanceId

theorem foldl_inv_congr {α β : Type} {P : α → Prop} {f g : α → β → α} : ∀ (l : List β), (∀ a, ∀ b ∈ l, P a → f a b = g a b ∧ P (f a b)) →
    ∀ a, P a → l.foldl f a = l.foldl g a ∧ P (l.foldl f a)
  | [], _, _, held => ⟨rfl, held⟩
  | b :: rest, each, a, held => by
    obtain ⟨same, kept⟩ := each a b (List.mem_cons_self ..) held
    rw [List.foldl_cons, List.foldl_cons, ← same]
    exact foldl_inv_congr rest (fun a b inside => each a b (List.mem_cons_of_mem _ inside)) _ kept

theorem foldlM_inv_congr {α β ε : Type} {P : α → Prop} {f g : α → β → Except ε α} : ∀ (l : List β),
    (∀ a, ∀ b ∈ l, P a → f a b = g a b ∧ ∀ c, f a b = .ok c → P c) → ∀ a, P a → l.foldlM f a = l.foldlM g a
  | [], _, _, _ => rfl
  | b :: rest, each, a, held => by
    obtain ⟨same, kept⟩ := each a b (List.mem_cons_self ..) held
    rw [List.foldlM_cons, List.foldlM_cons, ← same]
    cases ran : f a b with
    | error => rfl
    | ok c => exact foldlM_inv_congr rest (fun a b inside => each a b (List.mem_cons_of_mem _ inside)) c (kept c ran)

theorem contestOf_congr {linked linked' : OpenItem → OpenItem → Bool} {fired : List OpenItem} (same : ∀ a ∈ fired, ∀ b ∈ fired, linked a b = linked' a b) :
    ∀ (fuel : Nat) (members : List OpenItem), (∀ m ∈ members, m ∈ fired) → contestOf linked fired fuel members = contestOf linked' fired fuel members
  | 0, _, _ => rfl
  | fuel + 1, members, held => by
    have grown : (fired.filter fun item => members.any fun member => member.id == item.id || linked member item) =
        fired.filter fun item => members.any fun member => member.id == item.id || linked' member item :=
      List.filter_congr fun item inside => by
        rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
        exact exists_congr fun member => and_congr_right fun there => by rw [same member (held member there) item inside]
    unfold contestOf
    dsimp only
    rw [grown]
    split
    · rfl
    · exact contestOf_congr same fuel _ fun m inside => (List.mem_filter.mp inside).1

/-- A contest's walk asks only what its own members are withdrawn by. -/
theorem walk_congr {withdraws withdraws' : OpenItem → OpenItem → Bool} {pending contest : List OpenItem}
    (same : ∀ a, ∀ b ∈ contest, withdraws a b = withdraws' a b) : walk ctx withdraws pending contest = walk ctx withdraws' pending contest := by
  let P : List OpenItem × List OpenItem → Prop := fun progress => ∀ a ∈ progress.1, a ∈ contest
  have fire : ∀ (progress : List OpenItem × List OpenItem) (member : OpenItem), P progress →
      ((progress.1.filter fun other => other.id != member.id && !withdraws member other, progress.2 ++ [member]) : List OpenItem × List OpenItem) =
        (progress.1.filter fun other => other.id != member.id && !withdraws' member other, progress.2 ++ [member]) ∧
      P (progress.1.filter fun other => other.id != member.id && !withdraws member other, progress.2 ++ [member]) := fun progress member held =>
    ⟨by rw [List.filter_congr fun other inside => by rw [same member other (held other inside)]],
      fun a inside => held a (List.mem_filter.mp inside).1⟩
  obtain ⟨first, kept⟩ := foldl_inv_congr (P := P) (f := fun progress member =>
        if progress.1.any (·.id == member.id) then
          (progress.1.filter fun other => other.id != member.id && !withdraws member other, progress.2 ++ [member]) else progress)
      (g := fun progress member =>
        if progress.1.any (·.id == member.id) then
          (progress.1.filter fun other => other.id != member.id && !withdraws' member other, progress.2 ++ [member]) else progress) pending
      (fun progress member _ held => by
        split
        · exact fire progress member held
        · exact ⟨rfl, held⟩) (contest, []) fun a inside => inside
  unfold walk
  dsimp only
  rw [← first]
  congr 1
  refine foldlM_inv_congr (P := P) _ (fun progress choice _ held => ?_) _ kept
  have listed : ∀ member ∈ progress.1.filter fun member => ctx.program.publicId member.element == choice.element, member ∈ contest :=
    fun member inside => held member (List.mem_filter.mp inside).1
  have asked : ((progress.1.filter fun member => ctx.program.publicId member.element == choice.element).any fun member =>
        (progress.1.filter fun member => ctx.program.publicId member.element == choice.element).any (withdraws member ·)) =
      (progress.1.filter fun member => ctx.program.publicId member.element == choice.element).any fun member =>
        (progress.1.filter fun member => ctx.program.publicId member.element == choice.element).any (withdraws' member ·) := by
    rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
    refine exists_congr fun member => and_congr_right fun _ => ?_
    rw [List.any_eq_true, List.any_eq_true]
    exact exists_congr fun other => and_congr_right fun inside => by rw [same member other (listed other inside)]
  obtain ⟨folded, keeps⟩ := foldl_inv_congr (P := P)
    (f := fun progress member => ((progress.1.filter fun other => other.id != member.id && !withdraws member other, progress.2 ++ [member]) : List OpenItem × List OpenItem))
    (g := fun progress member => (progress.1.filter fun other => other.id != member.id && !withdraws' member other, progress.2 ++ [member]))
    (progress.1.filter fun member => ctx.program.publicId member.element == choice.element) (fun progress member _ held => fire progress member held) progress held
  rw [asked]
  split
  · exact ⟨rfl, fun _ ran => by cases ran⟩
  · exact ⟨by rw [← folded], fun _ ran => by cases ran; exact keeps⟩

/-- The firings the contests of `fired` leave, one contest at a time (`resolveContests`). -/
def settled (ctx : Ctx) (withdraws : OpenItem → OpenItem → Bool) (pending fired : List OpenItem) : Except Failure (List OpenItem × List ItemKey) :=
  fired.foldlM (fun (firings, handled) item => do
    if handled.contains item.id then pure (firings, handled)
    else
      match contestOf (fun a b => withdraws a b || withdraws b a) fired fired.length [item] with
      | [only] => pure (firings ++ [only], handled ++ [only.id])
      | contest => pure (firings ++ (← walk ctx withdraws pending contest), handled ++ contest.map (·.id))) ([], [])

theorem settled_congr {withdraws withdraws' : OpenItem → OpenItem → Bool} {pending fired : List OpenItem}
    (same : ∀ a, ∀ b ∈ fired, withdraws a b = withdraws' a b) : settled ctx withdraws pending fired = settled ctx withdraws' pending fired := by
  unfold settled
  refine Laws.Hooks.foldlM_congr (fun item inside made => ?_) _
  obtain ⟨firings, handled⟩ := made
  dsimp only
  have one : ∀ m ∈ [item], m ∈ fired := fun m there => by rw [List.mem_singleton.mp there]; exact inside
  rw [← contestOf_congr (linked := fun a b => withdraws a b || withdraws b a) (linked' := fun a b => withdraws' a b || withdraws' b a)
    (fun a ina b inb => by rw [same a b inb, same b a ina]) fired.length [item] one]
  have among := Laws.Subscriptions.contestOf_sub (linked := fun a b => withdraws a b || withdraws b a) fired.length [item] one
  split
  · rfl
  · split
    · rfl
    · rw [walk_congr fun a b there => same a b (among b there)]

theorem settled_from {withdraws : OpenItem → OpenItem → Bool} {pending fired firings : List OpenItem} {handled : List ItemKey}
    (ran : settled ctx withdraws pending fired = .ok (firings, handled)) : ∀ x ∈ firings, x ∈ fired ∨ x ∈ pending := by
  unfold settled at ran
  refine Laws.foldlM_holds (holds := fun pair : List OpenItem × List ItemKey => ∀ x ∈ pair.1, x ∈ fired ∨ x ∈ pending) _
    (fun pair item next inside held stepped => ?_) _ _ (by simp) ran
  obtain ⟨made, seen⟩ := pair
  dsimp only at stepped
  have one : ∀ m ∈ [item], m ∈ fired := fun m there => by rw [List.mem_singleton.mp there]; exact inside
  split at stepped
  · cases stepped; exact held
  · split at stepped
    · rename_i only contested
      cases stepped
      intro x member
      rcases List.mem_append.mp member with old | new
      · exact held x old
      · rw [List.mem_singleton.mp new]
        exact .inl (Laws.Subscriptions.contestOf_sub _ [item] one only (by rw [contested]; exact List.mem_singleton_self _))
    · obtain ⟨walked, walking, stepped⟩ := Laws.ok_bind stepped
      cases stepped
      intro x member
      rcases List.mem_append.mp member with old | new
      · exact held x old
      · exact (K5bAccuracy.walk_from walking x new).imp_left fun there => Laws.Subscriptions.contestOf_sub _ [item] one x there

/-- Whether one of `fired`'s firing takes another, as `resolveContests` looks it up. -/
def takesOf (ctx : Ctx) (s : State) (fired : List OpenItem) (member other : OpenItem) : Bool :=
  (((fired.map fun item => (item.id, withdrawnBy ctx s item)).lookup member.id).getD []).contains other.id

theorem takesOf_congr {fired : List OpenItem} {other : OpenItem}
    (same : ∀ a ∈ fired, (withdrawnBy ctx s' a).contains other.id = (withdrawnBy ctx s a).contains other.id) (member : OpenItem) :
    takesOf ctx s' fired member other = takesOf ctx s fired member other := by
  unfold takesOf
  induction fired with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, List.lookup_cons]
    split
    · exact same a (List.mem_cons_self ..)
    · exact ih fun a inside => same a (List.mem_cons_of_mem _ inside)

/-- The items an earlier write's firing does not take. -/
def standing (ctx : Ctx) (s : State) (earlier fired : List OpenItem) : List OpenItem :=
  fired.filter fun item => !((earlier.filter fun item => (withdrawal ctx item).isSome).flatMap (withdrawnBy ctx s)).contains item.id

theorem resolve_eq (s : State) (earlier fired : List OpenItem) : resolveContests ctx s earlier fired =
    match settled ctx (takesOf ctx s (standing ctx s earlier fired)) (earlier.filter fun item => (withdrawal ctx item).isSome) (standing ctx s earlier fired) with
    | .error failure => .error failure
    | .ok (firings, _) => if !overtakes ctx s (earlier ++ firings) then .ok (firings, [])
        else if overtakes ctx s (earlier ++ (settleOvertaken ctx s firings).1) then .error (.unsupported "interrupted-before-wait")
        else .ok (settleOvertaken ctx s firings) := by
  have unfolded : resolveContests ctx s earlier fired =
      (settled ctx (takesOf ctx s (standing ctx s earlier fired)) (earlier.filter fun item => (withdrawal ctx item).isSome) (standing ctx s earlier fired)).bind
        fun (firings, _) => if !overtakes ctx s (earlier ++ firings) then .ok (firings, [])
          else if overtakes ctx s (earlier ++ (settleOvertaken ctx s firings).1) then .error (.unsupported "interrupted-before-wait")
          else .ok (settleOvertaken ctx s firings) := by
    unfold resolveContests settled takesOf standing
    refine congr (congrArg Except.bind ?_) (funext fun made => ?_)
    · refine Laws.Hooks.foldlM_congr (fun item _ made => ?_) _
      obtain ⟨firings, handled⟩ := made
      dsimp only
      split
      · rfl
      · generalize contestOf _ _ _ _ = group
        rcases group with _ | ⟨one, _ | ⟨two, rest⟩⟩ <;> rfl
    obtain ⟨firings, handled⟩ := made
    dsimp only
    cases overtakes ctx s (earlier ++ firings) with
    | false => rfl
    | true => cases settleOvertaken ctx s firings; rfl
  rw [unfolded]
  cases settled ctx (takesOf ctx s (standing ctx s earlier fired)) (earlier.filter fun item => (withdrawal ctx item).isSome) (standing ctx s earlier fired) <;> rfl

theorem find?_same {α : Type} {p q : α → Bool} : ∀ (l : List α), (∀ a ∈ l, p a = q a) → l.find? p = l.find? q
  | [], _ => rfl
  | a :: rest, same => by
    rw [List.find?_cons, List.find?_cons, same a (List.mem_cons_self ..), find?_same rest fun a inside => same a (List.mem_cons_of_mem _ inside)]

/-- **What resolving the contests of one evaluation reads**, success or refusal. -/
theorem resolveContests_seen (formed : WellFormed program s) (formed' : WellFormed program s') {earlier fired : List OpenItem}
    (agree : ∀ c, ContestReads ctx (earlier ++ fired) s c → c.Agree s s') :
    resolveContests ctx s' earlier fired = resolveContests ctx s earlier fired := by
  have taken : ∀ a ∈ earlier ++ fired, ∀ b ∈ earlier ++ fired, (withdrawnBy ctx s' a).contains b.id = (withdrawnBy ctx s a).contains b.id := fun a ina b inb => by
    rw [withdrawnBy_contains formed, withdrawnBy_contains formed']
    cases withdraws : withdrawal ctx a with
    | none => rfl
    | some withdraw =>
      have entry := agree _ (.entry inb)
      simp only [Cell.Agree] at entry
      rw [Option.any_some, Option.any_some, entry]
      cases stored : s.openItems[b.id]? with
      | none => rfl
      | some there => rw [Option.any_some, Option.any_some, lost_seen fun c reads => agree c (.taken ina inb withdraws stored reads)]
  have around : ∀ a ∈ earlier ++ fired, ∀ b ∈ earlier ++ fired, interruptsAround ctx s' a b = interruptsAround ctx s a b := fun a ina b inb => by
    unfold interruptsAround
    cases withdraws : withdrawal ctx a with
    | none => rfl
    | some withdraw => rw [Option.any_some, Option.any_some, region_seen fun c reads => agree c (.around ina inb withdraws reads)]
  have over : ∀ sequence : List OpenItem, (∀ x ∈ sequence, x ∈ earlier ++ fired) → overtakes ctx s' sequence = overtakes ctx s sequence := fun sequence among => by
    unfold overtakes
    rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
    refine exists_congr fun pair => and_congr_right fun inside => ?_
    obtain ⟨later, index⟩ := pair
    have there : later ∈ sequence := (List.mem_zipIdx' inside).2 ▸ List.getElem_mem _
    dsimp only
    rw [List.any_eq_true, List.any_eq_true]
    refine exists_congr fun first => and_congr_right fun before => ?_
    have at_ := around later (among later there) first (among first (List.mem_of_mem_take before))
    unfold interruptsAround at at_
    cases withdraws : withdrawal ctx later with
    | none => rfl
    | some withdraw => rw [withdraws, Option.any_some, Option.any_some] at at_; simp only [Option.map_some, Option.getD_some, at_]
  have left : standing ctx s' earlier fired = standing ctx s earlier fired := by
    unfold standing
    refine List.filter_congr fun item inside => ?_
    congr 1
    rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem, List.mem_flatMap, List.mem_flatMap]
    refine exists_congr fun a => and_congr_right fun there => ?_
    rw [← List.contains_iff_mem, ← List.contains_iff_mem, taken a (List.mem_append_left _ (List.mem_filter.mp there).1) item (List.mem_append_right _ inside)]
  have standing_sub : ∀ x ∈ standing ctx s earlier fired, x ∈ earlier ++ fired := fun x inside => List.mem_append_right _ (List.mem_filter.mp inside).1
  rw [resolve_eq, resolve_eq, left, settled_congr (withdraws' := takesOf ctx s (standing ctx s earlier fired)) fun a b inb =>
    takesOf_congr (fun a ina => taken a (standing_sub a ina) b (standing_sub b inb)) a]
  cases ran : settled ctx (takesOf ctx s (standing ctx s earlier fired)) (earlier.filter fun item => (withdrawal ctx item).isSome) (standing ctx s earlier fired) with
  | error => rfl
  | ok made =>
    obtain ⟨firings, handled⟩ := made
    have from_ : ∀ x ∈ firings, x ∈ earlier ++ fired := fun x inside => (settled_from ran x inside).elim (standing_sub x) fun pending =>
      List.mem_append_left _ (List.mem_filter.mp pending).1
    have both : ∀ more : List OpenItem, (∀ x ∈ more, x ∈ firings) → ∀ x ∈ earlier ++ more, x ∈ earlier ++ fired := fun more fewer x inside =>
      (List.mem_append.mp inside).elim (List.mem_append_left _) fun there => from_ x (fewer x there)
    have dropped : settleOvertaken ctx s' firings = settleOvertaken ctx s firings := by
      unfold settleOvertaken
      split
      · rfl
      · clear ran both
        induction firings with
        | nil => rfl
        | cons item rest ih =>
          have sub := fun x inside => from_ x (List.mem_cons_of_mem _ inside)
          have next := ih sub
          rw [List.foldr_cons, List.foldr_cons, next]
          have fewer := (Laws.Subscriptions.settleOvertaken_settles ctx s rest).1
          unfold settleOvertaken at fewer
          rename_i mode
          rw [mode] at fewer
          dsimp only at fewer
          generalize List.foldr _ _ rest = made at fewer ⊢
          obtain ⟨fires, facts⟩ := made
          have here := from_ item (List.mem_cons_self ..)
          have found : fires.find? (interruptsAround ctx s' · item) = fires.find? (interruptsAround ctx s · item) :=
            find?_same _ fun later inside => around later (sub later (fewer later inside)) item here
          have keyed : ∀ a ∈ earlier ++ fired, s'.occurrence? a.id.occurrence = s.occurrence? a.id.occurrence ∧
              ∀ occurrence, s.occurrence? a.id.occurrence = some occurrence → s'.keyOf occurrence = s.keyOf occurrence := fun a ina =>
            ⟨occurrence?_seen (agree _ (.record ina)), fun occurrence stands =>
              keyOf_seen (fun c chain => agree c (.named ina (Option.filter_eq_some_iff.mp stands).1 chain)) (agree _ .instanceId)⟩
          dsimp only
          rw [found]
          cases later_ : fires.find? (interruptsAround ctx s · item) with
          | none => rfl
          | some later =>
            have there := keyed later (sub later (fewer later (List.mem_of_find?_eq_some later_)))
            have own := keyed item here
            simp only [Option.bind_eq_bind, Option.bind_some, own.1, there.1]
            cases first : s.occurrence? item.id.occurrence with
            | none => rfl
            | some one =>
              cases second : s.occurrence? later.id.occurrence with
              | none => rfl
              | some two => simp only [Option.bind_some, own.2 one first, there.2 two second]
    simp only [dropped, over _ (both firings fun _ inside => inside),
      over _ (both _ (Laws.Subscriptions.settleOvertaken_settles ctx s firings).1)]

end K5bContests

#print axioms K5bContests.resolveContests_seen
