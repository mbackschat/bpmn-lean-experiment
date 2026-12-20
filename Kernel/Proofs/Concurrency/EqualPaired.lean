module

public import Kernel.Proofs.Concurrency.EqualComposed
import all Kernel.State
import all Kernel.Step.Order
import all Kernel.Proofs.Concurrency.EqualSchedule

/-! # Spike: the pairing of two bursts, off the ghost

Two bursts that may start in a state never run in one derivation, so the ghost holds no two of their units live together, and its
invariant (`Ghost.Holds`) says nothing of most pairs. What it does say is of one burst beside the item the other starts with. Each pair
has its spot: the two siblings it parts at. A born item keeps its parent's spot, by what its birth owes already (`Birth.Valid.descends`,
`kept`); a signal a group re-roots brings its own, which no birth owes the other burst yet (`Spots.rooted`). -/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Equal

open Kernel Kernel.Step Kernel.Laws.State Kernel.Laws.Step Kernel.Proofs.Concurrency.Ghost Kernel.Proofs.Concurrency.Paired
open Confluent (Goes after)

variable {ctx : Ctx} {rule : Rule ctx.program} {cover : State → Laws.Flow.Account → Item → Prop}

/-- Where two items part: the prefix they share and the sibling each goes on with. -/
structure Spot (program : Program) where
  common : List (Branch program)
  a : Branch program
  b : Branch program

def Spot.swap {program : Program} (spot : Spot program) : Spot program := ⟨spot.common, spot.b, spot.a⟩

/-- The item goes on with the spot's first sibling, whose account against the second covers it. -/
def At {program : Program} (cover : Laws.Flow.Account → Item → Prop) (g : Lineage program) (item : Item) (spot : Spot program) : Prop :=
  ∃ rest, g item (spot.common ++ spot.a :: rest) ∧ cover (spot.a.against spot.b) item

/-- The closure relation from a derived state, along units of `own` alone. -/
inductive Trail (ctx : Ctx) (rule : Rule ctx.program) (own : Item → Prop) (d : Option UnitKey) (log : RunLog) (s : State) (g : Lineage ctx.program) :
    Option UnitKey → RunLog → State → Lineage ctx.program → Prop where
  | refl : Trail ctx rule own d log s g d log s g
  | snoc {d' log' a ga unit keys after parent} : Trail ctx rule own d log s g d' log' a ga → a.status = .running →
      fire Registry.hooks ctx d' unit a = some (.ok (keys, after)) → itemOf unit = some parent → own parent →
      Trail ctx rule own d log s g unit.draining (recorded log' keys) after (rule.next d' unit a after ga)

variable {own : Item → Prop} {d : Option UnitKey} {log : RunLog} {s : State} {g : Lineage ctx.program} {start : State} {first : RunLog}

theorem Trail.derived (pre : Derived Registry.hooks ctx rule none first start (rule.start start) d log s g) {d' log' a ga}
    (trail : Trail ctx rule own d log s g d' log' a ga) : Derived Registry.hooks ctx rule none first start (rule.start start) d' log' a ga := by
  induction trail with
  | refl => exact pre
  | snoc _ running fired _ _ ih => exact ih.snoc running fired

/-- An item one of the burst's states holds. -/
def Comes (ctx : Ctx) (rule : Rule ctx.program) (own : Item → Prop) (d : Option UnitKey) (log : RunLog) (s : State) (g : Lineage ctx.program) (item : Item) : Prop :=
  own item ∧ ∃ d' log' a ga, Trail ctx rule own d log s g d' log' a ga ∧ Active a item

/-- **What one burst owes a family of spots**: its items start there, an item born keeps its parent's and is not cut back beyond it, and
a re-rooted one is there. -/
structure Spots (ctx : Ctx) (rule : Rule ctx.program) (first : RunLog) (start : State) (cover : State → Laws.Flow.Account → Item → Prop) (own : Item → Prop) (d : Option UnitKey) (log : RunLog)
    (s : State) (g : Lineage ctx.program) (spot : Item → Spot ctx.program) : Prop where
  starts : ∀ item, own item → Active s item → At (cover s) g item (spot item)
  born : ∀ {d' log' a ga unit keys after parent item}, Derived Registry.hooks ctx rule none first start (rule.start start) d' log' a ga → Trail ctx rule own d log s g d' log' a ga → a.status = .running →
    fire Registry.hooks ctx d' unit a = some (.ok (keys, after)) → itemOf unit = some parent → own parent → own item → Active after item →
    ¬ (rule.birth d' unit a after ga).rerooted item → (rule.birth d' unit a after ga).born item →
    spot item = spot parent ∧ ∀ rest, ga parent ((spot parent).common ++ (spot parent).a :: rest) →
      (spot parent).common.length < (rule.birth d' unit a after ga).keep item ((spot parent).common ++ (spot parent).a :: rest)
  rooted : ∀ {d' log' a ga unit keys after parent item}, Derived Registry.hooks ctx rule none first start (rule.start start) d' log' a ga → Trail ctx rule own d log s g d' log' a ga → a.status = .running →
    fire Registry.hooks ctx d' unit a = some (.ok (keys, after)) → itemOf unit = some parent → own parent → own item → Active after item →
    (rule.birth d' unit a after ga).rerooted item → At (cover after) (rule.next d' unit a after ga) item (spot item)

/-- **Every item of a burst is at its spot**, at every state of it. -/
theorem Trail.at_spot (steps : Steps Registry.hooks ctx cover rule first start) (started : StartHolds ctx cover rule start)
    (pre : Derived Registry.hooks ctx rule none first start (rule.start start) d log s g) {spot : Item → Spot ctx.program}
    (spots : Spots ctx rule first start cover own d log s g spot) {d' log' a ga} (trail : Trail ctx rule own d log s g d' log' a ga) :
    ∀ item, own item → Active a item → At (cover a) ga item (spot item) := by
  induction trail with
  | refl => exact spots.starts
  | @snoc d' log' a ga unit keys after parent trail running fired named mine ih =>
    intro item owned active
    have derived := trail.derived pre
    have valid := steps.births _ _ _ _ _ _ _ _ derived running fired named (holds_derived steps started derived)
    have next : rule.next d' unit a after ga = (rule.birth d' unit a after ga).lineage ga parent := by simp [Rule.next, named]
    by_cases rooted : (rule.birth d' unit a after ga).rerooted item
    · exact spots.rooted (trail.derived pre) trail running fired named mine owned active rooted
    by_cases born : (rule.birth d' unit a after ga).born item
    · obtain ⟨same, below⟩ := spots.born (trail.derived pre) trail running fired named mine owned active rooted born
      obtain ⟨rest, inParent, covered⟩ := ih parent mine valid.consumed.1
      have deep := below rest inParent
      rw [same]
      refine ⟨rest.take ((rule.birth d' unit a after ga).keep item ((spot parent).common ++ (spot parent).a :: rest) - (spot parent).common.length - 1) ++
        (rule.birth d' unit a after ga).ext item, ?_, valid.descends item _ active rooted born inParent _ (mem_cut rfl deep) _ covered⟩
      rw [next]
      refine .inr (.inl ⟨rooted, born, _, inParent, ?_⟩)
      obtain ⟨n, keeps⟩ : ∃ n, (rule.birth d' unit a after ga).keep item ((spot parent).common ++ (spot parent).a :: rest) = (spot parent).common.length + (n + 1) :=
        (Nat.exists_eq_add_of_lt deep).imp fun _ same => by rw [same, Nat.add_assoc]
      rw [keeps]
      simp [List.take_append, List.take_succ_cons, Nat.add_sub_cancel_left, List.take_of_length_le (Nat.le_add_right _ _)]
    · obtain ⟨was, keeps⟩ := valid.survives item active ⟨rooted, born⟩
      obtain ⟨rest, inItem, covered⟩ := ih item owned was
      exact ⟨rest, next ▸ Birth.lineage_survives ⟨rooted, born⟩ inItem, keeps _ covered⟩

/-- **A birth beside an item that stands at the spot's other sibling cuts nothing above it**: the provenance obligation, read at the
standing item. So a burst none of whose births re-roots owes its one spot nothing new. -/
theorem keeps_below {birth : Birth ctx.program Item} {live live' : Item → Prop} {cover cover' : Laws.Flow.Account → Item → Prop} {g : Lineage ctx.program}
    {parent item standing : Item} (valid : birth.Valid live live' cover cover' g parent) {spot : Spot ctx.program} (sibling : spot.a.Sibling spot.b)
    (active : live' item) (rooted : ¬ birth.rerooted item) (born : birth.born item) (stands : live' standing) (survives : birth.Survives standing)
    {rest' : List (Branch ctx.program)} (beyond : g standing (spot.common ++ spot.b :: rest')) (rest : List (Branch ctx.program))
    (inParent : g parent (spot.common ++ spot.a :: rest)) : spot.common.length < birth.keep item (spot.common ++ spot.a :: rest) :=
  valid.kept item _ standing _ _ _ _ _ _ active rooted born inParent stands survives beyond rfl rfl sibling

/-- **The pair of two bursts**, as K5b's rule places it: each pair its spot, two siblings the fan-out leaves unordered, each burst owing it. -/
structure Spotted (ctx : Ctx) (rule : Rule ctx.program) (first : RunLog) (start : State) (cover : State → Laws.Flow.Account → Item → Prop) (own own' : Item → Prop) (d : Option UnitKey)
    (log : RunLog) (s : State) (g : Lineage ctx.program) (spot : Item → Item → Spot ctx.program) : Prop where
  free : ∀ x y, Comes ctx rule own d log s g x → Comes ctx rule own' d log s g y → (spot x y).a.Sibling (spot x y).b ∧ ¬ (spot x y).a.Ordered (spot x y).b
  one : ∀ y, Comes ctx rule own' d log s g y → Spots ctx rule first start cover own d log s g fun x => spot x y
  other : ∀ x, Comes ctx rule own d log s g x → Spots ctx rule first start cover own' d log s g fun y => (spot x y).swap

theorem Spotted.symm {own own' : Item → Prop} {spot : Item → Item → Spot ctx.program} (spotted : Spotted ctx rule first start cover own own' d log s g spot) :
    Spotted ctx rule first start cover own' own d log s g fun y x => (spot x y).swap where
  free y x comes comes' := ⟨(spotted.free x y comes' comes).1.symm, (spotted.free x y comes' comes).1.unordered (spotted.free x y comes' comes).2⟩
  one := spotted.other
  other := spotted.one

/-- The account of an item of the one burst against an item of the other. -/
def Spot.account {program : Program} (spot : Spot program) : Laws.Flow.Account := spot.a.against spot.b

/-- **Any two items of two bursts lie in two accounts of one fan-out**, though no state holds the two. -/
theorem Spotted.beside {own own' : Item → Prop} {spot : Item → Item → Spot ctx.program} (spotted : Spotted ctx rule first start cover own own' d log s g spot) {x y : Item}
    (comes : Comes ctx rule own d log s g x) (comes' : Comes ctx rule own' d log s g y) : Beside' ctx.program (spot x y).account (spot x y).swap.account :=
  ⟨_, Branch.concurrent (spotted.free x y comes comes').1 (spotted.free x y comes comes').2⟩

/-- Each item of the one burst lies in its account against each of the other's, where it is. -/
theorem Spotted.lies (steps : Steps Registry.hooks ctx cover rule first start) (started : StartHolds ctx cover rule start)
    (pre : Derived Registry.hooks ctx rule none first start (rule.start start) d log s g) {own own' : Item → Prop} {spot : Item → Item → Spot ctx.program}
    (spotted : Spotted ctx rule first start cover own own' d log s g spot) {d' log' a ga} (trail : Trail ctx rule own d log s g d' log' a ga) {x y : Item} (owned : own x)
    (active : Active a x) (comes : Comes ctx rule own' d log s g y) : cover a (spot x y).account x := by
  obtain ⟨_, _, covered⟩ := trail.at_spot steps started pre (spotted.one y comes) x owned active
  exact covered

/-! ## The pairing -/

variable {inv : State → Prop} {ι : Type} {K : ι → Cover}

/-- The ghost's cover: the work of the item, of some kind, lies in the account. -/
def Covering (K : ι → Cover) (s : State) (account : Laws.Flow.Account) (item : Item) : Prop := ∃ i work key, itemAt work = item ∧ K i account s work key

/-- The kinds tell the work of an item apart, whatever account it lies in. -/
def Sorted (K : ι → Cover) : Prop := ∀ {i j account account' s work work' key key'}, K i account s work key → K j account' s work' key' → itemAt work = itemAt work' →
  i = j ∧ work = work' ∧ key = key'

/-- What the burst of an item holds: the item and every signal, or the signals of one batch. -/
inductive Bursts (s : State) : Item → (Item → Prop) → Prop where
  | drain {item} : (∀ k : UnitKey, s.queuedSignals[k]? = none) → Bursts s item fun other => other = item ∨ ∃ key, other = .signal key
  | batch {key signal} : s.queuedSignals[key]? = some signal → Bursts s (.signal key) fun other => ∃ key', other = .signal key' ∧ batchOf key' = batchOf key

/-- The side a burst is, its accounts by the spots, its keys those of its items and its batches those of its signals. -/
def sideOf (ctx : Ctx) (rule : Rule ctx.program) (own : Item → Prop) (d : Option UnitKey) (log : RunLog) (s : State) (g : Lineage ctx.program)
    (spot : Item → Item → Spot ctx.program) : Side' where
  accounts x y := (spot x y).account
  items := Comes ctx rule own d log s g
  keys key := ∃ work, Comes ctx rule own d log s g (itemAt work) ∧ Keyed work key
  batches batch := ∃ key, Comes ctx rule own d log s g (.signal key) ∧ batchOf key = batch

theorem ready_unique {work work' : Enabled} {a : State} (distinct : Distinct a) (ready : Ready work a) {d : Option UnitKey}
    (member : work' ∈ enabledUnits a d (idleChecks a) ++ rootFirst a) (same : itemAt work = itemAt work') : work = work' := by
  cases work' <;> cases work <;> first | (cases same; done) | skip
  · simp only [itemAt, Item.signal.injEq] at same
    subst same
    obtain ⟨queued, rfl⟩ := offered_signal member
    cases Option.some.inj (queued.symm.trans ready.1)
    rw [ready.2]
  · simp only [itemAt, Item.token.injEq] at same
    subst same
    rw [Option.some.inj ((mem_offered member).1.symm.trans ready)]
  · simp only [itemAt, Item.idle.injEq] at same
    have listed := mem_offered member
    have listed' := ready.1
    unfold idleChecks at listed listed'
    rw [scope_unique distinct (List.mem_filter.mp listed').1 (List.mem_filter.mp listed).1 same]

/-- The work an item's unit runs. -/
theorem work_of_fire {d : Option UnitKey} {unit : ClosureUnit} {a after : State} {keys : List UnitKey} {parent : Item}
    (fired : fire Registry.hooks ctx d unit a = some (.ok (keys, after))) (named : itemOf unit = some parent) :
    ∃ work, work ∈ enabledUnits a d (idleChecks a) ++ rootFirst a ∧ itemAt work = parent ∧ unitRun Registry.hooks ctx work a = .ok after := by
  have worked : ((enabledUnits a d (idleChecks a) ++ rootFirst a).find? unit.names).map (fun found => (runEnabled Registry.hooks ctx found a).map fun (key, after) =>
      ([key], { after with reporting := [] })) = some (.ok (keys, after)) → (∀ work, unit.names work = true → itemAt work = parent) →
      ∃ work, work ∈ enabledUnits a d (idleChecks a) ++ rootFirst a ∧ itemAt work = parent ∧ unitRun Registry.hooks ctx work a = .ok after := by
    intro fired names
    obtain ⟨work, found, ran⟩ := Option.map_eq_some_iff.mp fired
    refine ⟨work, List.mem_of_find?_eq_some found, names _ (List.find?_some found), ?_⟩
    simp only [unitRun]
    cases made : runEnabled Registry.hooks ctx work a with
    | error => rw [made] at ran; cases ran
    | ok pair => rw [made] at ran; cases ran; rfl
  cases unit with
  | round | finish => cases named
  | signal | token | idle =>
    cases named
    refine worked fired fun work names => ?_
    cases work <;> simp_all [ClosureUnit.names, itemAt]

theorem active_of_ready {work : Enabled} {a : State} (ready : Ready work a) : Active a (itemAt work) := by
  cases work with
  | signal => exact ⟨_, ready.1⟩
  | token => exact ⟨_, ready⟩
  | idle => exact ⟨⟨_, ready.1, rfl⟩, ready.2.2⟩

theorem burst_all {one : State → Act → Prop} {b m : State} {us : List Act} (burst : Confluent.Burst (reg ctx) one b us m) : ∀ u ∈ us, ∃ m, one m u := by
  induction burst with
  | nil => intro u member; cases member
  | snoc _ own _ ih =>
    intro u member
    rcases List.mem_append.mp member with inside | last
    · exact ih u inside
    · cases List.mem_singleton.mp last; exact ⟨_, own⟩

/-- What a burst runs, the ghost's derivation runs. -/
theorem trail_of_goes (pre : Derived Registry.hooks ctx rule none first start (rule.start start) d log s g)
    (distinct : ∀ {d' log' a ga}, Derived Registry.hooks ctx rule none first start (rule.start start) d' log' a ga → Distinct a)
    (rootless : ∀ {d' log' a ga}, Derived Registry.hooks ctx rule none first start (rule.start start) d' log' a ga → Rootless a) {us : List Act} {a : State} (goes : Goes (reg ctx) d s us a)
    (within : ∀ u ∈ us, ∃ work, u = .unit work ∧ own (itemAt work)) : ∃ log' ga, Trail ctx rule own d log s g (after (reg ctx) d us) log' a ga := by
  induction goes with
  | nil => exact ⟨_, _, .refl⟩
  | snoc _ enabled ran ih =>
    obtain ⟨log', ga, trail⟩ := ih fun u member => within u (List.mem_append_left _ member)
    obtain ⟨work, rfl, owned⟩ := within _ (List.mem_append_right _ List.mem_cons_self)
    obtain ⟨unit, keys, fired, drains, named⟩ := fire_of_act (ctx := ctx) (act := .unit work) (distinct (trail.derived pre)) (rootless (trail.derived pre)) enabled ran
    rw [Confluent.after_snoc]
    exact ⟨_, _, drains ▸ trail.snoc enabled.1 fired (named work rfl) owned⟩

/-- **One burst beside another, off the ghost.** Only what a burst queues in the other's batches is left to its units. -/
theorem bursting_of_spots (steps : Steps Registry.hooks ctx (Covering K) rule first start) (started : StartHolds ctx (Covering K) rule start) (sorted : Sorted K)
    (kinds : ∀ i, UnitKind ctx inv (K i)) (pre : Derived Registry.hooks ctx rule none first start (rule.start start) d log s g)
    (distinct : ∀ {d' log' a ga}, Derived Registry.hooks ctx rule none first start (rule.start start) d' log' a ga → Distinct a)
    (rootless : ∀ {d' log' a ga}, Derived Registry.hooks ctx rule none first start (rule.start start) d' log' a ga → Rootless a)
    {own own' : Item → Prop} {spot : Item → Item → Spot ctx.program} (spotted : Spotted ctx rule first start (Covering K) own own' d log s g spot) {work : Enabled} {x y : Item}
    (runs : itemAt work = x) (bursts : Bursts s x own) (enabled : actEnabled Registry.hooks ctx d (.unit work) s) (unrun : EnabledUnrun s d) (comes : Comes ctx rule own' d log s g y)
    (foreign : ∀ {vs b us m u t}, Goes (reg ctx) d s vs b →
      Confluent.Burst (reg ctx) ((sideOf ctx rule own' d log s g fun y x => (spot x y).swap).Mine K (sideOf ctx rule own d log s g spot)) s vs b →
      Confluent.Burst (reg ctx) ((sideOf ctx rule own d log s g spot).Mine K (sideOf ctx rule own' d log s g fun y x => (spot x y).swap)) b us m → inv m →
      (sideOf ctx rule own d log s g spot).Mine K (sideOf ctx rule own' d log s g fun y x => (spot x y).swap) m u → actRun Registry.hooks ctx u m = some t →
      ∀ k, (sideOf ctx rule own' d log s g fun y x => (spot x y).swap).batches (batchOf k) → t.queuedSignals[k]? = m.queuedSignals[k]?) :
    Bursting ctx inv K d s (.unit work) (sideOf ctx rule own d log s g spot) (sideOf ctx rule own' d log s g fun y x => (spot x y).swap) := by
  have laid : ∀ {d' log' a ga item}, Trail ctx rule own d log s g d' log' a ga → own item → Active a item → ∃ i work key, itemAt work = item ∧ Ready work a ∧ Keyed work key ∧
      ∀ other, Comes ctx rule own' d log s g other → K i (spot item other).account a work key := by
    intro d' log' a ga item trail owned active
    obtain ⟨i, work, key, same, lies⟩ := spotted.lies steps started pre trail owned active comes
    refine ⟨i, work, key, same, (kinds i).ready lies, (kinds i).keyed lies, fun other comes' => ?_⟩
    obtain ⟨j, work', key', same', lies'⟩ := spotted.lies steps started pre trail owned active comes'
    obtain ⟨rfl, rfl, rfl⟩ := sorted lies lies' (same.trans same'.symm)
    exact lies'
  have trails : ∀ {us a}, Goes (reg ctx) d s us a →
      Confluent.Burst (reg ctx) ((sideOf ctx rule own d log s g spot).Mine K (sideOf ctx rule own' d log s g fun y x => (spot x y).swap)) s us a →
      ∃ log' ga, Trail ctx rule own d log s g (after (reg ctx) d us) log' a ga := fun goes burst =>
    trail_of_goes pre distinct rootless goes fun u member => by
      obtain ⟨_, _, work, _, rfl, _, ⟨inside, _⟩, _⟩ := burst_all burst u member
      exact ⟨work, rfl, inside.1⟩
  have signalled : ∀ {d' log' a ga k signal}, Trail ctx rule own d log s g d' log' a ga → a.queuedSignals[k]? = some signal → own (.signal k) →
      Comes ctx rule own d log s g (.signal k) := fun trail queued owned => ⟨owned, _, _, _, _, trail, _, queued⟩
  have starts : own (itemAt work) ∧ Active s (itemAt work) := by
    refine ⟨by rw [runs]; cases bursts with | drain => exact .inl rfl | batch => exact ⟨_, rfl, rfl⟩, ?_⟩
    have member := mem_offered enabled.2
    cases work with
    | signal => exact ⟨_, member⟩
    | token => exact ⟨_, member.1⟩
    | idle scope => exact ⟨⟨_, member, Eq.refl _⟩, unrun scope (listed_unsignalled enabled.2 fun _ _ _ => nofun)⟩
  refine ⟨?_, ?_, ?_, foreign⟩
  · obtain ⟨i, work', key, same, ready, keyed, lies⟩ := laid .refl starts.1 starts.2
    obtain rfl : work' = work := ready_unique (distinct pre) ready enabled.2 same
    have comes : Comes ctx rule own d log s g (itemAt work') := ⟨starts.1, _, _, _, _, .refl, starts.2⟩
    refine ⟨i, work', key, rfl, lies, ⟨comes, work', comes, keyed⟩, fun batch same => ?_⟩
    cases work' with
    | signal k signal batch' => cases same; exact ⟨k, comes, ready.2.symm⟩
    | token | idle => cases same
  · intro us a _ goes burst k signal queued ⟨k', ⟨owned', _⟩, sibling⟩
    obtain ⟨log', ga, trail⟩ := trails goes burst
    have owned : own (.signal k) := by
      cases bursts with
      | drain => exact .inr ⟨_, rfl⟩
      | batch =>
        obtain ⟨_, named, batch⟩ := owned'
        cases named
        exact ⟨_, rfl, sibling.symm.trans batch⟩
    have comes := signalled trail queued owned
    obtain ⟨i, work', key, same, ready, keyed, lies⟩ := laid trail owned ⟨_, queued⟩
    cases work' with
    | signal k'' signal' batch =>
      simp only [itemAt, Item.signal.injEq] at same
      subst same
      cases Option.some.inj (queued.symm.trans ready.1)
      obtain rfl := ready.2
      obtain rfl : k'' = key := keyed
      exact ⟨⟨comes, .signal k'' signal (batchOf k''), comes, rfl⟩, i, lies⟩
    | token | idle => cases same
  · revert starts laid trails signalled
    intro laid trails signalled starts
    cases bursts with
    | drain =>
      refine .inl fun _ goes burst k signal queued => ?_
      obtain ⟨_, _, trail⟩ := trails goes burst
      exact ⟨k, signalled trail queued (.inr ⟨_, rfl⟩), rfl⟩
    | batch queued =>
      refine .inr ⟨_, _, queued, fun batch ⟨k, ⟨⟨_, named, same⟩, _⟩, inside⟩ => by cases named; exact inside.symm.trans same, ?_⟩
      rintro m work' ⟨i, _, key, named, lies, ⟨⟨⟨k, same, batch⟩, _⟩, _⟩, _⟩
      cases named
      have ready := (kinds i).ready (lies _ comes)
      cases work' with
      | signal k' signal' batch' =>
        cases same
        rw [Enabled.batch?, ready.2, batch]
      | token | idle => cases same

/-! ## Where no group ends beyond the two: one spot -/

section Standing

variable {own : Item → Prop} {y : Item} {spot : Spot ctx.program}

/-- **An item of the other burst stands through the burst, and the burst stays at their one spot**: each unit commutes with the standing
item, since the two part at unordered siblings, so it leaves it; and what it queues is not cut back beyond it. `grouped` is all a group
owes: a signal it re-roots stays at the spot. -/
theorem Trail.stands (lawful : Lawful ctx.program) (fit : ∀ s, inv s → Fit ctx.program s) (kinds : ∀ i, UnitKind ctx inv (K i))
    (steps : Steps Registry.hooks ctx (Covering K) rule first start) (started : StartHolds ctx (Covering K) rule start)
    (pre : Derived Registry.hooks ctx rule none first start (rule.start start) d log s g)
    (holds : ∀ {d' log' a ga}, Derived Registry.hooks ctx rule none first start (rule.start start) d' log' a ga → inv a)
    (free : spot.a.Sibling spot.b ∧ ¬ spot.a.Ordered spot.b)
    (spares : ∀ {d' log' a ga unit keys after parent}, Derived Registry.hooks ctx rule none first start (rule.start start) d' log' a ga → Trail ctx rule own d log s g d' log' a ga → fire Registry.hooks ctx d' unit a = some (.ok (keys, after)) →
      itemOf unit = some parent → own parent → Active a y → Active after y → (rule.birth d' unit a after ga).Survives y)
    (apart : ∀ {a : State} {work work' key key'}, inv a → Ready work a → Ready work' a → own (itemAt work) → itemAt work' = y → Keyed work key → Keyed work' key' → key ≠ key')
    (begins : ∀ item, own item → Active s item → At (Covering K s) g item spot) (there : Active s y ∧ At (Covering K s) g y spot.swap)
    (grouped : ∀ {d' log' a ga unit keys after parent item}, Derived Registry.hooks ctx rule none first start (rule.start start) d' log' a ga → Trail ctx rule own d log s g d' log' a ga → fire Registry.hooks ctx d' unit a = some (.ok (keys, after)) →
      itemOf unit = some parent → own parent → own item → Active after item → (rule.birth d' unit a after ga).rerooted item → At (Covering K a) ga parent spot →
      At (Covering K after) (rule.next d' unit a after ga) item spot)
    {d' log' a ga} (trail : Trail ctx rule own d log s g d' log' a ga) :
    (Active a y ∧ At (Covering K a) ga y spot.swap) ∧ ∀ item, own item → Active a item → At (Covering K a) ga item spot := by
  induction trail with
  | refl => exact ⟨there, begins⟩
  | @snoc d' log' a ga unit keys after parent trail running fired named mine ih =>
    obtain ⟨⟨stood, rest', beyond, j, work', key', same', lies'⟩, spots⟩ := ih
    have derived := trail.derived pre
    have valid := steps.births _ _ _ _ _ _ _ _ derived running fired named (holds_derived steps started derived)
    have next : rule.next d' unit a after ga = (rule.birth d' unit a after ga).lineage ga parent := by simp [Rule.next, named]
    have atParent := spots parent mine valid.consumed.1
    obtain ⟨rest, inParent, i, work, key, same, lies⟩ := atParent
    have at_ := holds derived
    obtain ⟨one, member, itemed, ran⟩ := work_of_fire fired named
    obtain rfl : work = one := ready_unique (fit a at_).settled.formed.distinct ((kinds i).ready lies) member (same.trans itemed.symm)
    have distinct := apart at_ ((kinds i).ready lies) ((kinds j).ready lies') (same ▸ mine) same' ((kinds i).keyed lies) ((kinds j).keyed lies')
    obtain ⟨stands, _⟩ := kinds_commute lawful fit (kinds i) (kinds j) ⟨_, Branch.concurrent free.1 free.2⟩ at_ lies lies' distinct ran
    have active' : Active after y := same' ▸ active_of_ready ((kinds j).ready (stands _ lies'))
    have survives := spares (trail.derived pre) trail fired named mine stood active'
    refine ⟨⟨active', rest', next ▸ Birth.lineage_survives survives beyond, j, work', key', same', stands _ lies'⟩, fun item owned active => ?_⟩
    by_cases rooted : (rule.birth d' unit a after ga).rerooted item
    · exact grouped (trail.derived pre) trail fired named mine owned active rooted ⟨rest, inParent, i, work, key, same, lies⟩
    by_cases born : (rule.birth d' unit a after ga).born item
    · obtain ⟨l, inItem, parts, covered⟩ := valid.bornAt active rooted born active' survives inParent beyond
        ⟨free.1, spot.common, ⟨rest, rfl⟩, rest', rfl⟩ ⟨i, work, key, same, lies⟩
      have deep := keeps_below valid free.1 active rooted born active' survives beyond rest inParent
      obtain ⟨n, keeps⟩ := Nat.exists_eq_add_of_lt deep
      refine ⟨rest.take n ++ (rule.birth d' unit a after ga).ext item, ?_, covered⟩
      rw [next]
      refine .inr (.inl ⟨rooted, born, _, inParent, ?_⟩)
      rw [keeps]
      simp [List.take_append, Nat.add_assoc, List.take_succ_cons, Nat.add_sub_cancel_left, List.take_of_length_le (Nat.le_add_right _ _)]
    · obtain ⟨was, keeps⟩ := valid.survives item active ⟨rooted, born⟩
      obtain ⟨rest, inItem, covered⟩ := spots item owned was
      exact ⟨rest, next ▸ Birth.lineage_survives ⟨rooted, born⟩ inItem, keeps _ covered⟩

/-- So one spot serves the whole burst. -/
theorem spots_of_standing (lawful : Lawful ctx.program) (fit : ∀ s, inv s → Fit ctx.program s) (kinds : ∀ i, UnitKind ctx inv (K i))
    (steps : Steps Registry.hooks ctx (Covering K) rule first start) (started : StartHolds ctx (Covering K) rule start)
    (pre : Derived Registry.hooks ctx rule none first start (rule.start start) d log s g)
    (holds : ∀ {d' log' a ga}, Derived Registry.hooks ctx rule none first start (rule.start start) d' log' a ga → inv a)
    (free : spot.a.Sibling spot.b ∧ ¬ spot.a.Ordered spot.b)
    (spares : ∀ {d' log' a ga unit keys after parent}, Derived Registry.hooks ctx rule none first start (rule.start start) d' log' a ga → Trail ctx rule own d log s g d' log' a ga → fire Registry.hooks ctx d' unit a = some (.ok (keys, after)) →
      itemOf unit = some parent → own parent → Active a y → Active after y → (rule.birth d' unit a after ga).Survives y)
    (apart : ∀ {a : State} {work work' key key'}, inv a → Ready work a → Ready work' a → own (itemAt work) → itemAt work' = y → Keyed work key → Keyed work' key' → key ≠ key')
    (begins : ∀ item, own item → Active s item → At (Covering K s) g item spot) (there : Active s y ∧ At (Covering K s) g y spot.swap)
    (grouped : ∀ {d' log' a ga unit keys after parent item}, Derived Registry.hooks ctx rule none first start (rule.start start) d' log' a ga → Trail ctx rule own d log s g d' log' a ga → fire Registry.hooks ctx d' unit a = some (.ok (keys, after)) →
      itemOf unit = some parent → own parent → own item → Active after item → (rule.birth d' unit a after ga).rerooted item → At (Covering K a) ga parent spot →
      At (Covering K after) (rule.next d' unit a after ga) item spot) : Spots ctx rule first start (Covering K) own d log s g fun _ => spot where
  starts := begins
  rooted _ trail running fired named mine owned active rooted := by
    have derived := trail.derived pre
    have valid := steps.births _ _ _ _ _ _ _ _ derived running fired named (holds_derived steps started derived)
    exact grouped (trail.derived pre) trail fired named mine owned active rooted
      ((trail.stands lawful fit kinds steps started pre holds free spares apart begins there grouped).2 _ mine valid.consumed.1)
  born _ trail running fired named mine owned active rooted born := by
    refine ⟨rfl, fun rest inParent => ?_⟩
    have derived := trail.derived pre
    have valid := steps.births _ _ _ _ _ _ _ _ derived running fired named (holds_derived steps started derived)
    have before := trail.stands lawful fit kinds steps started pre holds free spares apart begins there grouped
    have after_ := (trail.snoc running fired named mine).stands lawful fit kinds steps started pre holds free spares apart begins there grouped
    obtain ⟨⟨stood, _, beyond, _⟩, _⟩ := before
    exact keeps_below valid free.1 active rooted born after_.1.1 (spares (trail.derived pre) trail fired named mine stood after_.1.1) beyond rest inParent

/-- Two bursts that each stay at the one spot where their first items part. -/
theorem spotted_of_standing {cover : State → Laws.Flow.Account → Item → Prop} {own' : Item → Prop} (free : spot.a.Sibling spot.b ∧ ¬ spot.a.Ordered spot.b)
    (one : Spots ctx rule first start cover own d log s g fun _ => spot) (other : Spots ctx rule first start cover own' d log s g fun _ => spot.swap) :
    Spotted ctx rule first start cover own own' d log s g fun _ _ => spot :=
  ⟨fun _ _ _ _ => free, fun _ _ => one, fun _ _ => other⟩

end Standing

/-! ## Two batches: every item stood together -/

/-- What a birth queues is of no batch queued before it. -/
def Batched (ctx : Ctx) (rule : Rule ctx.program) (first : RunLog) (start : State) : Prop :=
  ∀ {d log s g unit keys after parent key}, Derived Registry.hooks ctx rule none first start (rule.start start) d log s g →
    fire Registry.hooks ctx d unit s = some (.ok (keys, after)) → itemOf unit = some parent → Active after (.signal key) →
    (rule.birth d unit s after g).rerooted (.signal key) ∨ (rule.birth d unit s after g).born (.signal key) →
    ∀ (key' : UnitKey) (signal : Signal), s.queuedSignals[key']? = some signal → batchOf key ≠ batchOf key'

/-- The signals of one batch. -/
def InBatch (batch : UnitKey) (item : Item) : Prop := ∃ key, item = .signal key ∧ batchOf key = batch

theorem Trail.dwindles (steps : Steps Registry.hooks ctx cover rule first start) (started : StartHolds ctx cover rule start) (batched : Batched ctx rule first start)
    (pre : Derived Registry.hooks ctx rule none first start (rule.start start) d log s g) {batch : UnitKey} {d' log' a ga}
    (trail : Trail ctx rule (InBatch batch) d log s g d' log' a ga) : ∀ item, InBatch batch item → Active a item → Active s item := by
  induction trail with
  | refl => exact fun _ _ active => active
  | @snoc d' log' a ga unit keys after parent trail running fired named mine ih =>
    rintro _ ⟨key, rfl, same⟩ active
    have derived := trail.derived pre
    have valid := steps.births _ _ _ _ _ _ _ _ derived running fired named (holds_derived steps started derived)
    obtain ⟨key', rfl, same'⟩ := mine
    obtain ⟨signal, queued⟩ := valid.consumed.1
    refine ih _ ⟨key, rfl, same⟩ (valid.survives _ active ⟨fun rooted => ?_, fun born => ?_⟩).1
    · exact batched derived fired named active (.inl rooted) _ _ queued (same.trans same'.symm)
    · exact batched derived fired named active (.inr born) _ _ queued (same.trans same'.symm)

/-- **Two batches, off the ghost's invariant alone**: every two of their signals stood together where the two bursts start. -/
theorem spotted_batches (steps : Steps Registry.hooks ctx cover rule first start) (started : StartHolds ctx cover rule start) (batched : Batched ctx rule first start)
    (pre : Derived Registry.hooks ctx rule none first start (rule.start start) d log s g) {one other : UnitKey}
    (free : ∀ x y, InBatch one x → InBatch other y → Active s x → Active s y → ∃ found : Spot ctx.program, At (cover s) g x found ∧ At (cover s) g y found.swap ∧ found.a.Sibling found.b ∧ ¬ found.a.Ordered found.b)
    (some_ : ∃ x y, (InBatch one x ∧ Active s x) ∧ InBatch other y ∧ Active s y) :
    ∃ spot, Spotted ctx rule first start cover (InBatch one) (InBatch other) d log s g spot := by
  have each : ∀ x y, ∃ spot : Option (Spot ctx.program), (InBatch one x ∧ Active s x) → (InBatch other y ∧ Active s y) →
      ∃ found, spot = some found ∧ At (cover s) g x found ∧ At (cover s) g y found.swap ∧ found.a.Sibling found.b ∧ ¬ found.a.Ordered found.b := by
    intro x y
    by_cases both : (InBatch one x ∧ Active s x) ∧ InBatch other y ∧ Active s y
    · obtain ⟨⟨inX, activeX⟩, inY, activeY⟩ := both
      exact (free x y inX inY activeX activeY).imp' some fun found met _ _ => ⟨found, rfl, met⟩
    · exact ⟨none, fun first second => absurd ⟨first, second⟩ both⟩
  obtain ⟨x0, y0, inX0, inY0⟩ := some_
  obtain ⟨spare, _⟩ := (each x0 y0).choose_spec inX0 inY0
  refine ⟨fun x y => (each x y).choose.getD spare, ?_⟩
  have all : ∀ x y, (InBatch one x ∧ Active s x) → (InBatch other y ∧ Active s y) → ∀ found, found = (each x y).choose.getD spare →
      At (cover s) g x found ∧ At (cover s) g y found.swap ∧ found.a.Sibling found.b ∧ ¬ found.a.Ordered found.b := by
    intro x y inX inY found same
    obtain ⟨chosen, is, rest⟩ := (each x y).choose_spec inX inY
    rw [is, Option.getD_some] at same
    exact same ▸ rest
  have comes : ∀ {batch item}, Comes ctx rule (InBatch batch) d log s g item → InBatch batch item ∧ Active s item := fun ⟨owned, _, _, _, _, trail, active⟩ =>
    ⟨owned, trail.dwindles steps started batched pre _ owned active⟩
  have never : ∀ {batch d' log' a ga unit keys after parent item}, Trail ctx rule (InBatch batch) d log s g d' log' a ga → a.status = .running →
      fire Registry.hooks ctx d' unit a = some (.ok (keys, after)) → itemOf unit = some parent → InBatch batch parent → InBatch batch item → Active after item →
      (rule.birth d' unit a after ga).rerooted item ∨ (rule.birth d' unit a after ga).born item → False := by
    rintro batch d' log' a ga unit keys after _ _ trail running fired named ⟨key', rfl, same'⟩ ⟨key, rfl, same⟩ active new
    have derived := trail.derived pre
    have valid := steps.births _ _ _ _ _ _ _ _ derived running fired named (holds_derived steps started derived)
    obtain ⟨signal, queued⟩ := valid.consumed.1
    exact batched derived fired named active new _ _ queued (same.trans same'.symm)
  refine ⟨fun x y inX inY => (all x y (comes inX) (comes inY) _ rfl).2.2, fun y inY => ⟨fun x inX active => (all x y ⟨inX, active⟩ (comes inY) _ rfl).1, ?_, ?_⟩,
    fun x inX => ⟨fun y inY active => (all x y (comes inX) ⟨inY, active⟩ _ rfl).2.1, ?_, ?_⟩⟩
  · exact fun _ trail running fired named mine owned active _ born => (never trail running fired named mine owned active (.inr born)).elim
  · exact fun _ trail running fired named mine owned active rooted => (never trail running fired named mine owned active (.inl rooted)).elim
  · exact fun _ trail running fired named mine owned active _ born => (never trail running fired named mine owned active (.inr born)).elim
  · exact fun _ trail running fired named mine owned active rooted => (never trail running fired named mine owned active (.inl rooted)).elim

/-! ## The schedules of one closure, off the ghost -/

/-- **What is left to the keys of two bursts**: the two share no key and no batch, and no unit of the one queued a batch of the other's or
stands in one. It names neither a state nor a kind. -/
structure Strangers (one other : Side') : Prop where
  keys : ∀ k, one.keys k → ¬ other.keys k
  batches : ∀ k, one.batches k → ¬ other.batches k
  first : ∀ k, one.keys k → ¬ other.batches k ∧ ¬ other.batches (batchOf k)
  second : ∀ k, other.keys k → ¬ one.batches k ∧ ¬ one.batches (batchOf k)

/-- **A unit touches its own signal and those it queues, and no other**: no new duty, its effect tells every cell it writes. -/
theorem Owing.signals {s t : State} {work : Enabled} {key : UnitKey} {effect : Bridge.Effect} {F : Footprint} {K : Cover} (fit : Fit ctx.program s)
    (owing : Owing ctx inv K s work key effect F) (ran : unitRun Registry.hooks ctx work s = .ok t) {k : UnitKey} (other : k ≠ key) (batch : batchOf k ≠ key) :
    t.queuedSignals[k]? = s.queuedSignals[k]? := by
  obtain ⟨_, _, kept⟩ := owing.local_ s ⟨fit.settled.toResting, fun base _ => .refl base s⟩ (fun c _ => .refl c s) _ () (lift_ok.mpr ran)
  refine ((kept (.signal k)).2 fun writes => ?_).1
  cases owing.told.writes _ writes with
  | own owned =>
    cases owned with
    | taking => exact other rfl
    | signal index => exact batch (batchOf_signalUnit key index)
  | taken _ _ held => cases held
  | removed _ _ _ clears => cases clears
  | ended _ _ _ _ is => rcases is with h | h <;> cases h

/-- So no unit of one burst touches a batch of the other. -/
theorem foreign_of_strangers (fit : ∀ s, inv s → Fit ctx.program s) (kinds : ∀ i, UnitKind ctx inv (K i)) {one other : Side'} (filled : ∃ k, other.items k)
    (apart : ∀ k, one.keys k → ¬ other.batches k ∧ ¬ other.batches (batchOf k)) {m t : State} {u : Act} (at_ : inv m) (mine : one.Mine K other m u)
    (ran : actRun Registry.hooks ctx u m = some t) (k : UnitKey) (theirs : other.batches (batchOf k)) : t.queuedSignals[k]? = m.queuedSignals[k]? := by
  obtain ⟨i, work, key, rfl, lies, ⟨_, inK⟩, _⟩ := mine
  obtain ⟨_, filled⟩ := filled
  obtain ⟨_, _, owing⟩ := (kinds i).owes at_ (lies _ filled)
  obtain ⟨one, two⟩ := apart key inK
  exact owing.signals (fit m at_) (toOption_some ran) (fun same => two (same ▸ theirs)) fun same => one (same ▸ theirs)

theorem Bursts.begins {x : Item} (bursts : Bursts s x own) : own x := by
  cases bursts with
  | drain => exact .inl rfl
  | batch => exact ⟨_, rfl, rfl⟩

theorem active_of_enabled {work : Enabled} (enabled : actEnabled Registry.hooks ctx d (.unit work) s) (unrun : EnabledUnrun s d) :
    Active s (itemAt work) := by
  have member := mem_offered enabled.2
  cases work with
  | signal => exact ⟨_, member⟩
  | token => exact ⟨_, member.1⟩
  | idle scope => exact ⟨⟨_, member, Eq.refl _⟩, unrun scope (listed_unsignalled enabled.2 fun _ _ _ => nofun)⟩

/-- **The pairing of two units enabled together, off the ghost**: each pair of the two bursts at its spot. -/
theorem pairing_of_spotted (steps : Steps Registry.hooks ctx (Covering K) rule first start) (started : StartHolds ctx (Covering K) rule start) (sorted : Sorted K)
    (fit : ∀ s, inv s → Fit ctx.program s) (kinds : ∀ i, UnitKind ctx inv (K i)) (pre : Derived Registry.hooks ctx rule none first start (rule.start start) d log s g)
    (distinct : ∀ {d' log' a ga}, Derived Registry.hooks ctx rule none first start (rule.start start) d' log' a ga → Distinct a)
    (rootless : ∀ {d' log' a ga}, Derived Registry.hooks ctx rule none first start (rule.start start) d' log' a ga → Rootless a)
    {own own' : Item → Prop} {spot : Item → Item → Spot ctx.program} (spotted : Spotted ctx rule first start (Covering K) own own' d log s g spot) {work work' : Enabled}
    {x y : Item} (runs : itemAt work = x) (runs' : itemAt work' = y) (bursts : Bursts s x own) (bursts' : Bursts s y own')
    (enabled : actEnabled Registry.hooks ctx d (.unit work) s) (enabled' : actEnabled Registry.hooks ctx d (.unit work') s) (unrun : EnabledUnrun s d)
    (strangers : Strangers (sideOf ctx rule own d log s g spot) (sideOf ctx rule own' d log s g fun y x => (spot x y).swap)) :
    Pairing ctx inv K d s (.unit work) (.unit work') := by
  have comes : Comes ctx rule own d log s g x := ⟨bursts.begins, _, _, _, _, .refl, runs ▸ active_of_enabled enabled unrun⟩
  have comes' : Comes ctx rule own' d log s g y := ⟨bursts'.begins, _, _, _, _, .refl, runs' ▸ active_of_enabled enabled' unrun⟩
  exact ⟨_, _, ⟨fun _ _ one other => spotted.beside one other, strangers.keys, strangers.batches⟩,
    bursting_of_spots steps started sorted kinds pre distinct rootless spotted runs bursts enabled unrun comes'
      fun _ _ _ at_ mine ran k theirs => foreign_of_strangers fit kinds ⟨_, comes'⟩ strangers.first at_ mine ran k theirs,
    bursting_of_spots steps started sorted kinds pre distinct rootless spotted.symm runs' bursts' enabled' unrun comes
      fun _ _ _ at_ mine ran k theirs => foreign_of_strangers fit kinds ⟨_, comes⟩ strangers.second at_ mine ran k theirs⟩

/-- Two signals enabled together are the heads of two batches. -/
theorem heads_apart (rootless : Rootless s) {k k' batch batch' : UnitKey} {signal signal' : Signal} (one : actEnabled Registry.hooks ctx d (.unit (.signal k signal batch)) s)
    (other : actEnabled Registry.hooks ctx d (.unit (.signal k' signal' batch')) s) (apart : k ≠ k') : batchOf k ≠ batchOf k' := by
  intro same
  obtain ⟨_, _, named, head, _⟩ := (mem_enabled_signal (mem_enabledUnits (rootless.listed one))).mp (rootless.listed one)
  obtain ⟨_, _, named', head', _⟩ := (mem_enabled_signal (mem_enabledUnits (rootless.listed other))).mp (rootless.listed other)
  cases named
  cases named'
  rcases UnitKey.breadth_total apart with before | after_
  · exact head'.least _ _ head.queued same before
  · exact head.least _ _ head'.queued same.symm after_

/-- **What the composition asks of one closure, off the ghost** (`schedulesAgree_of`). Two signals are paired by the ghost's invariant; what is
left of two tokens or idle checks is where a group's last signal parts from the other burst (`drains`, one spot where none does,
`spots_of_standing`). -/
theorem supplied_of_ghost (fit : ∀ s, inv s → Fit ctx.program s) (kinds : ∀ i, UnitKind ctx inv (K i)) (sorted : Sorted K)
    {log : RunLog} {start : State} (holds : ∀ d s, Reached ctx log start d s → inv s)
    (steps : Steps Registry.hooks ctx (Covering K) rule log { start with reporting := [] }) (started : StartHolds ctx (Covering K) rule { start with reporting := [] })
    (batched : Batched ctx rule log { start with reporting := [] }) (unrun : ∀ d s, Reached ctx log start d s → EnabledUnrun s d)
    (free : ∀ {d log' s g one other}, Derived Registry.hooks ctx rule none log { start with reporting := [] } (rule.start { start with reporting := [] }) d log' s g → one ≠ other →
      (∃ k signal batch, actEnabled Registry.hooks ctx d (.unit (.signal k signal batch)) s ∧ batchOf k = one) →
      (∃ k signal batch, actEnabled Registry.hooks ctx d (.unit (.signal k signal batch)) s ∧ batchOf k = other) →
      ∀ x y, InBatch one x → InBatch other y → Active s x → Active s y → ∃ found : Spot ctx.program, At (Covering K s) g x found ∧ At (Covering K s) g y found.swap ∧ found.a.Sibling found.b ∧ ¬ found.a.Ordered found.b)
    (drains : ∀ {d log' s g work work'}, Derived Registry.hooks ctx rule none log { start with reporting := [] } (rule.start { start with reporting := [] }) d log' s g →
      (∀ k : UnitKey, s.queuedSignals[k]? = none) → work ≠ work' → actEnabled Registry.hooks ctx d (.unit work) s → actEnabled Registry.hooks ctx d (.unit work') s →
      ∃ spot, Spotted ctx rule log { start with reporting := [] } (Covering K) (fun other => other = itemAt work ∨ ∃ key, other = .signal key) (fun other => other = itemAt work' ∨ ∃ key, other = .signal key) d log' s g spot)
    (strangers : ∀ {d log' s g own own' spot work work'}, Derived Registry.hooks ctx rule none log { start with reporting := [] } (rule.start { start with reporting := [] }) d log' s g →
      work ≠ work' → actEnabled Registry.hooks ctx d (.unit work) s → actEnabled Registry.hooks ctx d (.unit work') s → Bursts s (itemAt work) own → Bursts s (itemAt work') own' →
      Strangers (sideOf ctx rule own d log' s g spot) (sideOf ctx rule own' d log' s g fun y x => (spot x y).swap)) :
    Supplied ctx log start := by
  refine ⟨inv, ι, K, fit, kinds, holds, fun d s work work' ⟨log', reach⟩ enabled enabled' apart => ?_⟩
  obtain ⟨g, pre⟩ := derived_of_reaches (rule := rule) reach (rule.start _)
  have distinct : ∀ {d' log' a ga}, Derived Registry.hooks ctx rule none log { start with reporting := [] } (rule.start { start with reporting := [] }) d' log' a ga → Distinct a :=
    fun derived => (fit _ (holds _ _ ⟨_, derived.reaches⟩)).settled.formed.distinct
  have rootless : ∀ {d' log' a ga}, Derived Registry.hooks ctx rule none log { start with reporting := [] } (rule.start { start with reporting := [] }) d' log' a ga → Rootless a :=
    fun derived => (fit _ (holds _ _ ⟨_, derived.reaches⟩)).rootless
  have rootlessS : Rootless s := (fit s (holds d s ⟨log', reach⟩)).rootless
  by_cases quiet : ∀ k : UnitKey, s.queuedSignals[k]? = none
  · obtain ⟨spot, spotted⟩ := drains pre quiet apart enabled enabled'
    exact pairing_of_spotted steps started sorted fit kinds pre distinct rootless spotted rfl rfl (.drain quiet) (.drain quiet) enabled enabled' (unrun d s ⟨log', reach⟩)
      (strangers pre apart enabled enabled' (.drain quiet) (.drain quiet))
  · have signal_ : ∀ {work}, actEnabled Registry.hooks ctx d (.unit work) s → ∃ k signal batch, work = .signal k signal batch := by
      intro work enabled
      obtain ⟨k, some_⟩ := Classical.not_forall.mp quiet
      obtain ⟨signal, queued⟩ := Option.ne_none_iff_exists'.mp some_
      obtain ⟨k, signal, rfl, _⟩ := (mem_enabled_signal queued).mp (rootlessS.listed enabled)
      exact ⟨_, _, _, rfl⟩
    obtain ⟨k, signal, batch, rfl⟩ := signal_ enabled
    obtain ⟨k', signal', batch', rfl⟩ := signal_ enabled'
    have queued := mem_enabledUnits (rootlessS.listed enabled)
    have queued' := mem_enabledUnits (rootlessS.listed enabled')
    have keys : k ≠ k' := by
      rintro rfl
      obtain ⟨_, _, named, _⟩ := (mem_enabled_signal queued).mp (rootlessS.listed enabled)
      obtain ⟨_, _, named', _⟩ := (mem_enabled_signal queued').mp (rootlessS.listed enabled')
      cases named; cases named'
      cases Option.some.inj (queued.symm.trans queued')
      exact apart rfl
    have batches := heads_apart rootlessS enabled enabled' keys
    obtain ⟨spot, spotted⟩ := spotted_batches steps started batched pre (free pre batches ⟨_, _, _, enabled, rfl⟩ ⟨_, _, _, enabled', rfl⟩)
      ⟨_, _, ⟨⟨k, rfl, rfl⟩, _, queued⟩, ⟨k', rfl, rfl⟩, _, queued'⟩
    exact pairing_of_spotted steps started sorted fit kinds pre distinct rootless spotted rfl rfl (.batch queued) (.batch queued') enabled enabled' (unrun d s ⟨log', reach⟩)
      (strangers pre apart enabled enabled' (.batch queued) (.batch queued'))

end Kernel.Proofs.Concurrency.Equal
