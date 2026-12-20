module

public import Kernel.Proofs.Concurrency.EqualGroups
import all Kernel.State
import all Kernel.Step.Order

/-! # Spike: two bursts beside each other, the signals that end a group among them

A token or an idle check runs with every signal it leads to, a signal with its batch. Each signal of a burst was there where the burst
starts, or descends, by its key, from one that was, from the unit the burst starts with or from a group open there (`home`), and lies
wherever that home lay (`Trail.homed`). So where two bursts part is read where both start. -/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Equal

open Kernel Kernel.Step Kernel.Laws.State Kernel.Laws.Step Kernel.Proofs.Concurrency.Ghost Kernel.Proofs.Concurrency.Paired

/-! ## The home of a signal -/

/-- The key of a root and a path. -/
def keyAt (root : UnitRoot) (path : List UnitStep) : UnitKey := ⟨root, path, (Spine.ofPath path).val, rfl⟩

theorem keyAt_eta (key : UnitKey) : keyAt key.root key.path = key := by
  obtain ⟨root, path, spine, ok⟩ := key
  subst ok
  rfl

open Classical in
/-- The nearest signal held whose key begins the path. -/
noncomputable def seat (owed : UnitKey → Prop) (root : UnitRoot) : List UnitStep → Option UnitKey
  | [] => if owed (keyAt root []) then some (keyAt root []) else none
  | step :: above => if owed (keyAt root (step :: above)) then some (keyAt root (step :: above)) else seat owed root above

theorem seat_owed {owed : UnitKey → Prop} {root : UnitRoot} {path : List UnitStep} {key : UnitKey} (found : seat owed root path = some key) : owed key := by
  induction path with
  | nil =>
    unfold seat at found
    split at found
    · next holds => cases found; exact holds
    · cases found
  | cons step above ih =>
    unfold seat at found
    split at found
    · next holds => cases found; exact holds
    · exact ih found

theorem seat_none {owed : UnitKey → Prop} {root : UnitRoot} {path : List UnitStep} (none_ : ∀ above, above <:+ path → ¬ owed (keyAt root above)) : seat owed root path = none := by
  induction path with
  | nil => simp [seat, none_ [] (List.suffix_refl _)]
  | cons step above ih => simp [seat, none_ _ (List.suffix_refl _), ih fun _ inside => none_ _ (inside.trans (List.suffix_cons _ _))]

variable {ctx : Ctx} {G : Groups} {cover : State → Laws.Flow.Account → Item → Prop} {s after : State} {g : Lineage ctx.program} {x y z p x0 y0 : Item}

/-- What an item of a burst descends from where the burst starts: a signal queued or a group open there, else `first`. -/
noncomputable def home (G : Groups) (s : State) (first : Item) : Item → Item
  | .signal key => ((seat (fun k => G.Held s (.signal k)) key.root key.path).map Item.signal).getD first
  | _ => first

theorem home_held {first : Item} (active : Active s first) (x : Item) : G.Held s (home G s first x) := by
  cases x with
  | signal key =>
    simp only [home]
    cases found : seat (fun k => G.Held s (.signal k)) key.root key.path with
    | none => exact .inl active
    | some k => exact seat_owed (owed := fun k => G.Held s (.signal k)) found
  | token | idle | parked => exact .inl active

theorem home_signal {first : Item} {key : UnitKey} (held : G.Held s (.signal key)) : home G s first (.signal key) = .signal key := by
  have found : seat (fun k => G.Held s (.signal k)) key.root key.path = some key := by
    have here : G.Held s (.signal (keyAt key.root key.path)) := (keyAt_eta key).symm ▸ held
    cases same : key.path with
    | nil => rw [same] at here; rw [seat, if_pos here, ← same, keyAt_eta]
    | cons => rw [same] at here; rw [seat, if_pos here, ← same, keyAt_eta]
  simp [home, found]

/-- The unit key of an item's unit. -/
def KeyOf : Item → UnitKey → Prop
  | .signal unit, key | .token unit, key => unit = key
  | .idle scope, key => UnitKey.idleUnit? scope = some key
  | .parked _, _ => False

theorem home_push {first : Item} {key : UnitKey} {step : UnitStep} (not : ¬ G.Held s (.signal (key.push step))) :
    home G s first (.signal (key.push step)) = ((seat (fun k => G.Held s (.signal k)) key.root key.path).map Item.signal).getD first := by
  have here : ¬ G.Held s (.signal (keyAt key.root (step :: key.path))) := fun owed => not (by rw [← keyAt_eta (key.push step)]; exact owed)
  simp only [home, UnitKey.push, seat, if_neg here]

section Drain

variable {G : Option UnitKey → Groups} {inv : State → Prop} {ι : Type} {K : ι → Cover} {rule : Rule ctx.program} {fans : Fans ctx.program} {base : Rule ctx.program} {first : RunLog} {start : State} {d : Option UnitKey} {log : RunLog}

/-- **What the unit keys say**, of every closure and of no feature: a unit's signals and the groups it opens have keys below its own, and a group
an earlier closure opened, which the unit wakes, has the unit's home in every burst that brings it; no
live token or idle check is keyed below a signal held, what the ghost no longer holds does not come again, and two live units have two keys. -/
structure Keys (ctx : Ctx) (G : Option UnitKey → Groups) (rule : Rule ctx.program) (first : RunLog) (start : State) : Prop where
  child : ∀ {d log s g unit keys after p key}, Derived Registry.hooks ctx rule none first start (rule.start start) d log s g → fire Registry.hooks ctx d unit s = some (.ok (keys, after)) →
    itemOf unit = some p → ¬ (G d).Held s (.signal key) → (G unit.draining).Held after (.signal key) → (∃ own step, KeyOf p own ∧ key = own.push step) ∨
      ∀ {d0 log0 s0 g0 own x0}, Derived Registry.hooks ctx rule none first start (rule.start start) d0 log0 s0 g0 → Trail ctx rule own d0 log0 s0 g0 d log s g → own p → home (G d0) s0 x0 (.signal key) = home (G d0) s0 x0 p
  unowed : ∀ {d log s g x key above}, Derived Registry.hooks ctx rule none first start (rule.start start) d log s g → Active s x → (∀ k, x ≠ .signal k) → KeyOf x key → above <:+ key.path →
    ¬ (G d).Held s (.signal (keyAt key.root above))
  once : ∀ {d log s g own d' log' a ga unit keys after p x}, Derived Registry.hooks ctx rule none first start (rule.start start) d log s g → Trail ctx rule own d log s g d' log' a ga → Derived Registry.hooks ctx rule none first start (rule.start start) d' log' a ga →
    fire Registry.hooks ctx d' unit a = some (.ok (keys, after)) → itemOf unit = some p → (G d).Held s x → ¬ (G d').Held a x → ¬ (G unit.draining).Held after x
  apart : ∀ {d log s g x y key}, Derived Registry.hooks ctx rule none first start (rule.start start) d log s g → Active s x → Active s y → KeyOf x key → KeyOf y key → x = y

theorem keyOf_unique {key key' : UnitKey} (one : KeyOf x key) (other : KeyOf x key') : key = key' := by
  cases x with
  | signal | token => exact (show _ = key from one).symm.trans other
  | idle => exact Option.some.inj ((show _ = some key from one).symm.trans other)
  | parked => exact one.elim

variable {own own' : Item → Prop}

theorem Bursts.inside (bursts : Bursts s x0 own) (mine : own x) : x = x0 ∨ ∃ key, x = .signal key := by
  cases bursts with
  | drain => exact mine
  | batch => exact .inr (mine.imp fun _ both => both.1)

/-- The home of what is held where the burst starts is the item itself. -/
theorem home_self (bursts : Bursts s x0 own) (held : (G d).Held s x) (mine : own x) : home (G d) s x0 x = x := by
  rcases bursts.inside mine with rfl | ⟨key, rfl⟩
  · cases x with
    | signal => exact home_signal held
    | token | idle | parked => rfl
  · exact home_signal held

/-- A signal the burst queues, or a group it opens, has its parent's home. -/
theorem home_child (keyed : Keys ctx G rule first start) (pre : Derived Registry.hooks ctx rule none first start (rule.start start) d log s g) (bursts : Bursts s x0 own)
    (active0 : Active s x0) {d' log' a ga unit keys} (trail : Trail ctx rule own d log s g d' log' a ga) (fired : fire Registry.hooks ctx d' unit a = some (.ok (keys, after)))
    (named : itemOf unit = some p) (mine : own p) (new : ¬ (G d').Held a x) (held : (G unit.draining).Held after x) (inside : own x) : home (G d) s x0 x = home (G d) s x0 p := by
  have notHeld : ¬ (G d).Held s x := fun was => keyed.once pre trail (trail.derived pre) fired named was new held
  rcases bursts.inside inside with rfl | ⟨key, rfl⟩
  · exact absurd (.inl active0) notHeld
  rcases keyed.child (trail.derived pre) fired named new held with ⟨above, step, keyedP, rfl⟩ | woken
  case inr => exact woken pre trail mine
  rw [home_push notHeld]
  cases p with
  | signal k =>
    cases (show k = above from keyedP)
    rfl
  | token | idle | parked =>
    obtain rfl := (bursts.inside mine).resolve_right fun ⟨_, same⟩ => by cases same
    have none_ : seat (fun k => (G d).Held s (.signal k)) above.root above.path = none :=
      seat_none fun _ suffix => keyed.unowed pre active0 (fun _ same => by cases same) keyedP suffix
    rw [none_]
    rfl

/-- **Whatever a burst holds lies wherever its home lay** when the burst started, at every state of the burst and whatever the other item is. -/
theorem Trail.homed (turns : Turns ctx G cover fans base first start) (keyed : Keys ctx G (gathered fans base) first start)
    (pre : Derived Registry.hooks ctx (gathered fans base) none first start ((gathered fans base).start start) d log s g) (bursts : Bursts s x0 own) (active0 : Active s x0)
    {d' log' a ga} (trail : Trail ctx (gathered fans base) own d log s g d' log' a ga) :
    ∀ x, own x → (G d').Held a x → own (home (G d) s x0 x) ∧ ∀ spot, At ((G d).Covers cover s) g (home (G d) s x0 x) spot → At ((G d').Covers cover a) ga x spot := by
  induction trail with
  | refl => exact fun x inside held => ⟨(home_self bursts held inside).symm ▸ inside, fun spot there => home_self bursts held inside ▸ there⟩
  | @snoc d' log' a ga unit keys after p trail running fired named mine ih =>
    intro x inside held
    have derived := trail.derived pre
    have turn := turns.turn derived running fired named
    by_cases was : (G d').Held a x
    · exact ⟨(ih x inside was).1, fun spot there => kept_at turn named (turns.grouped derived) was held ((ih x inside was).2 spot there)⟩
    · rw [home_child keyed pre bursts active0 trail fired named mine was held inside]
      obtain ⟨own_, there_⟩ := ih p mine (.inl turn.consumed.1)
      exact ⟨own_, fun spot there => new_at turn named (turns.grouped (derived.snoc running fired)) was held ((there_ spot there).live turn.consumed.1)⟩

/-! ## What the other burst starts with stands -/

theorem keyOf_keyed {work : Enabled} {key : UnitKey} (keyed : Keyed work key) : KeyOf (itemAt work) key := by cases work <;> exact keyed

/-- **An item of the other burst stands through the whole burst**, in every account that covered it, and no item of the burst ends a group
that holds it. -/
theorem Trail.beside (lawful : Lawful ctx.program) (fit : ∀ s, inv s → Fit ctx.program s) (kinds : ∀ i, UnitKind ctx inv (K i)) (sorted : Sorted K)
    (turns : Turns ctx G (Covering K) fans base first start) (keyed : Keys ctx G (gathered fans base) first start)
    (holds : ∀ {d' log' a ga}, Derived Registry.hooks ctx (gathered fans base) none first start ((gathered fans base).start start) d' log' a ga → inv a)
    (pre : Derived Registry.hooks ctx (gathered fans base) none first start ((gathered fans base).start start) d log s g) (bursts : Bursts s x0 own)
    (active0 : Active s x0) (stands : Active s y0) (other : ¬ own y0) (foes : ∀ x, own x → ¬ Mates s x y0)
    {d' log' a ga} (trail : Trail ctx (gathered fans base) own d log s g d' log' a ga) :
    (Active a y0 ∧ ∀ account, Covering K s account y0 → Covering K a account y0) ∧
      (∀ x, own x → (G d').Held a x → Active a x ∨ ¬ (G d).Held s x → (G d).Clear s (home (G d) s x0 x) y0) ∧
      ∀ x, (G d).Held s x → (G d').Held a x → (G d').Clear a x y0 → (G d).Clear s x y0 := by
  induction trail with
  | refl =>
    refine ⟨⟨stands, fun _ covered => covered⟩, fun x inside held either => ?_, fun _ _ _ clear => clear⟩
    rw [home_self bursts held inside]
    exact (turns.grouped pre).clear (either.resolve_right fun not => not held) stands fun same => other (same ▸ inside)
  | @snoc d' log' a ga unit keys after p trail running fired named mine ih =>
    obtain ⟨⟨stood, covers⟩, clears, back⟩ := ih
    have derived := trail.derived pre
    have derived' := derived.snoc running fired
    have turn := turns.turn derived running fired named
    have activeP := turn.consumed.1
    have clear := clears p mine (.inl activeP) (.inl activeP)
    obtain ⟨ownHome, homed⟩ := trail.homed turns keyed pre bursts active0 p mine (.inl activeP)
    obtain ⟨spot, met⟩ := (turns.partings pre).met _ _ (home_held active0 p) (.inl stands) clear
    have free : ¬ spot.a.Ordered spot.b := fun ordered => foes _ ownHome (met.mates ordered)
    obtain ⟨_, _, i, work, key, same, lies⟩ := (homed spot met.left).live activeP
    obtain ⟨_, _, covered⟩ := met.right.live stands
    obtain ⟨j, work', key', same', lies'⟩ := covers _ covered
    have at_ := holds derived
    obtain ⟨one, member, itemed, ran⟩ := work_of_fire fired named
    obtain rfl : work = one := ready_unique (fit a at_).settled.formed.distinct ((kinds i).ready lies) member (same.trans itemed.symm)
    have distinct : key ≠ key' := by
      rintro rfl
      exact other (keyed.apart derived activeP stood (same ▸ keyOf_keyed ((kinds i).keyed lies)) (same' ▸ keyOf_keyed ((kinds j).keyed lies')) ▸ mine)
    obtain ⟨keeps, _⟩ := kinds_commute lawful fit (kinds i) (kinds j) ⟨_, Branch.concurrent met.sibling free⟩ at_ lies lies' distinct ran
    have stood' : Active after y0 := same' ▸ active_of_ready ((kinds j).ready (keeps _ lies'))
    have back' : ∀ x, (G d).Held s x → (G unit.draining).Held after x → (G unit.draining).Clear after x y0 → (G d).Clear s x y0 := fun x was held clear => by
      have between : (G d').Held a x := Classical.byContradiction fun not => keyed.once pre trail (trail.derived pre) fired named was not held
      exact back x was between (turn.clear x y0 between (.inl stood) held (.inl stood') clear)
    refine ⟨⟨stood', fun account covered => ?_⟩, fun x inside held either => ?_, back'⟩
    · obtain ⟨j', work'', key'', same'', lies''⟩ := covers account covered
      obtain ⟨rfl, rfl, rfl⟩ := sorted lies' lies'' (same'.trans same''.symm)
      exact ⟨_, _, _, same', keeps _ lies''⟩
    · by_cases was : (G d').Held a x
      · by_cases live : Active a x ∨ ¬ (G d).Held s x
        · exact clears x inside was live
        · obtain ⟨notLive, heldS⟩ := not_or.mp live
          have heldS := Classical.not_not.mp heldS
          have active := either.resolve_right fun not => not heldS
          rw [home_self bursts heldS inside]
          exact back' x heldS held ((turns.grouped derived').clear active stood' fun same => other (same ▸ inside))
      · rw [home_child keyed pre bursts active0 trail fired named mine was held inside]
        exact clear

/-! ## The spots of two bursts -/

/-- Two bursts end no one group, and none that holds one the other ends. -/
def Rivals (ctx : Ctx) (G : Option UnitKey → Groups) (rule : Rule ctx.program) (first : RunLog) (start : State) : Prop :=
  ∀ {d log s g x0 y0 x y own own'}, Derived Registry.hooks ctx rule none first start (rule.start start) d log s g → Bursts s x0 own → Bursts s y0 own' → Active s x0 → Active s y0 →
    (∀ x y, own x → own' y → Active s x → Active s y → x ≠ y ∧ ¬ Mates s x y) → Comes ctx rule own d log s g x → Comes ctx rule own' d log s g y →
    (G d).owed s (home (G d) s x0 x) → (G d).owed s (home (G d) s y0 y) → (G d).Clear s (home (G d) s x0 x) (home (G d) s y0 y)

/-- The homes of what two bursts hold are clear of each other. -/
theorem Turns.clears (lawful : Lawful ctx.program) (fit : ∀ s, inv s → Fit ctx.program s) (kinds : ∀ i, UnitKind ctx inv (K i)) (sorted : Sorted K)
    (turns : Turns ctx G (Covering K) fans base first start) (keyed : Keys ctx G (gathered fans base) first start) (rivals : Rivals ctx G (gathered fans base) first start)
    (holds : ∀ {d' log' a ga}, Derived Registry.hooks ctx (gathered fans base) none first start ((gathered fans base).start start) d' log' a ga → inv a)
    (pre : Derived Registry.hooks ctx (gathered fans base) none first start ((gathered fans base).start start) d log s g) (bursts : Bursts s x0 own) (bursts' : Bursts s y0 own')
    (active0 : Active s x0) (active0' : Active s y0) (foes : ∀ x y, own x → own' y → Active s x → Active s y → x ≠ y ∧ ¬ Mates s x y) :
    ∀ x y, Comes ctx (gathered fans base) own d log s g x → Comes ctx (gathered fans base) own' d log s g y →
      (G d).Clear s (home (G d) s x0 x) (home (G d) s y0 y) := by
  have homed : ∀ {x0 x : Item} {own : Item → Prop}, Bursts s x0 own → Active s x0 → Comes ctx (gathered fans base) own d log s g x → own (home (G d) s x0 x) :=
    fun bursts active0 ⟨inside, _, _, _, _, trail, active⟩ => (trail.homed turns keyed pre bursts active0 _ inside (.inl active)).1
  have side : ∀ {x0 x y : Item} {own own' : Item → Prop}, Bursts s x0 own → Active s x0 → (∀ x y, own x → own' y → Active s x → Active s y → x ≠ y ∧ ¬ Mates s x y) →
      Comes ctx (gathered fans base) own d log s g x → own' y → Active s y → (G d).Clear s (home (G d) s x0 x) y :=
    fun bursts active0 foes ⟨inside, _, _, _, _, trail, active⟩ other stands => (trail.beside lawful fit kinds sorted turns keyed holds pre bursts active0 stands
      (fun mine => (foes _ _ mine other stands stands).1 rfl) fun _ mine mates => (foes _ _ mine other mates.1 stands).2 mates).2.1 _ inside (.inl active) (.inl active)
  intro x y comes comes'
  rcases home_held (G := G d) active0' y with live | owed
  · exact side bursts active0 foes comes (homed bursts' active0' comes') live
  rcases home_held (G := G d) active0 x with live | owed'
  · exact (side bursts' active0' (fun y x inY inX activeY activeX => ⟨Ne.symm (foes x y inX inY activeX activeY).1, fun mates => (foes x y inX inY activeX activeY).2 mates.symm⟩)
      comes' (homed bursts active0 comes) live).symm
  · exact rivals pre bursts bursts' active0 active0' foes comes comes' owed' owed

open Classical in
/-- **Two bursts part pair by pair**: each pair where its two homes part, a group either burst ends among them. Two tokens or idle checks, each
with every signal it leads to, and two batches alike. -/
theorem Turns.spotted (lawful : Lawful ctx.program) (fit : ∀ s, inv s → Fit ctx.program s) (kinds : ∀ i, UnitKind ctx inv (K i)) (sorted : Sorted K)
    (turns : Turns ctx G (Covering K) fans base first start) (keyed : Keys ctx G (gathered fans base) first start) (rivals : Rivals ctx G (gathered fans base) first start)
    (holds : ∀ {d' log' a ga}, Derived Registry.hooks ctx (gathered fans base) none first start ((gathered fans base).start start) d' log' a ga → inv a)
    (pre : Derived Registry.hooks ctx (gathered fans base) none first start ((gathered fans base).start start) d log s g) (bursts : Bursts s x0 own) (bursts' : Bursts s y0 own')
    (active0 : Active s x0) (active0' : Active s y0) (foes : ∀ x y, own x → own' y → Active s x → Active s y → x ≠ y ∧ ¬ Mates s x y) :
    ∃ spot, Spotted ctx (gathered fans base) first start (Covering K) own own' d log s g spot := by
  have met := (turns.partings pre).met
  have homed : ∀ {x0 x : Item} {own : Item → Prop}, Bursts s x0 own → Active s x0 → Comes ctx (gathered fans base) own d log s g x → own (home (G d) s x0 x) :=
    fun bursts active0 ⟨inside, _, _, _, _, trail, active⟩ => (trail.homed turns keyed pre bursts active0 _ inside (.inl active)).1
  have clear := turns.clears lawful fit kinds sorted keyed rivals holds pre bursts bursts' active0 active0' foes
  obtain ⟨spare, _⟩ := met x0 y0 (.inl active0) (.inl active0') ((turns.grouped pre).clear active0 active0' (foes x0 y0 bursts.begins bursts'.begins active0 active0').1)
  -- The spot of a pair is chosen by the two homes alone, so an item born keeps its parent's.
  let spot : Item → Item → Spot ctx.program := fun x y => if found : ∃ spot, Met (G d) (Covering K) s g (home (G d) s x0 x) (home (G d) s y0 y) spot then found.choose else spare
  have at_ : ∀ x y, Comes ctx (gathered fans base) own d log s g x → Comes ctx (gathered fans base) own' d log s g y →
      Met (G d) (Covering K) s g (home (G d) s x0 x) (home (G d) s y0 y) (spot x y) := fun x y comes comes' => by
    have found := met _ _ (home_held active0 x) (home_held active0' y) (clear x y comes comes')
    simp only [spot, dif_pos found]
    exact found.choose_spec
  have spots : ∀ {x0 : Item} {own : Item → Prop} (_ : Bursts s x0 own) (_ : Active s x0) (place : Item → Spot ctx.program) (_ : ∀ {x x'}, home (G d) s x0 x = home (G d) s x0 x' → place x = place x')
      (_ : ∀ x, Comes ctx (gathered fans base) own d log s g x → At ((G d).Covers (Covering K) s) g (home (G d) s x0 x) (place x)),
      Spots ctx (gathered fans base) first start (Covering K) own d log s g place := fun bursts active0 place same there => {
    starts := fun item inside active => by
      have := there item ⟨inside, _, _, _, _, .refl, active⟩
      rw [home_self bursts (.inl active) inside] at this
      exact this.live active
    born := fun _ trail _ fired named mine inside active _ born => by
      have new : ¬ (G _).Held _ _ := fun held => held.elim born.2.1 fun owed => born.2.2 ((turns.grouped (trail.derived pre)).ends _ owed)
      refine ⟨same (home_child keyed pre bursts active0 trail fired named mine new (.inl active) inside), fun rest _ => ?_⟩
      simp [gathered]
    rooted := fun _ trail running fired named mine inside active _ =>
      (((trail.snoc running fired named mine).homed turns keyed pre bursts active0 _ inside (.inl active)).2 _ (there _ ⟨inside, _, _, _, _, trail.snoc running fired named mine, active⟩)).live active }
  refine ⟨spot, fun x y comes comes' => ⟨(at_ x y comes comes').sibling, fun ordered => ?_⟩,
    fun y comes' => spots bursts active0 _ (fun same => by simp only [spot, same]) fun x comes => (at_ x y comes comes').left,
    fun x comes => spots bursts' active0' _ (fun same => by simp only [spot, same]) fun y comes' => (at_ x y comes comes').right⟩
  have mates := (at_ x y comes comes').mates ordered
  exact (foes _ _ (homed bursts active0 comes) (homed bursts' active0' comes') mates.1 mates.2.1).2 mates

theorem enabled_unique {work work' : Enabled} (distinct : Distinct s) (one : work ∈ enabledUnits s d (idleChecks s)) (other : work' ∈ enabledUnits s d (idleChecks s))
    (same : itemAt work = itemAt work') : work = work' := by
  cases work' <;> cases work <;> first | (cases same; done) | skip
  · simp only [itemAt, Item.signal.injEq] at same
    subst same
    obtain ⟨_, _, named, _⟩ := (mem_enabled_signal (mem_enabledUnits one)).mp one
    obtain ⟨_, _, named', _⟩ := (mem_enabled_signal (mem_enabledUnits other)).mp other
    cases named; cases named'
    rw [Option.some.inj ((mem_enabledUnits one).symm.trans (mem_enabledUnits other))]
  · simp only [itemAt, Item.token.injEq] at same
    subst same
    rw [Option.some.inj ((mem_enabledUnits one).1.symm.trans (mem_enabledUnits other).1)]
  · simp only [itemAt, Item.idle.injEq] at same
    have listed := mem_enabledUnits one
    have listed' := mem_enabledUnits other
    unfold idleChecks at listed listed'
    rw [scope_unique distinct (List.mem_filter.mp listed).1 (List.mem_filter.mp listed').1 same]

/-- Two units enabled together start two bursts that share no item and no batch. -/
theorem bursts_of_enabled {work work' : Enabled} (enabled : actEnabled Registry.hooks ctx d (.unit work) s) (enabled' : actEnabled Registry.hooks ctx d (.unit work') s) (apart : work ≠ work')
    (distinct : Distinct s) (rootless : Rootless s) :
    ∃ own own', Bursts s (itemAt work) own ∧ Bursts s (itemAt work') own' ∧ ∀ x y, own x → own' y → Active s x → Active s y → x ≠ y ∧ ¬ Mates s x y := by
  by_cases quiet : ∀ k : UnitKey, s.queuedSignals[k]? = none
  · refine ⟨_, _, .drain quiet, .drain quiet, fun x y inX inY activeX activeY => ?_⟩
    have dead : ∀ k, ¬ Active s (.signal k) := fun k ⟨_, queued⟩ => by rw [quiet k] at queued; cases queued
    obtain rfl := inX.resolve_right fun ⟨k, same⟩ => dead k (same ▸ activeX)
    obtain rfl := inY.resolve_right fun ⟨k, same⟩ => dead k (same ▸ activeY)
    exact ⟨fun same => apart (enabled_unique distinct (rootless.listed enabled) (rootless.listed enabled') same), fun ⟨_, _, _, ⟨k, same, _⟩, _⟩ => dead k (same ▸ activeX)⟩
  · have signal_ : ∀ {work}, actEnabled Registry.hooks ctx d (.unit work) s → ∃ k signal batch, work = .signal k signal batch := by
      intro work enabled
      obtain ⟨k, some_⟩ := Classical.not_forall.mp quiet
      obtain ⟨signal, queued⟩ := Option.ne_none_iff_exists'.mp some_
      obtain ⟨k, signal, rfl, _⟩ := (mem_enabled_signal queued).mp (rootless.listed enabled)
      exact ⟨_, _, _, rfl⟩
    obtain ⟨k, signal, batch, rfl⟩ := signal_ enabled
    obtain ⟨k', signal', batch', rfl⟩ := signal_ enabled'
    have queued := mem_enabledUnits (rootless.listed enabled)
    have queued' := mem_enabledUnits (rootless.listed enabled')
    have batches := heads_apart rootless enabled enabled' fun same => by
      subst same
      obtain ⟨_, _, named, _⟩ := (mem_enabled_signal queued).mp (rootless.listed enabled)
      obtain ⟨_, _, named', _⟩ := (mem_enabled_signal queued').mp (rootless.listed enabled')
      cases named; cases named'
      cases Option.some.inj (queued.symm.trans queued')
      exact apart rfl
    refine ⟨_, _, .batch queued, .batch queued', ?_⟩
    rintro _ _ ⟨_, rfl, same⟩ ⟨_, rfl, same'⟩ _ _
    refine ⟨fun equal => by cases equal; exact batches (same.symm.trans same'), fun ⟨_, _, _, ⟨_, named, one⟩, _, named', other⟩ => ?_⟩
    cases named; cases named'
    exact batches (same.symm.trans (one.trans (other.symm.trans same')))

/-- **What the composition asks of one closure, off the groups' rule** (`schedulesAgree_of`): what each unit owes the ghost, what the keys say,
and what is left to the keys of two bursts. -/
theorem supplied_of_turns (lawful : Lawful ctx.program) (fit : ∀ s, inv s → Fit ctx.program s) (kinds : ∀ i, UnitKind ctx inv (K i)) (sorted : Sorted K)
    {log : RunLog} {start : State} (holds : ∀ d s, Reached ctx log start d s → inv s)
    (turns : Turns ctx G (Covering K) fans base log { start with reporting := [] }) (keyed : Keys ctx G (gathered fans base) log { start with reporting := [] })
    (rivals : Rivals ctx G (gathered fans base) log { start with reporting := [] }) (unrun : ∀ d s, Reached ctx log start d s → EnabledUnrun s d)
    (strangers : ∀ {d log' s g own own' spot work work'}, Derived Registry.hooks ctx (gathered fans base) none log { start with reporting := [] } ((gathered fans base).start { start with reporting := [] }) d log' s g →
      work ≠ work' → actEnabled Registry.hooks ctx d (.unit work) s → actEnabled Registry.hooks ctx d (.unit work') s → Bursts s (itemAt work) own → Bursts s (itemAt work') own' →
      Strangers (sideOf ctx (gathered fans base) own d log' s g spot) (sideOf ctx (gathered fans base) own' d log' s g fun y x => (spot x y).swap)) :
    Supplied ctx log start := by
  refine ⟨inv, ι, K, fit, kinds, holds, fun d s work work' ⟨log', reach⟩ enabled enabled' apart => ?_⟩
  have unrunS := unrun d s ⟨log', reach⟩
  obtain ⟨g, pre⟩ := derived_of_reaches (rule := gathered fans base) reach ((gathered fans base).start _)
  have holds' : ∀ {d' log' a ga}, Derived Registry.hooks ctx (gathered fans base) none log { start with reporting := [] } ((gathered fans base).start { start with reporting := [] }) d' log' a ga → inv a :=
    fun derived => holds _ _ ⟨_, derived.reaches⟩
  have distinct : ∀ {d' log' a ga}, Derived Registry.hooks ctx (gathered fans base) none log { start with reporting := [] } ((gathered fans base).start { start with reporting := [] }) d' log' a ga → Distinct a :=
    fun derived => (fit _ (holds' derived)).settled.formed.distinct
  have rootless : ∀ {d' log' a ga}, Derived Registry.hooks ctx (gathered fans base) none log { start with reporting := [] } ((gathered fans base).start { start with reporting := [] }) d' log' a ga → Rootless a :=
    fun derived => (fit _ (holds' derived)).rootless
  obtain ⟨own, own', bursts, bursts', foes⟩ := bursts_of_enabled enabled enabled' apart (distinct pre) (rootless pre)
  obtain ⟨spot, spotted⟩ := turns.spotted lawful fit kinds sorted keyed rivals holds' pre bursts bursts' (active_of_enabled enabled unrunS) (active_of_enabled enabled' unrunS) foes
  exact pairing_of_spotted turns.steps turns.started sorted fit kinds pre distinct rootless spotted rfl rfl bursts bursts' enabled enabled' unrunS (strangers pre apart enabled enabled' bursts bursts')

end Drain

end Kernel.Proofs.Concurrency.Equal
