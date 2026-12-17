module

public import Kernel.Proofs.Concurrency.EqualSchedule
public import Kernel.Proofs.Concurrency.EqualBeside
import all Kernel.State
import all Kernel.Step.Order
import all Kernel.Proofs.Concurrency.EqualSchedule

/-! # Spike: from units that each owe their own to two schedules that commit alike

A unit kind is a cover: which items lie in which account, at which state. What a kind owes is of its own unit (`Owing`), and two
units of any two kinds commute from what each owes (`kinds_commute`). So the bursts of two items the pairing tells apart commute,
whatever each queues on its way (`duel_of_pairing`), and the closure's schedules agree (`commitsAgree_of`).

The grid of two bursts passes states no run reaches, since a token waits for the signals of the one before it. The pairing is read of
reached states alone: at the others an item lies where it lay, since nothing it reads changed (`Owing.again`). -/

@[expose] public section

namespace Kernel.Proofs.Concurrency.Equal

open Kernel Kernel.Step Kernel.Laws.State Kernel.Laws.Step
open Confluent (Goes Completes after)

/-- Which items lie in an account, at a state. -/
abbrev Cover := Laws.Flow.Account → State → Enabled → UnitKey → Prop

/-- What a unit finds where it may run: its signal under its own batch, its token, or its scope occurrence idle. -/
def Ready : Enabled → State → Prop
  | .signal key signal batch, s => s.queuedSignals[key]? = some signal ∧ batch = batchOf key
  | .token key token, s => s.queuedTokens[key]? = some token
  | .idle scope, s => scope ∈ idleChecks s ∧ s.scopeMap[scope.id]? = some scope

theorem Ready.stands {work : Enabled} {s : State} (ready : Ready work s) : Stands work s := by
  cases work with
  | signal => exact ready.1
  | token => exact ready
  | idle => exact ready.2

/-- What every state of two bursts holds. -/
structure Fit (program : Program) (s : State) : Prop where
  settled : Settled program s
  nested : NestedKey program s
  called : CalledOnce s

/-- **What one unit owes**, of itself: what it runs is local at a footprint its effect tells of, sound and exposed against its account;
where it reads the same it lies and ends the same; it goes on, or removes everything. -/
structure Owing (ctx : Ctx) (inv : State → Prop) (K : Cover) (account : Laws.Flow.Account) (s : State) (work : Enabled) (key : UnitKey) (effect : Bridge.Effect)
    (F : Footprint) : Prop where
  local_ : LocalAt (Keeping ctx.program s effect) (lift (unitRun Registry.hooks ctx work)) F s
  told : Told ctx.program key s effect F
  seat : F.reads (seatOf work)
  beside : Beside ctx.program key s effect F
  settles : ∀ {s' t}, Settled ctx.program s' → Stands work s' → (∀ c, F.reads c → c.Agree s s') → unitRun Registry.hooks ctx work s' = .ok t → Settled ctx.program t
  unrun : s.transitions.contains key = false ∧ key ≠ .ofRoot .seed
  confined : ∀ {t}, unitRun Registry.hooks ctx work s = .ok t → ∀ base, base ∈ s.scopeMap →
    (∀ place, effect.places place → ¬ Above place.scope base) → (∀ gone, Reaches ctx.program s effect gone → ¬ Above base gone) → SameInside base s t
  sound : Bridge.Sound ctx.program (Removal.RunRemoves ctx.program s) account effect
  exposes : ExposesWaits ctx.program s account effect
  placed : ∃ place, effect.places place
  again : ∀ {s'}, inv s' → (∀ c, F.reads c → c ≠ .running → c.Agree s s') → K account s' work key ∧
    ((unitRun Registry.hooks ctx work s).toOption = none → (unitRun Registry.hooks ctx work s').toOption = none)
  ends : ∀ {t}, unitRun Registry.hooks ctx work s = .ok t → t.status = s.status ∨ ∃ removed, effect.removes removed ∧ ∀ place, removed place

/-- **A unit kind**: what its items owe, wherever they lie. -/
structure UnitKind (ctx : Ctx) (inv : State → Prop) (K : Cover) : Prop where
  keyed : ∀ {account s work key}, K account s work key → Keyed work key
  shaped : ∀ {account s work key}, K account s work key → Shaped work
  ready : ∀ {account s work key}, K account s work key → Ready work s
  owes : ∀ {account s work key}, inv s → K account s work key → ∃ effect F, Owing ctx inv K account s work key effect F
  keeps : ∀ {account s work key t}, inv s → K account s work key → unitRun Registry.hooks ctx work s = .ok t → inv t

theorem Owing.owed {ctx : Ctx} {inv : State → Prop} {K : Cover} {account : Laws.Flow.Account} {s : State} {work : Enabled} {key : UnitKey} {effect : Bridge.Effect}
    {F : Footprint} (owing : Owing ctx inv K account s work key effect F) : Owed Registry.hooks ctx work key s effect True where
  told := ⟨F, owing.local_, owing.told, owing.seat, fun _ => owing.beside, owing.settles⟩
  fresh _ := owing.unrun
  confined _ := owing.confined

section Pair

variable {ctx : Ctx} {inv : State → Prop} {K K' : Cover}

/-- The law's premises on the program, none of which names a unit. -/
structure Lawful (program : Program) : Prop where
  apart : Laws.Flow.Apart program
  nested : Laws.IL.ILNested program
  whole : ∀ mechanism left right, Laws.Flow.Concurrent program mechanism left right → RootsWhole program left ∧ RootsWhole program right

/-- Two accounts of one fan-out, in either order. -/
def Beside' (program : Program) (left right : Laws.Flow.Account) : Prop :=
  ∃ mechanism, Laws.Flow.Concurrent program mechanism left right ∨ Laws.Flow.Concurrent program mechanism right left

theorem Beside'.symm {program : Program} {left right : Laws.Flow.Account} (beside : Beside' program left right) : Beside' program right left :=
  beside.imp fun _ => Or.symm

theorem effects_apart (lawful : Lawful ctx.program) (fit : ∀ s, inv s → Fit ctx.program s) {left right : Laws.Flow.Account}
    (beside : Beside' ctx.program left right) {s : State} (at_ : inv s) {a b : Enabled} {u v : UnitKey} {own other : Bridge.Effect} {F G : Footprint}
    (owing : Owing ctx inv K left s a u own F) (owing' : Owing ctx inv K' right s b v other G) : Bridge.Apart' own other := by
  have holds := fit s at_
  obtain ⟨_, one | one⟩ := beside
  · obtain ⟨whole, whole'⟩ := lawful.whole _ _ _ one
    exact Bridge.apart'_of_concurrent lawful.apart one owing.sound owing'.sound
      (waits_apart lawful.nested holds.nested holds.settled.formed whole owing'.exposes) (waits_apart lawful.nested holds.nested holds.settled.formed whole' owing.exposes)
  · obtain ⟨whole, whole'⟩ := lawful.whole _ _ _ one
    exact (Bridge.apart'_of_concurrent lawful.apart one owing'.sound owing.sound
      (waits_apart lawful.nested holds.nested holds.settled.formed whole owing.exposes) (waits_apart lawful.nested holds.nested holds.settled.formed whole' owing'.exposes)).symm

/-- **Two items of two kinds commute**: from what each owes of itself, where the law holds their accounts concurrent. The one leaves the
other where it lies, with the outcome it had, and the instance goes on. -/
theorem kinds_commute (lawful : Lawful ctx.program) (fit : ∀ s, inv s → Fit ctx.program s) (kind : UnitKind ctx inv K) (kind' : UnitKind ctx inv K')
    {left right : Laws.Flow.Account} (beside : Beside' ctx.program left right) {s t : State} (at_ : inv s) {a b : Enabled} {u v : UnitKey}
    (lies : K left s a u) (lies' : K' right s b v) (distinct : u ≠ v) (ran : unitRun Registry.hooks ctx a s = .ok t) :
    K' right t b v ∧ ((unitRun Registry.hooks ctx b s).toOption = none → (unitRun Registry.hooks ctx b t).toOption = none) ∧ t.status = s.status ∧
      ∀ t', unitRun Registry.hooks ctx b s = .ok t' → K left t' a u ∧ ∃ x, unitRun Registry.hooks ctx b t = .ok x ∧ unitRun Registry.hooks ctx a t' = .ok x := by
  obtain ⟨own, F, owing⟩ := kind.owes at_ lies
  obtain ⟨other, G, owing'⟩ := kind'.owes at_ lies'
  have holds := fit s at_
  have apart := effects_apart lawful fit beside at_ owing owing'
  have unrelated := stands_unrelated holds.settled.formed distinct (kind.keyed lies) (kind'.keyed lies') (kind.ready lies).stands (kind'.ready lies').stands
    (kind.shaped lies) (kind'.shaped lies') owing.unrun owing'.unrun
  have issuing : s.issuing = .ofRoot .seed := congrArg Prod.fst holds.settled.running
  obtain ⟨one, two⟩ := told_apart holds.settled.formed issuing unrelated owing.unrun owing'.unrun apart owing.told owing'.told
    (fun _ => owing.beside) (fun _ => owing'.beside) fun _ _ => holds.called
  have here : ∀ effect, Keeping ctx.program s effect s := fun _ => ⟨holds.settled.toResting, fun base _ => .refl base s⟩
  have left_ : ∀ c, G.reads c → c ≠ .running → c.Agree s t := fun c reads shared => by
    obtain ⟨_, _, kept⟩ := owing.local_ s (here _) (fun c _ => .refl c s) _ () (lift_ok.mpr ran)
    exact ((kept c).2 fun writes => (one c writes shared).1 reads).1
  have again := owing'.again (kind.keeps at_ lies ran) left_
  refine ⟨again.1, again.2, ?_, fun t' ran' => ?_⟩
  · refine (owing.ends ran).resolve_right fun ⟨removed, removes, whole⟩ => ?_
    obtain ⟨place, places⟩ := owing'.placed
    exact (apart.withdraws removed place).1 ⟨removes, places, whole place⟩
  · have right_ : ∀ c, F.reads c → c ≠ .running → c.Agree s t' := fun c reads shared => by
      obtain ⟨_, _, kept⟩ := owing'.local_ s (here _) (fun c _ => .refl c s) _ () (lift_ok.mpr ran')
      exact ((kept c).2 fun writes => two c writes shared reads).1
    refine ⟨(owing.again (kind'.keeps at_ lies' ran') right_).1, ?_⟩
    exact (owed_commute holds.settled distinct (kind.keyed lies) (kind'.keyed lies') (kind.shaped lies) (kind'.shaped lies') (kind.ready lies).stands (kind'.ready lies').stands
      owing.owed owing'.owed (fun _ => trivial) (fun _ => trivial) (fun _ _ => holds.called) apart ran ran').2

end Pair

/-! ## Two bursts -/

section Bursts

variable {ctx : Ctx} {inv : State → Prop} {ι : Type} {K : ι → Cover}

/-- The unit's item lies in the account, under a key of `keys`, and where it is a signal its batch is one of `batches`. -/
def LiesIn' (K : ι → Cover) (account : Laws.Flow.Account) (keys batches : UnitKey → Prop) (s : State) (act : Act) : Prop :=
  ∃ i work key, act = .unit work ∧ K i account s work key ∧ keys key ∧ ∀ batch, work.batch? = some batch → batches batch

/-- No signal of `batches` is queued. -/
def Drained (batches : UnitKey → Prop) (s : State) : Prop := ∀ k signal, s.queuedSignals[k]? = some signal → ¬ batches (batchOf k)

abbrev reg (ctx : Ctx) := system Registry.hooks ctx

/-- **One of two bursts that may start in `s`**, as the pairing knows it: the account its units lie in, their keys and their batches.
`lies` is read of the states the burst alone reaches, which the closure relation reaches. `foreign` is one unit's: what it queues
is in no batch of the other burst. -/
structure Bursting (ctx : Ctx) (inv : State → Prop) (K : ι → Cover) (d : Option UnitKey) (s : State) (x : Act) (account : Laws.Flow.Account)
    (keys batches others : UnitKey → Prop) : Prop where
  first : LiesIn' K account keys batches s x
  lies : ∀ {us a}, us ≠ [] → Goes (reg ctx) d s us a → Confluent.Burst (reg ctx) (LiesIn' K account keys batches) s us a →
    ∀ k signal, a.queuedSignals[k]? = some signal → batches (batchOf k) → keys k ∧ ∃ i, K i account a (.signal k signal (batchOf k)) k
  /-- The burst of a token or an idle check is every signal queued; a signal's is its batch. -/
  whole : (∀ {us a}, us ≠ [] → Goes (reg ctx) d s us a → Confluent.Burst (reg ctx) (LiesIn' K account keys batches) s us a →
      ∀ k signal, a.queuedSignals[k]? = some signal → batches (batchOf k)) ∨
    ∃ k signal, s.queuedSignals[k]? = some signal ∧ (∀ batch, batches batch → batch = batchOf k) ∧
      ∀ {m work}, LiesIn' K account keys batches m (.unit work) → work.batch? = some (batchOf k)
  foreign : ∀ {m u t}, inv m → LiesIn' K account keys batches m u → actRun Registry.hooks ctx u m = some t →
    ∀ k, others (batchOf k) → t.queuedSignals[k]? = m.queuedSignals[k]?

/-- **The pairing of two units enabled together**: their bursts lie in two accounts of one fan-out, under keys and batches apart. -/
def Pairing (ctx : Ctx) (inv : State → Prop) (K : ι → Cover) (d : Option UnitKey) (s : State) (x y : Act) : Prop :=
  ∃ left right keys keys' batches batches', Beside' ctx.program left right ∧ (∀ k, keys k → ¬ keys' k) ∧ (∀ k, batches k → ¬ batches' k) ∧
    Bursting ctx inv K d s x left keys batches batches' ∧ Bursting ctx inv K d s y right keys' batches' batches

variable {account account' : Laws.Flow.Account} {keys keys' batches batches' : UnitKey → Prop} {d : Option UnitKey} {s : State} {x y : Act}

theorem toOption_some {t : State} {r : Outcome} (ran : r.toOption = some t) : r = .ok t := by
  cases r with
  | error => cases ran
  | ok => cases ran; rfl

theorem bursts_cell (lawful : Lawful ctx.program) (fit : ∀ s, inv s → Fit ctx.program s) (kinds : ∀ i, UnitKind ctx inv (K i))
    (beside : Beside' ctx.program account account') (apart : ∀ k, keys k → ¬ keys' k) {m a : State} {u v : Act} (at_ : inv m)
    (mine : LiesIn' K account keys batches m u) (theirs : LiesIn' K account' keys' batches' m v) (ran : actRun Registry.hooks ctx u m = some a) :
    LiesIn' K account' keys' batches' a v ∧ (actRun Registry.hooks ctx v m = none → actRun Registry.hooks ctx v a = none) ∧ a.status = m.status ∧
      ∀ b, actRun Registry.hooks ctx v m = some b → LiesIn' K account keys batches b u ∧
        ∃ c, actRun Registry.hooks ctx v a = some c ∧ actRun Registry.hooks ctx u b = some c := by
  obtain ⟨i, work, key, rfl, lies, mineK, mineB⟩ := mine
  obtain ⟨j, work', key', rfl, lies', theirK, theirB⟩ := theirs
  obtain ⟨stands, fails, status, square⟩ := kinds_commute lawful fit (kinds i) (kinds j) beside at_ lies lies' (fun same => apart _ mineK (same ▸ theirK)) (toOption_some ran)
  refine ⟨⟨j, work', key', rfl, stands, theirK, theirB⟩, fails, status, fun b ranV => ?_⟩
  obtain ⟨stands', c, one, two⟩ := square b (toOption_some ranV)
  exact ⟨⟨i, work, key, rfl, stands', mineK, mineB⟩, c, congrArg Except.toOption one, congrArg Except.toOption two⟩

/-- A burst beside a standing unit of the other leaves the instance running and the other's batches as they were. -/
theorem burst_leaves (lawful : Lawful ctx.program) (fit : ∀ s, inv s → Fit ctx.program s) (kinds : ∀ i, UnitKind ctx inv (K i))
    (beside : Beside' ctx.program account account') (apart : ∀ k, keys k → ¬ keys' k) (bursting : Bursting ctx inv K d s x account keys batches batches')
    {b m : State} {us : List Act} (burst : Confluent.Burst (reg ctx) (LiesIn' K account keys batches) b us m) (at_ : inv b) {v : Act}
    (stands : LiesIn' K account' keys' batches' b v) :
    inv m ∧ LiesIn' K account' keys' batches' m v ∧ m.status = b.status := by
  induction burst with
  | nil => exact ⟨at_, stands, rfl⟩
  | snoc _ own ran ih =>
    obtain ⟨at', stands', status⟩ := ih
    obtain ⟨one, _, same, _⟩ := bursts_cell lawful fit kinds beside apart at' own stands' ran
    obtain ⟨i, work, key, rfl, lies, _⟩ := own
    exact ⟨(kinds i).keeps at' lies (toOption_some ran), one, same.trans status⟩

theorem burst_foreign (kinds : ∀ i, UnitKind ctx inv (K i)) (bursting : Bursting ctx inv K d s x account keys batches batches') {b m : State} {us : List Act}
    (burst : Confluent.Burst (reg ctx) (LiesIn' K account keys batches) b us m) (at_ : inv b) :
    inv m ∧ ∀ k, batches' (batchOf k) → m.queuedSignals[k]? = b.queuedSignals[k]? := by
  induction burst with
  | nil => exact ⟨at_, fun _ _ => rfl⟩
  | snoc _ own ran ih =>
    obtain ⟨at', same⟩ := ih
    refine ⟨?_, fun k other => (bursting.foreign at' own ran k other).trans (same k other)⟩
    obtain ⟨i, work, key, rfl, lies, _⟩ := own
    exact (kinds i).keeps at' lies (toOption_some ran)

/-- What drains after a burst is one of its batches. -/
theorem after_batch {b m : State} {us : List Act} (burst : Confluent.Burst (reg ctx) (LiesIn' K account keys batches) b us m) (some_ : us ≠ [])
    {batch : UnitKey} (drains : after (reg ctx) d us = some batch) : batches batch := by
  cases burst with
  | nil => exact absurd rfl some_
  | snoc _ own _ =>
    rw [Confluent.after_snoc] at drains
    obtain ⟨_, work, _, rfl, _, _, within⟩ := own
    exact within _ drains

/-- A unit enabled while a signal is queued is a head; while none is, it is a token or an idle check. -/
theorem enabled_ready {work : Enabled} {a : State} (kinds : ∀ i, UnitKind ctx inv (K i)) (lies : LiesIn' K account keys batches a (.unit work))
    (running : a.status = .running) (quiet : ∀ k : UnitKey, a.queuedSignals[k]? = none) (d : Option UnitKey) : actEnabled Registry.hooks ctx d (.unit work) a := by
  obtain ⟨i, _, key, same, lies, _⟩ := lies
  cases same
  refine ⟨running, (mem_enabled_rest quiet).mpr ?_⟩
  have ready := (kinds i).ready lies
  cases work with
  | signal key => rw [Ready, quiet] at ready; cases ready.1
  | token key token => exact .inl ⟨_, _, rfl, ready⟩
  | idle scope => exact .inr ⟨_, ready.1, rfl⟩

theorem bursts_side (lawful : Lawful ctx.program) (fit : ∀ s, inv s → Fit ctx.program s) (kinds : ∀ i, UnitKind ctx inv (K i)) (at_ : inv s)
    (beside : Beside' ctx.program account account') (apart : ∀ k, keys k → ¬ keys' k) (parted : ∀ k, batches k → ¬ batches' k)
    (one : Bursting ctx inv K d s x account keys batches batches') (two : Bursting ctx inv K d s y account' keys' batches' batches)
    (enabledX : actEnabled Registry.hooks ctx d x s) :
    Confluent.Side (reg ctx) d s inv (LiesIn' K account keys batches) (LiesIn' K account' keys' batches') (Drained batches) (Drained batches') where
  keeps := by
    rintro m u a at' ⟨i, work, key, rfl, lies, _⟩ ran
    exact (kinds i).keeps at' lies (toOption_some ran)
  cell := fun at' mine theirs ran => by
    obtain ⟨stands, fails, _, square⟩ := bursts_cell lawful fit kinds beside apart at' mine theirs ran
    exact ⟨stands, fails, square⟩
  holds := by
    intro us a some_ goes burst open_
    have running : a.status = .running := (burst_leaves lawful fit kinds beside apart one burst at_ two.first).2.2.trans enabledX.1
    simp only [Drained, Classical.not_forall, Classical.not_not] at open_
    obtain ⟨k, signal, queued, within⟩ := open_
    obtain ⟨_, nonempty, _⟩ := enabled_heads (d := after (reg ctx) d us) (idle := idleChecks a) queued
    have mine : ∀ work ∈ enabledUnits a (after (reg ctx) d us) (idleChecks a), LiesIn' K account keys batches a (.unit work) := by
      intro work member
      obtain ⟨key, sig, rfl, head, drains⟩ := (mem_enabled_signal queued).mp member
      have inside : batches (batchOf key) := by
        rcases one.whole with all | ⟨k0, _, _, only, batch⟩
        · exact all some_ goes burst _ _ head.queued
        · have last : after (reg ctx) d us = some (batchOf k0) := by
            cases burst with
            | nil => exact absurd rfl some_
            | snoc _ own _ =>
              rw [Confluent.after_snoc]
              obtain ⟨i, work, key, rfl, rest⟩ := own
              exact batch ⟨i, work, key, rfl, rest⟩
          have same := only _ within
          rw [drains _ last fun spent => spent _ _ queued same, ← same]; exact within
      obtain ⟨inK, i, lies⟩ := one.lies some_ goes burst _ _ head.queued inside
      exact ⟨i, _, key, rfl, lies, inK, fun batch same => by cases same; exact inside⟩
    refine ⟨?_, fun u enabled => ?_⟩
    · obtain ⟨work, member⟩ := List.exists_mem_of_ne_nil _ nonempty
      exact ⟨.unit work, running, member⟩
    · cases u with
      | unit work => exact mine _ enabled.2
      | round | finish => exact absurd enabled.2.1 nonempty
  lifts := by
    intro us a vs b m v some_ open_ goes burst over goes' burst' across along theirs enabled
    have atB := (burst_foreign kinds two burst' at_).1
    obtain ⟨_, stands, status⟩ := burst_leaves lawful fit kinds beside apart one across atB theirs
    have running : m.status = .running := status.trans enabled.1
    have same := (burst_foreign kinds one across atB).2
    obtain ⟨i, work, key, rfl, lies, inK, inB⟩ := theirs
    by_cases signalled : ∃ (k : UnitKey) (signal : Signal), b.queuedSignals[k]? = some signal
    · -- A signal is a head where it was one: no signal of its batch came or went.
      obtain ⟨_, _, queued⟩ := signalled
      obtain ⟨k, signal, rfl, head, drains⟩ := (mem_enabled_signal queued).mp enabled.2
      have within : batches' (batchOf k) := inB _ rfl
      have there : m.queuedSignals[k]? = some signal := (same k within).trans head.queued
      refine ⟨running, (mem_enabled_signal there).mpr ⟨k, signal, rfl, ⟨there, fun k' other queued' sibling =>
        head.least k' other ((same k' (sibling ▸ within)).symm.trans queued') sibling⟩, fun batch drained unspent => ?_⟩⟩
      simp only [Spent, Classical.not_forall, Classical.not_not] at unspent
      obtain ⟨k', signal', queued', named⟩ := unspent
      cases vs with
      | nil =>
        -- The first burst's batches are spent where it is over.
        obtain rfl := along.still
        exact absurd (named ▸ after_batch burst some_ drained) (over _ _ queued')
      | cons v vs =>
        have mine := after_batch burst' (by simp) (d := after (reg ctx) d us) drained
        refine drains batch ((Confluent.after_of_ne (by simp)).trans drained) fun spent => ?_
        exact spent k' signal' ((same k' (named ▸ mine)).symm.trans queued') named
    · have quiet : ∀ k : UnitKey, b.queuedSignals[k]? = none := fun k => by
        cases queued : b.queuedSignals[k]? with
        | none => rfl
        | some signal => exact absurd ⟨k, signal, queued⟩ signalled
      rcases open_ with rfl | open_
      · obtain rfl := burst'.still
        have same := along.still
        subst same
        rcases one.whole with all | ⟨k, signal, queued, _⟩
        · refine enabled_ready kinds stands running (fun k => ?_) _
          cases queued : m.queuedSignals[k]? with
          | none => rfl
          | some signal => exact absurd (all some_ goes burst _ _ queued) (over _ _ queued)
        · rw [quiet] at queued; cases queued
      · exact absurd (fun k signal queued => by rw [quiet] at queued; cases queued) open_

/-- **The bursts of two units the pairing tells apart commute.** -/
theorem duel_of_pairing (lawful : Lawful ctx.program) (fit : ∀ s, inv s → Fit ctx.program s) (kinds : ∀ i, UnitKind ctx inv (K i)) (at_ : inv s)
    (pairing : Pairing ctx inv K d s x y) (enabledX : actEnabled Registry.hooks ctx d x s) (enabledY : actEnabled Registry.hooks ctx d y s) :
    ∃ mixed mine theirs rested rested', Confluent.Duel (reg ctx) d s x y mixed mine theirs rested rested' := by
  obtain ⟨left, right, keys, keys', batches, batches', beside, apart, parted, one, two⟩ := pairing
  have back : ∀ k, keys' k → ¬ keys k := fun k theirs mine => apart k mine theirs
  have back' : ∀ k, batches' k → ¬ batches k := fun k theirs mine => parted k mine theirs
  refine ⟨inv, LiesIn' K left keys batches, LiesIn' K right keys' batches', Drained batches, Drained batches', at_, one.first, two.first,
    bursts_side lawful fit kinds at_ beside apart parted one two enabledX, bursts_side lawful fit kinds at_ beside.symm back back' two one enabledY, ?_⟩
  intro us a vs b m some_ some' burst burst' over over' across along u
  have atA := (burst_foreign kinds one burst at_).1
  have atB := (burst_foreign kinds two burst' at_).1
  have sameB := (burst_foreign kinds one across atB).2
  have sameA := (burst_foreign kinds two along atA).2
  have spentY : ∀ batch, after (reg ctx) (after (reg ctx) d us) vs = some batch → Spent m batch := fun batch drained k signal queued named => by
    have within := after_batch burst' some' drained
    exact over' k signal ((sameB k (named ▸ within)).symm.trans queued) (named ▸ within)
  have spentX : ∀ batch, after (reg ctx) (after (reg ctx) d vs) us = some batch → Spent m batch := fun batch drained k signal queued named => by
    have within := after_batch burst some_ drained
    exact over k signal ((sameA k (named ▸ within)).symm.trans queued) (named ▸ within)
  have whatever : ∀ {d d' : Option UnitKey}, (∀ batch, d = some batch → Spent m batch) → (∀ batch, d' = some batch → Spent m batch) →
      ∀ work, work ∈ enabledUnits m d (idleChecks m) → work ∈ enabledUnits m d' (idleChecks m) := by
    intro d d' _ spent' work member
    by_cases signalled : ∃ (k : UnitKey) (signal : Signal), m.queuedSignals[k]? = some signal
    · obtain ⟨_, _, queued⟩ := signalled
      obtain ⟨k, signal, rfl, head, _⟩ := (mem_enabled_signal queued).mp member
      exact (mem_enabled_signal queued).mpr ⟨k, signal, rfl, head, fun batch same unspent => absurd (spent' batch same) unspent⟩
    · have quiet : ∀ k : UnitKey, m.queuedSignals[k]? = none := fun k => by
        cases queued : m.queuedSignals[k]? with
        | none => rfl
        | some signal => exact absurd ⟨k, signal, queued⟩ signalled
      exact (mem_enabled_rest quiet).mpr ((mem_enabled_rest quiet).mp member)
  have one_ : ∀ {d d' : Option UnitKey}, (∀ batch, d = some batch → Spent m batch) → (∀ batch, d' = some batch → Spent m batch) →
      actEnabled Registry.hooks ctx d u m → actEnabled Registry.hooks ctx d' u m := by
    rintro d d' spent spent' ⟨running, enabled⟩
    refine ⟨running, ?_⟩
    cases u with
    | unit work => exact whatever spent spent' work enabled
    | round => exact ⟨empty_whatever enabled.1 _, enabled.2⟩
    | finish => exact ⟨empty_whatever enabled.1 _, enabled.2⟩
  exact ⟨one_ spentY spentX, one_ spentX spentY⟩

end Bursts

/-! ## The schedules of one closure -/

section Schedules

variable {ctx : Ctx} {inv : State → Prop} {ι : Type} {K : ι → Cover}

/-- What the system runs, the closure relation runs. -/
theorem fire_of_act {d : Option UnitKey} {act : Act} {s t : State} (distinct : Distinct s) (enabled : actEnabled Registry.hooks ctx d act s)
    (ran : actRun Registry.hooks ctx act s = some t) :
    ∃ unit keys, fire Registry.hooks ctx d unit s = some (.ok (keys, t)) ∧ unit.draining = act.drains := by
  have worked : ∀ (unit : ClosureUnit) work, act = .unit work → unit.names work = true → unit.draining = act.drains →
      (∀ other ∈ enabledUnits s d (idleChecks s), unit.names other = true → other = work) →
      (fire Registry.hooks ctx d unit s = ((enabledUnits s d (idleChecks s)).find? unit.names).map fun found =>
        (runEnabled Registry.hooks ctx found s).map fun (key, after) => ([key], { after with reporting := [] })) →
      ∃ unit keys, fire Registry.hooks ctx d unit s = some (.ok (keys, t)) ∧ unit.draining = act.drains := by
    rintro unit work rfl named drains only fires
    cases found : (enabledUnits s d (idleChecks s)).find? unit.names with
    | none => exact absurd named (by simpa using List.find?_eq_none.mp found work enabled.2)
    | some other =>
      obtain rfl := only other (List.mem_of_find?_eq_some found) (List.find?_some found)
      simp only [actRun, unitRun] at ran
      rw [found, Option.map_some] at fires
      cases made : runEnabled Registry.hooks ctx other s with
      | error => rw [made] at ran; cases ran
      | ok pair => rw [made] at ran fires; cases ran; exact ⟨unit, _, fires, drains⟩
  cases act with
  | unit work =>
    have member := enabled.2
    cases work with
    | signal key signal batch =>
      have queued := mem_enabledUnits member
      obtain ⟨_, _, same, _⟩ := (mem_enabled_signal queued).mp member
      cases same
      refine worked (.signal key) _ rfl (by simp [ClosureUnit.names]) rfl (fun other inside named => ?_) rfl
      obtain ⟨key', signal', rfl, head, _⟩ := (mem_enabled_signal queued).mp inside
      simp only [ClosureUnit.names, beq_iff_eq] at named
      subst named
      rw [Option.some.inj (head.queued.symm.trans queued)]
    | token key token =>
      have queued := (mem_enabledUnits member).1
      refine worked (.token key) _ rfl (by simp [ClosureUnit.names]) rfl (fun other inside named => ?_) rfl
      cases other with
      | token key' token' =>
        simp only [ClosureUnit.names, beq_iff_eq] at named
        subst named
        rw [Option.some.inj ((mem_enabledUnits inside).1.symm.trans queued)]
      | signal | idle => cases named
    | idle scope =>
      have listed := mem_enabledUnits member
      refine worked (.idle scope.id) _ rfl (by simp [ClosureUnit.names]) rfl (fun other inside named => ?_) rfl
      cases other with
      | idle scope' =>
        simp only [ClosureUnit.names, beq_iff_eq] at named
        have listed' := mem_enabledUnits inside
        unfold idleChecks at listed listed'
        rw [scope_unique distinct (List.mem_filter.mp listed').1 (List.mem_filter.mp listed).1 named.symm]
      | signal | token => cases named
  | round =>
    simp only [actRun] at ran
    cases ready : readyJoins Registry.hooks ctx s with
    | error => rw [ready] at ran; cases ran
    | ok slots =>
      cases slots with
      | nil => exact absurd ready enabled.2.2
      | cons slot slots =>
        rw [ready] at ran
        simp only at ran
        cases fired : fireRound Registry.hooks ctx (slot :: slots) s with
        | error => rw [fired] at ran; cases ran
        | ok pair =>
          rw [fired] at ran; cases ran
          exact ⟨.round, pair.1, by simp [fire, enabled.2.1, ready, fired], rfl⟩
  | finish =>
    simp only [actRun] at ran
    have ran := toOption_some ran
    exact ⟨.finish, _, by simp only [fire, enabled.2.1, enabled.2.2.1, enabled.2.2.2, List.isEmpty_nil, Bool.and_true, ite_true, ran]; rfl, rfl⟩

/-- A state the closure relation reaches, under what drains there. -/
def Reached (ctx : Ctx) (log : RunLog) (start : State) (d : Option UnitKey) (s : State) : Prop :=
  ∃ log', Concurrency.Reaches Registry.hooks ctx none log { start with reporting := [] } d log' s

/-- What a round of joins or the completion runs on, nothing else does: the round of the joins ready excludes the completion. -/
theorem works_of_both {d : Option UnitKey} {s : State} {x y : Act} (one : actEnabled Registry.hooks ctx d x s) (other : actEnabled Registry.hooks ctx d y s)
    (apart : x ≠ y) : ∃ work work', x = .unit work ∧ y = .unit work' := by
  obtain ⟨_, one⟩ := one
  obtain ⟨_, other⟩ := other
  cases x <;> cases y <;> first
    | exact ⟨_, _, rfl, rfl⟩
    | exact absurd rfl apart
    | exact absurd other.2.2 one.2
    | exact absurd one.2.2 other.2
    | (rw [one.1] at other; cases other)
    | (rw [other.1] at one; cases one)

/-- **The schedules of one closure agree.** Of the program, what admission gives; of every reached state, the invariant; of every unit
kind, what it owes; of every two units enabled together, the pairing. Then where one run commits every run commits, and alike. -/
theorem schedules_agree (lawful : Lawful ctx.program) (fit : ∀ s, inv s → Fit ctx.program s) (kinds : ∀ i, UnitKind ctx inv (K i)) {log : RunLog} {start : State}
    (holds : ∀ d s, Reached ctx log start d s → inv s)
    (paired : ∀ d s work work', Reached ctx log start d s → actEnabled Registry.hooks ctx d (.unit work) s → actEnabled Registry.hooks ctx d (.unit work') s →
      work ≠ work' → Pairing ctx inv K d s (.unit work) (.unit work'))
    {committed : State × RunLog} (run : Runs Registry.hooks ctx log start (.ok committed)) {outcome : Except Failure (State × RunLog)}
    (other : Runs Registry.hooks ctx log start outcome) :
    ∃ last, outcome = .ok (committed.1, last) := by
  refine runs_agree (good := Reached ctx log start) ?_ ?_ ⟨_, .refl _ _ _⟩ run other
  · rintro d u s m ⟨log', reach⟩ enabled ran
    obtain ⟨unit, keys, fired, drains⟩ := fire_of_act (fit s (holds _ _ ⟨_, reach⟩)).settled.formed.distinct enabled ran
    exact ⟨_, drains ▸ reaches_snoc reach enabled.1 fired⟩
  · intro d s x y reached enabledX enabledY apart
    obtain ⟨work, work', rfl, rfl⟩ := works_of_both enabledX enabledY apart
    exact duel_of_pairing lawful fit kinds (holds _ _ reached) (paired _ _ _ _ reached enabledX enabledY fun same => apart (same ▸ rfl)) enabledX enabledY

/-- What K5b supplies for one closure. -/
structure Supplied (ctx : Ctx) (log : RunLog) (start : State) : Prop where
  supplied : ∃ (inv : State → Prop) (ι : Type) (K : ι → Cover), (∀ s, inv s → Fit ctx.program s) ∧ (∀ i, UnitKind ctx inv (K i)) ∧
    (∀ d s, Reached ctx log start d s → inv s) ∧
    ∀ d s work work', Reached ctx log start d s → actEnabled Registry.hooks ctx d (.unit work) s → actEnabled Registry.hooks ctx d (.unit work') s →
      work ≠ work' → Pairing ctx inv K d s (.unit work) (.unit work')

/-- **P6 on the registered hooks, of the programs `admitted` holds of**: both halves of `SchedulesAgree`, the renamings the identity. -/
theorem schedulesAgree_of {admitted : Program → Prop} (lawful : ∀ program, admitted program → Laws.Flow.Apart program → Lawful program)
    (supplied : ∀ program input start, admitted program → program.options.branchSchedule = .orderInvariant → OpensAttempt Registry.hooks program input start →
      Supplied (inputCtx Registry.hooks program none input) (RunLog.record {} (.ofRoot .input)) start)
    {program : Program} {input : Input} {start : State} (admits : admitted program) (invariant : program.options.branchSchedule = .orderInvariant)
    (law : Laws.Flow.Apart program) (opens : OpensAttempt Registry.hooks program input start) {committed : State × RunLog}
    (run : Runs Registry.hooks (inputCtx Registry.hooks program none input) (RunLog.record {} (.ofRoot .input)) start (.ok committed))
    {outcome : Except Failure (State × RunLog)}
    (other : Runs Registry.hooks (inputCtx Registry.hooks program none input) (RunLog.record {} (.ofRoot .input)) start outcome) :
    (∃ last, outcome = .ok last) ∧ ∀ left right, orderJournal program.options.branchSchedule start (.ok committed) = .ok left →
      orderJournal program.options.branchSchedule start outcome = .ok right →
      ∃ ids keys, ScopesRenamed start ids ∧ Activations start keys ∧ Alike ids keys left right := by
  obtain ⟨⟨inv, ι, K, fit, kinds, holds, paired⟩⟩ := supplied program input start admits invariant opens
  have lawful' : Lawful (inputCtx Registry.hooks program none input).program := by rw [inputCtx_program]; exact lawful program admits law
  obtain ⟨last, rfl⟩ := schedules_agree lawful' fit kinds holds paired run other
  refine ⟨⟨_, rfl⟩, fun left right one two => ⟨id, id, ⟨fun _ _ h => h, fun t => ⟨t, rfl⟩, fun _ _ => rfl⟩,
    ⟨fun _ _ h => h, fun t => ⟨t, rfl⟩, fun _ => ⟨rfl, rfl, rfl⟩, fun _ _ _ _ => rfl⟩, ?_⟩⟩
  rw [invariant] at one two
  exact commits_alike one two

end Schedules

end Kernel.Proofs.Concurrency.Equal
