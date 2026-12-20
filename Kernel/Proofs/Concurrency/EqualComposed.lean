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
  | .idle scope, s => scope ∈ idleChecks s ∧ s.scopeMap[scope.id]? = some scope ∧
      ∀ u, UnitKey.idleUnit? scope.id = some u → s.transitions.contains u = false

theorem Ready.stands {work : Enabled} {s : State} (ready : Ready work s) : Stands work s := by
  cases work with
  | signal => exact ready.1
  | token => exact ready
  | idle => exact ready.2.1

/-- A unit `fire` offers that is no signal is one `Step.enabledUnits` lists: `rootFirst` offers only a signal. -/
theorem listed_unsignalled {s : State} {d : Option UnitKey} {idle : List ScopeOccurrence} {work : Enabled}
    (member : work ∈ enabledUnits s d idle ++ rootFirst s) (unsignalled : ∀ k signal b, work ≠ .signal k signal b) :
    work ∈ enabledUnits s d idle := by
  rcases List.mem_append.mp member with listed | rooted
  · exact listed
  · obtain ⟨u, sig, rfl, -⟩ := mem_rootFirst rooted
    exact absurd rfl (unsignalled _ _ _)

/-- A signal `fire` offers is queued under its key's batch. -/
theorem offered_signal {s : State} {d : Option UnitKey} {idle : List ScopeOccurrence} {k : UnitKey} {signal : Signal} {b : UnitKey}
    (member : Enabled.signal k signal b ∈ enabledUnits s d idle ++ rootFirst s) : s.queuedSignals[k]? = some signal ∧ b = batchOf k := by
  rcases List.mem_append.mp member with listed | rooted
  · have queued := mem_enabledUnits listed
    obtain ⟨_, _, named, _⟩ := (mem_enabled_signal queued).mp listed
    cases named
    exact ⟨queued, rfl⟩
  · obtain ⟨u, sig, named, -⟩ := mem_rootFirst rooted
    cases named
    exact ⟨mem_offered member, rfl⟩

/-- A queued group root (DC30: a Multi-Instance body's finish or a compensation run's readiness) is the only queued signal.
The closure relation offers a queued group root beside a draining batch (`rootFirst`, B8) and drains no batch after one
(`ClosureUnit.draining`, M15); a burst here runs its batch uninterrupted, which the relation does where a root stands alone, since
then the root it offers is one `Step.enabledUnits` lists and no root stands beside a signal of another burst. A compensation
run's readiness breaks it: it is queued beside the rest of a batch of handler begins and preempts it. -/
def RootAlone (s : State) : Prop :=
  ∀ k signal, s.queuedSignals[k]? = some signal → Laws.Step.groupRoot k = true → ∀ k' signal', s.queuedSignals[k']? = some signal' → k' = k

theorem rootFirst_listed {s : State} (alone : RootAlone s) {d : Option UnitKey} {idle : List ScopeOccurrence} {work : Enabled}
    (rooted : work ∈ rootFirst s) : work ∈ enabledUnits s d idle := by
  obtain ⟨u, sig, rfl, first, root⟩ := mem_rootFirst rooted
  have queued := Laws.Step.firstBreadth_mem first
  refine (mem_enabled_signal queued).mpr ⟨u, sig, rfl, ⟨queued, fun k other queued' _ => ?_⟩, fun b same unspent => ?_⟩
  · rw [alone u sig queued root k other queued']; exact Laws.Step.breadth_irrefl u
  · simp only [Spent, Classical.not_forall, Classical.not_not] at unspent
    obtain ⟨k, other, queued', named⟩ := unspent
    rw [alone u sig queued root k other queued'] at named; exact named

theorem offered_alone {s : State} (alone : RootAlone s) {d : Option UnitKey} {idle : List ScopeOccurrence} {work : Enabled} :
    work ∈ enabledUnits s d idle ++ rootFirst s ↔ work ∈ enabledUnits s d idle :=
  ⟨fun member => (List.mem_append.mp member).elim id (rootFirst_listed alone), List.mem_append_left _⟩

theorem RootAlone.listed {ctx : Ctx} {s : State} (alone : RootAlone s) {d : Option UnitKey} {work : Enabled}
    (enabled : actEnabled Registry.hooks ctx d (.unit work) s) : work ∈ enabledUnits s d (idleChecks s) :=
  (offered_alone alone).mp enabled.2

theorem find_alone {s : State} (alone : RootAlone s) {d : Option UnitKey} {idle : List ScopeOccurrence} (p : Enabled → Bool) :
    (enabledUnits s d idle ++ rootFirst s).find? p = (enabledUnits s d idle).find? p := by
  rw [List.find?_append]
  cases found : (enabledUnits s d idle).find? p with
  | some _ => rfl
  | none =>
    simp only [Option.none_or]
    exact List.find?_eq_none.mpr fun work rooted named => List.find?_eq_none.mp found work (rootFirst_listed alone rooted) named

/-- A signal queued beside another is no group root. -/
theorem unrooted_beside {s : State} (alone : RootAlone s) {k k' : UnitKey} {signal signal' : Signal} (queued : s.queuedSignals[k]? = some signal)
    (queued' : s.queuedSignals[k']? = some signal') (apart : k' ≠ k) : Laws.Step.groupRoot k = false := by
  cases root : Laws.Step.groupRoot k with
  | false => rfl
  | true => exact absurd (alone k signal queued root k' signal' queued') apart

/-- Only a signal drains, and the batch it drains is its key's. -/
theorem act_drains {work : Enabled} {batch : UnitKey} (drains : Act.drains (.unit work) = some batch) :
    ∃ key signal b, work = .signal key signal b ∧ batch = batchOf key := by
  cases work with
  | signal key signal b =>
    simp only [Act.drains, ClosureUnit.draining] at drains
    split at drains
    · cases drains
    · exact ⟨key, signal, b, rfl, (Option.some.inj drains).symm⟩
  | token => cases drains
  | idle => cases drains

/-- A signal that is no group root drains its batch. -/
theorem drains_unrooted {key : UnitKey} {signal : Signal} (unrooted : Laws.Step.groupRoot key = false) :
    Act.drains (.unit (.signal key signal (batchOf key))) = some (batchOf key) := by
  simp only [Act.drains, ClosureUnit.draining, unrooted, Bool.false_eq_true, ite_false]

/-- What every state of two bursts holds. -/
structure Fit (program : Program) (s : State) : Prop where
  settled : Settled program s
  nested : NestedKey program s
  called : CalledOnce s
  alone : RootAlone s

/-- **What one unit owes**, of itself: what it runs is local at a footprint its effect tells of, sound and exposed against every
account it lies in; where it reads the same it lies and ends the same; it goes on, or removes everything that stands. -/
structure Owing (ctx : Ctx) (inv : State → Prop) (K : Cover) (s : State) (work : Enabled) (key : UnitKey) (effect : Bridge.Effect)
    (F : Footprint) : Prop where
  local_ : LocalAt (Keeping ctx.program s effect) (lift (unitRun Registry.hooks ctx work)) F s
  told : Told ctx.program key s effect F
  seat : F.reads (seatOf work)
  beside : Beside ctx.program key s effect F
  settles : ∀ {s' t}, Settled ctx.program s' → Stands work s' → (∀ c, F.reads c → c.Agree s s') → unitRun Registry.hooks ctx work s' = .ok t → Settled ctx.program t
  unrun : s.transitions.contains key = false ∧ key ≠ .ofRoot .seed
  confined : ∀ {t}, unitRun Registry.hooks ctx work s = .ok t → ∀ base, base ∈ s.scopeMap →
    (∀ place, effect.places place → ¬ Above place.scope base) → (∀ gone, Reaches ctx.program s effect gone → ¬ Above base gone) → SameInside base s t
  sound : ∀ {account}, K account s work key → Bridge.Sound ctx.program (Removal.RunRemoves ctx.program s) account effect
  exposes : ∀ {account}, K account s work key → ExposesWaits ctx.program s account effect
  placed : ∃ place, effect.places place
  again : ∀ {s'}, inv s' → (∀ c, F.reads c → c ≠ .running → c.Agree s s') → (∀ account, K account s work key → K account s' work key) ∧
    ((unitRun Registry.hooks ctx work s).toOption = none → (unitRun Registry.hooks ctx work s').toOption = none)
  ends : ∀ {t}, unitRun Registry.hooks ctx work s = .ok t → t.status = s.status ∨
    ∃ removed, effect.removes removed ∧ ∀ place : Bridge.Place, place.scope ∈ s.scopeMap → removed place

/-- **A unit kind**: what its items owe, wherever they lie. -/
structure UnitKind (ctx : Ctx) (inv : State → Prop) (K : Cover) : Prop where
  keyed : ∀ {account s work key}, K account s work key → Keyed work key
  shaped : ∀ {account s work key}, K account s work key → Shaped work
  ready : ∀ {account s work key}, K account s work key → Ready work s
  owes : ∀ {account s work key}, inv s → K account s work key → ∃ effect F, Owing ctx inv K s work key effect F
  keeps : ∀ {account s work key t}, inv s → K account s work key → unitRun Registry.hooks ctx work s = .ok t → inv t

theorem Owing.owed {ctx : Ctx} {inv : State → Prop} {K : Cover} {s : State} {work : Enabled} {key : UnitKey} {effect : Bridge.Effect}
    {F : Footprint} (owing : Owing ctx inv K s work key effect F) : Owed Registry.hooks ctx work key s effect True where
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
    (lies : K left s a u) (lies' : K' right s b v) (owing : Owing ctx inv K s a u own F) (owing' : Owing ctx inv K' s b v other G) : Bridge.Apart' own other := by
  have holds := fit s at_
  obtain ⟨_, one | one⟩ := beside
  · obtain ⟨whole, whole'⟩ := lawful.whole _ _ _ one
    exact Bridge.apart'_of_concurrent lawful.apart one (owing.sound lies) (owing'.sound lies')
      (waits_apart lawful.nested holds.nested holds.settled.formed whole (owing'.exposes lies')) (waits_apart lawful.nested holds.nested holds.settled.formed whole' (owing.exposes lies))
  · obtain ⟨whole, whole'⟩ := lawful.whole _ _ _ one
    exact (Bridge.apart'_of_concurrent lawful.apart one (owing'.sound lies') (owing.sound lies)
      (waits_apart lawful.nested holds.nested holds.settled.formed whole (owing.exposes lies)) (waits_apart lawful.nested holds.nested holds.settled.formed whole' (owing'.exposes lies'))).symm

/-- **Two items of two kinds commute**: from what each owes of itself, where the law holds their accounts concurrent. The one leaves the
other where it lies, with the outcome it had, and the instance goes on. -/
theorem kinds_commute (lawful : Lawful ctx.program) (fit : ∀ s, inv s → Fit ctx.program s) (kind : UnitKind ctx inv K) (kind' : UnitKind ctx inv K')
    {left right : Laws.Flow.Account} (beside : Beside' ctx.program left right) {s t : State} (at_ : inv s) {a b : Enabled} {u v : UnitKey}
    (lies : K left s a u) (lies' : K' right s b v) (distinct : u ≠ v) (ran : unitRun Registry.hooks ctx a s = .ok t) :
    (∀ account, K' account s b v → K' account t b v) ∧ ((unitRun Registry.hooks ctx b s).toOption = none → (unitRun Registry.hooks ctx b t).toOption = none) ∧ t.status = s.status ∧
      ∀ t', unitRun Registry.hooks ctx b s = .ok t' → (∀ account, K account s a u → K account t' a u) ∧ ∃ x, unitRun Registry.hooks ctx b t = .ok x ∧ unitRun Registry.hooks ctx a t' = .ok x := by
  obtain ⟨own, F, owing⟩ := kind.owes at_ lies
  obtain ⟨other, G, owing'⟩ := kind'.owes at_ lies'
  have holds := fit s at_
  have apart := effects_apart lawful fit beside at_ lies lies' owing owing'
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
    exact (apart.withdraws removed place).1 ⟨removes, places, whole place (owing'.beside.stands place places)⟩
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

/-- The item a unit's work is. -/
def itemAt : Enabled → Paired.Item
  | .signal key _ _ => .signal key
  | .token key _ => .token key
  | .idle scope => .idle scope.id

/-- The unit's item lies in its account against each item of the other burst, under a key of `keys`, and where it is a signal its batch
is one of `batches`. The account is the pair's: what a group's last unit queues parts from the other burst where the group does, not
where that unit did. -/
def LiesIn' (K : ι → Cover) (accounts : Paired.Item → Paired.Item → Laws.Flow.Account) (items others : Paired.Item → Prop) (keys batches : UnitKey → Prop) (s : State) (act : Act) : Prop :=
  ∃ i work key, act = .unit work ∧ (∀ other, others other → K i (accounts (itemAt work) other) s work key) ∧ (items (itemAt work) ∧ keys key) ∧ ∀ batch, work.batch? = some batch → batches batch

/-- No signal of `batches` is queued. -/
def Drained (batches : UnitKey → Prop) (s : State) : Prop := ∀ k signal, s.queuedSignals[k]? = some signal → ¬ batches (batchOf k)

abbrev reg (ctx : Ctx) := system Registry.hooks ctx

/-- One of two bursts: the accounts its units lie in against the other's, their keys and their batches. -/
structure Side' where
  accounts : Paired.Item → Paired.Item → Laws.Flow.Account
  items : Paired.Item → Prop
  keys : UnitKey → Prop
  batches : UnitKey → Prop

abbrev Side'.Mine (K : ι → Cover) (one other : Side') : State → Act → Prop := LiesIn' K one.accounts one.items other.items one.keys one.batches

/-- **One of two bursts that may start in `s`**, as the pairing knows it. `lies` is read of the states the burst alone reaches, which the
closure relation reaches. -/
structure Bursting (ctx : Ctx) (inv : State → Prop) (K : ι → Cover) (d : Option UnitKey) (s : State) (x : Act) (one other : Side') : Prop where
  first : one.Mine K other s x
  lies : ∀ {us a}, us ≠ [] → Goes (reg ctx) d s us a → Confluent.Burst (reg ctx) (one.Mine K other) s us a →
    ∀ k signal, a.queuedSignals[k]? = some signal → one.batches (batchOf k) →
      (one.items (.signal k) ∧ one.keys k) ∧ ∃ i, ∀ other', other.items other' → K i (one.accounts (.signal k) other') a (.signal k signal (batchOf k)) k
  /-- The burst of a token or an idle check is every signal queued; a signal's is its batch. -/
  whole : (∀ {us a}, us ≠ [] → Goes (reg ctx) d s us a → Confluent.Burst (reg ctx) (one.Mine K other) s us a →
      ∀ k signal, a.queuedSignals[k]? = some signal → one.batches (batchOf k)) ∨
    ∃ k signal, s.queuedSignals[k]? = some signal ∧ (∀ batch, one.batches batch → batch = batchOf k) ∧
      ∀ {m work}, one.Mine K other m (.unit work) → work.batch? = some (batchOf k)
  /-- What a unit of the burst queues, with a part of the other burst run before it, is in no batch of the other. -/
  foreign : ∀ {vs b us m u t}, Goes (reg ctx) d s vs b → Confluent.Burst (reg ctx) (other.Mine K one) s vs b →
    Confluent.Burst (reg ctx) (one.Mine K other) b us m → inv m → one.Mine K other m u → actRun Registry.hooks ctx u m = some t →
    ∀ k, other.batches (batchOf k) → t.queuedSignals[k]? = m.queuedSignals[k]?

/-- Two bursts under keys and batches apart, each two of whose units lie in two accounts of one fan-out. -/
structure Parted' (program : Program) (one other : Side') : Prop where
  beside : ∀ k k', one.items k → other.items k' → Beside' program (one.accounts k k') (other.accounts k' k)
  keys : ∀ k, one.keys k → ¬ other.keys k
  batches : ∀ k, one.batches k → ¬ other.batches k

theorem Parted'.symm {program : Program} {one other : Side'} (parted : Parted' program one other) : Parted' program other one :=
  ⟨fun k k' mine theirs => (parted.beside k' k theirs mine).symm, fun k theirs mine => parted.keys k mine theirs, fun k theirs mine => parted.batches k mine theirs⟩

/-- **The pairing of two units enabled together.** -/
def Pairing (ctx : Ctx) (inv : State → Prop) (K : ι → Cover) (d : Option UnitKey) (s : State) (x y : Act) : Prop :=
  ∃ one other, Parted' ctx.program one other ∧ Bursting ctx inv K d s x one other ∧ Bursting ctx inv K d s y other one

variable {one other : Side'} {d : Option UnitKey} {s : State} {x y : Act}

theorem toOption_some {t : State} {r : Outcome} (ran : r.toOption = some t) : r = .ok t := by
  cases r with
  | error => cases ran
  | ok => cases ran; rfl

theorem bursts_cell (lawful : Lawful ctx.program) (fit : ∀ s, inv s → Fit ctx.program s) (kinds : ∀ i, UnitKind ctx inv (K i))
    (parted : Parted' ctx.program one other) {m a : State} {u v : Act} (at_ : inv m)
    (mine : one.Mine K other m u) (theirs : other.Mine K one m v) (ran : actRun Registry.hooks ctx u m = some a) :
    other.Mine K one a v ∧ (actRun Registry.hooks ctx v m = none → actRun Registry.hooks ctx v a = none) ∧ a.status = m.status ∧
      ∀ b, actRun Registry.hooks ctx v m = some b → one.Mine K other b u ∧
        ∃ c, actRun Registry.hooks ctx v a = some c ∧ actRun Registry.hooks ctx u b = some c := by
  obtain ⟨i, work, key, rfl, lies, mineK, mineB⟩ := mine
  obtain ⟨j, work', key', rfl, lies', theirK, theirB⟩ := theirs
  obtain ⟨stands, fails, status, square⟩ := kinds_commute lawful fit (kinds i) (kinds j) (parted.beside _ _ mineK.1 theirK.1) at_ (lies _ theirK.1) (lies' _ mineK.1)
    (fun same => parted.keys _ mineK.2 (same ▸ theirK.2)) (toOption_some ran)
  refine ⟨⟨j, work', key', rfl, fun k own => stands _ (lies' k own), theirK, theirB⟩, fails, status, fun b ranV => ?_⟩
  obtain ⟨stands', c, first, second⟩ := square b (toOption_some ranV)
  exact ⟨⟨i, work, key, rfl, fun k own => stands' _ (lies k own), mineK, mineB⟩, c, congrArg Except.toOption first, congrArg Except.toOption second⟩

theorem burst_keeps (kinds : ∀ i, UnitKind ctx inv (K i)) {b m : State} {us : List Act} (burst : Confluent.Burst (reg ctx) (one.Mine K other) b us m)
    (parted : ∃ k, other.items k) (at_ : inv b) : inv m := by
  induction burst with
  | nil => exact at_
  | snoc _ own ran ih =>
    obtain ⟨k, theirs⟩ := parted
    obtain ⟨i, work, key, rfl, lies, _⟩ := own
    exact (kinds i).keeps ih (lies k theirs) (toOption_some ran)

theorem Bursting.some_ (bursting : Bursting ctx inv K d s x one other) : ∃ k, one.items k := by
  obtain ⟨_, _, _, _, _, mine, _⟩ := bursting.first; exact ⟨_, mine.1⟩

/-- A burst beside a standing unit of the other leaves the instance running. -/
theorem burst_leaves (lawful : Lawful ctx.program) (fit : ∀ s, inv s → Fit ctx.program s) (kinds : ∀ i, UnitKind ctx inv (K i))
    (parted : Parted' ctx.program one other) {b m : State} {us : List Act} (burst : Confluent.Burst (reg ctx) (one.Mine K other) b us m) (at_ : inv b) {v : Act}
    (stands : other.Mine K one b v) : other.Mine K one m v ∧ m.status = b.status := by
  have filled : ∃ k, other.items k := by obtain ⟨_, _, _, _, _, mine, _⟩ := stands; exact ⟨_, mine.1⟩
  induction burst with
  | nil => exact ⟨stands, rfl⟩
  | snoc before own ran ih =>
    obtain ⟨stands', status⟩ := ih
    obtain ⟨left, _, same, _⟩ := bursts_cell lawful fit kinds parted (burst_keeps kinds before filled at_) own stands' ran
    exact ⟨left, same.trans status⟩

theorem burst_foreign (kinds : ∀ i, UnitKind ctx inv (K i)) (bursting : Bursting ctx inv K d s x one other) (filled : ∃ k, other.items k) {vs : List Act}
    {b m : State} {us : List Act} (goes : Goes (reg ctx) d s vs b) (beside : Confluent.Burst (reg ctx) (other.Mine K one) s vs b)
    (burst : Confluent.Burst (reg ctx) (one.Mine K other) b us m) (at_ : inv b) :
    ∀ k, other.batches (batchOf k) → m.queuedSignals[k]? = b.queuedSignals[k]? := by
  induction burst with
  | nil => exact fun _ _ => rfl
  | snoc before own ran ih =>
    exact fun k theirs => (bursting.foreign goes beside before (burst_keeps kinds before filled at_) own ran k theirs).trans (ih k theirs)

/-- What drains after a burst is one of its batches. -/
theorem after_batch (kinds : ∀ i, UnitKind ctx inv (K i)) (filled : ∃ k, other.items k) {b m : State} {us : List Act}
    (burst : Confluent.Burst (reg ctx) (one.Mine K other) b us m) (some_ : us ≠ [])
    {batch : UnitKey} (drains : after (reg ctx) d us = some batch) : one.batches batch := by
  cases burst with
  | nil => exact absurd rfl some_
  | snoc _ own _ =>
    rw [Confluent.after_snoc] at drains
    obtain ⟨i, work, _, rfl, lies, _, within⟩ := own
    obtain ⟨key, signal, b, rfl, rfl⟩ := act_drains drains
    obtain ⟨k, theirs⟩ := filled
    have ready := (kinds i).ready (lies k theirs)
    exact within _ (by simp only [Enabled.batch?, ready.2])

/-- A unit enabled while a signal is queued is a head; while none is, it is a token or an idle check. -/
theorem enabled_ready {work : Enabled} {a : State} (kinds : ∀ i, UnitKind ctx inv (K i)) (lies : one.Mine K other a (.unit work))
    (filled : ∃ k, other.items k) (running : a.status = .running) (quiet : ∀ k : UnitKey, a.queuedSignals[k]? = none) (d : Option UnitKey) : actEnabled Registry.hooks ctx d (.unit work) a := by
  obtain ⟨i, _, key, same, lies, _⟩ := lies
  obtain ⟨_, theirs⟩ := filled
  cases same
  refine ⟨running, List.mem_append_left _ ((mem_enabled_rest quiet).mpr ?_)⟩
  have ready := (kinds i).ready (lies _ theirs)
  cases work with
  | signal key => rw [Ready, quiet] at ready; cases ready.1
  | token key token => exact .inl ⟨_, _, rfl, ready⟩
  | idle scope => exact .inr ⟨_, ready.1, rfl⟩

theorem bursts_side (lawful : Lawful ctx.program) (fit : ∀ s, inv s → Fit ctx.program s) (kinds : ∀ i, UnitKind ctx inv (K i)) (at_ : inv s)
    (parted : Parted' ctx.program one other) (first : Bursting ctx inv K d s x one other) (two : Bursting ctx inv K d s y other one)
    (enabledX : actEnabled Registry.hooks ctx d x s) (enabledY : actEnabled Registry.hooks ctx d y s) :
    Confluent.Side (reg ctx) d s inv (one.Mine K other) (other.Mine K one) (Drained one.batches) (Drained other.batches) where
  keeps := by
    rintro m u a at' ⟨i, work, key, rfl, lies, _⟩ ran
    obtain ⟨_, theirs⟩ := two.some_
    exact (kinds i).keeps at' (lies _ theirs) (toOption_some ran)
  cell := fun at' mine theirs ran => by
    obtain ⟨stands, fails, _, square⟩ := bursts_cell lawful fit kinds parted at' mine theirs ran
    exact ⟨stands, fails, square⟩
  holds := by
    intro us a some_ goes burst open_
    have running : a.status = .running := (burst_leaves lawful fit kinds parted burst at_ two.first).2.trans enabledX.1
    simp only [Drained, Classical.not_forall, Classical.not_not] at open_
    obtain ⟨k, signal, queued, within⟩ := open_
    obtain ⟨_, nonempty, _⟩ := enabled_heads (d := after (reg ctx) d us) (idle := idleChecks a) queued
    have mine : ∀ work ∈ enabledUnits a (after (reg ctx) d us) (idleChecks a), one.Mine K other a (.unit work) := by
      intro work member
      obtain ⟨key, sig, rfl, head, drains⟩ := (mem_enabled_signal queued).mp member
      have inside : one.batches (batchOf key) := by
        rcases first.whole with all | ⟨k0, _, queued0, only, batch⟩
        · exact all some_ goes burst _ _ head.queued
        · have last : after (reg ctx) d us = some (batchOf k0) := by
            cases burst with
            | nil => exact absurd rfl some_
            | snoc before own _ =>
              rw [Confluent.after_snoc]
              obtain ⟨i, work, key, rfl, rest⟩ := own
              have batched := batch ⟨i, work, key, rfl, rest⟩
              obtain ⟨k', theirs⟩ := two.some_
              have ready := (kinds i).ready (rest.1 k' theirs)
              have keyed := (kinds i).keyed (rest.1 k' theirs)
              have alone := (fit _ (burst_keeps kinds before two.some_ at_)).alone
              cases work with
              | signal key' sig b =>
                obtain ⟨queuedW, named⟩ := ready
                subst named
                simp only [Enabled.batch?] at batched
                simp only [reg, system]
                -- The other burst's signal stands queued beside this one, which is therefore no group root.
                obtain ⟨j, workY, keyY, rfl, liesY, ⟨-, keysY⟩, batchesY⟩ := two.first
                obtain ⟨ky, sy, rfl, headY, -⟩ := (mem_enabled_signal queued0).mp ((offered_alone (fit s at_).alone).mp enabledY.2)
                have keyedY := (kinds j).keyed (liesY _ rest.2.1.1)
                have stays := burst_foreign kinds first two.some_ .nil .nil before at_ ky (batchesY _ rfl)
                have unrooted := unrooted_beside alone queuedW (stays.trans headY.queued) fun same => by
                  simp only [Keyed] at keyed keyedY
                  exact parted.keys _ rest.2.1.2 (keyed ▸ same ▸ keyedY ▸ keysY)
                rw [drains_unrooted unrooted, batched]
              | token => cases batched
              | idle => cases batched
          have same := only _ within
          rw [drains _ last fun spent => spent _ _ queued same, ← same]; exact within
      obtain ⟨inK, i, lies⟩ := first.lies some_ goes burst _ _ head.queued inside
      exact ⟨i, _, key, rfl, lies, inK, fun batch same => by cases same; exact inside⟩
    have alone := (fit a (burst_keeps kinds burst two.some_ at_)).alone
    refine ⟨?_, fun u enabled => ?_⟩
    · obtain ⟨work, member⟩ := List.exists_mem_of_ne_nil _ nonempty
      exact ⟨.unit work, running, List.mem_append_left _ member⟩
    · cases u with
      | unit work => exact mine _ ((offered_alone alone).mp enabled.2)
      | round | finish => exact absurd enabled.2.1 nonempty
  lifts := by
    intro us a vs b m v some_ open_ goes burst over goes' burst' across along theirs enabled
    have atB := burst_keeps kinds burst' first.some_ at_
    obtain ⟨stands, status⟩ := burst_leaves lawful fit kinds parted across atB theirs
    have running : m.status = .running := status.trans enabled.1
    have same := burst_foreign kinds first two.some_ goes' burst' across atB
    obtain ⟨i, work, key, rfl, lies, inK, inB⟩ := theirs
    by_cases signalled : ∃ (k : UnitKey) (signal : Signal), b.queuedSignals[k]? = some signal
    · -- A signal is a head where it was one: no signal of its batch came or went.
      obtain ⟨_, _, queued⟩ := signalled
      obtain ⟨k, signal, rfl, head, drains⟩ := (mem_enabled_signal queued).mp ((offered_alone (fit b atB).alone).mp enabled.2)
      have within : other.batches (batchOf k) := inB _ rfl
      have there : m.queuedSignals[k]? = some signal := (same k within).trans head.queued
      refine ⟨running, List.mem_append_left _ ((mem_enabled_signal there).mpr ⟨k, signal, rfl, ⟨there, fun k' other queued' sibling =>
        head.least k' other ((same k' (sibling ▸ within)).symm.trans queued') sibling⟩, fun batch drained unspent => ?_⟩)⟩
      simp only [Spent, Classical.not_forall, Classical.not_not] at unspent
      obtain ⟨k', signal', queued', named⟩ := unspent
      cases vs with
      | nil =>
        -- The first burst's batches are spent where it is over.
        obtain rfl := along.still
        exact absurd (named ▸ after_batch kinds two.some_ burst some_ drained) (over _ _ queued')
      | cons v vs =>
        have mine := after_batch kinds first.some_ burst' (by simp) (d := after (reg ctx) d us) drained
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
        rcases first.whole with all | ⟨k, signal, queued, _⟩
        · refine enabled_ready kinds stands first.some_ running (fun k => ?_) _
          cases queued : m.queuedSignals[k]? with
          | none => rfl
          | some signal => exact absurd (all some_ goes burst _ _ queued) (over _ _ queued)
        · rw [quiet] at queued; cases queued
      · exact absurd (fun k signal queued => by rw [quiet] at queued; cases queued) open_

/-- **The bursts of two units the pairing tells apart commute.** -/
theorem duel_of_pairing (lawful : Lawful ctx.program) (fit : ∀ s, inv s → Fit ctx.program s) (kinds : ∀ i, UnitKind ctx inv (K i)) (at_ : inv s)
    (pairing : Pairing ctx inv K d s x y) (enabledX : actEnabled Registry.hooks ctx d x s) (enabledY : actEnabled Registry.hooks ctx d y s) :
    ∃ mixed mine theirs rested rested', Confluent.Duel (reg ctx) d s x y mixed mine theirs rested rested' := by
  obtain ⟨one, other, parted, first, two⟩ := pairing
  refine ⟨inv, one.Mine K other, other.Mine K one, Drained one.batches, Drained other.batches, at_, first.first, two.first,
    bursts_side lawful fit kinds at_ parted first two enabledX enabledY, bursts_side lawful fit kinds at_ parted.symm two first enabledY enabledX, ?_⟩
  intro us a vs b m some_ some' goes goes' burst burst' over over' across along u
  have atA := burst_keeps kinds burst two.some_ at_
  have atB := burst_keeps kinds burst' first.some_ at_
  have sameB := burst_foreign kinds first two.some_ goes' burst' across atB
  have sameA := burst_foreign kinds two first.some_ goes burst along atA
  have spentY : ∀ batch, after (reg ctx) (after (reg ctx) d us) vs = some batch → Spent m batch := fun batch drained k signal queued named => by
    have within := after_batch kinds first.some_ burst' some' drained
    exact over' k signal ((sameB k (named ▸ within)).symm.trans queued) (named ▸ within)
  have spentX : ∀ batch, after (reg ctx) (after (reg ctx) d vs) us = some batch → Spent m batch := fun batch drained k signal queued named => by
    have within := after_batch kinds two.some_ burst some_ drained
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
    | unit work =>
      rcases List.mem_append.mp enabled with listed | rooted
      · exact List.mem_append_left _ (whatever spent spent' work listed)
      · exact List.mem_append_right _ rooted
    | round => exact ⟨empty_whatever enabled.1 _, enabled.2⟩
    | finish => exact ⟨empty_whatever enabled.1 _, enabled.2⟩
  exact ⟨one_ spentY spentX, one_ spentX spentY⟩

end Bursts

/-! ## The schedules of one closure -/

section Schedules

variable {ctx : Ctx} {inv : State → Prop} {ι : Type} {K : ι → Cover}

/-- What the system runs, the closure relation runs. -/
theorem fire_of_act {d : Option UnitKey} {act : Act} {s t : State} (distinct : Distinct s) (alone : RootAlone s) (enabled : actEnabled Registry.hooks ctx d act s)
    (ran : actRun Registry.hooks ctx act s = some t) :
    ∃ unit keys, fire Registry.hooks ctx d unit s = some (.ok (keys, t)) ∧ unit.draining = act.drains ∧ ∀ work, act = .unit work → Paired.itemOf unit = some (itemAt work) := by
  have worked : ∀ (unit : ClosureUnit) work, act = .unit work → unit.names work = true → unit.draining = act.drains → Paired.itemOf unit = some (itemAt work) →
      (∀ other ∈ enabledUnits s d (idleChecks s), unit.names other = true → other = work) →
      (fire Registry.hooks ctx d unit s = ((enabledUnits s d (idleChecks s) ++ rootFirst s).find? unit.names).map fun found =>
        (runEnabled Registry.hooks ctx found s).map fun (key, after) => ([key], { after with reporting := [] })) →
      ∃ unit keys, fire Registry.hooks ctx d unit s = some (.ok (keys, t)) ∧ unit.draining = act.drains ∧ ∀ work, act = .unit work → Paired.itemOf unit = some (itemAt work) := by
    rintro unit work rfl named drains itemed only fires
    rw [find_alone alone] at fires
    cases found : (enabledUnits s d (idleChecks s)).find? unit.names with
    | none => exact absurd named (by simpa using List.find?_eq_none.mp found work ((offered_alone alone).mp enabled.2))
    | some other =>
      obtain rfl := only other (List.mem_of_find?_eq_some found) (List.find?_some found)
      simp only [actRun, unitRun] at ran
      rw [found, Option.map_some] at fires
      cases made : runEnabled Registry.hooks ctx other s with
      | error => rw [made] at ran; cases ran
      | ok pair => rw [made] at ran fires; cases ran; exact ⟨unit, _, fires, drains, fun _ same => by cases same; exact itemed⟩
  cases act with
  | unit work =>
    have member := (offered_alone alone).mp enabled.2
    cases work with
    | signal key signal batch =>
      have queued := mem_enabledUnits member
      obtain ⟨_, _, same, _⟩ := (mem_enabled_signal queued).mp member
      cases same
      refine worked (.signal key) _ rfl (by simp [ClosureUnit.names]) rfl rfl (fun other inside named => ?_) rfl
      obtain ⟨key', signal', rfl, head, _⟩ := (mem_enabled_signal queued).mp inside
      simp only [ClosureUnit.names, beq_iff_eq] at named
      subst named
      rw [Option.some.inj (head.queued.symm.trans queued)]
    | token key token =>
      have queued := (mem_enabledUnits member).1
      refine worked (.token key) _ rfl (by simp [ClosureUnit.names]) rfl rfl (fun other inside named => ?_) rfl
      cases other with
      | token key' token' =>
        simp only [ClosureUnit.names, beq_iff_eq] at named
        subst named
        rw [Option.some.inj ((mem_enabledUnits inside).1.symm.trans queued)]
      | signal | idle => cases named
    | idle scope =>
      have listed := mem_enabledUnits member
      refine worked (.idle scope.id) _ rfl (by simp [ClosureUnit.names]) rfl rfl (fun other inside named => ?_) rfl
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
          exact ⟨.round, pair.1, by simp [fire, enabled.2.1, rootFirst_nil enabled.2.1, ready, fired], rfl, fun _ same => by cases same⟩
  | finish =>
    simp only [actRun] at ran
    have ran := toOption_some ran
    exact ⟨.finish, _, by simp only [fire, enabled.2.1, rootFirst_nil enabled.2.1, List.append_nil, enabled.2.2.1, enabled.2.2.2, List.isEmpty_nil, Bool.and_true, ite_true, ran]; rfl, rfl, fun _ same => by cases same⟩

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
    | (rw [one.1, rootFirst_nil one.1] at other; cases other)
    | (rw [other.1, rootFirst_nil other.1] at one; cases one)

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
    obtain ⟨unit, keys, fired, drains, _⟩ := fire_of_act (fit s (holds _ _ ⟨_, reach⟩)).settled.formed.distinct (fit s (holds _ _ ⟨_, reach⟩)).alone enabled ran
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

/-- **P6 on the registered hooks, of the programs `admitted` holds of**, the renamings the identity. -/
theorem schedulesAgree_of {admitted : Program → Prop} (lawful : ∀ program, admitted program → Laws.Flow.Apart program → Lawful program)
    (supplied : ∀ program input start, admitted program → program.options.branchSchedule = .orderInvariant → OpensAttempt Registry.hooks program input start →
      Supplied (inputCtx Registry.hooks program none input) (RunLog.record {} (.ofRoot .input)) start) : SchedulesAgree admitted Registry.hooks := by
  have agree : ∀ {program input start} {committed : State × RunLog} {outcome : Except Failure (State × RunLog)}, admitted program → program.options.branchSchedule = .orderInvariant →
      Laws.Flow.Apart program → OpensAttempt Registry.hooks program input start →
      Runs Registry.hooks (inputCtx Registry.hooks program none input) (RunLog.record {} (.ofRoot .input)) start (.ok committed) →
      Runs Registry.hooks (inputCtx Registry.hooks program none input) (RunLog.record {} (.ofRoot .input)) start outcome → ∃ last, outcome = .ok (committed.1, last) := by
    intro program input start committed outcome admits invariant law opens run other
    obtain ⟨⟨inv, ι, K, fit, kinds, holds, paired⟩⟩ := supplied program input start admits invariant opens
    have lawful' : Lawful (inputCtx Registry.hooks program none input).program := by rw [inputCtx_program]; exact lawful program admits law
    exact schedules_agree lawful' fit kinds holds paired run other
  refine ⟨fun program input start left right outcome outcome' admits invariant law opens run other one two => ?_,
    fun program input start committed outcome admits invariant law opens run other => (agree admits invariant law opens run other).imp' (committed.1, ·) fun _ same => same⟩
  cases outcome with
  | error failure => cases one
  | ok committed =>
    obtain ⟨last, rfl⟩ := agree admits invariant law opens run other
    refine ⟨id, id, ⟨fun _ _ h => h, fun t => ⟨t, rfl⟩, fun _ _ => rfl⟩, ⟨fun _ _ h => h, fun t => ⟨t, rfl⟩, fun _ => ⟨rfl, rfl, rfl⟩, fun _ _ _ _ => rfl⟩, ?_⟩
    rw [invariant] at one two
    exact commits_alike one two

end Schedules

end Kernel.Proofs.Concurrency.Equal
