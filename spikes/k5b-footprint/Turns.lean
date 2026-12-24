module

public import Broods
import all Broods
import all Growing
import all Heirs
import all Batch
import all Survive
import all Kinds
import all Tells
import all Grid
import all Signalled
import all Crosses
import all Cancels
import all Disarms
import all Breaks
import all Mixed
import all Lineage
import Stands
import all Kernel.Laws.Step

/-! # Spike (K5b, second trial): two stretches of units known when their turn comes

`Growing` says of a firing's own units, in the state it still waits in, all they will need. A producer whose own units produce again cannot say it so:
the item a token opens does not stand yet. Here a stretch says only that each unit is known when its turn comes (`Turns`), and that a unit it queues
is one its producer queues (`Stems`). That another unit's run keeps this follows from the exchange of two units alone, for every producer at once;
a producer owes that its units lie apart from whatever it lies apart from (`stem_apart`). -/

@[expose] public section

namespace K5bGeneral

open Kernel Kernel.Step Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge K5bOffered K5bUnit K5bSignalled K5bFired K5bDisarms K5bBreaks K5bCancels
open Kernel.Laws.State hiding ordered HangsOn Fired
open K5bAccuracy (Wired)
open K5bMixed (Mixed)

local instance : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t u : State} {v w : UnitKey}

/-- `key` is one of the keys `v`'s batch brings. -/
def Kin (v key : UnitKey) : Prop := ∃ i, key = v.tokenUnit i ∨ key = v.signalUnit i

/-- **What each producer queues**, by what the two units are. -/
def Stems (v : UnitKey) (k : Kind) (b : Kind) : Prop :=
  match k with
  | .fire item _ host => (∃ x o, b = .cancel host x o) ∨ (∃ o, b = .bare host o) ∨ ∃ o flows type_, b = .pass o flows type_ ∧ o.id = item.id.occurrence
  | .guard flow scope _ task _ _ _ _ => ∃ item fired, b = .fire item fired (begunTask v flow task scope).id
  | .pass o _ _ => (∃ flow source element, b = .job flow o.scope source element) ∨ (∃ flow source task header payload work type_, b = .enter flow o.scope source task header payload work type_) ∨
      ∃ flow source task header payload work type_, b = .guard flow o.scope source task header payload work type_
  | _ => False

/-- A key of a batch a unit has yet to run is new to what waits apart from it. -/
theorem kin_unrelated (mixed : Mixed ctx s) (unseeded : v ≠ .ofRoot .seed) (unrun : s.transitions.contains v = false) (waits : K5bDue.Hung s w) (unrelated : Unrelated v w) {key : UnitKey} (kin : Kin v key) : Unrelated key w := by
  have childless_ : ∀ {k : UnitKey}, Kin v k → ¬ Kernel.Laws.State.Journalled s k := fun {k} kin ran => by
    have hung : K5bDue.Hung s k := mixed.rooted.ran _ ran
    have parent : ¬ Kernel.Laws.State.Journalled s v := fun ran => ran.elim (fun ran => by rw [unrun] at ran; cases ran) unseeded
    obtain ⟨i, rfl | rfl⟩ := kin <;> exact parent (hung v _ rfl)
  have none_ := childless_ kin
  obtain ⟨i, same⟩ := kin
  refine ⟨fun eq => ?_, fun k => ⟨fun eq => ?_, fun eq => ?_, fun eq => none_ (waits key _ eq), fun eq => none_ (waits key _ eq)⟩⟩
  · subst eq; exact same.elim (unrelated.2 i).2.2.1 (unrelated.2 i).2.2.2
  · rcases same with rfl | rfl
    · exact unrelated.1 (UnitKey.tokenUnit_inj.mp eq).1
    · exact UnitKey.signalUnit_ne_tokenUnit _ _ _ _ eq
  · rcases same with rfl | rfl
    · exact UnitKey.signalUnit_ne_tokenUnit _ _ _ _ eq.symm
    · exact unrelated.1 (UnitKey.signalUnit_inj.mp eq).1

theorem Kind.Known.waits (mixed : Mixed ctx s) {k : Kind} (known : k.Known ctx v s) : K5bDue.Hung s v := by
  have site := known.site
  have queued := site.queued
  cases at_ : k.next with
  | signal next => rw [at_] at queued; exact mixed.rooted.signals _ (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [show s.queuedSignals[v]? = some next from queued]; rfl))
  | token flow scope source => rw [at_] at queued; exact mixed.rooted.tokens _ (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [show s.queuedTokens[v]? = _ from queued]; rfl))

/-- A unit that works where its producer did and owns nothing is as far from the rest. -/
theorem sep_idle {p q r : Own} (sep : Sep s p q) (home : r.home = p.home) (idle : ∀ x, ¬ r.region t x) (kept : ∀ {x}, q.region t x → q.region s x) (acts : ∀ id, r.acts = some id → q.acts ≠ some id) : Sep t r q :=
  ⟨acts, fun x inside => (idle x inside).elim, fun y inside => ⟨home ▸ (sep.clear' y (kept inside)).1, fun x inside => (idle x inside).elim⟩⟩

/-- No unit apart from a firing goes on with the reservation the fired boundary waits in. -/
theorem claimed {item : OpenItem} {fired : Fired} {host : OccurrenceId} (known : (Kind.fire item fired host).Known ctx v s) {c : Kind} (other : c.Known ctx w s) : c.own.acts ≠ some item.id.occurrence := by
  have stands := known.2.start.stands
  have hangs := known.1.hangs
  have waits : ∀ {h}, Seized ctx s h → h ≠ item.id.occurrence := fun seized same => by have := (seized.waits item stands same.symm).2.2; rw [hangs] at this; cases this
  cases c with
  | fire => exact fun same => waits other.2.seized (Option.some.inj same)
  | cancel => exact fun same => waits (Kind.CancelKnown.ending other).seized (Option.some.inj same)
  | bare => exact fun same => waits (Kind.BareKnown.baring other).seized (Option.some.inj same)
  | pass => exact fun same => ((Kind.PassKnown.start other).bare item (mem_itemList.mpr ⟨_, stands⟩)).1 (Option.some.inj same).symm
  | _ => exact nofun

/-- **What a unit queues lies apart from whatever the unit lies apart from.** -/
theorem stem_apart (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (whole : Whole ctx s) {k b c : Kind} {key : UnitKey} (a : k.Known ctx v s) (other : c.Known ctx w s) (apart : Apart s (v, k) (w, c))
    (ran : k.next.run ctx v s = .ok t) (kin : Kin v key) (stems : Stems v k b) (born : b.Known ctx key t) : Apart t (key, b) (w, c) := by
  have wholeT := whole.next wired asked a ran
  have formed := whole.mixed.placed.1
  have formedT := wholeT.mixed.placed.1
  have kept : ∀ {x}, c.own.region t x → c.own.region s x := fun {x} inside => region_kept wired other a apart.sep.symm formedT ran other.record inside
  refine ⟨?_, kin_unrelated whole.mixed a.unseeded a.site.unrun (other.waits whole.mixed) apart.unrelated kin⟩
  cases k with
  | fire item fired host =>
    have owners := (fire_leaves wired a.1 a.2.start ran).1.owners
    have same : ∀ {ends}, b.own = ⟨host.scope, some host, ends⟩ → Sep t b.own c.own := fun {ends} own => by
      have shrinks : ∀ {x}, b.own.region t x → (Kind.fire item fired host).own.region s x := fun {x} inside => by
        obtain ⟨id, acts, inside⟩ := inside; rw [own] at acts; cases acts; exact ⟨host, rfl, owners ▸ inside⟩
      refine ⟨fun id acts => apart.sep.acts id (by rw [own] at acts; exact acts), fun x inside => ?_, fun y inside => ?_⟩
      · have := apart.sep.clear x (shrinks inside); exact ⟨this.1, fun y other => this.2 y (kept other)⟩
      · have := apart.sep.clear' y (kept inside); exact ⟨by rw [own]; exact this.1, fun x other => this.2 x (shrinks other)⟩
    rcases stems with ⟨x, o, rfl⟩ | ⟨o, rfl⟩ | ⟨o, flows, type_, rfl, named⟩
    · exact same (ends := true) rfl
    · exact same (ends := true) rfl
    · have start := Kind.PassKnown.start born
      have hung : Hung host s item := ⟨a.2.start.stands, a.1.hangs⟩
      have record : s.occurrenceMap[item.id.occurrence]? = some o := by
        have := (fire_leaves wired a.1 a.2.start ran).1.records _ _ start.record
        rw [named] at this; exact this
      refine sep_idle apart.sep (hung_scope formed hung record) (fun x ⟨id, acts, inside⟩ => ?_) kept fun id acts => ?_
      · cases acts; rw [start.unowning] at inside; exact absurd inside (by simp)
      · cases acts; rw [named]; exact claimed a other
  | guard flow scope source task header payload work type_ =>
    obtain ⟨item, fired, rfl⟩ := stems
    obtain ⟨unseeded, target, unmarked, plain, typed, start⟩ := a
    obtain ⟨m, trail, rfl⟩ := K5bHosts.guard_leaves wired plain typed target unmarked unseeded start ran
    have absent := start.absent (task := task) unseeded
    refine sep_idle apart.sep rfl (fun x ⟨id, acts, inside⟩ => ?_) kept fun id acts taken_ => ?_
    · cases acts
      have owned := (formedT.owners.members _ _).mp inside
      unfold ownerIn at owned
      rw [(K5bHosts.fires_ended (v := v) (flow := flow) (scope := scope) (task := task) trail.batch).1, trail.scopes] at owned
      obtain ⟨entry, found, named⟩ := Option.bind_eq_some_iff.mp owned
      exact absurd named (Kernel.Proofs.Concurrency.ownerless formed absent entry (mem_scopeList.mpr ⟨_, found⟩))
    · cases acts
      obtain ⟨o, stands⟩ := other.record _ taken_
      rw [show s.occurrenceMap[(begunTask v flow task scope).id]? = none from absent] at stands; cases stands
  | pass o flows type_ =>
    rcases stems with ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩
    all_goals exact sep_idle apart.sep rfl (fun x ⟨_, no, _⟩ => nomatch no) kept nofun
  | cancel | bare | begin | job | enter => exact stems.elim

/-- A unit's run gives no occurrence that stood a scope occurrence more. -/
theorem region_steady (wired : Wired ctx) {c b : Kind} (formed : WellFormed ctx.program s) (formedT : WellFormed ctx.program t) (known : c.Known ctx w s) (ran : c.next.run ctx w s = .ok t) (record : ∀ id, b.own.acts = some id → ∃ o, s.occurrenceMap[id]? = some o)
    {x : ScopeOccurrenceId} (inside : b.own.region t x) : b.own.region s x := by
  obtain ⟨id, acts, inside⟩ := inside
  obtain ⟨o, stood⟩ := record id acts
  refine ⟨id, acts, ?_⟩
  have owned := (formedT.owners.members _ _).mp inside
  unfold ownerIn at owned
  obtain ⟨entry, found, owns⟩ := Option.bind_eq_some_iff.mp owned
  refine (formed.owners.members _ _).mpr ?_
  unfold ownerIn
  rw [((known.adds wired ran).steady x entry found).resolve_right fun new => by rw [new id owns] at stood; cases stood]
  exact owns

/-! ## A stretch, turn by turn -/

/-- **Each unit is known when its turn comes.** `P` holds of those that wait already; the units a run queues wait from then on. -/
def Turns (ctx : Ctx) : (Job → Prop) → List Job → State → Prop
  | _, [], _ => True
  | P, a :: rest, s => P a ∧ a.2.Known ctx a.1 s ∧ ∀ u, a.2.next.run ctx a.1 s = .ok u →
      (∀ b ∈ rest, Kin a.1 b.1 → Stems a.1 a.2 b.2) ∧ (∀ b ∈ rest, P b ∨ Kin a.1 b.1 → b.2.Known ctx b.1 u) ∧ Turns ctx (fun b => P b ∨ Kin a.1 b.1) rest u

/-- **A stretch keeps its turns beside any unit all that waits of it lies apart from.** Nothing of any producer is asked but `stem_apart`. -/
theorem Turns.beside (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) {c : Job} : ∀ {one : List Job} {P : Job → Prop} {s t : State}, Whole ctx s → Turns ctx P one s → c.2.Known ctx c.1 s → c.2.next.run ctx c.1 s = .ok t →
    (∀ b ∈ one, P b → b.2.Known ctx b.1 s ∧ Apart s b c) → Turns ctx P one t
  | [], _, _, _, _, _, _, _, _ => trivial
  | a :: rest, P, s, t, whole, turns, known, ran, pending => by
    obtain ⟨waits, first, onward⟩ := turns
    have apart := (pending a (.head _) waits).2
    have wholeT := whole.next wired asked known ran
    have firstT := (first.survives wired asked whole.mixed whole.called whole.bound known apart.sep apart.unrelated ran).1
    refine ⟨waits, firstT, fun m next => ?_⟩
    obtain ⟨u, one, two⟩ := kinds_meet wired asked whole known first apart.symm.sep apart.symm.unrelated ran next
    obtain ⟨stems, later, onward⟩ := onward u one
    have wholeU := whole.next wired asked first one
    have knownU := (known.survives wired asked whole.mixed whole.called whole.bound first apart.symm.sep apart.symm.unrelated one).1
    have apartU : ∀ b ∈ rest, P b ∨ Kin a.1 b.1 → b.2.Known ctx b.1 u ∧ Apart u b c := fun b inside which => by
      have bornU := later b inside which
      by_cases kin : Kin a.1 b.1
      · exact ⟨bornU, stem_apart wired asked whole first known apart one kin (stems b inside kin) bornU⟩
      · obtain ⟨knownS, apartS⟩ := pending b (.tail _ inside) (which.resolve_right kin)
        exact ⟨bornU, apart_kept apartS (region_steady wired whole.mixed.placed.1 wholeU.mixed.placed.1 first one knownS.record) (region_steady wired whole.mixed.placed.1 wholeU.mixed.placed.1 first one known.record)⟩
    refine ⟨stems, fun b inside which => ?_, Turns.beside wired asked wholeU onward knownU two apartU⟩
    obtain ⟨knownB, apartB⟩ := apartU b inside which
    exact (knownB.survives wired asked wholeU.mixed wholeU.called wholeU.bound knownU apartB.sep apartB.unrelated two).1

/-- Two stretches at the state both wait in. -/
structure Abreast (ctx : Ctx) (P Q : Job → Prop) (one two : List Job) (s : State) : Prop where
  whole : Whole ctx s
  left : Turns ctx P one s
  right : Turns ctx Q two s
  known : ∀ a ∈ one, P a → a.2.Known ctx a.1 s
  known' : ∀ b ∈ two, Q b → b.2.Known ctx b.1 s
  across : ∀ a ∈ one, P a → ∀ b ∈ two, Q b → Apart s a b

theorem Abreast.symm {P Q : Job → Prop} {one two : List Job} (at_ : Abreast ctx P Q one two s) : Abreast ctx Q P two one s :=
  ⟨at_.whole, at_.right, at_.left, at_.known', at_.known, fun b two q a one p => (at_.across a one p b two q).symm⟩

theorem Abreast.next (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) {P Q : Job → Prop} {one two : List Job} {c : Job} (at_ : Abreast ctx P Q (c :: one) two s) (ran : c.2.next.run ctx c.1 s = .ok t) :
    Abreast ctx (fun b => P b ∨ Kin c.1 b.1) Q one two t := by
  obtain ⟨waits, first, onward⟩ := at_.left
  obtain ⟨stems, later, onward⟩ := onward t ran
  have whole := at_.whole
  have wholeT := whole.next wired asked first ran
  have steady : ∀ {b : Job}, b.2.Known ctx b.1 s → ∀ {x}, b.2.own.region t x → b.2.own.region s x := fun known => region_steady wired whole.mixed.placed.1 wholeT.mixed.placed.1 first ran known.record
  have cross : ∀ b ∈ two, Q b → Apart s c b := fun b inside q => at_.across c (.head _) waits b inside q
  refine ⟨wholeT, onward, at_.right.beside wired asked whole first ran fun b inside q => ⟨at_.known' b inside q, (cross b inside q).symm⟩, later, fun b inside q => ?_, fun a inA which b inB q => ?_⟩
  · have apart := (cross b inside q).symm
    exact ((at_.known' b inside q).survives wired asked whole.mixed whole.called whole.bound first apart.sep apart.unrelated ran).1
  · have knownB := at_.known' b inB q
    by_cases kin : Kin c.1 a.1
    · exact stem_apart wired asked whole first knownB (cross b inB q) ran kin (stems a inA kin) (later a inA which)
    · have p := which.resolve_right kin
      exact apart_kept (at_.across a (.tail _ inA) p b inB q) (steady (at_.known a (.tail _ inA) p)) (steady knownB)

def Level (ctx : Ctx) (xs ys : List (UnitKey × Work)) (s : State) : Prop := ∃ P Q one two, xs = one.map Job.act ∧ ys = two.map Job.act ∧ Abreast ctx P Q one two s

/-- **Two stretches exchange, whatever their units queue in turn.** -/
theorem turns_meet (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) {P Q : Job → Prop} {one two : List Job} (at_ : Abreast ctx P Q one two s) {m : State}
    (first : K5bExchange.Path (works ctx) s (one.map Job.act) t) (second : K5bExchange.Path (works ctx) t (two.map Job.act) m) :
    ∃ n, K5bExchange.Path (works ctx) s (two.map Job.act) n ∧ K5bExchange.Path (works ctx) n (one.map Job.act) m := by
  refine K5bExchange.grid (At := Level ctx) (fun {as x bs c a} at_ ran => ?_) (fun {as y bs c b} at_ ran => ?_) (fun {as x bs y c} at_ {a m} ran ran' => ?_) ⟨P, Q, one, two, rfl, rfl, at_⟩ first second
  · obtain ⟨P, Q, one, two, same, rfl, at_⟩ := at_
    cases one with
    | nil => cases same
    | cons job rest => cases same; exact ⟨_, _, rest, two, rfl, rfl, at_.next wired asked (work_iff.mp ran)⟩
  · obtain ⟨P, Q, one, two, rfl, same, at_⟩ := at_
    cases two with
    | nil => cases same
    | cons job rest => cases same; exact ⟨_, _, one, rest, rfl, rfl, (at_.symm.next wired asked (work_iff.mp ran)).symm⟩
  · obtain ⟨P, Q, one, two, same, same', at_⟩ := at_
    cases one with
    | nil => cases same
    | cons job rest =>
      cases two with
      | nil => cases same'
      | cons job' rest' =>
        cases same; cases same'
        have apart := at_.across job (.head _) at_.left.1 job' (.head _) at_.right.1
        have one : job.2.next.run ctx job.1 c = .ok a := work_iff.mp ran
        have two : job'.2.next.run ctx job'.1 a = .ok m := work_iff.mp ran'
        obtain ⟨u, one, two⟩ := kinds_meet wired asked at_.whole at_.left.2.1 at_.right.2.1 apart.sep apart.unrelated one two
        exact ⟨u, work_iff.mpr one, work_iff.mpr two⟩

end K5bGeneral
