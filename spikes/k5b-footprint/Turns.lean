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

/-- What stands above a new scope occurrence stands above its parent. -/
theorem climbs {x y p : ScopeOccurrenceId} (new : x ∉ s.scopeMap) (parent : x.parent? = some p) (stands : y ∈ s.scopeMap) (above : Above x y) : Above p y := by
  obtain ⟨_, segments⟩ := ScopeOccurrenceId.parent?_eq_some.mp parent
  unfold Above at above ⊢
  rw [segments, List.suffix_cons_iff] at above
  exact above.resolve_left fun same => new (by rw [show x = y from ScopeOccurrenceId.ext (segments.trans same.symm)]; exact stands)

/-- **A unit at work in a scope occurrence its producer entered is as far from the rest**: what is new there lies in no region the rest may end, and
the rest works at nothing new. What a token that begins a Sub-Process queues asks it (`nest_apart`). -/
theorem sep_new {program : Program} (formed : WellFormed program s) {p q r : Own} (sep : Sep s p q) (home : r.home = p.home ∨ r.home ∉ s.scopeMap ∧ r.home.parent? = some p.home) (stands : q.home ∈ s.scopeMap)
    (fresh : ∀ x, r.region t x → x ∉ s.scopeMap ∧ x.parent? = some r.home) (kept : ∀ {x}, q.region t x → q.region s x) (acts : ∀ id, r.acts = some id → q.acts ≠ some id) : Sep t r q := by
  have lies : ∀ {x}, q.region t x → x ∈ s.scopeMap := fun inside => (region_stands formed (kept inside)).1
  have clear : ∀ {y}, q.region t y → ¬ Above r.home y := fun inside above => (sep.clear' _ (kept inside)).1 (home.elim (fun same => same ▸ above) fun ⟨new, parent⟩ => climbs new parent (lies inside) above)
  exact ⟨acts, fun x inside => ⟨fun above => (fresh x inside).1 (around_stands formed stands above), fun y other above => (fresh x inside).1 (around_stands formed (lies other) above)⟩,
    fun y inside => ⟨clear inside, fun x other above => clear inside (climbs (fresh x other).1 (fresh x other).2 (lies inside) above)⟩⟩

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
    obtain ⟨m, trail, rfl, _⟩ := K5bHosts.guard_leaves wired plain typed target unmarked unseeded start ran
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
  | cancel | bare | begin | job | enter | nest | dial => exact stems.elim

/-- **What a token that begins a Sub-Process queues there lies apart from the rest**: whatever works in the scope occurrence it entered and owns
nothing yet. The start Event's begin, which it queues, is no kind here, so `Stems` names none. -/
theorem nest_apart (wired : Wired ctx) (whole : Whole ctx s) (wholeT : Whole ctx t) {flow : FlowId} {scope : ScopeOccurrenceId} {source : Option FlowSource} {sub : ElementId} {header : Header} {payload : ScopePayload} {start : ElementId} {type_ : String} {c : Kind}
    (a : (Kind.nest flow scope source sub header payload start type_).Known ctx v s) (other : c.Known ctx w s) (apart : Apart s (v, .nest flow scope source sub header payload start type_) (w, c))
    (ran : (Kind.nest flow scope source sub header payload start type_).next.run ctx v s = .ok t) (stands : c.own.home ∈ s.scopeMap) {ends : Bool} : Sep t ⟨scope.child sub (.fresh v 2), none, ends⟩ c.own := by
  have formed := whole.mixed.placed.1
  have new : scope.child sub (.fresh v 2) ∉ s.scopeMap := fun stood => K5bPlain.unentered formed ((Kind.NestKnown.start_ a).untabled a.unseeded) stood ⟨_, _, _, rfl, ⟨2, rfl⟩⟩
  exact sep_new formed apart.sep (.inr ⟨new, ScopeOccurrenceId.parent?_child ..⟩) stands (fun x ⟨_, no, _⟩ => nomatch no) (region_kept wired other a apart.sep.symm wholeT.mixed.placed.1 ran other.record) nofun

/-- **What a token that begins a Call queues there lies apart from the rest**: whatever works in the scope occurrence it entered and owns
nothing yet. The start Event's begin, which it queues, is no kind here, so `Stems` names none. -/
theorem dial_apart (wired : Wired ctx) (whole : Whole ctx s) (wholeT : Whole ctx t) {flow : FlowId} {scope : ScopeOccurrenceId} {source : Option FlowSource} {task : ElementId} {header : Header} {payload : ActivityPayload} {work : CallWork} {called : K5bCalls.Calling} {type_ : String} {c : Kind}
    (a : (Kind.dial flow scope source task header payload work called type_).Known ctx v s) (other : c.Known ctx w s) (apart : Apart s (v, .dial flow scope source task header payload work called type_) (w, c))
    (ran : (Kind.dial flow scope source task header payload work called type_).next.run ctx v s = .ok t) (stands : c.own.home ∈ s.scopeMap) {ends : Bool} : Sep t ⟨scope.child task (.fresh v 2), none, ends⟩ c.own := by
  have formed := whole.mixed.placed.1
  have new : scope.child task (.fresh v 2) ∉ s.scopeMap := fun stood => K5bPlain.unentered formed ((Kind.DialKnown.start_ a).untabled a.unseeded) stood ⟨_, _, _, rfl, ⟨2, rfl⟩⟩
  exact sep_new formed apart.sep (.inr ⟨new, ScopeOccurrenceId.parent?_child ..⟩) stands (fun x ⟨_, no, _⟩ => nomatch no) (region_kept wired other a apart.sep.symm wholeT.mixed.placed.1 ran other.record) nofun

/-- An insertion's new entries are the inserted. -/
theorem inserted_signals {signal : Signal} {unit v : UnitKey} : ∀ (l : List (Signal × Nat)) {m : TreeMap UnitKey Signal compare},
    (l.foldl (fun queued (signal, index) => queued.insert (batchKey v (fun _ => none) index) signal) m)[unit]? = some signal → m[unit]? = some signal ∨ ∃ index, (signal, index) ∈ l
  | [], _, found => .inl found
  | (a, i) :: rest, m, found => by
    rcases inserted_signals rest found with old | ⟨index, inside⟩
    · rw [Std.ExtTreeMap.getElem?_insert] at old
      split at old
      · cases old; exact .inr ⟨i, .head _⟩
      · exact .inl old
    · exact .inr ⟨index, .tail _ inside⟩

/-- What any unit journals is itself. -/
theorem Kind.Known.journals (asked : K5bDue.Asked ctx.program) (mixed : Mixed ctx s) {k : Kind} (known : k.Known ctx v s) (ran : k.next.run ctx v s = .ok t) {key : UnitKey} (other : key ≠ v) (unseeded : key ≠ .ofRoot .seed)
    (unrun : s.transitions.contains key = false) : t.transitions.contains key = false := by
  have queued := known.site.queued
  cases work : k.next with
  | signal next => rw [work] at queued ran; exact journals_own asked mixed queued ran other unseeded unrun
  | token flow scope source =>
    rw [work] at queued ran
    unfold Work.run tokenUnit at ran
    dsimp only at ran
    cases moved : moveToken Registry.hooks ctx v (.flow flow scope source) (s.takeToken v) with
    | error e => rw [moved] at ran; cases ran
    | ok a =>
      rw [moved] at ran; cases ran
      obtain ⟨ran, -⟩ := K5bMixed.ran_mixed asked mixed (.token queued moved)
      exact Bool.eq_false_iff.mpr fun found => ((ran.journal key).mp (.inl found)).elim (fun old => old.elim (fun old => by rw [unrun] at old; cases old) unseeded) other

/-- **Whatever a token that begins a task with boundaries queues is a firing known where it waits.** What no law of the state says is asked of the
state it leaves: `Heard`, `Unconditional`; of the program: identifiers name one element, and no boundary's names an Activity. -/
theorem guard_born (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (whole : Whole ctx s) {flow : FlowId} {scope : ScopeOccurrenceId} {source : Option FlowSource} {task : ElementId} {header : Header} {payload : ActivityPayload}
    {work : UserWork} {type_ : String} (known : (Kind.guard flow scope source task header payload work type_).Known ctx v s) (ran : (Kind.guard flow scope source task header payload work type_).next.run ctx v s = .ok t)
    (heard : Heard ctx t) (calm : Unconditional ctx t) (unique : ∀ element ∈ ctx.program.elements, ctx.program.element? element.header.id = some element)
    (evented : ∀ id found, ctx.program.boundary? id = some found → ((ctx.program.element? id).bind (·.activity?)) = none) {i : Nat} {next : Signal} (queued : t.queuedSignals[v.signalUnit i]? = some next) :
    ∃ item : OpenItem, next = .fire item.id (.condition none) ∧ (Kind.fire item (.condition none) (begunTask v flow task scope).id).Known ctx (v.signalUnit i) t := by
  have wholeT := whole.next wired asked known ran
  have rest := known.rested wired asked whole ran
  have formed := rest.formed
  have journal := known.journals asked whole.mixed ran (K5bStands.signalUnit_ne v i) (child_unseeded i) (childless whole.mixed known.unseeded known.site.unrun i).1
  obtain ⟨unseeded, target, unmarked, plain, typed, start⟩ := known
  obtain ⟨w, trail, rfl, armed⟩ := K5bHosts.guard_leaves wired plain typed target unmarked unseeded start ran
  obtain ⟨scopes, items, records, slots, -, tokens, -⟩ := K5bHosts.fires_ended (v := v) (flow := flow) (scope := scope) (task := task) trail.batch
  have none_ := childless whole.mixed unseeded start.site.unrun i
  have among : next ∈ w.batchSignals := by
    have shape : (K5bHosts.firesEnded v flow scope task w).queuedSignals = w.batchSignals.zipIdx.foldl (fun queued (signal, index) => queued.insert (batchKey v (fun _ => none) index) signal) w.queuedSignals := by
      simp [K5bHosts.firesEnded, queueBatch_grouped_eq, Kernel.Laws.Step.journalDraft_eq]
    rw [shape] at queued
    rcases inserted_signals _ queued with old | ⟨index, inside⟩
    · rw [trail.queue, none_.2.2] at old; cases old
    · exact (List.mem_zipIdx' inside).2 ▸ List.getElem_mem _
  obtain ⟨item, rfl, stands, hangs, at_, owner, boundary, found, interrupts⟩ := armed next among
  have record : (K5bHosts.firesEnded v flow scope task w).occurrenceMap[(begunTask v flow task scope).id]? = some (begunTask v flow task scope) := by rw [records]; exact trail.stands
  have standsT : (K5bHosts.firesEnded v flow scope task w).openItems[item.id]? = some item := by rw [items]; exact stands
  have seized := seized_of formed heard calm unique (by unfold Enveloped; simp [begunTask, plain.declared, Element.envelope?]) record rfl
  have runless : (K5bHosts.firesEnded v flow scope task w).slots.compensation.runMap = ∅ := by rw [slots, trail.slots]; exact start.runless
  refine ⟨item, rfl, ⟨child_unseeded i, trivial, at_, hangs, ⟨owner, boundary, found, interrupts⟩, evented _ _ found⟩, ⟨⟨⟨rest, queued, journal⟩, standsT, alike_self formed runless, (hung_alone formed ⟨standsT, hangs⟩).2.2.2.2⟩, seized, fun x inside => ?_, ?_⟩⟩
  · have owned := (formed.owners.members _ _).mp inside
    unfold ownerIn at owned
    rw [scopes, trail.scopes] at owned
    obtain ⟨entry, found, named⟩ := Option.bind_eq_some_iff.mp owned
    exact absurd named (Kernel.Proofs.Concurrency.ownerless start.site.rest.formed (start.absent (task := task) unseeded) entry (mem_scopeList.mpr ⟨_, found⟩))
  · rw [tokens, trail.tokens, Std.ExtTreeMap.getElem?_erase]
    split
    · rfl
    · exact none_.2.1

/-- **And what that firing owes is what its item says**: the task it hangs on, which owns nothing yet, and the boundary's reservation. That this
reservation completes by its flows is asked (`Passer`). -/
theorem guard_brood (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (whole : Whole ctx s) {flow : FlowId} {scope : ScopeOccurrenceId} {source : Option FlowSource} {task : ElementId} {header : Header} {payload : ActivityPayload}
    {work : UserWork} {type_ : String} (known : (Kind.guard flow scope source task header payload work type_).Known ctx v s) (ran : (Kind.guard flow scope source task header payload work type_).next.run ctx v s = .ok t)
    (heard : Heard ctx t) (calm : Unconditional ctx t) (unique : ∀ element ∈ ctx.program.elements, ctx.program.element? element.header.id = some element)
    (evented : ∀ id found, ctx.program.boundary? id = some found → ((ctx.program.element? id).bind (·.activity?)) = none) {i : Nat} {next : Signal} (queued : t.queuedSignals[v.signalUnit i]? = some next)
    (passes_ : ∀ (key : ItemKey) (item : OpenItem) b, t.openItems[key]? = some item → item.attachedTo = some (begunTask v flow task scope).id → t.occurrenceMap[item.id.occurrence]? = some b → ∃ name, K5bPasses.Passer ctx b name) :
    ∃ (item : OpenItem) (b : Occurrence) (flows : List FlowId) (name : String), next = .fire item.id (.condition none) ∧
      Brood ctx (v.signalUnit i) item (.condition none) (begunTask v flow task scope).id (.bare (begunTask v flow task scope).id (begunTask v flow task scope)) (begunTask v flow task scope) b flows name t := by
  obtain ⟨item, rfl, born⟩ := guard_born wired asked whole known ran heard calm unique evented queued
  have formed := (whole.next wired asked known ran).mixed.placed.1
  obtain ⟨unseeded, target, unmarked, plain, typed, start⟩ := known
  obtain ⟨w, trail, rfl, -⟩ := K5bHosts.guard_leaves wired plain typed target unmarked unseeded start ran
  obtain ⟨scopes, items, records, slots, -⟩ := K5bHosts.fires_ended (v := v) (flow := flow) (scope := scope) (task := task) trail.batch
  have absent := start.absent (task := task) unseeded
  have hung : Hung (begunTask v flow task scope).id (K5bHosts.firesEnded v flow scope task w) item := ⟨born.2.start.stands, born.1.hangs⟩
  obtain ⟨⟨b, reserved⟩, -⟩ := hung_alone formed hung
  obtain ⟨name, passer⟩ := passes_ _ item b hung.1 hung.2 reserved
  have named : b.id = item.id.occurrence := formed.distinct.occurrencesKeyed _ _ reserved
  obtain ⟨owner, boundary, found, -⟩ := born.1.found
  refine ⟨item, b, boundary.outgoing, name, rfl, born, ⟨by rw [records]; exact trail.stands, rfl, .inr ⟨rfl, ?_⟩, ?_, named ▸ reserved, named, passer, owner, boundary, found, rfl⟩⟩
  · rw [K5bWipes.owned_ids formed]
    refine List.eq_nil_iff_forall_not_mem.mpr fun x inside => ?_
    have owned := (formed.owners.members _ _).mp (Std.ExtTreeMap.mem_keys.mp inside)
    unfold ownerIn at owned
    rw [scopes, trail.scopes] at owned
    obtain ⟨entry, found, owns⟩ := Option.bind_eq_some_iff.mp owned
    exact absurd owns (Kernel.Proofs.Concurrency.ownerless start.site.rest.formed absent entry (mem_scopeList.mpr ⟨_, found⟩))
  · rw [slots, trail.slots]
    cases held : s.slots.heldMap[(begunTask v flow task scope).id]? with
    | none => rfl
    | some e =>
      have issued := (start.site.rest.formed.covered.held _ _ held).2.2.2.2.2 v 0 rfl
      rw [start.untabled unseeded 0] at issued; cases issued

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

/-! ## A real stretch from its token on -/

theorem kin_signal (i : Nat) : Kin v (v.signalUnit i) := ⟨i, .inr rfl⟩

theorem Apart.unkin {a b : Job} (apart : Apart s a b) : ¬ Kin a.1 b.1 := fun ⟨i, kin⟩ => kin.elim (apart.unrelated.2 i).2.2.1 (apart.unrelated.2 i).2.2.2

theorem Child.kin {a b : Job} (child : Child ctx s a b) : Kin a.1 b.1 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl | rfl⟩ := child
  · exact kin_signal 0
  · exact kin_signal 1

theorem Child.stems {a b : Job} (child : Child ctx s a b) : Stems a.1 a.2 b.2 := by
  obtain ⟨item, fired, host, k, o, bear, flows, type_, same, heir, which⟩ := child
  rw [same]
  rcases which with rfl | rfl
  · exact heir.cancels.elim (fun ⟨x, same, _⟩ => .inl ⟨x, o, same⟩) fun ⟨same, _⟩ => .inr (.inl ⟨o, same⟩)
  · exact .inr (.inr ⟨bear, flows, type_, rfl, heir.named⟩)

/-- What waits as a stretch of firings and what they owe is known turn by turn. -/
theorem Row.turns (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) {jobs : List Job} {P : Job → Prop} {s : State} (whole : Whole ctx s) (row : Row ctx s jobs) (pending : ∀ b ∈ jobs, P b → b.2.Known ctx b.1 s)
    (owed : ∀ b ∈ jobs, P b ∨ ∃ a ∈ jobs, Child ctx s a b) : Turns ctx P jobs s := by
  induction jobs generalizing P s with
  | nil => trivial
  | cons c rest again =>
    have first := row.head
    have headed : P c := (owed c (.head _)).resolve_right fun ⟨a, inside, child⟩ => by
      clear again
      rcases List.mem_cons.mp inside with rfl | later
      · exact child.childless child
      · exact ((List.pairwise_cons.mp row.apart).1 a later).elim child.unapart fun no => child.childless no
    refine ⟨headed, first, fun u ran => ?_⟩
    have wholeU := whole.next wired asked first ran
    have waiting : Waiting ctx (c :: rest) [] s := ⟨whole, row, ⟨fun _ no => absurd no List.not_mem_nil, .nil⟩, fun _ _ _ no => absurd no List.not_mem_nil⟩
    have next := (waiting.next wired asked ran).left
    have after := (List.pairwise_cons.mp row.apart).1
    have known : ∀ b ∈ rest, P b ∨ Kin c.1 b.1 → b.2.Known ctx b.1 u := fun b inside which => by
      rcases after b inside with apart | child
      · have p := which.resolve_right apart.unkin
        exact ((pending b (.tail _ inside) p).survives wired asked whole.mixed whole.called whole.bound first apart.symm.sep apart.symm.unrelated ran).1
      · exact child.born wired asked whole first ran
    refine ⟨fun b inside kin => ?_, known, again wholeU next known fun b inside => ?_⟩
    · exact ((after b inside).resolve_left fun apart => apart.unkin kin).stems
    · rcases owed b (.tail _ inside) with p | ⟨a, listed, child⟩
      · exact .inl (.inl p)
      · rcases List.mem_cons.mp listed with rfl | later
        · exact .inl (.inr child.kin)
        · rcases after a later with apart | no
          · exact .inr ⟨a, later, child.survives wired asked whole (row.parent listed child) first apart.symm ran⟩
          · exact (no.childless child).elim

/-- A token that begins a task whose boundary's Condition holds already: its unit, the firing, the task's cancellation and the boundary's completion. -/
def opening (v : UnitKey) (token : Kind) (i : Nat) (item : OpenItem) (fired : Fired) (host : OccurrenceId) (k : Kind) (o b : Occurrence) (flows : List FlowId) (type_ : String) : List Job :=
  (v, token) :: units (v.signalUnit i) item fired host k o b flows type_

theorem opening_turns (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (whole : Whole ctx s) {flow : FlowId} {scope : ScopeOccurrenceId} {source : Option FlowSource} {task : ElementId} {header : Header} {payload : ActivityPayload} {work : UserWork} {name : String}
    {i : Nat} {item : OpenItem} {fired : Fired} {k : Kind} {o b : Occurrence} {flows : List FlowId} {type_ : String} (known : (Kind.guard flow scope source task header payload work name).Known ctx v s)
    (brood : ∀ t, (Kind.guard flow scope source task header payload work name).next.run ctx v s = .ok t → Brood ctx (v.signalUnit i) item fired (begunTask v flow task scope).id k o b flows type_ t) :
    Turns ctx (·.1 = v) (opening v (.guard flow scope source task header payload work name) i item fired (begunTask v flow task scope).id k o b flows type_) s := by
  refine ⟨rfl, known, fun u ran => ?_⟩
  have owes := brood u ran
  have wholeU := whole.next wired asked known ran
  have row := owes.row wholeU.mixed.placed.1
  have grand : ∀ {j}, ¬ Kin v ((v.signalUnit i).signalUnit j) := fun {j} ⟨n, kin⟩ => kin.elim (UnitKey.signalUnit_ne_tokenUnit _ _ _ _) fun same => K5bStands.signalUnit_ne v i (UnitKey.signalUnit_inj.mp same).1
  have old : ∀ {j}, (v.signalUnit i).signalUnit j ≠ v := fun {j} same => by
    have hung := known.waits whole.mixed
    exact absurd (hung (v.signalUnit i) _ same.symm) fun ran => ran.elim (fun ran => by rw [(childless whole.mixed known.unseeded known.site.unrun i).1] at ran; cases ran) (child_unseeded i)
  have only : ∀ b' ∈ units (v.signalUnit i) item fired (begunTask v flow task scope).id k o b flows type_, b'.1 = v ∨ Kin v b'.1 → b' = (v.signalUnit i, .fire item fired (begunTask v flow task scope).id) := fun b' inside which => by
    simp only [units, List.mem_cons, List.not_mem_nil, or_false] at inside
    rcases inside with rfl | rfl | rfl
    · rfl
    · exact (which.elim old grand).elim
    · exact (which.elim old grand).elim
  refine ⟨fun b' inside kin => ?_, fun b' inside which => ?_, Row.turns wired asked wholeU row (fun b' inside which => ?_) (fun b' inside => ?_)⟩
  · rw [only b' inside (.inr kin)]; exact ⟨item, fired, rfl⟩
  · rw [only b' inside which]; exact owes.known
  · rw [only b' inside which]; exact owes.known
  · rcases row.status b' inside with _ | owed
    · simp only [units, List.mem_cons, List.not_mem_nil, or_false] at inside
      rcases inside with rfl | rfl | rfl
      · exact .inl (.inr (kin_signal i))
      · exact .inr ⟨_, .head _, ⟨_, _, _, _, _, _, _, _, rfl, owes.heir, .inl rfl⟩⟩
      · exact .inr ⟨_, .head _, ⟨_, _, _, _, _, _, _, _, rfl, owes.heir, .inr rfl⟩⟩
    · exact .inr owed

/-- **Two real openings exchange whole.** Each token begins a task on whose boundary a Condition holds already, and its stretch goes on with that firing,
the task's cancellation and the boundary's completion. Where both tokens wait, nothing is asked but that they are known and no batch of one queued the other. -/
theorem openings_meet (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (whole : Whole ctx s) {flow flow' : FlowId} {scope scope' : ScopeOccurrenceId} {source source' : Option FlowSource} {task task' : ElementId} {header header' : Header}
    {payload payload' : ActivityPayload} {work work' : UserWork} {name name' : String} {i i' : Nat} {item item' : OpenItem} {fired fired' : Fired} {k k' : Kind} {o o' b b' : Occurrence} {flows flows' : List FlowId} {type_ type_' : String}
    (known : (Kind.guard flow scope source task header payload work name).Known ctx v s) (known' : (Kind.guard flow' scope' source' task' header' payload' work' name').Known ctx w s) (unrelated : Unrelated v w)
    (brood : ∀ t, (Kind.guard flow scope source task header payload work name).next.run ctx v s = .ok t → Brood ctx (v.signalUnit i) item fired (begunTask v flow task scope).id k o b flows type_ t)
    (brood' : ∀ t, (Kind.guard flow' scope' source' task' header' payload' work' name').next.run ctx w s = .ok t → Brood ctx (w.signalUnit i') item' fired' (begunTask w flow' task' scope').id k' o' b' flows' type_' t) {m : State}
    (first : K5bExchange.Path (works ctx) s ((opening v (.guard flow scope source task header payload work name) i item fired (begunTask v flow task scope).id k o b flows type_).map Job.act) t)
    (second : K5bExchange.Path (works ctx) t ((opening w (.guard flow' scope' source' task' header' payload' work' name') i' item' fired' (begunTask w flow' task' scope').id k' o' b' flows' type_').map Job.act) m) :
    ∃ n, K5bExchange.Path (works ctx) s ((opening w (.guard flow' scope' source' task' header' payload' work' name') i' item' fired' (begunTask w flow' task' scope').id k' o' b' flows' type_').map Job.act) n ∧
      K5bExchange.Path (works ctx) n ((opening v (.guard flow scope source task header payload work name) i item fired (begunTask v flow task scope).id k o b flows type_).map Job.act) m := by
  have only : ∀ {v : UnitKey} {token : Kind} {i : Nat} {item : OpenItem} {fired : Fired} {host : OccurrenceId} {k : Kind} {o b : Occurrence} {flows : List FlowId} {type_ : String}, token.Known ctx v s →
      ∀ a ∈ opening v token i item fired host k o b flows type_, a.1 = v → a = (v, token) := fun {v token i _ _ _ _ _ _ _ _} known a inside same => by
    have hung := known.waits whole.mixed
    have parent : ∀ {p : UnitKey} {j}, s.transitions.contains p = false → p ≠ .ofRoot .seed → p.signalUnit j ≠ v := fun {p j} unrun unseeded same => (hung p _ same.symm).elim (fun ran => by rw [unrun] at ran; cases ran) unseeded
    have child := childless whole.mixed known.unseeded known.site.unrun i
    simp only [opening, units, List.mem_cons, List.not_mem_nil, or_false] at inside
    rcases inside with rfl | rfl | rfl | rfl
    · rfl
    · exact (parent known.site.unrun known.unseeded same).elim
    · exact (parent child.1 (child_unseeded i) same).elim
    · exact (parent child.1 (child_unseeded i) same).elim
  refine turns_meet wired asked ⟨whole, opening_turns wired asked whole known brood, opening_turns wired asked whole known' brood', fun a inside same => ?_, fun a inside same => ?_, fun a inA same c inC same' => ?_⟩ first second
  · rw [only known a inside same]; exact known
  · rw [only known' a inside same]; exact known'
  · rw [only known a inA same, only known' c inC same']
    exact ⟨Sep.mk (fun _ no => nomatch no) (fun _ inside => by obtain ⟨_, no, _⟩ := inside; cases no) (fun _ inside => by obtain ⟨_, no, _⟩ := inside; cases no), unrelated⟩

end K5bGeneral
