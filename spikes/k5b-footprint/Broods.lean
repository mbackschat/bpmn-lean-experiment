module

public import Growing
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

/-! # Spike (K5b, second trial): two interruptions, each run whole

`interruptions_meet` is the exchange of two real stretches: an interrupting boundary fires, its host is cancelled and the boundary completes, beside
the same of another host. It asks what each firing is, what its host and its reservation are, and that the hosts stand apart, all at the state both
firings wait in; keys, regions and everything about the four later units follow. -/

@[expose] public section

namespace K5bGeneral

open Kernel Kernel.Step Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge K5bOffered K5bUnit K5bSignalled K5bFired K5bDisarms K5bBreaks K5bCancels
open Kernel.Laws.State hiding ordered HangsOn Fired
open K5bAccuracy (Wired)
open K5bMixed (Mixed)
open K5bBegun (Act signals)

local instance : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t u : State} {v w : UnitKey}

/-- The keys one firing brings: its own and its two units'. -/
def Bred (v key : UnitKey) : Prop := key = v ∨ ∃ i, key = v.signalUnit i

/-- **Two firings that wait bring unrelated keys.** -/
theorem bred_unrelated (mixed : Mixed ctx s) {next next' : Signal} (queued : s.queuedSignals[v]? = some next) (queued' : s.queuedSignals[w]? = some next') (unrun : s.transitions.contains v = false) (unrun' : s.transitions.contains w = false)
    (unseeded : v ≠ .ofRoot .seed) (unseeded' : w ≠ .ofRoot .seed) (apart : v ≠ w) {a b : UnitKey} (one : Bred v a) (two : Bred w b) : Unrelated a b := by
  have hung : ∀ {k : UnitKey} {n : Signal}, s.queuedSignals[k]? = some n → K5bDue.Hung s k := fun found => mixed.rooted.signals _ (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [found]; rfl))
  have fresh : ∀ {k : UnitKey}, s.transitions.contains k = false → k ≠ .ofRoot .seed → ¬ Kernel.Laws.State.Journalled s k := fun no no' ran => ran.elim (fun ran => by rw [no] at ran; cases ran) no'
  -- the parent of a queued key has run, and neither firing nor any child of one has
  have orphan : ∀ {k : UnitKey} {n : Signal}, s.queuedSignals[k]? = some n → ∀ {p : UnitKey} step, s.transitions.contains p = false → p ≠ .ofRoot .seed → k ≠ p.push step := fun found p step no no' same => fresh no no' (hung found p step same)
  have child := fun i => (childless mixed unseeded unrun i).1
  have child' := fun i => (childless mixed unseeded' unrun' i).1
  rcases one with rfl | ⟨i, rfl⟩ <;> rcases two with rfl | ⟨j, rfl⟩
  · exact ⟨apart, fun k => ⟨orphan queued _ unrun' unseeded', orphan queued _ unrun' unseeded', orphan queued' _ unrun unseeded, orphan queued' _ unrun unseeded⟩⟩
  · exact ⟨orphan queued _ unrun' unseeded', fun k => ⟨orphan queued _ (child' j) (child_unseeded j), orphan queued _ (child' j) (child_unseeded j), UnitKey.signalUnit_ne_tokenUnit _ _ _ _, fun same => apart (UnitKey.signalUnit_inj.mp same).1.symm⟩⟩
  · exact ⟨(orphan queued' _ unrun unseeded).symm, fun k => ⟨UnitKey.signalUnit_ne_tokenUnit _ _ _ _, fun same => apart (UnitKey.signalUnit_inj.mp same).1, orphan queued' _ (child i) (child_unseeded i), orphan queued' _ (child i) (child_unseeded i)⟩⟩
  · exact ⟨fun same => apart (UnitKey.signalUnit_inj.mp same).1, fun k => ⟨UnitKey.signalUnit_ne_tokenUnit _ _ _ _,
      fun same => orphan queued _ unrun' unseeded' (UnitKey.signalUnit_inj.mp same).1, UnitKey.signalUnit_ne_tokenUnit _ _ _ _, fun same => orphan queued' _ unrun unseeded (UnitKey.signalUnit_inj.mp same).1⟩⟩

/-- What an occurrence owns lies strictly below where it stands. -/
theorem owned_strict (formed : WellFormed ctx.program s) {host : OccurrenceId} {x : ScopeOccurrenceId} (inside : x ∈ s.owners.getD host ∅) : ¬ Above host.scope x := fun above => by
  have owned := (formed.owners.members _ _).mp inside
  unfold ownerIn at owned
  obtain ⟨entry, found, named⟩ := Option.bind_eq_some_iff.mp owned
  obtain ⟨_, segments⟩ := ScopeOccurrenceId.parent?_eq_some.mp (owned_parent formed found named)
  have := List.IsSuffix.length_le above
  rw [segments] at this; simp only [List.length_cons] at this; omega

/-- The two places a firing's units go on at: the host, and the boundary's reservation beside it. -/
inductive Post (host : OccurrenceId) (b : Occurrence) : Own → Prop where
  | host {ends} : Post host b ⟨host.scope, some host, ends⟩
  | bear {ends} : Post host b ⟨b.scope, some b.id, ends⟩

/-- A firing that waits, with all it owes. -/
structure Brood (ctx : Ctx) (v : UnitKey) (item : OpenItem) (fired : Fired) (host : OccurrenceId) (k : Kind) (o b : Occurrence) (flows : List FlowId) (type_ : String) (s : State) : Prop where
  known : (Kind.fire item fired host).Known ctx v s
  heir : Heir ctx item host k o b flows type_ s

def units (v : UnitKey) (item : OpenItem) (fired : Fired) (host : OccurrenceId) (k : Kind) (_ b : Occurrence) (flows : List FlowId) (type_ : String) : List Job :=
  [(v, .fire item fired host), (v.signalUnit 0, k), (v.signalUnit 1, .pass b flows type_)]

section

variable {item item' : OpenItem} {fired fired' : Fired} {host host' : OccurrenceId} {k k' : Kind} {o o' b b' : Occurrence} {flows flows' : List FlowId} {type_ type_' : String}

theorem Brood.facts (brood : Brood ctx v item fired host k o b flows type_ s) (formed : WellFormed ctx.program s) :
    Hung host s item ∧ b.scope = host.scope ∧ b.id ≠ host ∧ (∀ y, y ∉ s.owners.getD b.id ∅) ∧ ∀ (key : ItemKey) other, s.openItems[key]? = some other → key.occurrence = b.id → key = item.id := by
  have hung : Hung host s item := ⟨brood.known.2.start.stands, brood.known.1.hangs⟩
  have seized := brood.known.2.seized
  have named := brood.heir.named
  have ⟨alone, unowning⟩ : (∀ (key : ItemKey) other, s.openItems[key]? = some other → key.occurrence = item.id.occurrence → key = item.id) ∧ ∀ (y : ScopeOccurrenceId) (entry : ScopeOccurrence), s.scopeMap[y]? = some entry → entry.occurrence ≠ some item.id.occurrence :=
    (seized.hung item hung).elim (fun fires => ⟨fires.1.alone, fires.1.unowning⟩) fun rides => ⟨rides.alone, rides.unowning⟩
  refine ⟨hung, hung_scope formed hung (by rw [← named]; exact brood.heir.reserved), fun same => ?_, fun y inside => ?_, named ▸ alone⟩
  · have := (seized.waits item hung.1 (named ▸ same)).2.2; rw [hung.2] at this; cases this
  · have owned := (formed.owners.members _ _).mp inside
    unfold ownerIn at owned
    obtain ⟨entry, found, owns⟩ := Option.bind_eq_some_iff.mp owned
    exact unowning y entry found (named ▸ owns)

/-- **Hosts apart keep all six units apart.** -/
theorem Brood.apart (one : Brood ctx v item fired host k o b flows type_ s) (two : Brood ctx w item' fired' host' k' o' b' flows' type_' s) (formed : WellFormed ctx.program s) (separate : Separate s host host') {p q : Own}
    (left : Post host b p) (right : Post host' b' q) : Sep s p q := by
  obtain ⟨hung, lies, _, bare, alone⟩ := one.facts formed
  obtain ⟨hung', lies', _, bare', alone'⟩ := two.facts formed
  have seized := one.known.2.seized
  have seized' := two.known.2.seized
  have named := one.heir.named
  have named' := two.heir.named
  have acts : ∀ id, p.acts = some id → q.acts ≠ some id := fun id a b => by
    cases left <;> cases right <;> cases a <;> have b := Option.some.inj b
    · exact separate.hosts b.symm
    · have := (seized.waits item' hung'.1 (named' ▸ b)).2.2; rw [hung'.2] at this; cases this
    · have := (seized'.waits item hung.1 (named ▸ b.symm)).2.2; rw [hung.2] at this; cases this
    · have same := alone' item.id item hung.1 (named ▸ b.symm)
      have := hung.1; rw [same, hung'.1] at this; cases this
      exact separate.hosts (Option.some.inj (hung.2.symm.trans hung'.2))
  have within : ∀ {y}, p.region s y → y ∈ s.owners.getD host ∅ := fun ⟨id, acts, inside⟩ => by
    cases left <;> cases acts
    · exact inside
    · exact (bare _ inside).elim
  have within' : ∀ {y}, q.region s y → y ∈ s.owners.getD host' ∅ := fun ⟨id, acts, inside⟩ => by
    cases right <;> cases acts
    · exact inside
    · exact (bare' _ inside).elim
  have home : p.home = host.scope := by cases left with | host => rfl | bear => exact lies
  have home' : q.home = host'.scope := by cases right with | host => rfl | bear => exact lies'
  exact ⟨acts, fun y inside => ⟨home' ▸ (separate.outside y (within inside)).1, fun z other => (separate.outside y (within inside)).2 z (within' other)⟩,
    fun z inside => ⟨home ▸ (separate.outside' z (within' inside)).1, fun y other => (separate.outside' z (within' inside)).2 y (within other)⟩⟩

/-- A firing and what it owes wait as one stretch. -/
theorem Brood.row (brood : Brood ctx v item fired host k o b flows type_ s) (formed : WellFormed ctx.program s) : Row ctx s (units v item fired host k o b flows type_) := by
  obtain ⟨_, lies, other, bare, _⟩ := brood.facts formed
  have cancels : Child ctx s (v, .fire item fired host) (v.signalUnit 0, k) := ⟨_, _, _, _, _, _, _, _, rfl, brood.heir, .inl rfl⟩
  have passes : Child ctx s (v, .fire item fired host) (v.signalUnit 1, .pass b flows type_) := ⟨_, _, _, _, _, _, _, _, rfl, brood.heir, .inr rfl⟩
  refine ⟨fun job inside => ?_, ?_⟩
  · simp only [units, List.mem_cons, List.not_mem_nil, or_false] at inside
    rcases inside with rfl | rfl | rfl
    · exact .inl brood.known
    · exact .inr ⟨_, .head _, cancels⟩
    · exact .inr ⟨_, .head _, passes⟩
  · refine .cons (fun job inside => ?_) (.cons (fun job inside => ?_) (.cons (fun _ no => nomatch no) .nil))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
      rcases inside with rfl | rfl
      · exact .inr cancels
      · exact .inr passes
    · obtain rfl := List.mem_singleton.mp inside
      refine .inl ⟨⟨fun id a c => ?_, fun y ⟨id, acts, within⟩ => ?_, fun y ⟨id, acts, within⟩ => ?_⟩, ?_⟩
      · have a : k.own.acts = some id := a; rw [brood.heir.own.1] at a; cases a; exact other (Option.some.inj c)
      · have acts : k.own.acts = some id := acts; rw [brood.heir.own.1] at acts; cases acts; exact ⟨show ¬ Above b.scope y by rw [lies]; exact owned_strict formed within, fun z ⟨_, acts, none_⟩ => by cases acts; exact (bare _ none_).elim⟩
      · cases acts; exact (bare _ within).elim
      · refine ⟨fun same => absurd (UnitKey.signalUnit_inj.mp same).2 (by decide), fun k => ⟨UnitKey.signalUnit_ne_tokenUnit _ _ _ _, fun same => ?_, UnitKey.signalUnit_ne_tokenUnit _ _ _ _, fun same => ?_⟩⟩
        · exact K5bStands.signalUnit_ne v 1 (UnitKey.signalUnit_inj.mp same).1.symm
        · exact K5bStands.signalUnit_ne v 0 (UnitKey.signalUnit_inj.mp same).1.symm

/-- **Two interruptions exchange whole**: the one boundary fires, its host is cancelled and it completes, and then the other's three units; the other's
three can run first, and both orders end in one state. All that is asked is asked where both firings wait. -/
theorem interruptions_meet (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (whole : Whole ctx s) (one : Brood ctx v item fired host k o b flows type_ s) (two : Brood ctx w item' fired' host' k' o' b' flows' type_' s)
    (apart : v ≠ w) (separate : Separate s host host') {m : State}
    (first : K5bExchange.Path (signals ctx) s ((units v item fired host k o b flows type_).map Job.act) t)
    (second : K5bExchange.Path (signals ctx) t ((units w item' fired' host' k' o' b' flows' type_').map Job.act) m) :
    ∃ n, K5bExchange.Path (signals ctx) s ((units w item' fired' host' k' o' b' flows' type_').map Job.act) n ∧ K5bExchange.Path (signals ctx) n ((units v item fired host k o b flows type_).map Job.act) m := by
  have formed := whole.mixed.placed.1
  refine stretches_meet wired asked ⟨whole, one.row formed, two.row formed, fun a inA c inC => ?_⟩ first second
  have post : ∀ {v item fired host k o b flows type_} {a : Job}, Heir ctx item host k o b flows type_ s → a ∈ units v item fired host k o b flows type_ → Bred v a.1 ∧ Post host b a.2.own := fun {v item fired host k o b flows type_ a} heir inside => by
    simp only [units, List.mem_cons, List.not_mem_nil, or_false] at inside
    rcases inside with rfl | rfl | rfl
    · exact ⟨.inl rfl, .host⟩
    · exact ⟨.inr ⟨0, rfl⟩, by dsimp only; rw [heir.own.1]; exact .host⟩
    · exact ⟨.inr ⟨1, rfl⟩, .bear⟩
  exact ⟨one.apart two formed separate (post one.heir inA).2 (post two.heir inC).2,
    bred_unrelated whole.mixed one.known.site.queued two.known.site.queued one.known.site.unrun two.known.site.unrun one.known.unseeded two.known.unseeded apart (post one.heir inA).1 (post two.heir inC).1⟩

end

end K5bGeneral
