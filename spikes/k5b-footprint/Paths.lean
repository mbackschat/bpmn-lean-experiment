module

public import Lanes
import all Lanes
import all Allots
import all Passages
import all Throughs
import all Crossing
import all Exits
import all Closers
import all Born
import all Lines
import all Kinds
import all Batch
import all Survive
import all Inner
import all Solo
import all Signalled
import all Tallied
import all Writes
import all Strangers
import all Siblings
import all Passes
import all Counts
import all Settles
import all Removes
import all Works
import all Cancels
import all Crosses
import all Fired
import all Signalled
import all Stages
import all Unit
import all Leaves
import all Mixed
import all Lineage
import all EqualWrite
import all EqualNames
import all Kernel.State
import all Kernel.State.Items
import all Kernel.State.Wait
import all Kernel.State.Token
import all Kernel.State.Removal
import all Kernel.State.Busy
import all Kernel.State.Draft
import all Kernel.Hooks
import all Kernel.IL.Types
import all Kernel.Step
import all Kernel.Step.Begin
import all Kernel.Step.Stale
import all Kernel.Step.Outputs
import all Kernel.Step.Release
import all Kernel.Registry
import all Kernel.Feature.Flow
import all Kernel.Feature.Data
import all Kernel.Feature.Compensation
import all Kernel.Feature.Subscriptions
import all Kernel.Laws.Step
import all Kernel.Step.Finish
import all Kernel.State.Tree
import all Kernel.Feature.Scopes
import all Kernel.Laws.Hooks

/-! # Spike (K5b, third pilot): two Sub-Processes that write, from the split's birth to the exchange -/

@[expose] public section

namespace K5bLanes

open Kernel Kernel.Step Kernel.Proofs.Concurrency.Equal
open Kernel.Laws.State hiding ordered HangsOn Fired
open Kernel.Laws.Flow (WorkUnit Shared Targets)
open Kernel.Proofs.Concurrency.Ghost
open Kernel.Proofs.Concurrency.Paired (Item Lineage)
open Kernel.Proofs.Concurrency.Bridge (Apart')
open K5bGeneral (Whole)
open K5bAccuracy (Wired)
open K5bClosers (Model Pends closerEffect)

local instance waitsPaths : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {R : ElementId → Prop} {s t : State} {v : UnitKey}

/-- A Sub-Process's own start starts no instance. -/
theorem inner_start (flat : Flat ctx R s) {scope : ScopeOccurrenceId} {entry : ScopeOccurrence} (stands : s.scopeMap[scope]? = some entry) (rootless : scope ≠ State.root) {u : State} (alike : u.scopeMap = s.scopeMap) : startsInstance u scope = false := by
  have named := flat.rest.formed.distinct.scopesKeyed _ _ stands
  have uncalled := (flat.rooms _ _ stands rootless).2.1
  unfold startsInstance State.scopeOf?
  rw [alike, show s.scopeMap[scope]? = some entry from stands]
  simp only [Option.filter, Option.any]
  split
  · split at *
    all_goals simp_all
  · rfl

theorem step_begin (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (modelled : Modelled ctx R) (flat : Flat ctx R s) {scope : ScopeOccurrenceId} {e : ElementId} {element : Element} {type_ : String} {leave : Leave} {flows : List FlowId}
    (queued : s.queuedSignals[v]? = some (.begin (K5bBegun.asks e scope))) (through : K5bThroughs.Through ctx e type_ leave flows)
    (passing : Passing ctx R e element (Feature.Flow.queued ctx false flows)) (sends : ∀ u, startsInstance u scope = false → K5bThroughs.Sends ctx leave (K5bBegun.made v e scope) u) (ran : K5bSignalled.act ctx v (.begin (K5bBegun.asks e scope)) s = .ok t) {g : Lineage ctx.program} (lined : Lined ctx.program R s g) :
    Flat ctx R t ∧ ∃ g', Lined ctx.program R t g' := by
  obtain ⟨raw, step, same⟩ := K5bSignalled.act_steps queued ran
  obtain ⟨unran, unseeded⟩ := Laws.Step.fireStep_fresh step
  have shaped := flat.signals _ _ queued
  have untokened : s.queuedTokens[v]? = none := by
    cases found : s.queuedTokens[v]? with
    | none => rfl
    | some _ => obtain ⟨p, i, one⟩ := shaped; obtain ⟨q, j, two⟩ := flat.tokens _ _ found; exact (unlike (two.symm.trans one)).elim
  obtain ⟨rootless, entry, stands⟩ := flat.stands _ _ queued
  have inner := fun (u : State) (alike : u.scopeMap = s.scopeMap) => inner_start flat stands rootless alike
  have passed := K5bThroughs.signal_passes wired through unseeded (by obtain ⟨p, i, rfl⟩ := shaped; exact signalUnit_unoffered) ⟨⟨flat.rest, queued, unran⟩, Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [stands]; rfl), flat.whole.bound, flat.runless⟩ flat.unlooped untokened (fun u alike => sends u (inner u alike)) ran
  have whole := flat.whole
  have whole' : Whole ctx t := by
    subst same
    exact ⟨K5bFired.Mixed.unreport wired (whole.mixed.step wired asked (fun _ _ _ _ found => by rw [untokened] at found; cases found) (.fired step)),
      K5bGeneral.unreported_calls (K5bGeneral.calls_mixed ⟨whole.mixed.placed.1, whole.calls⟩ whole.mixed.between (.fired step)), whole.references, whole.apart, whole.bound.frame passed.scopes passed.variables⟩
  have level := fun entry found rootless => flat.starts _ _ queued _ passing.declared entry found rootless
  have flat' := flat.passes passing whole' passed (.inr shaped) level
  exact ⟨flat', lined.passes passing (flat.shifts flat' modelled passing passed level (.inr rfl) ⟨_, queued⟩ (fun _ at_ => by rw [untokened] at at_; cases at_) (fun request at_ => by rw [queued] at at_; cases at_; rfl) (fun _ => untokened) (fun no => nomatch no) unran unseeded
    fun unit ⟨_, _, at_, declared, reached⟩ => by rw [queued] at at_; cases at_; rw [passing.declared] at declared; cases declared; exact reached) ⟨_, queued⟩⟩

theorem step_nest (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (flat : Flat ctx R s) {flow : FlowId} {scope : ScopeOccurrenceId} {source : Option FlowSource} {sub start : ElementId} {header : Header} {payload : ScopePayload} {type_ : String}
    (queued : s.queuedTokens[v]? = some (.flow flow scope source)) (target : ctx.program.target? flow = some sub) (nesting : Nesting ctx R sub header payload start type_) (ran : tokenUnit Registry.hooks ctx v (.flow flow scope source) s = .ok t) {g : Lineage ctx.program} (lined : Lined ctx.program R s g) :
    Flat ctx R t ∧ ∃ g', Lined ctx.program R t g' := by
  obtain ⟨unran, unseeded⟩ := token_unran ran
  have start_ : K5bArrived.ArriveStart ctx v flow scope source s := ⟨⟨flat.rest, queued, unran⟩, flat.whole.bound, flat.runless⟩
  have known : (K5bGeneral.Kind.nest flow scope source sub header payload start type_).Known ctx v s := ⟨unseeded, target, nesting.unmarked, nesting.plain, nesting.typed, start_⟩
  have whole' := flat.whole.next wired asked known ran
  have rest' := known.rested wired asked flat.whole ran
  obtain ⟨slots, items, tokens, signals, records, _, ⟨entry, _, owns, element, uncalled, scopes⟩, _⟩ := K5bInner.nest_leaves wired nesting.plain nesting.typed target nesting.unmarked unseeded start_ ran
  obtain ⟨marks, past⟩ := nest_marks wired nesting target unseeded start_ ran
  have unhosted := start_.absent (task := sub) unseeded
  have unentered : s.scopeMap[(scope.child sub (.fresh v 2) : ScopeOccurrenceId)]? = none := by
    cases found : s.scopeMap[(scope.child sub (.fresh v 2) : ScopeOccurrenceId)]? with
    | none => rfl
    | some _ => exact (K5bPlain.unentered flat.rest.formed (start_.untabled unseeded) (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [found]; rfl)) ⟨_, _, _, rfl, ⟨_, rfl⟩⟩).elim
  have nested : Nested v scope sub start (begunTask v flow sub scope) entry s t := ⟨slots, items, tokens, signals, records, scopes, marks, past, owns, element, uncalled, unhosted, unentered, rfl, rfl, rfl, rfl⟩
  have flat' := flat.nests nesting whole' rest' nested unran unseeded (flat.tokens _ _ queued)
  exact ⟨flat', lined.nests flat flat' nesting nested queued target unran unseeded⟩

/-- **Every state of a path has a lineage**, given one at its first. -/
inductive Path (ctx : Ctx) (R : ElementId → Prop) (s : State) : State → Prop
  | refl : Path ctx R s s
  | step {t u : State} : Path ctx R s t → Walks ctx R t u → Path ctx R s u

theorem Walks.keeps (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (modelled : Modelled ctx R) (walks : Walks ctx R s t) (flat : Flat ctx R s) {g : Lineage ctx.program} (lined : Lined ctx.program R s g) : Flat ctx R t ∧ ∃ g', Lined ctx.program R t g' := by
  cases walks with
  | token queued target unmarked through passing sends ran => exact step_token wired asked modelled flat queued target unmarked through passing sends ran lined
  | begins queued through passing sends ran => exact step_begin wired asked modelled flat queued through passing sends ran lined
  | nests queued target nesting ran => exact step_nest wired asked flat queued target nesting ran lined

theorem Path.keeps (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (modelled : Modelled ctx R) (path : Path ctx R s t) (flat : Flat ctx R s) {g : Lineage ctx.program} (lined : Lined ctx.program R s g) : Flat ctx R t ∧ ∃ g', Lined ctx.program R t g' := by
  induction path with
  | refl => exact ⟨flat, g, lined⟩
  | step _ walks ih => obtain ⟨flat', _, lined'⟩ := ih; exact walks.keeps wired asked modelled flat' lined'

theorem segments_inj : ∀ {l l' : List ScopeSegment} {path}, l.mapM (·.committed?) = some path → l'.mapM (·.committed?) = some path → l = l'
  | [], [], _, _, _ => rfl
  | [], b :: l', path, one, two => by
    rw [List.mapM_nil] at one; cases one
    rw [List.mapM_cons] at two
    obtain ⟨_, _, two⟩ := Option.bind_eq_some_iff.mp two
    obtain ⟨_, _, two⟩ := Option.bind_eq_some_iff.mp two
    cases two
  | a :: l, [], path, one, two => by
    rw [List.mapM_nil] at two; cases two
    rw [List.mapM_cons] at one
    obtain ⟨_, _, one⟩ := Option.bind_eq_some_iff.mp one
    obtain ⟨_, _, one⟩ := Option.bind_eq_some_iff.mp one
    cases one
  | a :: l, b :: l', path, one, two => by
    rw [List.mapM_cons] at one two
    obtain ⟨c, first, one⟩ := Option.bind_eq_some_iff.mp one
    obtain ⟨cs, rest, one⟩ := Option.bind_eq_some_iff.mp one
    obtain ⟨d, first', two⟩ := Option.bind_eq_some_iff.mp two
    obtain ⟨ds, rest', two⟩ := Option.bind_eq_some_iff.mp two
    cases one; cases two
    rw [segments_inj rest rest']
    refine congrArg (· :: l') ?_
    obtain ⟨name, issue⟩ := a
    obtain ⟨name', issue'⟩ := b
    cases issue <;> cases issue' <;> simp [ScopeSegment.committed?] at first first'
    have same := first.trans first'.symm
    injection same with a b
    subst a; subst b; rfl

/-- Two scope occurrences that stand have two idle checks. -/
theorem idleUnit_inj (formed : WellFormed ctx.program s) {x y : ScopeOccurrenceId} (stands : x ∈ scopeIds s) (stands' : y ∈ scopeIds s) (keyed : UnitKey.idleUnit? x = some v) (keyed' : UnitKey.idleUnit? y = some v) : x = y := by
  obtain ⟨e, inside, rfl⟩ := List.mem_map.mp stands
  obtain ⟨e', inside', rfl⟩ := List.mem_map.mp stands'
  obtain ⟨H, history, one⟩ := formed.issued.scopes e inside
  have two := history.standing e' inside'
  have shape : ∀ {z : ScopeOccurrenceId}, UnitKey.idleUnit? z = some v → H z → (∃ unit index segment rest, z.segments = segment :: rest ∧ segment.ordinal = .fresh unit index ∧ v = unit.push (.idle index)) ∨ ∃ path, z.segments.mapM (·.committed?) = some path ∧ v = .ofRoot (.idle path) := fun {z} keyed _ => by
    unfold UnitKey.idleUnit? at keyed
    split at keyed
    · rename_i none_; cases keyed; exact .inr ⟨[], by rw [none_]; rfl, rfl⟩
    · rename_i segment rest same
      split at keyed
      · rename_i unit index fresh; cases keyed; exact .inl ⟨unit, index, segment, rest, same, fresh, rfl⟩
      · obtain ⟨path, made, rfl⟩ := Option.map_eq_some_iff.mp keyed; exact .inr ⟨path, made, rfl⟩
  refine ScopeOccurrenceId.ext ?_
  rcases shape keyed one with ⟨unit, index, a, rest, same, fresh, rfl⟩ | ⟨path, same, rfl⟩ <;> rcases shape keyed' two with ⟨unit', index', b, rest', same', fresh', key⟩ | ⟨path', same', key⟩
  · obtain ⟨rfl, step⟩ := UnitKey.push_inj.mp key
    cases step
    have at_ := history.tabled a rest unit index (by rw [← same, ScopeOccurrenceId.ofSegments_eta]; exact one) fresh
    have at' := history.tabled b rest' unit index (by rw [← same', ScopeOccurrenceId.ofSegments_eta]; exact two) fresh'
    rw [at_] at at'
    simp only [Option.some.injEq, ClaimSlot.scope.injEq, ScopeSlot.mk.injEq] at at'
    have tails : rest = rest' := by have := congrArg ScopeOccurrenceId.segments at'.1; simpa using this
    rw [same, same', tails]
    obtain ⟨name, issue⟩ := a; obtain ⟨name', issue'⟩ := b
    simp_all
  · exact (UnitKey.push_ne_ofRoot _ _ _ key).elim
  · exact (UnitKey.push_ne_ofRoot _ _ _ key.symm).elim
  · have paths : path = path' := by simpa using congrArg UnitKey.root key
    exact segments_inj same (paths ▸ same')

/-- **What the lineage gives of two idle Sub-Processes**: both completions are pending, and what they write lies apart. -/
theorem idles_apart (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (modelled : Modelled ctx R) (flat : Flat ctx R s) {g : Lineage ctx.program} (lined : Lined ctx.program R s g) {x x' : ScopeOccurrenceId} (idle : Live s (.idle x)) (idle' : Live s (.idle x')) (other : x ≠ x') :
    ∃ v w entry entry' o o' header header' payload payload' type_ type' writes writes' flows flows', Model ctx o header payload type_ writes flows ∧ Model ctx o' header' payload' type' writes' flows' ∧
      Pends ctx v x entry o s ∧ Pends ctx w x' entry' o' s ∧ s.queuedTokens[v]? = none ∧ s.queuedTokens[w]? = none ∧ K5bClosers.Pair v w o o' ∧ Apart' (closerEffect o writes) (closerEffect o' writes') := by
  obtain ⟨v, entry, o, pends, room, begun, role, continues, bare⟩ := flat.pends idle.1
  obtain ⟨w, entry', o', pends', room', begun', role', continues', bare'⟩ := flat.pends idle'.1
  obtain ⟨header, payload, type_, writes, flows, model⟩ := modelled o room begun role continues
  obtain ⟨header', payload', type', writes', flows', model'⟩ := modelled o' room' begun' role' continues'
  obtain ⟨parting, paired⟩ := lined.holds.paired idle idle' (fun same => other (Item.idle.inj same))
  have pair := paired fun either => either.elim (lined.free _ _ parting.inLeft _ (by obtain ⟨common, ⟨rest, same⟩, _⟩ := parting.parts.splits; rw [same]; simp) _ _) (lined.free _ _ parting.inLeft _ (by obtain ⟨common, ⟨rest, same⟩, _⟩ := parting.parts.splits; rw [same]; simp) _ _)
  obtain ⟨unit, same, -, e, id, el, found, named, declared, reached⟩ := parting.coverLeft
  obtain ⟨unit', same', -, e', id', el', found', named', declared', reached'⟩ := parting.coverRight
  rw [pends.found] at found; cases found
  rw [pends'.found] at found'; cases found'
  rw [pends.closes.idles.element] at named; cases named
  rw [pends'.closes.idles.element] at named'; cases named'
  rw [model.declared] at declared; cases declared
  rw [model'.declared] at declared'; cases declared'
  refine ⟨v, w, entry, entry', o, o', header, header', payload, payload', type_, type', writes, writes', flows, flows', model, model', pends, pends', bare, bare', ⟨?_, fun same => ?_⟩, ?_⟩
  · have stands : ∀ {y : ScopeOccurrenceId} {e}, s.scopeMap[y]? = some e → y ∈ scopeIds s := fun found => List.mem_map.mpr ⟨_, mem_scopeList.mpr ⟨_, found⟩, flat.rest.formed.distinct.scopesKeyed _ _ found⟩
    have one := idleUnit_other (ctx := ctx) pends.unit
    have two := idleUnit_other (ctx := ctx) pends'.unit
    exact ⟨fun same => other (idleUnit_inj flat.rest.formed (stands pends.found) (stands pends'.found) pends.unit (same ▸ pends'.unit)), fun i => ⟨one.2.1 w i, one.2.2.1 w i, two.2.1 v i, two.2.2.1 v i⟩⟩
  · exact other (flat.sole _ _ _ _ _ pends.found pends'.found pends.closes.idles.owner (same ▸ pends'.closes.idles.owner))
  · unfold Parting.Paired at pair
    rw [same, same'] at pair
    exact K5bClosers.closers_admitted wired.stage.admitted asked.ordered model model' reached reached' pair

/-- **From the split's birth to the exchange.** A path that starts at a state with a lineage, as one where a single token waits before a Parallel split,
reaches a state where two Sub-Processes that write are idle. Whichever completes first, the other completes after it, and both orders end in one state. That the
two write different variables is asked of nothing but admission, through the branches at which their lineages part. -/
theorem paths_meet (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (modelled : Modelled ctx R) (path : Path ctx R s t) (flat : Flat ctx R s) {g : Lineage ctx.program} (lined : Lined ctx.program R s g) {x x' : ScopeOccurrenceId} (idle : Live t (.idle x)) (idle' : Live t (.idle x')) (other : x ≠ x') :
    ∃ v w entry entry', UnitKey.idleUnit? x = some v ∧ UnitKey.idleUnit? x' = some w ∧ t.scopeMap[x]? = some entry ∧ t.scopeMap[x']? = some entry' ∧
      ∀ m y, K5bTallied.tally ctx v x entry t = .ok m → K5bTallied.tally ctx w x' entry' m = .ok y → ∃ u, K5bTallied.tally ctx w x' entry' t = .ok u ∧ K5bTallied.tally ctx v x entry u = .ok y := by
  obtain ⟨flat', _, lined'⟩ := path.keeps wired asked modelled flat lined
  obtain ⟨v, w, entry, entry', o, o', _, _, _, _, _, _, writes, writes', _, _, model, model', pends, pends', bare, bare', pair, apart⟩ := idles_apart wired asked modelled flat' lined' idle idle' other
  exact ⟨v, w, entry, entry', pends.unit, pends'.unit, pends.found, pends'.found, fun m y ran ran' => K5bClosers.closers_meet wired asked flat'.whole model model' pends pends' pair bare bare' apart ran ran'⟩

end K5bLanes

#print axioms K5bLanes.paths_meet
