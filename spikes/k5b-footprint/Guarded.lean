module

public import Hosts
import all Hosts
import all Arrived
import all Own
import all Offer
import all Offered
import all Carried
import all Hosted
import all Hung
import all Caught
import all Kernel.State.Summarized
import all Kernel.Laws.State.Summarized
import all Begun
import all Standing
import all Pair
import all Jobs
import all Opens
import all Leads
import all EqualTask
import all EqualBegin
import all EqualCompact
import all EqualSettled
import all EqualWrite
import all Kernel.Step.Release
import all Kernel.Step.Jobs
import all Kernel.Step.Finish
import all Kernel.Step.Commit
import all Kernel.Step.Order
import all Kernel.State.Token
import all Works
import all Removes
import all Cancels
import all Crosses
import all Fired
import all Signalled
import all Stages
import all Unit
import all Mixed
import all Lineage
import all Kernel.State
import all Kernel.State.Items
import all Kernel.State.Wait
import all Kernel.State.Removal
import all Kernel.State.Busy
import all Kernel.State.Draft
import all Kernel.Hooks
import all Kernel.IL.Types
import all Kernel.Step
import all Kernel.Step.Begin
import all Kernel.Step.Stale
import all Kernel.Registry
import all Kernel.Feature.Work
import all Kernel.Laws.Step
import all Kernel.Feature.Flow
import all Kernel.Feature.Subscriptions
import all Kernel.Feature.Subscriptions.Conditions

/-! # Spike (K5b, second trial): the whole unit of a token that begins a User Task with boundaries

Its four hooks run within what its effect tells at the state it starts in, whichever Conditions hold there. -/

@[expose] public section

namespace K5bHosts

open Kernel Kernel.Step Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge K5bOffered K5bUnit K5bStages K5bPlain K5bWaking K5bWipes K5bCarried K5bLeaves K5bOpens K5bSignalled K5bArrived K5bHung
open Kernel.Laws.State hiding ordered HangsOn Fired
open Kernel.Feature.Subscriptions
open K5bAccuracy (Wired)
open K5bHosted (begunRun hostRun boundaryOne openBegun_run openBegun_held)
open K5bBegins (Hosting begunItems begunRest awaited awaited_blind begunItems_woken begunItems_same begun_parts around)
open K5bEvaluates (takes takes_seen)
open K5bQ3.Offer (chain contested finish fireAll_eq)
open K5bOwn (settled_kept settled_runs ownCells own_covers own_told)

local instance : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t u : State} {v : UnitKey} {flow : FlowId} {source : Option FlowSource} {task : ElementId} {scope : ScopeOccurrenceId} {header : Header} {payload : ActivityPayload}
  {work : UserWork} {type_ : String} {element : ElementId}

/-- An item on the task is one of its boundaries', whose firing cancels the task. -/
def Cutting (ctx : Ctx) (v : UnitKey) (flow : FlowId) (scope : ScopeOccurrenceId) (task : ElementId) (t : State) : Prop :=
  ∀ (key : ItemKey) i, t.openItems[key]? = some i → i.attachedTo = some (begunTask v flow task scope).id →
    i.site = .boundary (begunTask v flow task scope).id ∧ ∃ owner found, ctx.program.boundary? i.element = some (owner, found) ∧ found.interrupting = true

/-- Its three states between the hooks. -/
structure First (ctx : Ctx) (v : UnitKey) (flow : FlowId) (scope : ScopeOccurrenceId) (source : Option FlowSource) (task : ElementId) (s t : State) : Prop where
  start : ArriveStart ctx v flow scope source s
  formed : WellFormed ctx.program t
  trail : Trail v flow scope task s t
  unwaited : Unwaited v flow scope task t
  quiet : t.batchSignals = []
  unhung : ∀ (key : ItemKey) i, t.openItems[key]? = some i → i.attachedTo ≠ some (begunTask v flow task scope).id

structure Second (ctx : Ctx) (v : UnitKey) (flow : FlowId) (scope : ScopeOccurrenceId) (source : Option FlowSource) (task : ElementId) (header : Header) (payload : ActivityPayload) (s t : State) : Prop where
  start : ArriveStart ctx v flow scope source s
  hosting : Hosting ctx v (.activity header payload) (begunTask v flow task scope) true none t
  trail : Trail v flow scope task s t
  unwaited : Unwaited v flow scope task t
  quiet : t.batchSignals = []
  cutting : Cutting ctx v flow scope task t

/-- Each firing it queues is of an item that stands on the task, at a boundary of its own that interrupts. -/
def Armed (ctx : Ctx) (v : UnitKey) (flow : FlowId) (scope : ScopeOccurrenceId) (task : ElementId) (t : State) : Prop :=
  ∀ signal ∈ t.batchSignals, ∃ item : OpenItem, signal = .fire item.id (.condition none) ∧ t.openItems[item.id]? = some item ∧ item.attachedTo = some (begunTask v flow task scope).id ∧
    item.site = .boundary (begunTask v flow task scope).id ∧ ∃ owner found, ctx.program.boundary? item.element = some (owner, found) ∧ found.interrupting = true

structure Third (ctx : Ctx) (v : UnitKey) (flow : FlowId) (scope : ScopeOccurrenceId) (source : Option FlowSource) (task : ElementId) (cut : Bool) (s t : State) : Prop where
  start : ArriveStart ctx v flow scope source s
  formed : WellFormed ctx.program t
  trail : Trail v flow scope task s t
  behaving : t.batchSignals = [] → K5bWorks.Behaving v (begunTask v flow task scope) t
  uncut : cut = false → t.batchSignals = []
  armed : Armed ctx v flow scope task t

theorem Trail.unowned (trail : Trail v flow scope task s t) (unseeded : v ≠ .ofRoot .seed) (start : ArriveStart ctx v flow scope source s) (x : ScopeOccurrenceId) : x ∉ t.owners.getD (begunTask v flow task scope).id ∅ := fun inside => by
  rw [trail.owners] at inside
  have owner := (start.site.rest.formed.owners.members _ _).mp inside
  unfold ownerIn at owner
  obtain ⟨entry, found, named⟩ := Option.bind_eq_some_iff.mp owner
  exact absurd named (Kernel.Proofs.Concurrency.ownerless start.site.rest.formed (start.absent (task := task) unseeded) entry (mem_scopeList.mpr ⟨_, found⟩))

theorem Trail.behaving (trail : Trail v flow scope task s t) (unseeded : v ≠ .ofRoot .seed) (start : ArriveStart ctx v flow scope source s) (unwaited : Unwaited v flow scope task t) (quiet : t.batchSignals = []) :
    K5bWorks.Behaving v (begunTask v flow task scope) t := by
  refine ⟨⟨⟨trail.issuing, trail.stands⟩, quiet, trail.intents, trail.cancelled⟩, fun x inside => absurd inside (trail.unowned unseeded start x), fun index => ?_,
    Sound.congr (Sound.of start.site.rest.formed start.bound) trail.scopes trail.variables, fun no => by cases no⟩
  cases found : t.openItems[(⟨(begunTask v flow task scope).id, .wait, .fresh v index⟩ : ItemKey)]? with
  | none => rfl
  | some i => exact absurd rfl (unwaited _ i found)

theorem first_of (unseeded : v ≠ .ofRoot .seed) (plain : HostTask ctx task header payload work) (start : ArriveStart ctx v flow scope source s) : First ctx v flow scope source task s (openedTask v flow task scope type_ s).1 := by
  obtain ⟨trail, unwaited, quiet, unhung⟩ := trail_begins (task := task) (type_ := type_) unseeded start
  refine ⟨start, ?_, trail, unwaited, quiet, unhung⟩
  have open_ := opened_open unseeded start.site
  refine begin_wellFormed (opened_formed unseeded start.site) (request task scope flow) .element type_ ?_ (fun id inside => by cases inside) (fun _ => .inl rfl) (fun no => by cases no) ⟨?_, fun no => by cases no⟩
  · obtain ⟨entry, found⟩ := Option.isSome_iff_exists.mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp open_.stands)
    exact List.mem_map.mpr ⟨entry, by rw [scopes_eq]; exact mem_scopeList.mpr ⟨_, found⟩, (opened_formed unseeded start.site).distinct.scopesKeyed _ _ found⟩
  · exact ⟨fun _ no => (by simp [request] at no), fun _ no => (by simp [request] at no)⟩

theorem First.site (first : First ctx v flow scope source task s t) (unseeded : v ≠ .ofRoot .seed) : K5bHosted.Site v (begunTask v flow task scope) true none t :=
  ⟨first.trail.issuing ▸ Opening.of first.formed, fun _ x inside => absurd inside (first.trail.unowned unseeded first.start x), fun _ no => by cases no⟩

theorem opened_run (plain : HostTask ctx task header payload work) : begunRun ctx (begunTask v flow task scope) true none = payload.envelope.boundaries.map (boundaryOne ctx (begunTask v flow task scope)) := by
  unfold begunRun hostRun
  simp [plain.declared, Element.envelope?]

/-- **Its boundaries open.** -/
theorem First.next (wired : Wired ctx) (unseeded : v ≠ .ofRoot .seed) (plain : HostTask ctx task header payload work) (first : First ctx v flow scope source task s t)
    (ran : Registry.hooks.openBegun ctx (begunTask v flow task scope) true none t = .ok u) : Second ctx v flow scope source task header payload s u := by
  have contract := Kernel.Proofs.Step.registered_contract Kernel.Proofs.Step.registeredOps_wellFormed Kernel.Proofs.State.stateFacts
  have site := first.site unseeded
  have opened_ : openAll (payload.envelope.boundaries.map (boundaryOne ctx (begunTask v flow task scope))) t = .ok u := by
    rw [← opened_run (v := v) (flow := flow) (scope := scope) plain, ← openBegun_run site, ← Laws.Registry.hooks_openBegun]; exact ran
  have each : ∀ one ∈ payload.envelope.boundaries.map (boundaryOne ctx (begunTask v flow task scope)), one.scope = scope ∧ ∀ id, one.site.host? = some id → id = (begunTask v flow task scope).id := fun one inside => by
    obtain ⟨boundary, _, rfl⟩ := List.mem_map.mp inside
    exact ⟨rfl, fun id same => by cases same; rfl⟩
  obtain ⟨trail, unwaited, same⟩ := Trail.opens first.trail first.unwaited site.opening each opened_
  have stands : Laws.Step.ScopeStands t scope := by
    obtain ⟨entry, found⟩ := Option.isSome_iff_exists.mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp (queued_stands first.start.site.rest.formed first.start.site.queued))
    have found : t.scopeMap[scope]? = some entry := by rw [first.trail.scopes]; exact found
    exact ⟨entry, by rw [scopes_eq]; exact mem_scopeList.mpr ⟨_, found⟩, first.formed.distinct.scopesKeyed _ _ found⟩
  have formed : WellFormed ctx.program u := (contract.openBegun ctx (begunTask v flow task scope) true none t u first.formed (mem_occurrenceList.mpr ⟨_, first.trail.stands⟩) rfl stands
    ⟨fun _ => .inr (by simp [plain.declared, Element.envelope?, plain.single]), fun _ no => by cases no⟩ ran).1
  have hosting := K5bLeads.openBegun_hosting wired (host := begunTask v flow task scope) (boundaries := true) (opened := none) plain.declared rfl (fun _ no => by cases no) (fun no => by cases no) site
    (fun key i found => by unfold K5bBegins.hung; simp [first.unhung key i found]) ran formed
  refine ⟨first.start, hosting, trail, unwaited, same.trans first.quiet, fun key i found hung => ?_⟩
  obtain ⟨-, items⟩ := K5bLeads.openAll_items site.opening opened_
  rcases items key i found with old | ⟨one, inside, from_⟩
  · exact absurd hung (first.unhung key i old)
  · obtain ⟨boundary, listed, rfl⟩ := List.mem_map.mp inside
    obtain ⟨owner, found_, at_, cuts⟩ := plain.cuts boundary listed
    exact ⟨from_.site, owner, found_, by rw [from_.element]; exact at_, cuts⟩

/-- With no write to offer, the hook evaluates what the begin opened. -/
theorem evaluates_own (host : Occurrence) (w : State) : Registry.hooks.evaluateBegun ctx host true none [] w = begunRest ctx host true none [] w := by
  rw [begun_parts]
  unfold andThen offerBeside
  simp [pure, Except.pure, takes]

/-- **A firing of a boundary keeps the task's work from beginning.** -/
theorem Second.next (wired : Wired ctx) (unseeded : v ≠ .ofRoot .seed) (second : Second ctx v flow scope source task header payload s t) {cut : Bool}
    (ran : Registry.hooks.evaluateBegun ctx (begunTask v flow task scope) true none [] t = .ok (u, cut)) : Third ctx v flow scope source task cut s u := by
  have contract := Kernel.Proofs.Step.registered_contract Kernel.Proofs.Step.registeredOps_wellFormed Kernel.Proofs.State.stateFacts
  have formed := (contract.evaluateBegun _ _ _ _ _ _ _ _ second.hosting.formed ran).1
  rw [evaluates_own] at ran
  unfold begunRest andThen at ran
  cases first : K5bOwn.settled ctx (begunItems ctx (begunTask v flow task scope) true none) t with
  | error => simp only [first] at ran; cases ran
  | ok made =>
    obtain ⟨w, fires⟩ := made
    simp only [first, List.nil_append, Except.ok.injEq, Prod.mk.injEq] at ran
    obtain ⟨rfl, asked⟩ := ran
    have woken := begunItems_woken second.hosting
    have untabled := second.start.untabled unseeded
    obtain ⟨onward, known⟩ := settled_kept (awaited_blind _ _ _) second.hosting.formed woken (.refl t) first
    have hangs : ∀ {i}, Woken (awaited ctx (begunTask v flow task scope) true none) t i → i.attachedTo = some (begunTask v flow task scope).id := fun {i} at_ => by
      have := (Bool.and_eq_true_iff.mp at_.2).1
      unfold K5bBegins.hung at this
      simpa using this
    have new : ∀ {i}, Woken (awaited ctx (begunTask v flow task scope) true none) t i → s.openItems[i.id]? = none := fun {i} at_ => by
      have mine := second.hosting.mine i.id i at_.1 (Bool.and_eq_true_iff.mp at_.2).1
      cases old : s.openItems[i.id]? with
      | none => rfl
      | some j => exact absurd mine (item_old second.start.site.rest.formed untabled old)
    obtain ⟨trail, unwaited, quiet, shots⟩ := second.trail.settles wired.edge second.unwaited second.quiet (fun i inside condition => new (woken i inside condition)) (fun i inside => by
      obtain ⟨old, kind, at_, rfl⟩ := known i inside
      rcases second.trail.items _ old at_.1 with there | ⟨_, own, placed, _⟩
      · rw [new at_] at there; cases there
      · exact ⟨own, placed⟩) first
    refine ⟨second.start, formed, trail, fun quiet => trail.behaving unseeded second.start unwaited quiet, fun uncut => quiet ?_, ?_⟩
    rotate_left
    · intro signal inside
      obtain ⟨item, among, rfl⟩ := shots signal inside
      obtain ⟨old, kind, at_, rfl⟩ := known item among
      obtain ⟨site, owner, found, at_', cuts⟩ := second.cutting _ old at_.1 (hangs at_)
      obtain ⟨kind', _, stands⟩ := onward.items old.id
      rw [at_.1] at stands
      exact ⟨{ old with kind := kind' old }, rfl, stands, (hangs at_ : old.attachedTo = _), site, owner, found, at_', cuts⟩
    cases fires with
    | nil => rfl
    | cons i rest =>
      obtain ⟨old, kind, at_, rfl⟩ := known i (.head _)
      obtain ⟨site, owner, found, at_', cuts⟩ := second.cutting _ old at_.1 (hangs at_)
      rw [uncut] at asked
      unfold takes at asked
      rw [List.any_cons] at asked
      have : withdrawal ctx { old with kind } = some (.host (begunTask v flow task scope).id) := by unfold withdrawal; simp [site, at_', cuts]
      rw [this] at asked
      simp [Withdrawal.removes] at asked

/-- The hooks behind the begin. -/
def stages (ctx : Ctx) (v : UnitKey) (flow : FlowId) (task : ElementId) (scope : ScopeOccurrenceId) (header : Header) (payload : ActivityPayload) (t : State) : Outcome :=
  (Registry.hooks.openBegun ctx (begunTask v flow task scope) true none t).bind fun t => (Registry.hooks.evaluateBegun ctx (begunTask v flow task scope) true none [] t).bind fun (t, cut) =>
    if cut then .ok t else behaves ctx v flow task scope header payload t

/-- What the unit leaves before it ends. -/
theorem Third.next (unseeded : v ≠ .ofRoot .seed) (plain : HostTask ctx task header payload work) (third : Third ctx v flow scope source task false s t) (ran : behaves ctx v flow task scope header payload t = .ok u) : Trail v flow scope task s u := by
  have shape : ∃ detail, u = t.openItem (.userTask detail) (begunTask v flow task scope) := by
    unfold behaves at ran
    rw [Laws.Registry.hooks_behaveActivity] at ran
    unfold Feature.Work.behaveActivity at ran
    simp only [plain.user, bind, Except.bind] at ran
    split at ran
    · cases ran
    · cases ran; exact ⟨_, rfl⟩
  obtain ⟨detail, rfl⟩ := shape
  exact third.trail.waits (third.trail.issuing ▸ Opening.of third.formed) (fun key i found => item_old third.start.site.rest.formed (third.start.untabled unseeded) found) _

theorem First.whole (wired : Wired ctx) (unseeded : v ≠ .ofRoot .seed) (plain : HostTask ctx task header payload work) (first : First ctx v flow scope source task s t) (ran : stages ctx v flow task scope header payload t = .ok u) :
    Trail v flow scope task s u := by
  unfold stages at ran
  cases one : Registry.hooks.openBegun ctx (begunTask v flow task scope) true none t with
  | error => rw [one] at ran; cases ran
  | ok w =>
    rw [one] at ran; simp only [Except.bind] at ran
    have second := first.next wired unseeded plain one
    cases two : Registry.hooks.evaluateBegun ctx (begunTask v flow task scope) true none [] w with
    | error => rw [two] at ran; cases ran
    | ok made =>
      obtain ⟨x, cut⟩ := made
      rw [two] at ran; simp only at ran
      have third := second.next wired unseeded two
      cases cut
      · exact third.next unseeded plain ran
      · cases ran; exact third.trail

theorem marked_same (none_ : u.draft.offered = 0) : ({ u with draft := { u.draft with offered := 0 } } : State) = u := by
  have : ({ u.draft with offered := 0 } : Draft) = u.draft := by rw [← none_]
  rw [this]

/-- A firing is no completion, so a lone one is not absorbed. -/
theorem fires_unabsorbed (signals : ∀ signal ∈ t.batchSignals, Fires v scope signal) : absorb Registry.hooks ctx 0 t = .ok t := by
  unfold absorb
  rw [List.drop_zero]
  split
  · rename_i sole batch
    obtain ⟨key, rfl, _⟩ := signals sole (by rw [batch]; exact .head _)
    rfl
  · rfl

theorem First.armed (wired : Wired ctx) (unseeded : v ≠ .ofRoot .seed) (plain : HostTask ctx task header payload work) (first : First ctx v flow scope source task s t) (ran : stages ctx v flow task scope header payload t = .ok u) :
    Armed ctx v flow scope task u := by
  unfold stages at ran
  cases one : Registry.hooks.openBegun ctx (begunTask v flow task scope) true none t with
  | error => rw [one] at ran; cases ran
  | ok w =>
    rw [one] at ran; simp only [Except.bind] at ran
    have second := first.next wired unseeded plain one
    cases two : Registry.hooks.evaluateBegun ctx (begunTask v flow task scope) true none [] w with
    | error => rw [two] at ran; cases ran
    | ok made =>
      obtain ⟨x, cut⟩ := made
      rw [two] at ran; simp only at ran
      have third := second.next wired unseeded two
      cases cut
      · have same : u.batchSignals = x.batchSignals := by
          simp only [Bool.false_eq_true, ite_false] at ran
          unfold behaves at ran
          rw [Laws.Registry.hooks_behaveActivity] at ran
          unfold Feature.Work.behaveActivity at ran
          simp only [plain.user, bind, Except.bind] at ran
          split at ran
          · cases ran
          · cases ran; simp [Feature.Work.openWork, openItem_eq, putItem_eq]
        intro signal inside
        rw [same, third.uncut rfl] at inside; cases inside
      · cases ran; exact third.armed

theorem Trail.batched (trail : Trail v flow scope task s t) : Batched t.batchSignals t := ⟨rfl, trail.batch, trail.intents, trail.writes⟩

theorem guard_begins (wired : Wired ctx) (plain : HostTask ctx task header payload work) (typed : ctx.program.sourceType? task = some type_) (target : ctx.program.target? flow = some task)
    (unmarked : (ctx.program.element? task).any (·.jobBefore) = false) (unseeded : v ≠ .ofRoot .seed) (site : K5bUnit.Site ctx v flow scope source s)
    (kept : ∀ w, Registry.hooks.openBegun ctx (begunTask v flow task scope) true none (openedTask v flow task scope type_ s).1 = .ok w →
      w.writes = [] ∧ ∀ u cut, Registry.hooks.evaluateBegun ctx (begunTask v flow task scope) true none [] w = .ok (u, cut) → u.draft.offered = 0) :
    arrive Registry.hooks ctx flow scope source (opened v s) = stages ctx v flow task scope header payload (openedTask v flow task scope type_ s).1 := by
  have open_ := opened_open unseeded site
  have standing : (opened v s).stands scope = true := by
    unfold State.stands State.scopeOf?
    obtain ⟨entry, found⟩ := Option.isSome_iff_exists.mp (Std.ExtTreeMap.mem_iff_isSome_getElem?.mp open_.stands)
    rw [found]
    simp [Option.filter, (opened_formed unseeded site).distinct.scopesKeyed _ _ found]
  have unlistened := K5bSilent.silent wired.stage.admitted
  have role : roleOf ctx.program { element := task, scope, incoming := some flow } = .element := by unfold roleOf; simp [plain.declared, Element.envelope?, plain.single, Continuation.body?]
  have loops : bodyLoop? (.activity header payload) (begunTask v flow task scope) = none := by unfold bodyLoop?; simp
  have deferred_ := fun a b => Laws.Step.deferred_unmarked (K5bThrown.unmarked wired) a b
  have made_ : (opened v s).beginOccurrence { element := task, scope, incoming := some flow } .element type_ = ((openedTask v flow task scope type_ s).1, begunTask v flow task scope) :=
    Prod.ext rfl (openedTask_eq v flow task scope type_ s)
  unfold arrive takeFlow
  simp only [target, requireScope, standing, ite_true, unlistened.take, bind, Except.bind, pure, Except.pure, unmarked]
  simp only [reduceCtorEq, beq_iff_eq, ite_false, Bool.not_true, Bool.false_eq_true, ite_true, show ((Heard.silent == Heard.raised) = false) from rfl, show ((Heard.silent == Heard.silent) = true) from rfl]
  show begin Registry.hooks ctx { element := task, scope, incoming := some flow } (opened v s) = _
  unfold begin
  simp only [typed, requireScope, standing, ite_true, role, made_, deferred_, bind, Except.bind]
  unfold dispatch runStages entryOf
  simp only [plain.declared, loops, List.isEmpty_nil, ite_true]
  have member : Element.activity header payload ∈ ctx.program.elements := List.mem_of_find?_eq_some plain.declared
  have bare : work.properties = [] := Laws.AdmissionRegistry.unpropertied_of_admit wired.stage.admitted member plain.user
  have picked : ∀ c, ctx.evaluateMappings c [] = .ok (some []) := fun _ => by
    unfold Ctx.evaluateMappings Ctx.evaluateMappingsWith
    simp only [bind, Except.bind, List.foldlM_nil, pure, Except.pure, ↓reduceIte, Except.ok.injEq, Option.some.injEq]
    exact List.eq_nil_of_length_eq_zero (by unfold lastWrites; rw [List.length_mergeSort]; rfl)
  have same : ∀ o : Occurrence, Feature.Work.enterLocal ctx.program header payload [] o ((openedTask v flow task scope type_ s).1) = (openedTask v flow task scope type_ s).1 := fun o => by
    unfold Feature.Work.enterLocal
    rw [plain.unframed]; simp [Feature.Work.instanceFrames, plain.single, Laws.Work.enterInputs_eq]
  unfold activityEntry
  rw [Laws.Registry.hooks_enterActivity]
  unfold Feature.Work.enterActivity
  simp only [plain.user, Work.user?, Work.call?, Option.map_some, Option.getD_some, bare, List.isEmpty_nil, ite_true, plain.unmapped, picked, same, bind, Except.bind, Option.any_none, Bool.false_eq_true, ite_false]
  unfold afterEntry openStage opensBoundaries stages
  have opens : (!payload.envelope.boundaries.isEmpty && payload.envelope.multiInstance.isNone) = true := by rw [plain.bounded, plain.single]; rfl
  simp only [opens, Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false, bind, Except.bind]
  cases opened_ : Registry.hooks.openBegun ctx (begunTask v flow task scope) true none (openedTask v flow task scope type_ s).1 with
  | error => rfl
  | ok w =>
    obtain ⟨writes, offered⟩ := kept w opened_
    simp only [Laws.Registry.hooks_openTimers, Feature.Work.openTimers, plain.user, Work.user?, Option.map_some, Option.getD_some, plain.untimed, List.foldlM_nil, pure, Except.pure, unlistened.listen,
      show ((Listened.silent == Listened.raised) = false) from rfl, Bool.false_eq_true, ite_false, writes, List.drop_nil, List.append_nil, List.length_nil]
    cases evaluated_ : Registry.hooks.evaluateBegun ctx (begunTask v flow task scope) true none [] w with
    | error => rfl
    | ok made =>
      obtain ⟨u, cut⟩ := made
      have same := marked_same (offered u cut evaluated_)
      dsimp only
      rw [same]
      cases cut
      · simp only [Bool.false_eq_true, ite_false]
        unfold behaves
        rw [Laws.Registry.hooks_behaveActivity]
        unfold Feature.Work.behaveActivity
        simp only [plain.user]
      · rfl

/-- **The unit is its stages**: the begin, the hooks behind it, the end with its firings. -/
theorem guard_stages (wired : Wired ctx) (plain : HostTask ctx task header payload work) (typed : ctx.program.sourceType? task = some type_) (target : ctx.program.target? flow = some task)
    (unmarked : (ctx.program.element? task).any (·.jobBefore) = false) (unseeded : v ≠ .ofRoot .seed) (s : State) (start : ArriveStart ctx v flow scope source s) :
    ∃ h : Failure → Failure, lift (tokenUnit Registry.hooks ctx v (.flow flow scope source)) s =
      (andThen (fun s => .ok ((openedTask v flow task scope type_ s).1, ())) (fun _ => andThen (lift (stages ctx v flow task scope header payload)) fun _ t => .ok (firesEnded v flow scope task t, ())) s).mapError h := by
  have site := start.site
  have unlistened := K5bSilent.silent wired.stage.admitted
  have run := site.rest.running
  simp only [runningOf, Prod.mk.injEq] at run
  have unrun : (s.takeToken v).transitions.contains v = false := by simpa [takeToken_eq] using site.unrun
  have before : (s.takeToken v).batchSignals.length = 0 := by simp [takeToken_eq, run.2.2.2.1]
  have first := first_of (type_ := type_) unseeded plain start
  have body := guard_begins wired plain typed target unmarked unseeded site fun w ran =>
    ⟨(first.next wired unseeded plain ran).trail.writes, fun u cut ran' => ((first.next wired unseeded plain ran).next wired unseeded ran').trail.offered⟩
  refine ⟨locate (some task <|> v.parent?.bind fun (parent, _) => (s.takeToken v).transitions[parent]?.bind (·.element)), ?_⟩
  unfold tokenUnit moveToken microStep
  simp only [target, unrun, beq_eq_false_iff_ne.mpr unseeded, Bool.or_false, Bool.false_eq_true, ite_false, Laws.Step.deferred_unmarked (K5bThrown.unmarked wired), before]
  unfold lift
  dsimp only
  rw [if_neg (by rw [unrun]; exact Bool.false_ne_true)]
  change Except.map _ (Except.map _ (Except.mapError _ ((arrive Registry.hooks ctx flow scope source (opened v s)).bind _))) = _
  rw [body, List.length_eq_zero_iff.mp before]
  cases ran : stages ctx v flow task scope header payload (openedTask v flow task scope type_ s).1 with
  | error e => simp [andThen, ran, Except.bind, Except.map, Except.mapError]
  | ok t =>
    have trail := first.whole wired unseeded plain ran
    have absorbed : absorb Registry.hooks ctx 0 t = .ok t := fires_unabsorbed trail.signals
    have concluded := fires_conclude (v := v) (flow := flow) (task := task) (scope := scope) unlistened (Asks := fun _ => True) (fun _ _ _ _ _ held => held) (fires_ungrouped trail.signals) rfl trail.writes trivial
    cases ends : conclude Registry.hooks ctx v (.arrive flow) (some task) scope t with
    | error e => rw [ends] at concluded; cases concluded
    | ok w =>
      rw [ends] at concluded
      simp only [Except.map, Except.ok.injEq] at concluded
      simp [andThen, ran, bind, Except.bind, Except.map, Except.mapError, absorbed, ends, concluded]

/-! ## Its cells -/

/-- What the unit does at its place: it opens what hangs on the task and reads the names its fields and its Conditions read. -/
abbrev guardEffect (ctx : Ctx) (header : Header) (payload : ActivityPayload) (task : ElementId) (scope : ScopeOccurrenceId) : Effect := catchEffect ctx (.activity header payload) ⟨scope, task⟩

theorem Trail.between {effect : Effect} (trail : Trail v flow scope task s t) (unseeded : v ≠ .ofRoot .seed) (start : ArriveStart ctx v flow scope source s) (mute : Mute effect) (places : effect.places ⟨scope, task⟩)
    (formed : WellFormed ctx.program t) (told : ∀ c, ¬ c.Agree s t → Wrote (conditionReads ctx) ctx.program v s effect c) : Between (conditionReads ctx) ctx.program v s effect t := by
  have untabled := start.untabled unseeded
  refine ⟨formed, trail.issuing, told, mute.seated (fun id o found own => ?_) (fun x entry found _ entered => ?_) trail.kept⟩
  · rcases trail.records id o found with old | ⟨_, placed⟩
    · rw [of_new start.site.rest.formed untabled own] at old; cases old
    · exact .inr ⟨_, places, queued_stands start.site.rest.formed start.site.queued, placed.symm⟩
  · exact unentered start.site.rest.formed untabled (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [← trail.scopes, found]; rfl)) entered

/-- What the evaluation touches: the boundaries it opened, and the task's place. -/
def evaluates (ctx : Ctx) (v : UnitKey) (host : Occurrence) (s : State) : Foot where
  reads c := (ownCells ctx v (awaited ctx host true none) s).reads c ∨ c = .scope host.scope
  writes := (ownCells ctx v (awaited ctx host true none) s).writes

theorem evaluate_runs (wired : Wired ctx) {owner : Element} {host : Occurrence} (at_ : Hosting ctx v owner host true none t) :
    Runs (Hosting ctx v owner host true none) (Registry.hooks.evaluateBegun ctx host true none []) (evaluates ctx v host t) t := by
  rw [show Registry.hooks.evaluateBegun ctx host true none [] = begunRest ctx host true none [] from funext (evaluates_own host)]
  have covers : ∀ c, (evaluates ctx v host t).writes c → ¬ c.Scan → (evaluates ctx v host t).reads c := fun c written keyed => .inl (own_covers c written keyed)
  have own := settled_runs (Holds := Hosting ctx v owner host true none) (sel := begunItems ctx host true none) wired.declared (awaited_blind host true none)
    (fun _ held => held.formed) (fun _ held => begunItems_woken held) (.refl t) at_ fun t' held agree => begunItems_same at_ held agree
  refine Runs.next (Then := fun _ => True) covers (own.widen (fun _ => .inl) (fun _ => id) covers) at_ (fun u firings settled => ?_) fun _ _ _ _ _ _ => trivial
  obtain ⟨onward, known⟩ := settled_kept (awaited_blind host true none) at_.formed (begunItems_woken at_) (.refl t) settled
  refine K5bBegins.runs_answer covers fun t' _ agree => ?_
  rw [List.nil_append]
  refine takes_seen (scans := False) onward known fun c read => agree c ?_
  rcases read with read | ⟨y, among, rfl⟩
  · exact .inl (.inr read)
  · rcases List.mem_cons.mp among with rfl | no
    · exact .inr rfl
    · cases no

theorem evaluate_told {effect : Effect} {owner : Element} {host : Occurrence} (at_ : Hosting ctx v owner host true none t) (covers : Covers ctx owner ⟨host.scope, host.element⟩ effect) (own : Of v host.id.ordinal) (stands : host.scope ∈ t.scopeMap) :
    Told (conditionReads ctx) ctx.program v t effect (evaluates ctx v host t) := by
  have told : Told (conditionReads ctx) ctx.program v t effect (ownCells ctx v (awaited ctx host true none) t) := own_told covers (.inl own) stands fun item woken => by
    obtain ⟨hangs, condition⟩ := Bool.and_eq_true_iff.mp woken.2
    exact at_.each _ _ woken.1 hangs condition
  refine ⟨told.writes, fun c read => read.elim (told.reads c) ?_⟩
  rintro rfl
  exact .placed covers.places stands (.scope (List.suffix_refl _))

/-- What the unit touches: what its effect tells, and no scan: none of its hooks looks through the open items. -/
def guardCells (ctx : Ctx) (v : UnitKey) (task : ElementId) (scope : ScopeOccurrenceId) (header : Header) (payload : ActivityPayload) (s : State) : Foot where
  reads c := (whole (conditionReads ctx) ctx.program v s (guardEffect ctx header payload task scope)).reads c ∧ ∀ p, c ≠ .itemsWhere p
  writes := (whole (conditionReads ctx) ctx.program v s (guardEffect ctx header payload task scope)).writes

theorem guard_covers (c : Cell) (written : (guardCells ctx v task scope header payload s).writes c) (keyed : ¬ c.Scan) : (guardCells ctx v task scope header payload s).reads c :=
  ⟨whole_covers c written keyed, fun _ same => keyed (same ▸ trivial)⟩

/-- One more hook, which scans nothing. -/
theorem hook_narrow (between : Between (conditionReads ctx) ctx.program v s (guardEffect ctx header payload task scope) t) (starts : Starts ctx.program v s (guardEffect ctx header payload task scope))
    {α : Type} {Holds : State → Prop} {f : State → Except Failure (State × α)} {F : Foot} (holds : Holds t) (runs : Runs Holds f F t) (tells : Told (conditionReads ctx) ctx.program v t (guardEffect ctx header payload task scope) F)
    (still : ∀ p, ¬ F.reads (.itemsWhere p)) :
    Runs Holds f (guardCells ctx v task scope header payload s) t ∧ ∀ t' a, f t = .ok (t', a) → ∀ c, ¬ c.Agree s t' → Wrote (conditionReads ctx) ctx.program v s (guardEffect ctx header payload task scope) c := by
  have made := starts.plain.made starts.formed starts.untabled between.told between.formed starts.runless between.seated
  have told := made.tells starts.plain starts.formed starts.untabled between.told between.issuing starts.idle tells
  exact ⟨runs.widen (fun c read => ⟨.inl (told.reads c read), fun p same => still p (same ▸ read)⟩) told.writes guard_covers, (between.hook starts holds runs tells).2⟩

theorem open_still {hosts : OccurrenceId → Prop} {scope : ScopeOccurrenceId} {names : String → Prop} {run : List Opened} : ∀ p, ¬ RunReads v (K5bHosted.PickReads v hosts scope names) run s (.itemsWhere p) := fun p read => by
  cases read with
  | picks pick => cases pick with | own own => cases own
  | opens _ reads => cases reads with
    | own own => cases own
    | placed placed => cases placed

theorem evaluate_still {host : Occurrence} : ∀ p, ¬ (evaluates ctx v host s).reads (.itemsWhere p) := fun p read => by
  rcases read with (own | reads) | no
  · cases own
  · cases reads with
    | scan no => exact no
    | home _ reads => cases reads
  · cases no

theorem behave_still (user : payload.work = .user work) {owner : Element} {occurrence : Occurrence} {inputs : List (String × Value)} {begun : Bool} :
    ∀ p, ¬ (K5bWorks.behaveCells ctx v owner header payload occurrence inputs begun s).reads (.itemsWhere p) := fun p read => by
  rcases read with reads | ⟨does, made, reads⟩
  · rcases reads with pick | no
    · cases pick with | own own => cases own
    · cases no
  · unfold K5bWorks.doing at made
    rw [user] at made
    dsimp only at made
    cases detail : Feature.Work.userTaskDetail ctx (K5bWorks.inner ctx occurrence s) work inputs with
    | error => rw [detail] at made; cases made
    | ok d =>
      rw [detail] at made; cases made
      cases reads with
      | own own => cases own
      | placed placed => cases placed
      | source at_ => cases at_ with | seen at_ => cases at_

/-- A hook that needs an empty batch reads that it is. -/
theorem runs_quiet {α : Type} {Holds : State → Prop} {f : State → Except Failure (State × α)} {F : Foot} (runs : Runs Holds f F t) (reads : F.reads .running) (quiet : t.batchSignals = []) :
    Runs (fun u => u.batchSignals = [] → Holds u) f F t := by
  have same : ∀ t', (∀ c, F.reads c → c.Agree t t') → t'.batchSignals = [] := fun t' agree => by
    have run := agree _ reads
    simp only [Cell.Agree, runningOf, Prod.mk.injEq] at run
    rw [← quiet]
    first | exact run.2.2.2.1 | exact run.2.2.2.1.symm
  exact ⟨fun t' held agree => runs.located t' (held (same t' agree)) agree, fun t' held agree => runs.fails t' (held (same t' agree)) agree⟩

/-- **The whole unit runs in what its effect tells at its start**, whichever Conditions hold. -/
theorem guard_held (wired : Wired ctx) (plain : HostTask ctx task header payload work) (typed : ctx.program.sourceType? task = some type_) (target : ctx.program.target? flow = some task)
    (unmarked : (ctx.program.element? task).any (·.jobBefore) = false) (unseeded : v ≠ .ofRoot .seed) (start : ArriveStart ctx v flow scope source s) :
    Runs (ArriveStart ctx v flow scope source) (lift (tokenUnit Registry.hooks ctx v (.flow flow scope source))) (guardCells ctx v task scope header payload s) s := by
  have site := start.site
  have run := site.rest.running
  simp only [runningOf, Prod.mk.injEq] at run
  have untabled := start.untabled unseeded
  have free := K5bRaised.unheld_none site.rest.formed start.runless
  have starts : Starts ctx.program v s (guardEffect ctx header payload task scope) := ⟨catch_plain, site.rest.formed, untabled, run.1, start.runless, free⟩
  have stands : scope ∈ s.scopeMap := queued_stands site.rest.formed site.queued
  have own : Of v (begunTask v flow task scope).id.ordinal := ⟨0, rfl⟩
  have there : ∀ {t}, Trail v flow scope task s t → scope ∈ t.scopeMap := fun trail => by rw [trail.scopes]; exact stands
  have covers := guard_covers (ctx := ctx) (v := v) (task := task) (scope := scope) (header := header) (payload := payload) (s := s)
  have hook := fun {t} (trail : Trail v flow scope task s t) formed told => trail.between (effect := guardEffect ctx header payload task scope) unseeded start catch_mute rfl formed told
  refine Runs.relabel ?_ start fun s' start' => guard_stages wired plain typed target unmarked unseeded s' start'
  have first : Runs (ArriveStart ctx v flow scope source) (fun s => .ok ((openedTask v flow task scope type_ s).1, ())) (guardCells ctx v task scope header payload s) s :=
    ((Runs.mk (openedTask_local (start.absent unseeded)) (fun _ _ _ e ran => by cases ran) : Runs _ (fun s => .ok (openedTask v flow task scope type_ s)) _ s).map (fun _ => ()) fun _ => rfl).widen
      (fun c read => by cases read with
        | own own => exact ⟨.inl (.own own), fun _ same => by subst same; cases own⟩
        | placed placed => exact ⟨.inl (.placed (place := ⟨scope, task⟩) rfl stands placed), fun _ same => by subst same; cases placed⟩)
      (fun _ own => .own own) covers
  have begun := first_of (task := task) (type_ := type_) unseeded plain start
  refine Runs.next (Then := fun t => ∃ s, First ctx v flow scope source task s t) covers first start ?_ fun s' t _ held _ ran => by cases ran; exact ⟨s', first_of unseeded plain held⟩
  intro t _ ran
  cases ran
  have between := hook begun.trail begun.formed (first.changed start rfl)
  have opens := openBegun_held wired begun.formed (host := begunTask v flow task scope) (boundaries := true) (opened := none) plain.declared rfl rfl (there begun.trail) (fun _ no => by cases no) (fun no => by cases no) (begun.site unseeded)
  obtain ⟨second, told2⟩ := hook_narrow between starts (Holds := fun t => ∃ s, First ctx v flow scope source task s t) ⟨s, begun⟩ (opens.1.on ⟨s, begun⟩ (fun _ held => held.choose_spec.site unseeded) fun _ _ => rfl) (opens.2.1 _ catch_covers (.inl own)) open_still
  have parts : (lift (stages ctx v flow task scope header payload)) = andThen (lift (Registry.hooks.openBegun ctx (begunTask v flow task scope) true none)) fun _ => andThen (Registry.hooks.evaluateBegun ctx (begunTask v flow task scope) true none []) fun cut =>
      if cut then fun t => .ok (t, ()) else lift (behaves ctx v flow task scope header payload) := by
    funext t
    unfold lift stages andThen
    dsimp only
    cases opened_ : Registry.hooks.openBegun ctx (begunTask v flow task scope) true none t with
    | error => rfl
    | ok w =>
      simp only [Except.bind, Except.map]
      cases evaluated_ : Registry.hooks.evaluateBegun ctx (begunTask v flow task scope) true none [] w with
      | error => rfl
      | ok made => obtain ⟨u, cut⟩ := made; cases cut <;> rfl
  refine Runs.next (Then := fun u => Batched u.batchSignals u ∧ u.issuing = v) covers (parts ▸ ?_) ⟨s, begun⟩ ?_ fun s' t _ held _ ran => by
    obtain ⟨s0, held⟩ := held
    have trail := held.whole wired unseeded plain (lift_ok.mp ran)
    exact ⟨trail.batched, trail.issuing⟩
  · refine Runs.next (Then := fun t => ∃ s, Second ctx v flow scope source task header payload s t) covers second ⟨s, begun⟩ ?_ fun s' t _ held _ ran => ⟨held.choose, held.choose_spec.next wired unseeded plain (lift_ok.mp ran)⟩
    intro w _ ran2
    have two := begun.next wired unseeded plain (lift_ok.mp ran2)
    have between := hook two.trail two.hosting.formed (told2 w () ran2)
    obtain ⟨third, told3⟩ := hook_narrow between starts (Holds := fun t => ∃ s, Second ctx v flow scope source task header payload s t) ⟨s, two⟩ ((evaluate_runs wired two.hosting).on ⟨s, two⟩ (fun _ held => held.choose_spec.hosting) fun _ _ => rfl)
      (evaluate_told two.hosting catch_covers own (there two.trail)) evaluate_still
    refine Runs.next (Then := fun t => t.batchSignals = [] → K5bWorks.Behaving v (begunTask v flow task scope) t) covers third ⟨s, two⟩ ?_ fun s' t cut held _ ran => (held.choose_spec.next wired unseeded ran).behaving
    intro x cut ran3
    have three := two.next wired unseeded ran3
    cases cut with
    | true => exact K5bBegins.runs_answer (q := fun _ => ()) covers fun _ _ _ => rfl
    | false =>
      have quiet := three.uncut rfl
      have behaving := three.behaving quiet
      have between := hook three.trail three.formed (told3 x false ran3)
      have works : K5bWorks.Works ctx (.activity header payload) payload (begunTask v flow task scope) (guardEffect ctx header payload task scope) :=
        ⟨rfl, fun name held _ => .inr held, fun cell held => (by obtain ⟨no, _⟩ := held; cases no), rfl⟩
      have behaves_ := K5bWorks.behaveActivity_held (occurrence := begunTask v flow task scope) (owner := .activity header payload) wired [] (State.initial "" []) plain.declared rfl (by rw [plain.user]; rfl) (there three.trail) (fun y => by rw [three.trail.slots]; exact free y) behaving
      exact runs_quiet (hook_narrow between starts behaving behaves_.1 (behaves_.2 _ works (.inl own)) (behave_still plain.user)).1 ⟨.inl (.own .running), nofun⟩ quiet
  · intro w _ ran
    have trail := begun.whole wired unseeded plain (lift_ok.mp ran)
    exact (fires_end trail.batched trail.issuing).widen (fun _ rim => ⟨.inl (.own rim.owns), fun _ same => by subst same; cases rim.owns⟩) (fun _ rim => .own rim.owns) covers

/-- **What the unit leaves**: its own record, items and firings new, all else that stands as it was. -/
theorem guard_leaves (wired : Wired ctx) (plain : HostTask ctx task header payload work) (typed : ctx.program.sourceType? task = some type_) (target : ctx.program.target? flow = some task)
    (unmarked : (ctx.program.element? task).any (·.jobBefore) = false) (unseeded : v ≠ .ofRoot .seed) (start : ArriveStart ctx v flow scope source s)
    (ran : tokenUnit Registry.hooks ctx v (.flow flow scope source) s = .ok t) : ∃ w, Trail v flow scope task s w ∧ t = firesEnded v flow scope task w ∧ Armed ctx v flow scope task w := by
  obtain ⟨_, same⟩ := guard_stages wired plain typed target unmarked unseeded s start
  have whole_ : lift (tokenUnit Registry.hooks ctx v (.flow flow scope source)) s = .ok (t, ()) := lift_ok.mpr ran
  rw [same] at whole_
  cases made : stages ctx v flow task scope header payload (openedTask v flow task scope type_ s).1 with
  | error e => simp [andThen, lift, made, Except.map, Except.mapError] at whole_
  | ok w =>
    simp only [andThen, lift, made, Except.map, Except.mapError, Except.ok.injEq, Prod.mk.injEq, and_true] at whole_
    exact ⟨w, (first_of (type_ := type_) unseeded plain start).whole wired unseeded plain made, whole_.symm, (first_of (type_ := type_) unseeded plain start).armed wired unseeded plain made⟩

/-- An effect that only opens and reads names. -/
theorem guard_binding (formed : WellFormed ctx.program s) (untabled : Untabled v s) {y : ScopeOccurrenceId} {name : String} (stood : y ∈ s.scopeMap)
    (read : (guardCells ctx v task scope header payload s).reads (.binding y name)) : Above scope y := by
  rcases read.1 with read | ⟨wrote, _⟩
  · cases read with
    | own owned => cases owned with | binding _ entered => exact absurd ⟨_, _, _, rfl, entered⟩ (unentered formed untabled stood)
    | placed _ _ placed => cases placed
    | binding places _ above _ => cases places; exact above
    | solely sole _ => exact sole.1.elim
    | rewritten _ _ _ writes => exact writes.elim
    | woken wakes _ => exact wakes.written.elim (fun ⟨_, _, _, writes⟩ => writes.elim) fun first => first.sole.elim
    | acted acting _ => exact acting.acts.elim
    | unhosting _ no => cases no
    | known _ no => cases no
    | released _ _ no => cases no
    | held _ held => cases held
    | gone _ no => cases no
    | removing reaches _ _ _ _ _ => obtain ⟨_, _, _, _, removes, _⟩ := reaches; exact removes.elim
    | named _ _ _ _ named => simpa using named_shape named
    | marked _ _ _ no => cases no
    | ended removes _ _ _ _ => exact removes.elim
    | closing closing _ => exact closing.acts.elim
    | counting counting _ => exact counting.acts.elim
    | leaving ending _ _ => exact ending.acts.elim
  · cases wrote with
    | own owned => cases owned with | binding _ entered => exact absurd ⟨_, _, _, rfl, entered⟩ (unentered formed untabled stood)
    | binding _ _ _ writes => exact writes.elim
    | solely sole _ _ => exact sole.1.elim
    | acted acting _ => exact acting.acts.elim
    | unhosted _ no => cases no
    | taken _ _ held => cases held
    | gone _ no => cases no
    | removed reaches _ _ _ _ => obtain ⟨_, _, _, _, removes, _⟩ := reaches; exact removes.elim
    | marked reaches _ _ _ => obtain ⟨_, _, _, _, removes, _⟩ := reaches; exact removes.elim
    | closing closing _ => exact closing.acts.elim
    | counting counting _ => exact counting.acts.elim
    | ended removes _ _ _ _ => exact removes.elim

/-- What it writes that is no scan it also reads. -/
theorem guard_reads (formed : WellFormed ctx.program s) {c : Cell} (read : (guardCells ctx v task scope header payload s).reads c) : Read (conditionReads ctx) ctx.program v s (guardEffect ctx header payload task scope) c := by
  rcases read.1 with read | ⟨wrote, keyed⟩
  · exact read
  · cases wrote with
    | own owned => exact .own owned
    | binding _ _ _ writes => exact writes.elim
    | solely sole _ _ => exact sole.1.elim
    | acted acting is => exact .acted acting is
    | unhosted hosts same => subst same; exact .unhosting hosts .attached
    | opened | stood | holding | closed | rescanned => exact absurd trivial keyed
    | taken takes _ held => exact .held takes held
    | gone ended same => exact .gone ended same
    | removed reaches _ _ _ _ => obtain ⟨_, _, _, _, removes, _⟩ := reaches; exact removes.elim
    | recorded wakes same => subst same; exact .woken wakes .item
    | marked reaches _ _ _ => obtain ⟨_, _, _, _, removes, _⟩ := reaches; exact removes.elim
    | closing closing _ => exact closing.acts.elim
    | counting counting _ => exact counting.acts.elim
    | ended removes _ _ _ _ => exact removes.elim

theorem fires_ended (tokens : s.batchTokens = []) : (firesEnded v flow scope task s).scopeMap = s.scopeMap ∧ (firesEnded v flow scope task s).openItems = s.openItems ∧ (firesEnded v flow scope task s).occurrenceMap = s.occurrenceMap ∧
    (firesEnded v flow scope task s).slots = s.slots ∧ (firesEnded v flow scope task s).variables = s.variables ∧ (firesEnded v flow scope task s).queuedTokens = s.queuedTokens ∧
    (firesEnded v flow scope task s).reporting = [] ∧ runningOf (firesEnded v flow scope task s) = (.ofRoot .seed, 0, [], [], [], [], {}) := by
  simp [firesEnded, runningOf, queueBatch_grouped_eq, Laws.Step.journalDraft_eq, tokens]

theorem fires_compact (at_ : Compact s) : Compact (firesEnded v flow scope task s) := by
  have ends := queueBatch_compact (journalDraft_compact at_ v (.arrive flow) (some task) scope) v fun _ => none
  exact ⟨ends.busyCount, ends.calledIn, ends.offerRounds, ends.tokensIn, ends.reachIn, ends.registry⟩

end K5bHosts
