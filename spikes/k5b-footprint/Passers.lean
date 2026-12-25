module

public import Neighbours
public import Lanes
public import Passages
import all Neighbours
import all Accounts
import all Accuracy
import all AccuracyLaws
import all Allots
import all Batch
import all Begins
import all Blending
import all Born
import all Bound
import all Bounded
import all Cancels
import all Closers
import all Counts
import all Crosses
import all Crossing
import all Ends
import all EqualBound
import all EqualIndex
import all EqualLeave
import all EqualNames
import all EqualWrite
import all Exits
import all Fired
import all Fork
import all Hearing
import all Inner
import all Kernel.Feature.Compensation
import all Kernel.Feature.Data
import all Kernel.Feature.Flow
import all Kernel.Feature.Scopes
import all Kernel.Feature.Subscriptions
import all Kernel.Feature.Subscriptions.Conditions
import all Kernel.Hooks
import all Kernel.IL.Types
import all Kernel.Laws.Hooks
import all Kernel.Laws.Step
import all Kernel.Proofs.Concurrency.Absence
import all Kernel.Registry
import all Kernel.State
import all Kernel.State.Busy
import all Kernel.State.Draft
import all Kernel.State.Items
import all Kernel.State.Removal
import all Kernel.State.Token
import all Kernel.State.Tree
import all Kernel.State.Wait
import all Kernel.Step
import all Kernel.Step.Begin
import all Kernel.Step.Finish
import all Kernel.Step.Outputs
import all Kernel.Step.Release
import all Kernel.Step.Stale
import all Kinds
import all Lanes
import all Leaves
import all Lineage
import all Lines
import all Mixed
import all Mixing
import all Needs
import all Offer
import all Offered
import all Overheard
import all Passages
import all Passes
import all Queued
import all Raised
import all Removes
import all Scribes
import all Settles
import all Siblings
import all Signalled
import all Solo
import all Stages
import all Stands
import all Strangers
import all Stretch
import all Survive
import all Tallied
import all Tells
import all Tended
import all Throughs
import all Unit
import all Waking
import all Works
import all Writes

/-!
# Spike (K5b, eleventh pilot): a unit that runs an element through is a `Neighbour`

A token or a queued begin whose element begins and completes in one unit (`Through`): the unit touches its own cells and reads its place, adds only its
tokens there, and lasts beside any unit apart from it. So `neighbours_meet` exchanges it with every unit that writes nothing, a Sub-Process entered among them.
-/

@[expose] public section

namespace K5bClosers

open Kernel Kernel.Step Kernel.Feature.Flow
open Kernel.Proofs.Concurrency.Equal hiding closing
open Kernel.Proofs.Concurrency.Bridge K5bGeneral K5bOffered K5bExchange K5bUnit K5bPlain K5bWipes
open Kernel.Laws.State hiding ordered HangsOn Fired
open K5bWaking (conditionReads)
open K5bTallied (closing)
open K5bThroughs
open K5bArrived (ArriveStart)
open K5bBegun (asks made begun BeginStart)
open K5bSignalled (act taken)
open K5bAccuracy (Wired)

local instance waitsPassers : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t u : State} {v w : UnitKey} {e : ElementId} {element : Element} {type_ : String} {leave : Leave} {flows : List FlowId} {o : Occurrence} {scope : ScopeOccurrenceId} {flow : FlowId} {source : Option FlowSource}

/-- No loop's record stands under an occurrence that does not. -/
theorem bodiless {program : Program} (formed : WellFormed program s) {id : OccurrenceId} (gone : s.occurrenceMap[id]? = none) : s.slots.multiInstanceMap[id]? = none := by
  cases found : s.slots.multiInstanceMap[id]? with
  | none => rfl
  | some run =>
    obtain ⟨stands, owned⟩ := formed.covered.bodies id run found
    obtain ⟨entry, inside, named⟩ := List.mem_map.mp stands
    obtain ⟨o, among, same, _⟩ := formed.owned.scopeOwners entry inside _ (owned entry inside named).2
    obtain ⟨k, there⟩ := mem_occurrenceList.mp among
    rw [← formed.distinct.occurrencesKeyed _ _ there, same, gone] at there; cases there

/-! ## The completion in the same unit is local -/

/-- What stands between the begin and the completion. -/
structure Midway (v : UnitKey) (o : Occurrence) (u : State) : Prop where
  record : u.occurrenceMap[o.id]? = some o
  issuing : u.issuing = v
  signals : u.batchSignals = []
  tokens : u.batchTokens = []
  intents : u.batchIntents = []

/-- **The completion's state, in one piece.** -/
theorem ends_shape (cause : Cause) (named : Option ElementId) (owner : ScopeOccurrenceId) (mid : Midway v o u) : ∃ busy reach rounds tokensIn, closing v cause named owner (left ctx o flows u) = { u with
    occurrenceMap := u.occurrenceMap.erase o.id, itemOrdinals := u.itemOrdinals.erase o.id, endRaised := u.endRaised.erase o.id, refs := u.refs.erase (key u o)
    queuedTokens := queuing v ((queued ctx false flows).map (Token.flow · o.scope (leaveSource o))) u.queuedTokens
    idled := idleReport (idleReport u.idled v o.busy) v (((queued ctx false flows).map (Token.flow · o.scope (leaveSource o))).zipIdx.filterMap fun (_, index) => (u.queuedTokens[v.tokenUnit index]?).map (·.busyScope))
    transitions := u.transitions.insert v (({ u.draft with ended := u.draft.ended ++ [(key u o, .completed)] } : Draft).transition cause named owner)
    issuing := .ofRoot .seed, issueNext := 0, batchTokens := [], batchSignals := [], batchIntents := [], writes := [], draft := {}, reporting := []
    busyCount := busy, reachIn := reach, offerRounds := rounds, tokensIn := tokensIn } := by
  have erases : u.refsErase u.refs o.id = u.refs.erase (key u o) := by simp [State.refsErase, mid.record, keyOf_eq]
  unfold closing left
  rw [recordEnd_eq, emit_eq, withoutRecord_eq, Laws.Step.journalDraft_eq, queueBatch_grouped_eq]
  simp only [erases, mid.record, mid.signals, mid.tokens, mid.intents, mid.issuing, List.nil_append, Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.zipIdx_nil, List.foldl_nil]
  exact ⟨_, _, _, _, rfl⟩

/-- Two such states agree cell by cell, or both are as they were. -/
theorem ends_cells {t' : State} {k : OccurrenceKey} {tokens : List Token} {record : Transition} {gone back : List ScopeOccurrenceId} (mine : Of v o.id.ordinal) (active : Of v k.activation)
    (agree : ∀ c, Owns v c → c.Agree t t') (u u' : State)
    (shape : ∃ busy reach rounds tokensIn, u = { t with
      occurrenceMap := t.occurrenceMap.erase o.id, itemOrdinals := t.itemOrdinals.erase o.id, endRaised := t.endRaised.erase o.id, refs := t.refs.erase k
      queuedTokens := queuing v tokens t.queuedTokens, idled := idleReport (idleReport t.idled v gone) v back, transitions := t.transitions.insert v record
      issuing := .ofRoot .seed, issueNext := 0, batchTokens := [], batchSignals := [], batchIntents := [], writes := [], draft := {}, reporting := []
      busyCount := busy, reachIn := reach, offerRounds := rounds, tokensIn := tokensIn })
    (shape' : ∃ busy reach rounds tokensIn, u' = { t' with
      occurrenceMap := t'.occurrenceMap.erase o.id, itemOrdinals := t'.itemOrdinals.erase o.id, endRaised := t'.endRaised.erase o.id, refs := t'.refs.erase k
      queuedTokens := queuing v tokens t'.queuedTokens, idled := idleReport (idleReport t'.idled v gone) v back, transitions := t'.transitions.insert v record
      issuing := .ofRoot .seed, issueNext := 0, batchTokens := [], batchSignals := [], batchIntents := [], writes := [], draft := {}, reporting := []
      busyCount := busy, reachIn := reach, offerRounds := rounds, tokensIn := tokensIn }) (c : Cell) : (Owns v c ∧ ((c.Scan → c.Agree t t') → c.Agree u u')) ∨ c.Agree t u ∧ c.Agree t' u' := by
  obtain ⟨_, _, _, _, rfl⟩ := shape
  obtain ⟨_, _, _, _, rfl⟩ := shape'
  cases c
  case running => exact .inl ⟨.running, fun _ => rfl⟩
  case transition unit =>
    by_cases is_ : v = unit
    · subst is_; exact .inl ⟨.transition, fun _ => by simp [Cell.Agree]⟩
    · refine .inr ⟨?_, ?_⟩ <;> simp [Cell.Agree, Std.ExtTreeMap.getElem?_insert, is_]
  case token unit =>
    by_cases ours : ∃ x ∈ tokens.zipIdx, v.tokenUnit x.2 = unit
    · obtain ⟨x, _, rfl⟩ := ours
      exact .inl ⟨.token _, fun _ => (inserted_getElem? _ _ _).1 (agree _ (.token _))⟩
    · have apart : ∀ x ∈ tokens.zipIdx, v.tokenUnit x.2 ≠ unit := fun x inside is_ => ours ⟨x, inside, is_⟩
      exact .inr ⟨(inserted_getElem? (m' := t.queuedTokens) _ _ _).2 apart, (inserted_getElem? (m' := t'.queuedTokens) _ _ _).2 apart⟩
  case record id =>
    by_cases is_ : o.id = id
    · subst is_; exact .inl ⟨.record mine, fun _ => by simp [Cell.Agree]⟩
    · refine .inr ⟨?_, ?_⟩ <;> simp [Cell.Agree, Std.ExtTreeMap.getElem?_erase, is_]
  case itemOrdinal id =>
    by_cases is_ : o.id = id
    · subst is_; exact .inl ⟨.itemOrdinal mine, fun _ => by simp [Cell.Agree]⟩
    · refine .inr ⟨?_, ?_⟩ <;> simp [Cell.Agree, Std.ExtTreeMap.getElem?_erase, is_]
  case endRaised id =>
    by_cases is_ : o.id = id
    · subst is_; exact .inl ⟨.endRaised mine, fun _ => by simp [Cell.Agree]⟩
    · refine .inr ⟨?_, ?_⟩ <;> simp [Cell.Agree, Std.ExtTreeMap.getElem?_erase, is_]
  case ref ref =>
    by_cases is_ : k = ref
    · subst is_; exact .inl ⟨.ref active, fun _ => by simp [Cell.Agree]⟩
    · refine .inr ⟨?_, ?_⟩ <;> simp [Cell.Agree, Std.ExtTreeMap.getElem?_erase, is_]
  case idled unit =>
    by_cases is_ : v = unit
    · subst is_; exact .inl ⟨.idled, fun _ => idleReport_congr _ (idleReport_congr _ (agree _ .idled))⟩
    · exact .inr ⟨(idleReport_other _ _ is_).trans (idleReport_other _ _ is_), (idleReport_other _ _ is_).trans (idleReport_other _ _ is_)⟩
  all_goals exact .inr ⟨rfl, rfl⟩

theorem ends_runs (cause : Cause) (named : Option ElementId) (owner : ScopeOccurrenceId) (mid : Midway v o t) (at_ : o.scope = scope) (mine : Of v o.id.ordinal) (active : Of v o.activation) :
    Runs (Midway v o) (fun u => .ok (closing v cause named owner (left ctx o flows u), ())) (K5bInner.nestCells v scope s) t := by
  subst at_
  refine Runs.mk (LocalAt.step K5bInner.nest_covers fun t' mid' agree => ⟨rfl, ?_⟩) fun _ _ _ e ran => by cases ran
  have run := agree _ (.own .running)
  simp only [Cell.Agree, runningOf, Prod.mk.injEq] at run
  have same : key t' o = key t o := key_congr (instanceOf_seen (base := o.scope) (fun c chain => by cases chain with | scope above => exact agree _ (.placed (.scope above))) (agree _ (.placed .instanceId)))
  have replaced : ∀ index : Nat, t'.queuedTokens[v.tokenUnit index]? = t.queuedTokens[v.tokenUnit index]? := fun index => agree _ (.own (.token index))
  have shape := ends_shape (ctx := ctx) (flows := flows) cause named owner mid
  have shape' := ends_shape (ctx := ctx) (flows := flows) cause named owner mid'
  simp only [same, replaced, run.2.2.2.2.2.2] at shape'
  exact ends_cells mine active (fun c own => agree c (.own own)) _ _ shape shape'

/-- **A unit that begins its occurrence and completes it runs in its own cells.** -/
theorem through_held {Start : State → Prop} {enter : State → State} {run : State → Outcome} {cause : Cause} {named : Option ElementId} {owner : ScopeOccurrenceId}
    (enters : Runs Start (fun u => .ok (enter u, ())) (K5bInner.nestCells v scope s) s) (start : Start s) (mids : ∀ u, Start u → Midway v o (enter u)) (at_ : o.scope = scope) (mine : Of v o.id.ordinal) (active : Of v o.activation)
    (closed : ∀ u, Start u → run u = .ok (closing v cause named owner (left ctx o flows (enter u)))) : Runs Start (lift run) (K5bInner.nestCells v scope s) s := by
  refine Runs.relabel (Runs.next (Then := Midway v o) (g := fun _ u => .ok (closing v cause named owner (left ctx o flows u), ())) K5bInner.nest_covers enters start (fun t _ ran => ?_) fun u t _ held _ ran => by cases ran; exact mids u held) start
    fun u held => ⟨_root_.id, by simp [lift, closed u held, andThen, Except.map, Except.mapError]⟩
  cases ran
  exact ends_runs cause named owner (mids s start) at_ mine active

/-! ## What it leaves, with no loop's record asked away

As `Passages` has them, but for `unlooped`: that the state holds no loop at all is not kept by any unit beside, and `bodiless` gives what is used of it. -/

theorem token_fresh_ {e : ElementId} {type_ : String} (unseeded : v ≠ .ofRoot .seed) (unoffered : ∀ s' : State, s'.issuing = v → offerFiring ctx s' = false) {flow : FlowId} {scope : ScopeOccurrenceId} {source : Option FlowSource} (start : ArriveStart ctx v flow scope source s) : Fresh ctx v (begunTask v flow e scope) (openedTask v flow e scope type_ s).1 := by
  have formed := start.site.rest.formed
  have run := start.site.rest.running
  simp only [runningOf, Prod.mk.injEq] at run
  have gone := start.absent (task := e) unseeded
  obtain ⟨scopes, variables, _, owners, items, attached, signals, intents, _, _, issuing, slots, found⟩ := openedTask_kept (u := v) (f := flow) (d := e) (σ := scope) (type_ := type_) s
  obtain ⟨records, tokens, batch, _⟩ := K5bArrived.opened_shape (flow := flow) (type_ := type_) gone
  have unowned : ∀ x, x ∉ s.owners.getD (begunTask v flow e scope).id ∅ := fun x inside => by
    have owner := (formed.owners.members _ _).mp inside
    unfold ownerIn at owner
    obtain ⟨entry, found, named⟩ := Option.bind_eq_some_iff.mp owner
    exact absurd named (Kernel.Proofs.Concurrency.ownerless formed gone entry (mem_scopeList.mpr ⟨_, found⟩))
  have none_ : ∀ {o : Occurrence}, o ∈ occurrenceList s.occurrenceMap → o.id ≠ (begunTask v flow e scope).id := fun {o} inside same => by
    obtain ⟨k, found⟩ := mem_occurrenceList.mp inside
    have keyed := formed.distinct.occurrencesKeyed _ _ found
    rw [← keyed, same] at found
    exact absurd (found.symm.trans gone) (by simp)
  refine ⟨found, rfl, rfl, rfl, ⟨s, formed, items, attached, fun item inside => ?_⟩, ?_, by rw [slots]; exact bodiless formed gone, signals.trans run.2.2.2.1, batch.trans run.2.2.1, issuing, unoffered⟩
  · obtain ⟨one, among, same, _⟩ := formed.owned.itemOccurrences item inside
    exact ⟨fun is_ => none_ among (same.trans is_), fun hangs => by
      obtain ⟨host, among, same, _⟩ := formed.owned.attachments item inside _ hangs
      exact none_ among same⟩
  · rw [owners]; exact set_empty _ unowned

theorem token_passes_ (wired : Wired ctx) (through : Through ctx e type_ leave flows) {flow : FlowId} {scope : ScopeOccurrenceId} {source : Option FlowSource} (target : ctx.program.target? flow = some e)
    (unmarked : (ctx.program.element? e).any (·.jobBefore) = false) (unseeded : v ≠ .ofRoot .seed) (unoffered : ∀ s' : State, s'.issuing = v → offerFiring ctx s' = false) (start : ArriveStart ctx v flow scope source s) (unsignalled : s.queuedSignals[v]? = none)
    (sends : ∀ u, Sends ctx leave (begunTask v flow e scope) u) (ran : tokenUnit Registry.hooks ctx v (.flow flow scope source) s = .ok t) :
    Passed v ((queued ctx false flows).map (Token.flow · scope (leaveSource (begunTask v flow e scope)))) s t := by
  have run := start.site.rest.running
  simp only [runningOf, Prod.mk.injEq] at run
  have gone := start.absent (task := e) unseeded
  obtain ⟨scopes, variables, _, owners, items, attached, signals, intents, _, _, issuing, slots, found⟩ := openedTask_kept (u := v) (f := flow) (d := e) (σ := scope) (type_ := type_) s
  obtain ⟨records, tokens, batch, _⟩ := K5bArrived.opened_shape (flow := flow) (type_ := type_) gone
  have fresh := token_fresh_ (e := e) (type_ := type_) unseeded unoffered start
  rw [token_through wired through target unmarked unseeded start.site fresh (sends _)] at ran
  cases ran
  obtain ⟨a, b, c, d, f, g, h, i, r, j, k, l, n⟩ := closing_left (ctx := ctx) (v := v) (o := begunTask v flow e scope) (flows := flows) (.arrive flow) (some e) scope fresh.signals fresh.tokens (openedTask_compact start.site.rest.compact v flow e scope type_) (intents.trans run.2.2.2.2.1)
  have marks : (openedTask v flow e scope type_ s).1.interrupted = s.interrupted ∧ (openedTask v flow e scope type_ s).1.queuedSignals = s.queuedSignals ∧ (openedTask v flow e scope type_ s).1.transitions = s.transitions := by simp [openedTask, beginOccurrence_eq, takeToken_eq]
  refine ⟨a.trans scopes, ?_, c.trans items, d.trans slots, f.trans marks.1, g.trans variables, h.trans (by rw [tokens]), i.trans (marks.2.1.trans (K5bSiblings.erased_none unsignalled).symm), fun w other => (r w other).trans (by rw [marks.2.2]), j, k, l, n.1.trans (by simp [openedTask, beginOccurrence_eq, takeToken_eq]), n.2.trans (by simp [openedTask, beginOccurrence_eq, takeToken_eq])⟩
  rw [b, records]; exact put_erase gone

theorem signal_fresh_ {e : ElementId} {type_ : String} (unseeded : v ≠ .ofRoot .seed) (unoffered : ∀ s' : State, s'.issuing = v → offerFiring ctx s' = false) {scope : ScopeOccurrenceId} (start : BeginStart ctx v e scope s) : Fresh ctx v (made v e scope) (begun e scope type_ (taken v s)) ∧ (begun e scope type_ (taken v s)).scopeMap = s.scopeMap := by
  have formed := start.site.rest.formed
  have run := start.site.rest.running
  simp only [runningOf, Prod.mk.injEq] at run
  have gone : s.occurrenceMap[(made v e scope).id]? = none := K5bBegun.Opened.absent (t := taken v s) unseeded ⟨s, start, rfl⟩
  have shape := K5bBegun.begun_shape (type_ := type_) (task := e) (scope := scope) (t := taken v s) (v := v) rfl rfl gone
  have none_ : ∀ {o : Occurrence}, o ∈ occurrenceList s.occurrenceMap → o.id ≠ (made v e scope).id := fun {o} inside same => by
    obtain ⟨k, found⟩ := mem_occurrenceList.mp inside
    have keyed := formed.distinct.occurrencesKeyed _ _ found
    rw [← keyed, same] at found
    exact absurd (found.symm.trans gone) (by simp)
  have unowned : ∀ x, x ∉ s.owners.getD (made v e scope).id ∅ := fun x inside => by
    have owner := (formed.owners.members _ _).mp inside
    unfold ownerIn at owner
    obtain ⟨entry, found, named⟩ := Option.bind_eq_some_iff.mp owner
    exact absurd named (Kernel.Proofs.Concurrency.ownerless formed gone entry (mem_scopeList.mpr ⟨_, found⟩))
  have facts : (begun e scope type_ (taken v s)).occurrenceMap = s.occurrenceMap.insert (made v e scope).id (made v e scope) ∧ (begun e scope type_ (taken v s)).openItems = s.openItems ∧ (begun e scope type_ (taken v s)).attached = s.attached ∧
      (begun e scope type_ (taken v s)).owners = s.owners ∧ (begun e scope type_ (taken v s)).slots = s.slots ∧ (begun e scope type_ (taken v s)).batchSignals = s.batchSignals ∧ (begun e scope type_ (taken v s)).batchTokens = s.batchTokens ∧
      (begun e scope type_ (taken v s)).issuing = v ∧ (begun e scope type_ (taken v s)).scopeMap = s.scopeMap ∧ (begun e scope type_ (taken v s)).interrupted = s.interrupted ∧ (begun e scope type_ (taken v s)).variables = s.variables ∧
      (begun e scope type_ (taken v s)).queuedTokens = s.queuedTokens ∧ (begun e scope type_ (taken v s)).queuedSignals = s.queuedSignals.erase v ∧ (begun e scope type_ (taken v s)).batchIntents = s.batchIntents ∧ (begun e scope type_ (taken v s)).transitions = s.transitions := by
    rw [shape]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨records, items, attached, owners, slots, signals, batch, issuing, scopes, marks, variables, tokens, queue, intents, past⟩ := facts
  refine ⟨?_, scopes⟩
  refine ⟨by rw [records]; simp, rfl, rfl, rfl, ⟨s, formed, items, attached, fun item inside => ?_⟩, ?_, by rw [slots]; exact bodiless formed gone, signals.trans run.2.2.2.1, batch.trans run.2.2.1, issuing, unoffered⟩
  · obtain ⟨one, among, same, _⟩ := formed.owned.itemOccurrences item inside
    exact ⟨fun is_ => none_ among (same.trans is_), fun hangs => by
      obtain ⟨host, among, same, _⟩ := formed.owned.attachments item inside _ hangs
      exact none_ among same⟩
  · rw [owners]; exact set_empty _ unowned

theorem signal_passes_ (wired : Wired ctx) (through : Through ctx e type_ leave flows) {scope : ScopeOccurrenceId} (unseeded : v ≠ .ofRoot .seed) (unoffered : ∀ s' : State, s'.issuing = v → offerFiring ctx s' = false) (start : BeginStart ctx v e scope s) (untokened : s.queuedTokens[v]? = none) (sends : ∀ u, u.scopeMap = s.scopeMap → Sends ctx leave (made v e scope) u) (ran : act ctx v (.begin (asks e scope)) s = .ok t) :
    Passed v ((queued ctx false flows).map (Token.flow · scope (leaveSource (made v e scope)))) s t := by
  have formed := start.site.rest.formed
  have run := start.site.rest.running
  simp only [runningOf, Prod.mk.injEq] at run
  have gone : s.occurrenceMap[(made v e scope).id]? = none := K5bBegun.Opened.absent (t := taken v s) unseeded ⟨s, start, rfl⟩
  have shape := K5bBegun.begun_shape (type_ := type_) (task := e) (scope := scope) (t := taken v s) (v := v) rfl rfl gone
  have facts : (begun e scope type_ (taken v s)).occurrenceMap = s.occurrenceMap.insert (made v e scope).id (made v e scope) ∧ (begun e scope type_ (taken v s)).openItems = s.openItems ∧ (begun e scope type_ (taken v s)).attached = s.attached ∧
      (begun e scope type_ (taken v s)).owners = s.owners ∧ (begun e scope type_ (taken v s)).slots = s.slots ∧ (begun e scope type_ (taken v s)).batchSignals = s.batchSignals ∧ (begun e scope type_ (taken v s)).batchTokens = s.batchTokens ∧
      (begun e scope type_ (taken v s)).issuing = v ∧ (begun e scope type_ (taken v s)).scopeMap = s.scopeMap ∧ (begun e scope type_ (taken v s)).interrupted = s.interrupted ∧ (begun e scope type_ (taken v s)).variables = s.variables ∧
      (begun e scope type_ (taken v s)).queuedTokens = s.queuedTokens ∧ (begun e scope type_ (taken v s)).queuedSignals = s.queuedSignals.erase v ∧ (begun e scope type_ (taken v s)).batchIntents = s.batchIntents ∧ (begun e scope type_ (taken v s)).transitions = s.transitions := by
    rw [shape]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨records, items, attached, owners, slots, signals, batch, issuing, scopes, marks, variables, tokens, queue, intents, past⟩ := facts
  have fresh := (signal_fresh_ (type_ := type_) unseeded unoffered start).1
  rw [signal_through wired through unseeded start fresh (sends _ scopes)] at ran
  cases ran
  have rest := start.site.rest.compact
  have small : Compact (begun e scope type_ (taken v s)) := beginOccurrence_compact (s := taken v s) ⟨rest.busyCount, rest.calledIn, rest.offerRounds, rest.tokensIn, rest.reachIn, rest.registry⟩ rfl .element type_
  obtain ⟨a, b, c, d, f, g, h, i, r, j, k, l, n⟩ := closing_left (ctx := ctx) (v := v) (o := made v e scope) (flows := flows) (.signal (signalName (.begin (asks e scope)))) none State.root fresh.signals fresh.tokens small (intents.trans run.2.2.2.2.1)
  refine ⟨a.trans scopes, ?_, c.trans items, d.trans slots, f.trans marks, g.trans variables, h.trans (by rw [tokens, K5bSiblings.erased_none untokened]), i.trans queue, fun w other => (r w other).trans (by rw [past]), j, k, l, n.1.trans (by rw [shape]; rfl), n.2.trans (by rw [shape]; rfl)⟩
  rw [b, records]; exact put_erase gone

/-! ## Such a unit, as any beside it sees it -/

theorem placed_tells {names : ElementId → String → Prop} (rest : Rested ctx.program s) (unseeded : v ≠ .ofRoot .seed) (unrun : s.transitions.contains v = false) (stands : scope ∈ s.scopeMap) (seat : ∀ token, s.queuedTokens[v]? = some token → token.busyScope = scope) :
    Tells names ctx.program v ⟨scope, none, false⟩ (K5bLeaves.choosingEffect ⟨scope, e⟩ {}) ⟨fun c => (K5bInner.nestCells v scope s).reads c ∨ c = .token v ∨ c = .scope scope, (K5bInner.nestCells v scope s).writes⟩ s := by
  have formed := rest.formed
  have untabled := untabled_of formed (Kind.idle_of rest) unrun unseeded
  refine { unseeded, unrun, seat, unheld := nofun, waits := fun _ _ no => (nomatch no), calm := ?_,
           writes := fun c written => .inr (.own written), reads := fun c read => .inr ?_, bindings := fun y name stood read => .inr ?_, unscanned := fun p read => ?_ }
  · exact { writes := fun _ no => no, uses := fun _ no => no, ends := fun _ no => no, sole := fun _ no => no.elim, acts := fun _ no => no.elim, homes := stands,
            homed := ⟨_, rfl, rfl⟩, places := fun place same => .inl (by rw [show place = _ from same]), removes := fun _ no => no.elim, rooted := fun _ reaches => by obtain ⟨_, _, _, _, no, _⟩ := reaches; exact no.elim }
  · rcases read with read | rfl | rfl
    · cases read with
      | own owned => exact .own owned
      | placed placed => exact .placed (place := ⟨scope, e⟩) rfl stands placed
    · exact .own .taken
    · exact .placed (place := ⟨scope, e⟩) rfl stands (.scope (List.suffix_refl _))
  · rcases read with read | no | no
    · cases read with
      | own owned => cases owned with | binding _ entered => exact absurd ⟨_, _, _, rfl, entered⟩ (unentered formed untabled stood)
      | placed placed => cases placed
    all_goals cases no
  · rcases read with read | no | no
    · cases read with
      | own owned => cases owned
      | placed placed => cases placed
    · cases no
    · cases no

/-- It adds its tokens, where it runs. -/
theorem passed_adds {tokens : List Token} (passed : Passed v tokens s t) (there : ∀ token ∈ tokens, token.busyScope = scope) : Adds ⟨scope, none, false⟩ s t := by
  obtain ⟨scopes, records, items, slots, _, variables, queue, _, _, compact, quiet, running, _⟩ := passed
  exact { compact, quiet, running, runless := fun none_ => by rw [slots]; exact none_, bound := fun bound => bound.frame scopes variables, items := fun key item found => .inl ⟨item, items ▸ found, rfl⟩, records := fun id o found => .inl ⟨o, records ▸ found⟩,
          scopes := fun y e found => .inl (scopes ▸ found), steady := fun y e found => .inl (scopes ▸ found), held := fun id e found => .inl ⟨e, slots ▸ found⟩, parked := fun id f found => .inl ⟨f, slots ▸ found⟩,
          tokens := fun unit token found => by
            rw [queue] at found
            rcases K5bSolo.inserted_tokens _ found with old | ⟨i, inside, _⟩
            · rw [Std.ExtTreeMap.getElem?_erase] at old
              split at old
              · cases old
              · exact .inl old
            · exact .inr (there token (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp inside)) ▸ Lies.here _)
          retained := fun i r found => .inl ⟨r, slots ▸ found, rfl⟩, bodies := fun id r found => .inl ⟨r, slots ▸ found, rfl⟩ }

/-- What a token's unit starts from: no signal waits under its key. -/
def TokenAt (ctx : Ctx) (v : UnitKey) (flow : FlowId) (scope : ScopeOccurrenceId) (source : Option FlowSource) (u : State) : Prop := ArriveStart ctx v flow scope source u ∧ u.queuedSignals[v]? = none

abbrev passFoot (v : UnitKey) (scope : ScopeOccurrenceId) (s : State) : Foot := K5bInner.nestCells v scope s
abbrev passWide (v : UnitKey) (scope : ScopeOccurrenceId) (s : State) : Foot := ⟨fun c => (K5bInner.nestCells v scope s).reads c ∨ c = .token v ∨ c = .scope scope, (K5bInner.nestCells v scope s).writes⟩

/-- **A token whose element is run through.** Every premise is the program's but that it waits. -/
theorem token_neighbour (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (whole : Whole ctx s) (through : Through ctx e type_ leave flows) (target : ctx.program.target? flow = some e) (unmarked : (ctx.program.element? e).any (·.jobBefore) = false) (quiet : ¬ K5bAccuracy.Terminates ctx e)
    (sends : ∀ u, Sends ctx leave (begunTask v flow e scope) u) (unseeded : v ≠ .ofRoot .seed) (unoffered : ∀ s' : State, s'.issuing = v → offerFiring ctx s' = false) (start : TokenAt ctx v flow scope source s) :
    Neighbour ctx v ⟨scope, none, false⟩ (K5bLeaves.choosingEffect ⟨scope, e⟩ {}) (passFoot v scope s) (passWide v scope s) (tokenUnit Registry.hooks ctx v (.flow flow scope source)) (TokenAt ctx v flow scope source) s := by
  have passes := fun {u y : State} (at_ : TokenAt ctx v flow scope source u) (ran : tokenUnit Registry.hooks ctx v (.flow flow scope source) u = .ok y) => token_passes_ wired through target unmarked unseeded unoffered at_.1 at_.2 sends ran
  have wholes := fun {u y : State} (whole : Whole ctx u) (at_ : TokenAt ctx v flow scope source u) (ran : tokenUnit Registry.hooks ctx v (.flow flow scope source) u = .ok y) =>
    K5bLanes.token_whole wired asked whole at_.1.site.queued target quiet ⟨(passes at_ ran).scopes, (passes at_ ran).variables⟩ ran
  refine { tells := placed_tells start.1.site.rest unseeded start.1.site.unrun (queued_stands start.1.site.rest.formed start.1.site.queued) fun token found => by rw [start.1.site.queued] at found; cases found; rfl
           reads := fun _ => .inl, writes := fun _ => id, runs := ?_, holds := start, seat := nofun, adds := fun t ran => passed_adds (passes start ran) fun token inside => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp inside; rfl
           whole := fun t ran => wholes whole start ran, lasts := fun p t sep waits adds whole' same => ?_ }
  · refine through_held (o := begunTask v flow e scope) (enter := fun u => (openedTask v flow e scope type_ u).1) (((Runs.mk (openedTask_local (start.1.absent unseeded)) (fun _ _ _ e ran => by cases ran) : Runs (TokenAt ctx v flow scope source) (fun s => .ok (openedTask v flow e scope type_ s)) _ s).map (fun _ => ()) fun _ => rfl)) start
      (fun u at_ => ?_) rfl ⟨0, rfl⟩ ⟨1, rfl⟩ fun u at_ => token_through wired through target unmarked unseeded at_.1.site (token_fresh_ unseeded unoffered at_.1) (sends _)
    have fresh := token_fresh_ (e := e) (type_ := type_) unseeded unoffered at_.1
    have run := at_.1.site.rest.running
    simp only [runningOf, Prod.mk.injEq] at run
    obtain ⟨_, _, _, _, _, _, _, intents, _, _, _, _, _⟩ := openedTask_kept (u := v) (f := flow) (d := e) (σ := scope) (type_ := type_) u
    exact ⟨fresh.record, fresh.issuing, fresh.signals, fresh.tokens, intents.trans run.2.2.2.2.1⟩
  · have rest' : Rested ctx.program t := ⟨whole'.mixed.placed.1, adds.compact, adds.quiet, adds.running⟩
    have at_ : TokenAt ctx v flow scope source t := by
      refine ⟨⟨⟨rest', ?_, ?_⟩, whole'.bound, adds.runless start.1.runless⟩, ?_⟩
      · have := same (.token v) (.inr (.inl rfl)) nofun; simp only [Cell.Agree] at this; exact this.trans start.1.site.queued
      · have := same (.transition v) (.inl (.own .transition)) nofun; simp only [Cell.Agree] at this
        exact (Std.ExtTreeMap.contains_eq_isSome_getElem?.trans (this ▸ rfl)).trans (Std.ExtTreeMap.contains_eq_isSome_getElem?.symm.trans start.1.site.unrun)
      · have := same (.signal v) (.inl (.own .taking)) nofun; simp only [Cell.Agree] at this; exact this.trans start.2
    exact ⟨at_, fun y ran => ⟨(wholes whole' at_ ran).mixed.placed.1, (passes at_ ran).compact, (passes at_ ran).quiet, (passes at_ ran).running⟩⟩

/-- What a queued begin's unit starts from. -/
def BeginAt (ctx : Ctx) (v : UnitKey) (e : ElementId) (scope : ScopeOccurrenceId) (u : State) : Prop := BeginStart ctx v e scope u ∧ u.queuedTokens[v]? = none ∧ startsInstance u scope = false

theorem begins_alike {u u' : State} (same : u'.scopeMap[scope]? = u.scopeMap[scope]?) : startsInstance u' scope = startsInstance u scope := by
  unfold startsInstance State.scopeOf?; rw [same]

/-- A queued begin that runs its element through keeps what holds between two stretches. -/
theorem begin_whole (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (whole : Whole ctx s) (queued : s.queuedSignals[v]? = some (.begin (asks e scope))) (untokened : s.queuedTokens[v]? = none) (same : t.scopeMap = s.scopeMap ∧ t.variables = s.variables)
    (ran : act ctx v (.begin (asks e scope)) s = .ok t) : Whole ctx t := by
  obtain ⟨raw, step, rfl⟩ := K5bSignalled.act_steps queued ran
  exact ⟨K5bFired.Mixed.unreport wired (whole.mixed.step wired asked (fun _ _ _ _ found => by rw [untokened] at found; cases found) (.fired step)),
    K5bGeneral.unreported_calls (K5bGeneral.calls_mixed ⟨whole.mixed.placed.1, whole.calls⟩ whole.mixed.between (.fired step)), whole.references, whole.apart, whole.bound.frame same.1 same.2⟩

/-- **A queued begin whose element is run through.** -/
theorem begin_neighbour (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (whole : Whole ctx s) (through : Through ctx e type_ leave flows)
    (sends : ∀ u, startsInstance u scope = false → Sends ctx leave (made v e scope) u) (unseeded : v ≠ .ofRoot .seed) (unoffered : ∀ s' : State, s'.issuing = v → offerFiring ctx s' = false) (start : BeginAt ctx v e scope s) :
    Neighbour ctx v ⟨scope, none, false⟩ (K5bLeaves.choosingEffect ⟨scope, e⟩ {}) (passFoot v scope s) (passWide v scope s) (act ctx v (.begin (asks e scope))) (BeginAt ctx v e scope) s := by
  have sends_ := fun {u : State} (at_ : BeginAt ctx v e scope u) (y : State) (same : y.scopeMap = u.scopeMap) => sends y ((begins_alike (by rw [same])).trans at_.2.2)
  have passes := fun {u y : State} (at_ : BeginAt ctx v e scope u) (ran : act ctx v (.begin (asks e scope)) u = .ok y) => signal_passes_ wired through unseeded unoffered at_.1 at_.2.1 (sends_ at_) ran
  have wholes := fun {u y : State} (whole : Whole ctx u) (at_ : BeginAt ctx v e scope u) (ran : act ctx v (.begin (asks e scope)) u = .ok y) =>
    begin_whole wired asked whole at_.1.site.queued at_.2.1 ⟨(passes at_ ran).scopes, (passes at_ ran).variables⟩ ran
  refine { tells := placed_tells start.1.site.rest unseeded start.1.site.unrun start.1.stands fun token found => by rw [start.2.1] at found; cases found
           reads := fun _ => .inl, writes := fun _ => id, runs := ?_, holds := start, seat := nofun, adds := fun t ran => passed_adds (passes start ran) fun token inside => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp inside; rfl
           whole := fun t ran => wholes whole start ran, lasts := fun p t sep waits adds whole' same => ?_ }
  · have enters : Runs (BeginAt ctx v e scope) (fun u => .ok (begun e scope type_ (taken v u), ())) (passFoot v scope s) s := by
      refine Runs.relabel (g := andThen (fun u => .ok (taken v u, ())) fun _ u => .ok (begun e scope type_ u, ())) (Runs.next (Then := K5bBegun.Opened ctx v e scope) K5bInner.nest_covers
        (((K5bSignalled.taken_runs start.1.site.rest.running).on start (fun u at_ => at_.1.site.rest.running) fun _ _ => rfl).widen (fun _ rim => .own rim.owns) (fun _ rim => rim.owns) K5bInner.nest_covers) start (fun t _ ran => ?_)
        fun u t _ at_ _ ran => by cases ran; exact ⟨u, at_.1, rfl⟩) start fun u _ => ⟨_root_.id, rfl⟩
      cases ran
      refine (K5bBegun.begun_local (type_ := type_) unseeded ⟨s, start.1, rfl⟩).widen (fun c read => ?_) (fun _ => id) K5bInner.nest_covers
      cases read with
      | own owned => exact .own owned
      | placed placed => exact .placed (placed.congr (s := s) (t := taken v s) rfl fun _ _ _ _ _ _ found => found)
    refine through_held (o := made v e scope) enters start (fun u at_ => ?_) rfl ⟨0, rfl⟩ ⟨1, rfl⟩ fun u at_ => signal_through wired through unseeded at_.1 (signal_fresh_ unseeded unoffered at_.1).1 (sends_ at_ _ (signal_fresh_ unseeded unoffered at_.1).2)
    have fresh := (signal_fresh_ (e := e) (type_ := type_) unseeded unoffered at_.1).1
    have run := at_.1.site.rest.running
    simp only [runningOf, Prod.mk.injEq] at run
    have gone := K5bBegun.Opened.absent (t := taken v u) unseeded ⟨u, at_.1, rfl⟩
    exact ⟨fresh.record, fresh.issuing, fresh.signals, fresh.tokens, by rw [K5bBegun.begun_shape rfl rfl gone]; exact run.2.2.2.2.1⟩
  · have rest' : Rested ctx.program t := ⟨whole'.mixed.placed.1, adds.compact, adds.quiet, adds.running⟩
    have seat := same (.scope scope) (.inr (.inr rfl)) nofun
    simp only [Cell.Agree] at seat
    have at_ : BeginAt ctx v e scope t := by
      refine ⟨⟨⟨rest', ?_, ?_⟩, ?_, whole'.bound, adds.runless start.1.runless⟩, ?_, (begins_alike seat).trans start.2.2⟩
      · have := same (.signal v) (.inl (.own .taking)) nofun; simp only [Cell.Agree] at this; exact this.trans start.1.site.queued
      · have := same (.transition v) (.inl (.own .transition)) nofun; simp only [Cell.Agree] at this
        exact (Std.ExtTreeMap.contains_eq_isSome_getElem?.trans (this ▸ rfl)).trans (Std.ExtTreeMap.contains_eq_isSome_getElem?.symm.trans start.1.site.unrun)
      · exact Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (seat ▸ Std.ExtTreeMap.mem_iff_isSome_getElem?.mp start.1.stands)
      · have := same (.token v) (.inr (.inl rfl)) nofun; simp only [Cell.Agree] at this; exact this.trans start.2.1
    exact ⟨at_, fun y ran => ⟨(wholes whole' at_ ran).mixed.placed.1, (passes at_ ran).compact, (passes at_ ran).quiet, (passes at_ ran).running⟩⟩

end K5bClosers

#print axioms K5bClosers.token_neighbour
#print axioms K5bClosers.begin_neighbour
