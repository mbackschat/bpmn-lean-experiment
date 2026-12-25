module

public import Std.Data.ExtTreeMap.Lemmas
public import Throughs
public import Kinds
public import Batch
import all Throughs
import all Closers
import all Crossing
import all Arrived
import all Begun
import all Begins
import all Solo
import all Inner
import all Kinds
import all Batch
import all Siblings
import all Offered
import all EqualCompact
import all EqualBegin
import all EqualTask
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

/-! # Spike (K5b, third pilot): what a unit that runs through leaves -/

@[expose] public section

namespace K5bThroughs

open Kernel Kernel.Step Kernel.Feature.Flow Kernel.Proofs.Concurrency.Equal K5bOffered K5bUnit
open Kernel.Laws.State hiding ordered HangsOn Fired
open K5bTallied (closing)
open K5bAccuracy (Wired)
open K5bArrived (ArriveStart)
open K5bBegun (asks made begun BeginStart)
open K5bSignalled (act taken)

local instance waitsPassages : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t u : State} {v : UnitKey} {e : ElementId} {type_ : String} {leave : Leave} {flows : List FlowId} {o : Occurrence}

/-- The tokens it queues, under its own key. -/
abbrev queuing (v : UnitKey) (tokens : List Token) (m : TreeMap UnitKey Token compare) : TreeMap UnitKey Token compare :=
  tokens.zipIdx.foldl (fun queued (token, index) => queued.insert (v.tokenUnit index) token) m

/-- **What the unit leaves**: all as it was, but its own token and signal taken and its tokens queued. -/
structure Passed (v : UnitKey) (tokens : List Token) (s t : State) : Prop where
  scopes : t.scopeMap = s.scopeMap
  records : t.occurrenceMap = s.occurrenceMap
  items : t.openItems = s.openItems
  slots : t.slots = s.slots
  marks : t.interrupted = s.interrupted
  variables : t.variables = s.variables
  tokens : t.queuedTokens = queuing v tokens (s.queuedTokens.erase v)
  signals : t.queuedSignals = s.queuedSignals.erase v
  ran : ∀ w : UnitKey, w ≠ v → t.transitions[w]? = s.transitions[w]?
  compact : Compact t
  quiet : t.reporting = []
  running : runningOf t = (.ofRoot .seed, 0, [], [], [], [], {})
  durable : t.transients = s.transients ∧ t.status = s.status

theorem closing_left (cause : Cause) (element : Option ElementId) (owner : ScopeOccurrenceId) (signals : u.batchSignals = []) (tokens : u.batchTokens = []) (compact : Compact u) (intents : u.batchIntents = []) :
    let t := K5bTallied.closing v cause element owner (left ctx o flows u)
    t.scopeMap = u.scopeMap ∧ t.occurrenceMap = u.occurrenceMap.erase o.id ∧ t.openItems = u.openItems ∧ t.slots = u.slots ∧ t.interrupted = u.interrupted ∧ t.variables = u.variables ∧
      t.queuedTokens = queuing v ((queued ctx false flows).map (Token.flow · o.scope (leaveSource o))) u.queuedTokens ∧ t.queuedSignals = u.queuedSignals ∧ (∀ w : UnitKey, w ≠ v → t.transitions[w]? = u.transitions[w]?) ∧ Compact t ∧ t.reporting = [] ∧ runningOf t = (.ofRoot .seed, 0, [], [], [], [], {}) ∧ t.transients = u.transients ∧ t.status = u.status := by
  have ends := queueBatch_compact (journalDraft_compact (recordEnd_compact (emit_compact (withoutRecord_compact compact o.id) (queued ctx false flows) o.scope (leaveSource o)) (key u o) .completed) v cause element owner) v fun _ => none
  have small : Compact (K5bTallied.closing v cause element owner (left ctx o flows u)) := ⟨ends.busyCount, ends.calledIn, ends.offerRounds, ends.tokensIn, ends.reachIn, ends.registry⟩
  unfold K5bTallied.closing left at small ⊢
  simp only [queueBatch_grouped_eq, Laws.Step.journalDraft_eq, recordEnd_eq, emit_eq, withoutRecord_eq, tokens, signals, List.nil_append] at small ⊢
  exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, rfl, fun w other => by rw [Std.ExtTreeMap.getElem?_insert, ite_eq_right (fun same => other (Std.LawfulEqCmp.eq_of_compare same).symm)], small, trivial, by simp [runningOf, intents], trivial, trivial⟩

theorem set_empty (m : TreeMap ScopeOccurrenceId Unit compare) (none_ : ∀ x, x ∉ m) : m = ∅ := Std.ExtTreeMap.eq_empty_iff_forall_not_mem.mpr none_

/-- An occurrence begun where none of its key stood and gone again. -/
theorem put_erase {m : TreeMap OccurrenceId Occurrence compare} {id : OccurrenceId} (absent : m[id]? = none) : (m.insert id o).erase id = m := Std.ExtTreeMap.ext_getElem? fun k => by
  rw [Std.ExtTreeMap.getElem?_erase, Std.ExtTreeMap.getElem?_insert]
  split
  · rename_i same; rw [← Std.LawfulEqCmp.eq_of_compare same, absent]
  · rfl

/-- What an occurrence a token began is, before its completion. -/
theorem token_fresh {e : ElementId} {type_ : String} (unseeded : v ≠ .ofRoot .seed) (unoffered : ∀ s' : State, s'.issuing = v → offerFiring ctx s' = false) {flow : FlowId} {scope : ScopeOccurrenceId} {source : Option FlowSource} (start : ArriveStart ctx v flow scope source s)
    (unlooped : s.slots.multiInstanceMap = ∅) : Fresh ctx v (begunTask v flow e scope) (openedTask v flow e scope type_ s).1 := by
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
  refine ⟨found, rfl, rfl, rfl, ⟨s, formed, items, attached, fun item inside => ?_⟩, ?_, by rw [slots, unlooped]; simp, signals.trans run.2.2.2.1, batch.trans run.2.2.1, issuing, unoffered⟩
  · obtain ⟨one, among, same, _⟩ := formed.owned.itemOccurrences item inside
    exact ⟨fun is_ => none_ among (same.trans is_), fun hangs => by
      obtain ⟨host, among, same, _⟩ := formed.owned.attachments item inside _ hangs
      exact none_ among same⟩
  · rw [owners]; exact set_empty _ unowned

/-- **Reached by a token.** -/
theorem token_passes (wired : Wired ctx) (through : Through ctx e type_ leave flows) {flow : FlowId} {scope : ScopeOccurrenceId} {source : Option FlowSource} (target : ctx.program.target? flow = some e)
    (unmarked : (ctx.program.element? e).any (·.jobBefore) = false) (unseeded : v ≠ .ofRoot .seed) (unoffered : ∀ s' : State, s'.issuing = v → offerFiring ctx s' = false) (start : ArriveStart ctx v flow scope source s)
    (unlooped : s.slots.multiInstanceMap = ∅) (unsignalled : s.queuedSignals[v]? = none)
    (sends : ∀ u, Sends ctx leave (begunTask v flow e scope) u) (ran : tokenUnit Registry.hooks ctx v (.flow flow scope source) s = .ok t) :
    Passed v ((queued ctx false flows).map (Token.flow · scope (leaveSource (begunTask v flow e scope)))) s t := by
  have run := start.site.rest.running
  simp only [runningOf, Prod.mk.injEq] at run
  have gone := start.absent (task := e) unseeded
  obtain ⟨scopes, variables, _, owners, items, attached, signals, intents, _, _, issuing, slots, found⟩ := openedTask_kept (u := v) (f := flow) (d := e) (σ := scope) (type_ := type_) s
  obtain ⟨records, tokens, batch, _⟩ := K5bArrived.opened_shape (flow := flow) (type_ := type_) gone
  have fresh := token_fresh (e := e) (type_ := type_) unseeded unoffered start unlooped
  rw [token_through wired through target unmarked unseeded start.site fresh (sends _)] at ran
  cases ran
  obtain ⟨a, b, c, d, f, g, h, i, r, j, k, l, n⟩ := closing_left (ctx := ctx) (v := v) (o := begunTask v flow e scope) (flows := flows) (.arrive flow) (some e) scope fresh.signals fresh.tokens (openedTask_compact start.site.rest.compact v flow e scope type_) (intents.trans run.2.2.2.2.1)
  have marks : (openedTask v flow e scope type_ s).1.interrupted = s.interrupted ∧ (openedTask v flow e scope type_ s).1.queuedSignals = s.queuedSignals ∧ (openedTask v flow e scope type_ s).1.transitions = s.transitions := by simp [openedTask, beginOccurrence_eq, takeToken_eq]
  refine ⟨a.trans scopes, ?_, c.trans items, d.trans slots, f.trans marks.1, g.trans variables, h.trans (by rw [tokens]), i.trans (marks.2.1.trans (K5bSiblings.erased_none unsignalled).symm), fun w other => (r w other).trans (by rw [marks.2.2]), j, k, l, n.1.trans (by simp [openedTask, beginOccurrence_eq, takeToken_eq]), n.2.trans (by simp [openedTask, beginOccurrence_eq, takeToken_eq])⟩
  rw [b, records]; exact put_erase gone

/-- **The unit succeeds.** -/
theorem token_runs (wired : Wired ctx) (through : Through ctx e type_ leave flows) {flow : FlowId} {scope : ScopeOccurrenceId} {source : Option FlowSource} (target : ctx.program.target? flow = some e)
    (unmarked : (ctx.program.element? e).any (·.jobBefore) = false) (unseeded : v ≠ .ofRoot .seed) (unoffered : ∀ s' : State, s'.issuing = v → offerFiring ctx s' = false) (start : ArriveStart ctx v flow scope source s)
    (unlooped : s.slots.multiInstanceMap = ∅) (sends : ∀ u, Sends ctx leave (begunTask v flow e scope) u) : ∃ t, tokenUnit Registry.hooks ctx v (.flow flow scope source) s = .ok t :=
  ⟨_, token_through wired through target unmarked unseeded start.site (token_fresh unseeded unoffered start unlooped) (sends _)⟩

/-- **Reached by a queued begin.** -/
theorem signal_passes (wired : Wired ctx) (through : Through ctx e type_ leave flows) {scope : ScopeOccurrenceId} (unseeded : v ≠ .ofRoot .seed) (unoffered : ∀ s' : State, s'.issuing = v → offerFiring ctx s' = false) (start : BeginStart ctx v e scope s)
    (unlooped : s.slots.multiInstanceMap = ∅) (untokened : s.queuedTokens[v]? = none) (sends : ∀ u, u.scopeMap = s.scopeMap → Sends ctx leave (made v e scope) u) (ran : act ctx v (.begin (asks e scope)) s = .ok t) :
    Passed v ((queued ctx false flows).map (Token.flow · scope (leaveSource (made v e scope)))) s t := by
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
  have fresh : Fresh ctx v (made v e scope) (begun e scope type_ (taken v s)) := by
    refine ⟨by rw [records]; simp, rfl, rfl, rfl, ⟨s, formed, items, attached, fun item inside => ?_⟩, ?_, by rw [slots, unlooped]; simp, signals.trans run.2.2.2.1, batch.trans run.2.2.1, issuing, unoffered⟩
    · obtain ⟨one, among, same, _⟩ := formed.owned.itemOccurrences item inside
      exact ⟨fun is_ => none_ among (same.trans is_), fun hangs => by
        obtain ⟨host, among, same, _⟩ := formed.owned.attachments item inside _ hangs
        exact none_ among same⟩
    · rw [owners]; exact set_empty _ unowned
  rw [signal_through wired through unseeded start fresh (sends _ scopes)] at ran
  cases ran
  have rest := start.site.rest.compact
  have small : Compact (begun e scope type_ (taken v s)) := beginOccurrence_compact (s := taken v s) ⟨rest.busyCount, rest.calledIn, rest.offerRounds, rest.tokensIn, rest.reachIn, rest.registry⟩ rfl .element type_
  obtain ⟨a, b, c, d, f, g, h, i, r, j, k, l, n⟩ := closing_left (ctx := ctx) (v := v) (o := made v e scope) (flows := flows) (.signal (signalName (.begin (asks e scope)))) none State.root fresh.signals fresh.tokens small (intents.trans run.2.2.2.2.1)
  refine ⟨a.trans scopes, ?_, c.trans items, d.trans slots, f.trans marks, g.trans variables, h.trans (by rw [tokens, K5bSiblings.erased_none untokened]), i.trans queue, fun w other => (r w other).trans (by rw [past]), j, k, l, n.1.trans (by rw [shape]; rfl), n.2.trans (by rw [shape]; rfl)⟩
  rw [b, records]; exact put_erase gone

/-- What an occurrence a queued begin began is, before its completion. -/
theorem signal_fresh {e : ElementId} {type_ : String} (unseeded : v ≠ .ofRoot .seed) (unoffered : ∀ s' : State, s'.issuing = v → offerFiring ctx s' = false) {scope : ScopeOccurrenceId} (start : BeginStart ctx v e scope s)
    (unlooped : s.slots.multiInstanceMap = ∅) : Fresh ctx v (made v e scope) (begun e scope type_ (taken v s)) ∧ (begun e scope type_ (taken v s)).scopeMap = s.scopeMap := by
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
  refine ⟨by rw [records]; simp, rfl, rfl, rfl, ⟨s, formed, items, attached, fun item inside => ?_⟩, ?_, by rw [slots, unlooped]; simp, signals.trans run.2.2.2.1, batch.trans run.2.2.1, issuing, unoffered⟩
  · obtain ⟨one, among, same, _⟩ := formed.owned.itemOccurrences item inside
    exact ⟨fun is_ => none_ among (same.trans is_), fun hangs => by
      obtain ⟨host, among, same, _⟩ := formed.owned.attachments item inside _ hangs
      exact none_ among same⟩
  · rw [owners]; exact set_empty _ unowned

/-- **The unit succeeds.** -/
theorem signal_runs (wired : Wired ctx) (through : Through ctx e type_ leave flows) {scope : ScopeOccurrenceId} (unseeded : v ≠ .ofRoot .seed) (unoffered : ∀ s' : State, s'.issuing = v → offerFiring ctx s' = false) (start : BeginStart ctx v e scope s)
    (unlooped : s.slots.multiInstanceMap = ∅) (sends : ∀ u, u.scopeMap = s.scopeMap → Sends ctx leave (made v e scope) u) : ∃ t, act ctx v (.begin (asks e scope)) s = .ok t :=
  have fresh := signal_fresh (type_ := type_) unseeded unoffered start unlooped
  ⟨_, signal_through wired through unseeded start fresh.1 (sends _ fresh.2)⟩

end K5bThroughs
