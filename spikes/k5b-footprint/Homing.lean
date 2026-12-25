module

public import Meeting
public import Closes
public import Paths
public import Mingling
public import Passers
import all Mingling
import all Passers
import all Neighbours
import all Mixing
import all EqualLeave
import all EqualEffect
import all Tended
import all Broods
import all Meeting
import all Paths
import all Closes
import all Queued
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
import all Accounts
import all Fork
import all Alone
import all Twins
import all Ties
import all Exchange
import all Growing
import all Due
import all Heirs
import all Tells
import all Bared
import all Arrived
import all Begun
import all Strands
import all Kernel.State.ParkedOrder
import all Kernel.Laws.State
import all Kernel.Step.Order
import all Kernel.Step.Offer

/-!
# Spike (K5b, eleventh pilot): an idle Sub-Process's completion leaves a state of a path

What `Tying.Remains.steps` had no proof of. The completion takes its scope occurrence, that one's host and nothing else, and queues its tokens where the
host stood. So the state's facts are kept (`Flat.homes`) and the lineage goes on (`Lined.homes`): the idle item hands its lineage to the tokens, or where
there are none to the scope occurrence it leaves idle. One fact more is carried, `Seated`: an entered Sub-Process stands at its parent's level.
-/

@[expose] public section

namespace K5bLanes

open Kernel Kernel.Step Kernel.Laws.Step Kernel.Proofs.Concurrency Kernel.Proofs.Concurrency.Equal
open Kernel.Laws.State hiding ordered HangsOn Fired
open Kernel.Laws.Flow (Shared Targets Continuing Handler)
open Kernel.Proofs.Concurrency.Paired (Item Lineage)
open K5bGeneral K5bClosers
open K5bThroughs (queuing)
open K5bTallied (tally Less)
open K5bAccuracy (Wired)
open Kernel.Feature.Flow (queued leaveSource)

local instance waitsHoming : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {R : ElementId → Prop} {s t : State} {v w : UnitKey} {x : ScopeOccurrenceId} {entry : ScopeOccurrence} {o : Occurrence} {header : Header} {payload : ScopePayload} {type_ : String}
  {writes : List (String × Value)} {flows : List FlowId} {tokens : List Token}

/-- What stands under a unit's own token keys after it queued. -/
theorem queuing_at {tokens : List Token} {m : TreeMap UnitKey Token compare} {i : Nat} (none_ : m[v.tokenUnit i]? = none) : (queuing v tokens m)[v.tokenUnit i]? = tokens[i]? := by
  suffices h : ∀ (tokens : List Token) (k : Nat) (m : TreeMap UnitKey Token compare), ((tokens.zipIdx k).foldl (fun queued (token, index) => queued.insert (v.tokenUnit index) token) m)[v.tokenUnit i]? = if i < k then m[v.tokenUnit i]? else (tokens[i - k]?).or m[v.tokenUnit i]? by
    have := h tokens 0 m
    simp only [Nat.not_lt_zero, ite_false, Nat.sub_zero, none_, Option.or_none] at this
    exact this
  intro tokens
  induction tokens with
  | nil => intro k m; simp
  | cons token rest ih =>
    intro k m
    simp only [List.zipIdx_cons, List.foldl_cons]
    rw [ih, Std.ExtTreeMap.getElem?_insert]
    by_cases before : i < k
    · have other : ¬ compare (v.tokenUnit k) (v.tokenUnit i) = .eq := fun same => by have := (UnitKey.tokenUnit_inj.mp (Std.LawfulEqCmp.eq_of_compare same)).2; omega
      simp [before, Nat.lt_succ_of_lt before, other]
    · by_cases same : i = k
      · subst same; simp
      · have other : ¬ compare (v.tokenUnit k) (v.tokenUnit i) = .eq := fun is_ => by have := (UnitKey.tokenUnit_inj.mp (Std.LawfulEqCmp.eq_of_compare is_)).2; omega
        have later : ¬ i < k + 1 := by omega
        have step : i - k = (i - (k + 1)) + 1 := by omega
        simp [before, later, other, step]

/-- **What the completion leaves**, cell by cell. -/
structure Homed (v : UnitKey) (x : ScopeOccurrenceId) (o : Occurrence) (tokens : List Token) (s t : State) : Prop where
  scopes : ∀ y, y ≠ x → t.scopeMap[y]? = s.scopeMap[y]?
  ended : t.scopeMap[x]? = none
  records : ∀ id, id ≠ o.id → t.occurrenceMap[id]? = s.occurrenceMap[id]?
  gone : t.occurrenceMap[o.id]? = none
  items : ∀ key : ItemKey, t.openItems[key]? = s.openItems[key]?
  marks : ∀ y : ScopeOccurrenceId, t.interrupted[y]? = none ∨ t.interrupted[y]? = s.interrupted[y]?
  queue : ∀ key : UnitKey, (∀ i, key ≠ v.tokenUnit i) → t.queuedTokens[key]? = s.queuedTokens[key]?
  born : ∀ i, s.queuedTokens[v.tokenUnit i]? = none → t.queuedTokens[v.tokenUnit i]? = tokens[i]?
  signals : t.queuedSignals = s.queuedSignals
  ran : ∀ w : UnitKey, w ≠ v → t.transitions[w]? = s.transitions[w]?
  status : t.status = s.status
  left : Left o s t

/-- The cells asked of here that the completion does not write. -/
def Spared (v : UnitKey) (x : ScopeOccurrenceId) (o : Occurrence) : Cell → Prop
  | .scope y => y ≠ x
  | .record id => id ≠ o.id
  | .item _ => True
  | .interrupted y => y ≠ x
  | .token key => ∀ i, key ≠ v.tokenUnit i
  | .transition w => w ≠ v
  | _ => False

theorem closer_unwrites {c : Cell} (spared : Spared v x o c) : ¬ (closerCells v o x writes s).writes c := by
  rintro (mine | written)
  · cases mine with
    | brim brim =>
      cases brim with
      | rim rim => cases rim <;> first | exact spared rfl | exact spared.elim
      | token i => exact spared i rfl
    | inner kept => cases kept <;> first | exact spared rfl | exact spared.elim
    | record => exact spared rfl
    | _ => exact spared.elim
  · cases written <;> exact spared.elim

theorem closer_homes (wired : Wired ctx) (model : Model ctx o header payload type_ writes flows) (closes : Closes ctx v x entry o s) (ran : tally ctx v x entry s = .ok t) :
    Homed v x o ((queued ctx false flows).map (Token.flow · o.scope (leaveSource o))) s t := by
  have silent := closer_silent wired model closes ran
  have left := closer_left wired model closes ran
  obtain ⟨_, _, kept⟩ := (closer_held wired model closes).located s ⟨closes, rfl⟩ (fun c _ => .refl c s) t () (lift_ok.mpr ran)
  have still := fun {c : Cell} (unwritten : ¬ (closerCells v o x writes s).writes c) => ((kept c).2 unwritten).1
  obtain ⟨m, made, rfl⟩ := closer_leaves wired model closes ran
  have dry : Dry v x o s m := Wet.dry (ctx := ctx) (entry := entry) (writes := writes) (ref := key s o) ⟨s, ⟨closes, rfl⟩, made⟩
  have tokens := (dry.quieted ctx.positionLe).tokens
  have lessM : Less s m := by obtain ⟨_, _, _, rfl⟩ := (wrote_penned made).same; have at_ := K5bTallied.begins_less (v := v) (s := s); exact ⟨at_.1, at_.2, at_.3, at_.4, at_.5, at_.6, at_.7, at_.8, at_.9⟩
  have less := (lessM.trans (K5bTallied.without_less m o.id)).trans (K5bTallied.leave_less (le := ctx.positionLe) (m.withoutRecord o.id) x)
  have after := K5bTallied.leave_less (le := ctx.positionLe) (m.withoutRecord o.id) x
  obtain ⟨⟨scopes, records, _, _, _⟩, _⟩ := finishes_same (ctx := ctx) (v := v) (x := x) (entry := entry) (o := o) (flows := flows) (ref := key s o) _ tokens
  have gone : ((m.withoutRecord o.id).leaveScope ctx.positionLe x).occurrenceMap[o.id]? = none := by
    cases found : ((m.withoutRecord o.id).leaveScope ctx.positionLe x).occurrenceMap[o.id]? with
    | none => rfl
    | some r => have := after.records _ _ found; rw [withoutRecord_eq] at this; simp at this
  have ended : ((m.withoutRecord o.id).leaveScope ctx.positionLe x).scopeMap[x]? = none := by rw [leave_erased]; simp [erased]
  have marks : ∀ y : ScopeOccurrenceId, y = x → (closed ctx v x entry o flows (key s o) m).interrupted[y]? = none := fun y same => by
    subst same
    have : (closed ctx v y entry o flows (key s o) m).interrupted = ((m.withoutRecord o.id).leaveScope ctx.positionLe y).interrupted := by
      unfold closed finishes; simp only [K5bTallied.closing, queueBatch_grouped_eq, Laws.Step.journalDraft_eq, recordEnd_eq, emit_eq]
    rw [this, leave_erased]; simp [erased]
  have queue : (closed ctx v x entry o flows (key s o) m).queuedTokens = queuing v ((queued ctx false flows).map (Token.flow · o.scope (leaveSource o))) ((m.withoutRecord o.id).leaveScope ctx.positionLe x).queuedTokens := by
    unfold closed finishes; simp only [K5bTallied.closing, queueBatch_grouped_eq, Laws.Step.journalDraft_eq, recordEnd_eq, emit_eq, tokens, List.nil_append]
  refine ⟨fun y other => ?_, scopes ▸ ended, fun id other => ?_, records ▸ gone, fun key => ?_, fun y => ?_, fun key other => ?_, fun i fresh => ?_, silent.1, fun w other => ?_, silent.2, left⟩
  · exact still (c := .scope y) (closer_unwrites other)
  · exact still (c := .record id) (closer_unwrites other)
  · exact still (c := .item key) (closer_unwrites trivial)
  · by_cases same : y = x
    · exact .inl (marks y same)
    · exact .inr (still (c := .interrupted y) (closer_unwrites same))
  · exact still (c := .token key) (closer_unwrites other)
  · have none_ : ((m.withoutRecord o.id).leaveScope ctx.positionLe x).queuedTokens[v.tokenUnit i]? = none := by
      cases found : ((m.withoutRecord o.id).leaveScope ctx.positionLe x).queuedTokens[v.tokenUnit i]? with
      | none => rfl
      | some token => have := less.tokens _ _ found; rw [fresh] at this; cases this
    rw [queue]
    exact queuing_at none_
  · exact still (c := .transition w) (closer_unwrites other)

/-! ## The level a Sub-Process stands at -/

/-- **An entered Sub-Process stands at its parent's level**: where its host lies in no process root, the scope occurrence around it is of the element's own parent. -/
def Seated (program : Program) (s : State) : Prop :=
  ∀ (x : ScopeOccurrenceId) entry (o : Occurrence) element outer, s.scopeMap[x]? = some entry → entry.occurrence = some o.id → s.occurrenceMap[o.id]? = some o → program.element? o.element = some element →
    o.scope ≠ State.root → s.scopeMap[o.scope]? = some outer → element.header.parent = outer.element

theorem Homed.stood (homed : Homed v x o tokens s t) {y : ScopeOccurrenceId} {e : ScopeOccurrence} (found : t.scopeMap[y]? = some e) : y ≠ x ∧ s.scopeMap[y]? = some e := by
  have other : y ≠ x := fun same => by rw [same, homed.ended] at found; cases found
  exact ⟨other, (homed.scopes y other).symm.trans found⟩

theorem Homed.recorded (homed : Homed v x o tokens s t) {id : OccurrenceId} {r : Occurrence} (found : t.occurrenceMap[id]? = some r) : id ≠ o.id ∧ s.occurrenceMap[id]? = some r := by
  have other : id ≠ o.id := fun same => by rw [same, homed.gone] at found; cases found
  exact ⟨other, (homed.records id other).symm.trans found⟩

/-- **The completion keeps it.** -/
theorem Seated.homes {program : Program} (seated : Seated program s) (homed : Homed v x o tokens s t) : Seated program t := fun y e r element outer found owns record declared rootless around =>
  seated y e r element outer (homed.stood found).2 owns (homed.recorded record).2 declared rootless (homed.stood around).2

/-- A unit that leaves the scope occurrences and the records as they are keeps it. -/
theorem Seated.still {program : Program} (seated : Seated program s) (scopes : t.scopeMap = s.scopeMap) (records : t.occurrenceMap = s.occurrenceMap) : Seated program t := by
  unfold Seated; rw [scopes, records]; exact seated

/-- **Entering one keeps it**: the token waits at the level its scope occurrence opened (`Flat.level`). -/
theorem Seated.nests {scope : ScopeOccurrenceId} {sub start : ElementId} {host : Occurrence} (seated : Seated ctx.program s) (formed : WellFormed ctx.program s) (nested : Nested v scope sub start host entry s t) (at_ : host.scope = scope)
    (level : ∀ element outer, ctx.program.element? sub = some element → s.scopeMap[scope]? = some outer → scope ≠ State.root → element.header.parent = outer.element) : Seated ctx.program t := by
  intro y e r element outer found owns record declared rootless around
  have new : ∀ {z : ScopeOccurrenceId} {e}, t.scopeMap[z]? = some e → (z = scope.child sub (.fresh v 2) ∧ e = entry) ∨ s.scopeMap[z]? = some e := fun {z e} found => by
    rw [nested.scopes, Std.ExtTreeMap.getElem?_insert] at found
    split at found
    · rename_i same; cases found; exact .inl ⟨(Std.LawfulEqCmp.eq_of_compare same).symm, rfl⟩
    · exact .inr found
  have strict : ∀ {z : ScopeOccurrenceId}, z ≠ z.child sub (.fresh v 2) := fun {z} same => by have := congrArg (·.segments.length) same; simp at this
  rcases new found with ⟨rfl, rfl⟩ | old
  · obtain rfl : r = host := by
      have named := nested.owns; rw [owns] at named
      rw [Option.some.inj named, nested.records, Std.ExtTreeMap.getElem?_insert_self] at record; exact (Option.some.inj record).symm
    rw [nested.host_.1] at declared
    subst at_
    rcases new around with ⟨same, _⟩ | was
    · exact (strict same).elim
    · exact level element outer declared was rootless
  · -- an old one: its host's record is old, and so is what stands around it
    have parent := owned_parent formed old owns
    have host_ : s.occurrenceMap[r.id]? = some r := by
      rw [nested.records, Std.ExtTreeMap.getElem?_insert] at record
      split at record
      · rename_i same
        obtain ⟨one, among, is_, _⟩ := formed.owned.scopeOwners e (mem_scopeList.mpr ⟨_, old⟩) _ owns
        obtain ⟨k, there⟩ := mem_occurrenceList.mp among
        have keyed := formed.distinct.occurrencesKeyed _ _ there
        rw [← keyed, is_, ← Std.LawfulEqCmp.eq_of_compare same, nested.unhosted] at there; cases there
      · exact record
    rcases new around with ⟨same, _⟩ | was
    · obtain ⟨e', inside, named⟩ := List.mem_map.mp (formed.owned.occurrenceScopes _ (mem_occurrenceList.mpr ⟨_, host_⟩))
      obtain ⟨k, there⟩ := mem_scopeList.mp inside
      rw [← formed.distinct.scopesKeyed _ _ there, named, same, nested.unentered] at there; cases there
    · exact seated y e r element outer old owns host_ declared rootless was

/-! ## The state's facts -/

/-- **The state's facts are kept** by a completion, whose Sub-Process is run past as any element is (`Passing`). -/
theorem Flat.homes (flat : Flat ctx R s) (seated : Seated ctx.program s) {element : Element} (passing : Passing ctx R o.element element flows) {source : Option FlowSource} (whole : Whole ctx t) (rest : Rested ctx.program t) (pends : Pends ctx v x entry o s)
    (homed : Homed v x o (flows.map (Token.flow · o.scope source)) s t) (fresh : ∀ i, s.queuedTokens[v.tokenUnit i]? = none) (clear : ∀ (key : UnitKey) request, s.queuedSignals[key]? = some (.begin request) → request.scope ≠ x) : Flat ctx R t := by
  have formed := flat.rest.formed
  obtain ⟨r, less, _, _, _, slots, _⟩ := homed.left.less
  have empties : ∀ {κ β : Type} [Ord κ] [Std.TransOrd κ] [Std.LawfulEqOrd κ] {m m' : TreeMap κ β compare}, m' = ∅ → (∀ (k : κ) (b : β), m[k]? = some b → ∃ b' : β, m'[k]? = some b') → m = ∅ := fun {κ β _ _ _ m m'} none_ sub =>
    Std.ExtTreeMap.ext_getElem? fun k => by
      cases found : m[k]? with
      | none => simp
      | some b => obtain ⟨b', no⟩ := sub k b found; rw [none_] at no; simp at no
  have stands : ∀ {y : ScopeOccurrenceId} {e}, s.scopeMap[y]? = some e → y ∈ scopeIds s := fun found => List.mem_map.mpr ⟨_, mem_scopeList.mpr ⟨_, found⟩, formed.distinct.scopesKeyed _ _ found⟩
  have either : ∀ (key : UnitKey) token, t.queuedTokens[key]? = some token → (∃ i flow, flow ∈ flows ∧ key = v.tokenUnit i ∧ token = .flow flow o.scope source) ∨ s.queuedTokens[key]? = some token := fun key token found => by
    by_cases new : ∃ i, key = v.tokenUnit i
    · obtain ⟨i, rfl⟩ := new
      rw [homed.born i (fresh i), List.getElem?_map] at found
      obtain ⟨flow, taken, made⟩ := Option.map_eq_some_iff.mp found
      exact .inl ⟨i, flow, List.mem_of_getElem? taken, rfl, made.symm⟩
    · exact .inr ((homed.queue key fun i same => new ⟨i, same⟩).symm.trans found)
  refine ⟨whole, rest, empties flat.unlooped fun k b found => (less.bodies k b (slots ▸ found)).imp fun _ both => both.1, empties flat.runless fun k b found => ⟨b, less.runs k b (slots ▸ found)⟩, empties flat.unretained fun k b found => ⟨b, less.retained k b (slots ▸ found)⟩,
    empties flat.unheld fun k b found => ⟨b, less.held k b (slots ▸ found)⟩, empties flat.unparked fun k b found => ⟨b, less.parked k b (slots ▸ found)⟩, empties flat.unmarked fun k b found => ⟨b, ((homed.marks k).resolve_left fun no => by rw [no] at found; cases found).symm.trans found⟩,
    fun key item found => flat.itemless key item ((homed.items key).symm.trans found), fun id r found => flat.begun id r (homed.recorded found).2, fun key token found => ?_, by rw [homed.signals]; exact flat.signals, fun y e w found rootless keyed => ?_, fun y e found rootless => ?_,
    fun y e h found named item inside => ?_, fun key flow σ source' found target lands e around rootless => ?_, fun key request found el declared e around rootless => ?_, fun key request found => ?_, fun y z e e' h found found' => flat.sole y z e e' h (homed.stood found).2 (homed.stood found').2⟩
  · rcases either _ _ found with ⟨i, _, _, same, _⟩ | old
    · exact ⟨v, i, same⟩
    · exact flat.tokens _ _ old
  · obtain ⟨other, was⟩ := homed.stood found
    rw [homed.ran w fun same => other (idleUnit_inj formed (stands was) (stands pends.found) keyed (same ▸ pends.unit))]
    exact flat.unrun y e w was rootless keyed
  · obtain ⟨other, was⟩ := homed.stood found
    obtain ⟨a, b, r, owns, record, more⟩ := flat.rooms y e was rootless
    exact ⟨a, b, r, owns, (homed.records _ fun same => other (flat.sole _ _ _ _ _ was pends.found owns (pends.closes.idles.owner.trans (congrArg some same.symm)))).trans record, more⟩
  · obtain ⟨key, there⟩ := mem_itemList.mp inside
    exact flat.unhosted y e h (homed.stood found).2 named item (mem_itemList.mpr ⟨key, (homed.items key).symm.trans there⟩)
  · obtain ⟨_, was⟩ := homed.stood around
    rcases either _ _ found with ⟨i, flow', among, _, same⟩ | old
    · cases same
      exact (passing.onward _ among _ lands).2.trans (seated x entry o element e pends.found pends.closes.idles.owner pends.closes.idles.record passing.declared rootless was)
    · exact flat.level _ _ _ _ old _ lands _ was rootless
  · rw [homed.signals] at found
    exact flat.starts _ _ found _ declared _ (homed.stood around).2 rootless
  · rw [homed.signals] at found
    obtain ⟨rootless, e, there⟩ := flat.stands _ _ found
    exact ⟨rootless, e, (homed.scopes _ (clear _ _ found)).trans there⟩

/-! ## The lineage -/

/-- **The idle item hands its lineage on**: to the tokens, or where the Sub-Process leaves by no flow to the scope occurrence it stood in. -/
theorem Flat.homing (flat : Flat ctx R s) (flat' : Flat ctx R t) (modelled : Modelled ctx R) (seated : Seated ctx.program s) {element : Element} (passing : Passing ctx R o.element element flows) {source : Option FlowSource} (pends : Pends ctx v x entry o s)
    (homed : Homed v x o (flows.map (Token.flow · o.scope source)) s t) (fresh : ∀ i, s.queuedTokens[v.tokenUnit i]? = none) :
    Shifts ctx.program R v flows o.scope source (.idle x) s t := by
  have formed := flat.rest.formed
  have formed' := flat'.rest.formed
  have run := flat.rest.running
  have run' := flat'.rest.running
  simp only [runningOf, Prod.mk.injEq] at run run'
  have token : ∀ i (token : Token), t.queuedTokens[v.tokenUnit i]? = some token → ∃ flow, flows[i]? = some flow ∧ token = .flow flow o.scope source := fun i token found => by
    rw [homed.born i (fresh i), List.getElem?_map] at found
    obtain ⟨flow, taken, made⟩ := Option.map_eq_some_iff.mp found
    exact ⟨flow, taken, made.symm⟩
  have meets_ : ∀ {unit}, Meets ctx.program s unit (.idle x) → Shared ctx.program unit (.completes element) := fun ⟨e, id, el, found, named, declared, reached⟩ => by
    rw [pends.found] at found; cases found
    rw [pends.closes.idles.element] at named; cases named
    rw [passing.declared] at declared; cases declared
    exact reached
  have around := owned_parent formed pends.found pends.closes.idles.owner
  have seat : o.id.scope = o.scope := formed.owned.occurrenceKeys _ (mem_occurrenceList.mpr ⟨_, pends.closes.idles.record⟩)
  refine ⟨fun ⟨idle, _⟩ => ?_, fun y there new => ?_, fun y there new unit ascends meets => ?_, token⟩
  · obtain ⟨⟨e, found⟩, _⟩ := idle_free formed' idle
    rw [homed.ended] at found; cases found
  · cases y with
    | parked => exact there.elim
    | token key =>
      obtain ⟨tok, found⟩ := there
      by_cases ours : ∃ i, key = v.tokenUnit i
      · obtain ⟨i, rfl⟩ := ours
        obtain ⟨flow, at_i, _⟩ := token i tok found
        exact (new (.inl ⟨i, flow, at_i, rfl⟩)).elim
      · have same := homed.queue key fun i is_ => ours ⟨i, is_⟩
        exact ⟨⟨tok, same.symm.trans found⟩, fun unit ⟨flow, scope, src, at_, reached⟩ => ⟨flow, scope, src, same.trans at_, reached⟩⟩
    | signal key =>
      obtain ⟨sig, found⟩ := there
      exact ⟨⟨sig, homed.signals ▸ found⟩, fun unit ⟨request, el, at_, reached⟩ => ⟨request, el, by rw [homed.signals]; exact at_, reached⟩⟩
    | idle y =>
      obtain ⟨idle, clear⟩ := there
      obtain ⟨e, found, plain, free⟩ := (K5bTwins.idle_iff formed' run'.2.2.1).mp idle
      obtain ⟨other, was⟩ := homed.stood found
      have apart : y ≠ o.scope := fun same => by
        subst same
        cases flows with
        | nil => exact new (.inr ⟨rfl, rfl⟩)
        | cons flow rest =>
          have there : t.queuedTokens[v.tokenUnit 0]? = some (.flow flow o.scope source) := by rw [homed.born 0 (fresh 0)]; rfl
          exact free _ (.token there rfl)
      refine ⟨⟨(K5bTwins.idle_iff formed run.2.2.1).mpr ⟨e, was, plain, fun c busy => ?_⟩, fun key request queued => clear key request (by rw [homed.signals]; exact queued)⟩, fun unit ⟨e', id, el, at_, more⟩ => ⟨e', id, el, (homed.scopes y other).trans at_, more⟩⟩
      cases busy with
      | @token k tok there same => exact free _ (.token ((homed.queue k fun i is_ => by rw [is_, fresh] at there; cases there).trans there) same)
      | @item key item there waits same => exact free _ (.item ((homed.items key).trans there) waits same)
      | @record id r there begun same =>
        refine free _ (.record ((homed.records id fun is_ => ?_).trans there) begun same)
        rw [is_, pends.closes.idles.record] at there; cases there; exact apart same.symm
      | @scope z e' there same =>
        refine free _ (.scope ((homed.scopes z fun is_ => ?_).trans there) same)
        subst is_
        rw [ScopeOccurrence.parent_eq, formed.distinct.scopesKeyed _ _ there, around] at same
        exact apart ((Option.some.inj same).symm.trans seat)
      | parked there _ => rw [flat.unparked] at there; simp at there
      | held there _ => rw [flat.unheld] at there; simp at there
  · rcases new with ⟨i, flow, at_i, rfl⟩ | ⟨none_, rfl⟩
    · obtain ⟨tok, found⟩ := there
      obtain ⟨flow', at_j, rfl⟩ := token i tok found
      exact ⟨flow', _, _, found, fun target lands => .completes (meets_ meets) (.inl (.blind (.next (passing.onward flow' (List.mem_of_getElem? at_j) target lands).1)))⟩
    · obtain ⟨⟨e, found⟩, rootless, -⟩ := idle_free formed' there.1
      obtain ⟨_, was⟩ := homed.stood found
      obtain ⟨-, -, host, -, record, named, room, role, continues⟩ := flat'.rooms _ e found rootless
      obtain ⟨header, payload, _, _, _, model⟩ := modelled host room (flat'.begun _ _ record) role continues
      refine ⟨e, host.element, _, found, named, model.declared, .completes (meets_ meets) (.inl (.blind (.parent ascends.ascends (passing.ends none_).1 (passing.ends none_).2 ?_ (ascends.into _ room) model.declared)))⟩
      exact (seated x entry o element e pends.found pends.closes.idles.owner pends.closes.idles.record passing.declared rootless was).trans named

/-- The program of such a path: where a Sub-Process it enters completes, its tokens leave as any element's that is run through. -/
def Homeward (ctx : Ctx) (R : ElementId → Prop) : Prop := ∀ o : Occurrence, R o.element → o.begun = true → o.role = .element → o.continuation = .flow →
  ∃ header payload type_ writes flows, Model ctx o header payload type_ writes flows ∧ Passing ctx R o.element (.scope header payload) (queued ctx false flows)

theorem Homeward.modelled (homeward : Homeward ctx R) : Modelled ctx R := fun o inside begun role continues =>
  have ⟨header, payload, type_, writes, flows, model, _⟩ := homeward o inside begun role continues
  ⟨header, payload, type_, writes, flows, model⟩

/-- **Each idle Sub-Process's completion leaves a state of a path, with a lineage.** -/
theorem step_idle (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (homeward : Homeward ctx R) (flat : Flat ctx R s) (seated : Seated ctx.program s) {g : Lineage ctx.program} (lined : Lined ctx.program R s g) (live : Live s (.idle x))
    (unit : UnitKey.idleUnit? x = some v) (found : s.scopeMap[x]? = some entry) (ran : tally ctx v x entry s = .ok t) :
    Flat ctx R t ∧ Seated ctx.program t ∧ (∃ g', Lined ctx.program R t g') ∧ ∃ o flows source, R o.element ∧ s.occurrenceMap[o.id]? = some o ∧ Homed v x o ((queued ctx false flows).map (Token.flow · o.scope source)) s t ∧ ∃ header payload type_ writes, Model ctx o header payload type_ writes flows := by
  obtain ⟨v', e, o, pends, room, begun, role, continues, bare⟩ := flat.pends live.1
  obtain rfl := Option.some.inj (unit.symm.trans pends.unit)
  obtain rfl := Option.some.inj (found.symm.trans pends.found)
  obtain ⟨header, payload, type_, writes, flows, model, passing⟩ := homeward o room begun role continues
  have left := closer_left wired model pends.closes ran
  have whole := closer_whole wired asked flat.whole pends bare left.bound ran
  have homed := closer_homes wired model pends.closes ran
  have fresh : ∀ i, s.queuedTokens[v.tokenUnit i]? = none := fun i => by
    cases there : s.queuedTokens[v.tokenUnit i]? with
    | none => rfl
    | some _ =>
      have hung := flat.whole.mixed.rooted.tokens _ (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [there]; rfl))
      exact ((hung v _ rfl).elim (fun ran => by rw [pends.closes.idles.unrun] at ran; cases ran) pends.closes.idles.unseeded).elim
  have flat' := flat.homes seated passing whole ⟨whole.mixed.placed.1, left.compact, left.quiet, left.running⟩ pends homed fresh live.2
  exact ⟨flat', seated.homes homed, lined.passes passing (flat.homing flat' homeward.modelled seated passing pends homed fresh) live, o, flows, _, room, pends.closes.idles.record, homed, header, payload, type_, writes, model⟩

end K5bLanes

#print axioms K5bLanes.closer_homes
#print axioms K5bLanes.step_idle
