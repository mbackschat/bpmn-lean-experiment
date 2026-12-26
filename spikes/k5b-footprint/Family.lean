module

public import Freely
public import Swaps
public import Moves
public import Meeting
public import Closes
public import Paths
public import Mingling
public import Passers
public import Homing
import all Homing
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
import all Moves
import all Tying
import all Swaps
import all Always
import all Swaps
import all Homing
import all Arriving
import all Shifting
import all Queued
import all Mingling
import all Mixing
import all Exchange
import all Ties
import all Due
import all Paths
import all Closes
import all Squares
import all Acting
import all Freely

/-!
# Spike (K5b, twelfth pilot): the earlier kinds, each by itself

One theorem a kind: its claim lasts, and where its thing waits its unit is known (`Acts`). What it leaves new is asked to be of the class it stands in, whichever that
is; none names another kind.
-/

@[expose] public section

namespace K5bAlways

open Kernel Kernel.Step Kernel.Laws.Step Kernel.Proofs.Concurrency Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge
open Kernel.Laws.State hiding ordered HangsOn Fired
open Kernel.Proofs.Concurrency.Metered Kernel.Proofs.Concurrency.Schedules
open Kernel.State (atOrBelow below)
open K5bGeneral K5bClosers K5bDue K5bTies K5bExchange K5bUnit K5bTwins
open K5bTallied (tally)
open K5bAccuracy (Wired)
open K5bTwins (Busies)
open K5bThroughs (Through Sends)
open K5bLanes (Halts Halted Nested idleUnit_other unlike tokenUnit_unoffered signalUnit_unoffered closer_quiet closer_halts token_run signal_run idle_run)
open Kernel.Feature.Flow (queued leaveSource)

local instance waitsFamily : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t : State} {v w : UnitKey} {Loose : ElementId → Prop} {Cls : State → Thing → Prop} {flow : FlowId} {σ : ScopeOccurrenceId} {source : Option FlowSource}

theorem Always.runless (always : Always ctx s) (asked : K5bDue.Asked ctx.program) : s.slots.compensation.runMap = ∅ :=
  Std.ExtTreeMap.ext_getElem? fun key => by rw [Kernel.Proofs.Concurrency.Absence.no_run (always.whole.mixed.absent.2 asked.plain) key]; simp

theorem unsignalled (always : Always ctx s) {token : Token} (waits : s.queuedTokens[v]? = some token) : s.queuedSignals[v]? = none := by
  cases found : s.queuedSignals[v]? with
  | none => rfl
  | some signal => obtain ⟨p, i, same⟩ := always.tokenKeys _ _ waits; exact ((always.signalKeys _ _ found).1 p i same).elim

/-- What a token's unit starts from. -/
theorem arrives (always : Always ctx s) (asked : K5bDue.Asked ctx.program) (waits : s.queuedTokens[v]? = some (.flow flow σ source)) (unrun : s.transitions.contains v = false) : K5bArrived.ArriveStart ctx v flow σ source s :=
  ⟨⟨always.rest, waits, unrun⟩, always.whole.bound, always.runless asked⟩

theorem token_stands (always : Always ctx s) (waits : s.queuedTokens[v]? = some (.flow flow σ source)) : σ ∈ scopeIds s :=
  always.rest.formed.owned.tokenScopes _ (List.mem_append_left _ (Laws.State.mem_values.mpr ⟨_, waits⟩))

/-- A unit that owns nothing. -/
theorem plain_own : (∀ x, ¬ (⟨σ, none, false⟩ : K5bGeneral.Own).region s x) := fun _ ⟨_, no, _⟩ => nomatch no

theorem moved_plain {thing_ : Thing} (moved : Moved Loose Cls (· = thing_) (fun _ => False) v σ s t) : Moved Loose Cls (· = thing_) (fun id => (⟨σ, none, false⟩ : K5bGeneral.Own).acts = some id) v σ s t := by
  have same : (fun id : OccurrenceId => (⟨σ, none, false⟩ : K5bGeneral.Own).acts = some id) = fun _ => False := by funext id; simp
  rw [same]; exact moved

/-! ## An element run through -/

/-- What the program owes of an element a token runs through. -/
structure Passable (ctx : Ctx) (e : ElementId) (type_ : String) (leave : Leave) (flows : List FlowId) : Prop where
  through : Through ctx e type_ leave flows
  quiet : ¬ K5bAccuracy.Terminates ctx e

/-- That the tokens a unit queues are of the class wherever they wait, each under its key. -/
def Lands (Cls : State → Thing → Prop) (v : UnitKey) (flows : List FlowId) : Prop := ∀ s σ source (i : Nat) flow, flows[i]? = some flow → Cls s (.token (v.tokenUnit i) (.flow flow σ source))

theorem through_acts (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (good : Good ctx Cls s) (waits : s.queuedTokens[v]? = some (.flow flow σ source)) (unrun : s.transitions.contains v = false) (unseeded : v ≠ .ofRoot .seed)
    {e : ElementId} {type_ : String} {leave : Leave} {flows : List FlowId} (target : ctx.program.target? flow = some e) (pass : Passable ctx e type_ leave flows) (unmarked : (ctx.program.element? e).any (·.jobBefore) = false)
    (sends : ∀ u, Sends ctx leave (begunTask v flow e σ) u) (onward : Lands Cls v (queued ctx false flows)) : Acts ctx Loose Cls v (.token v (.flow flow σ source)) s := by
  have always := good.always
  obtain ⟨p, i, shape⟩ := always.tokenKeys _ _ waits
  have start := arrives always asked waits unrun
  have unoffered : ∀ s' : State, s'.issuing = v → offerFiring ctx s' = false := by rw [shape]; exact tokenUnit_unoffered
  refine .quiet (token_neighbour wired asked always.whole pass.through target unmarked pass.quiet sends unseeded unoffered ⟨start, unsignalled always waits⟩) (fun _ _ => token_run) rfl (token_stands always waits) plain_own (fun _ no => nomatch no) (fun _ _ => closer_quiet) fun t ran => ?_
  have passed := token_passes_ wired pass.through target unmarked unseeded unoffered start (unsignalled always waits) sends (token_run.mp ran)
  exact moved_plain (passed_moved (e := .token v (.flow flow σ source)) always waits rfl (fun _ _ same => nomatch same) unrun unseeded passed (fun entry idle => idle.away always ⟨_, .token waits rfl⟩) fun i flow inside => onward _ _ _ i flow inside)

/-! ## A queued begin -/

/-- The claim on a queued begin: of an element it runs through, in a Sub-Process that stands. -/
def Beginning (opens : ElementId → Prop) (s : State) : Thing → Prop
  | .signal _ signal => ∃ e scope, signal = .begin (K5bBegun.asks e scope) ∧ opens e ∧ scope ≠ State.root ∧ ∃ r, s.scopeMap[scope]? = some r ∧ r.calledInstance = none
  | _ => False

theorem beginning_keeps {opens : ElementId → Prop} : Keeps ctx Loose (Beginning opens) := fun {s t _ _ _ _ _ th} _ _ moved there other claim => by
  cases th with
  | signal key signal =>
    obtain ⟨e, scope, rfl, inside, rootless, r, stands, uncalled⟩ := claim
    exact ⟨e, scope, rfl, inside, rootless, r, (moved.keeps (.room scope r) ⟨stands, rootless⟩ (moved.housed _ scope r there other rfl ⟨stands, rootless⟩)).1, uncalled⟩
  | _ => exact claim.elim

theorem uncalled_start (always : Always ctx s) {scope : ScopeOccurrenceId} {r : ScopeOccurrence} (stands : s.scopeMap[scope]? = some r) (uncalled : r.calledInstance = none) (rootless : scope ≠ State.root) : startsInstance s scope = false := by
  have named := always.rest.formed.distinct.scopesKeyed _ _ stands
  unfold startsInstance State.scopeOf?
  rw [show s.scopeMap[scope]? = some r from stands]
  simp only [Option.filter, Option.any]
  split
  · split at *
    all_goals simp_all
  · simp_all

theorem begins_acts (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (good : Good ctx Cls s) {e : ElementId} (waits : s.queuedSignals[v]? = some (.begin (K5bBegun.asks e σ))) (unrun : s.transitions.contains v = false) (unseeded : v ≠ .ofRoot .seed)
    (unoffered : ∀ s' : State, s'.issuing = v → offerFiring ctx s' = false) {r : ScopeOccurrence} (stands : s.scopeMap[σ]? = some r) (uncalled : r.calledInstance = none) (rootless : σ ≠ State.root) {type_ : String} {leave : Leave} {flows : List FlowId} (pass : Passable ctx e type_ leave flows)
    (sends : ∀ u, startsInstance u σ = false → Sends ctx leave (K5bBegun.made v e σ) u) (onward : Lands Cls v (queued ctx false flows)) : Acts ctx Loose Cls v (.signal v (.begin (K5bBegun.asks e σ)) (batchOf v)) s := by
  have always := good.always
  have inner := uncalled_start always stands uncalled rootless
  have untokened : s.queuedTokens[v]? = none := by
    cases found : s.queuedTokens[v]? with
    | none => rfl
    | some token => obtain ⟨p, i, same⟩ := always.tokenKeys _ _ found; exact ((always.signalKeys _ _ waits).1 p i same).elim
  have start : BeginAt ctx v e σ s := ⟨⟨⟨always.rest, waits, unrun⟩, Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [stands]; rfl), always.whole.bound, always.runless asked⟩, untokened, inner⟩
  have there : σ ∈ scopeIds s := List.mem_map.mpr ⟨r, mem_scopeList.mpr ⟨_, stands⟩, always.rest.formed.distinct.scopesKeyed _ _ stands⟩
  refine .quiet (begin_neighbour wired asked always.whole pass.through sends unseeded unoffered start) (fun _ _ => signal_run) rfl there plain_own (fun _ no => nomatch no) (fun _ _ => closer_quiet) fun t ran => ?_
  have passed := signal_passes_ wired pass.through unseeded unoffered start.1 untokened (fun u same => sends u ((begins_alike (by rw [same])).trans inner)) (signal_run.mp ran)
  exact moved_plain (passed_moved (e := .signal v (.begin (K5bBegun.asks e σ)) (batchOf v)) always waits rfl (fun _ _ same => nomatch same) unrun unseeded passed (fun entry idle same => idle.2 _ _ waits (by rw [same]; rfl)) fun i flow inside => onward _ _ _ i flow inside)

/-! ## A User Task's begin -/

theorem halts_acts (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (good : Good ctx Cls s) (waits : s.queuedTokens[v]? = some (.flow flow σ source)) (unrun : s.transitions.contains v = false) (unseeded : v ≠ .ofRoot .seed)
    {e : ElementId} {header : Header} {payload : ActivityPayload} {work : UserWork} {type_ : String} (target : ctx.program.target? flow = some e) (halts : Halts ctx e header payload work type_) : Acts ctx Loose Cls v (.token v (.flow flow σ source)) s := by
  have always := good.always
  have start := arrives always asked waits unrun
  have known : (Kind.enter flow σ source e header payload work type_).Known ctx v s := ⟨unseeded, target, halts.unmarked, halts.plain, halts.typed, start⟩
  refine .quiet (known_neighbour wired asked always.whole known) (fun _ _ => token_run) rfl (token_stands always waits) plain_own (fun _ no => nomatch no) (fun _ _ => closer_halts halts) fun t ran => ?_
  obtain ⟨item, halted⟩ := K5bLanes.halted_of wired halts target unseeded start (token_run.mp ran)
  exact moved_plain (halted_moved always waits rfl halted halted.free.1 halted.free.2)

/-! ## A Sub-Process entered -/

/-- What the program owes of a Sub-Process a token enters. -/
structure Enterable (ctx : Ctx) (Loose : ElementId → Prop) (sub : ElementId) (header : Header) (payload : ScopePayload) (start : ElementId) (type_ : String) : Prop where
  plain : K5bInner.PlainScope ctx sub header payload start
  typed : ctx.program.sourceType? sub = some type_
  unmarked : (ctx.program.element? sub).any (·.jobBefore) = false
  strict : ¬ Loose sub
  child : ∃ element, ctx.program.element? start = some element ∧ Laws.Flow.EnteredChildren ctx.program sub element

/-- That what the queued signals name was issued. The claim on a signal says it. -/
def Named (ctx : Ctx) (Cls : State → Thing → Prop) : Prop := ∀ (s : State), Always ctx s → ∀ (key : UnitKey) (signal : Signal), Cls s (.signal key signal) → ∀ id, names signal = some id → OccurrenceIssued s id

theorem nests_acts (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (good : Good ctx Cls s) (named : Named ctx Cls) (waits : s.queuedTokens[v]? = some (.flow flow σ source)) (unrun : s.transitions.contains v = false) (unseeded : v ≠ .ofRoot .seed)
    {sub start : ElementId} {header : Header} {payload : ScopePayload} {type_ : String} (target : ctx.program.target? flow = some sub) (enters : Enterable ctx Loose sub header payload start type_)
    (begins : ∀ t scope r, scope ≠ State.root → t.scopeMap[scope]? = some r → r.calledInstance = none → Cls t (.signal (v.signalUnit 0) (.begin (K5bBegun.asks start scope)))) (rooms : ∀ t y entry o, Room ctx Loose y entry (v.push (.idle 2)) o t → o.element = sub → Cls t (.room y entry)) :
    Acts ctx Loose Cls v (.token v (.flow flow σ source)) s := by
  have always := good.always
  have start_ := arrives always asked waits unrun
  have known : (Kind.nest flow σ source sub header payload start type_).Known ctx v s := ⟨unseeded, target, enters.unmarked, enters.plain, enters.typed, start_⟩
  refine .quiet (known_neighbour wired asked always.whole known) (fun _ _ => token_run) rfl (token_stands always waits) plain_own (fun _ no => nomatch no) (fun _ _ => closer_quiet) fun t ran => ?_
  have ran := token_run.mp ran
  have nesting : K5bLanes.Nesting ctx (fun _ => True) sub header payload start type_ := ⟨enters.plain, enters.typed, enters.unmarked, trivial, enters.child⟩
  have whole := always.whole.next wired asked known ran
  have rest := known.rested wired asked always.whole ran
  obtain ⟨slots, items, tokens, signals, records, _, ⟨entry, _, owns, element, uncalled, scopes⟩, _⟩ := K5bInner.nest_leaves wired enters.plain enters.typed target enters.unmarked unseeded start_ ran
  obtain ⟨marks, past⟩ := K5bLanes.nest_marks wired nesting target unseeded start_ ran
  have status := K5bLanes.nest_status wired nesting target unseeded start_ ran
  have unentered : s.scopeMap[(σ.child sub (.fresh v 2) : ScopeOccurrenceId)]? = none := by
    cases found : s.scopeMap[(σ.child sub (.fresh v 2) : ScopeOccurrenceId)]? with
    | none => rfl
    | some _ => exact (K5bPlain.unentered always.rest.formed (start_.untabled unseeded) (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [found]; rfl)) ⟨_, _, _, rfl, ⟨_, rfl⟩⟩).elim
  have nested : Nested v σ sub start (begunTask v flow sub σ) entry s t := ⟨slots, items, tokens, signals, records, scopes, marks, past, owns, element, uncalled, start_.absent (task := sub) unseeded, unentered, rfl, rfl, rfl, rfl⟩
  have stands : t.scopeMap[(σ.child sub (.fresh v 2) : ScopeOccurrenceId)]? = some entry := by rw [nested.scopes]; simp
  have parent : entry.parent = some σ := rest.formed.ownedBelow entry (mem_scopeList.mpr ⟨_, stands⟩) _ (mem_occurrenceList.mpr ⟨(begunTask v flow sub σ).id, by rw [nested.records]; simp⟩) nested.owns
  -- the record is kept whatever the class is
  have always' : Always ctx t := always.next (Loose := Loose) whole rest (nested_moved (Cls := fun _ _ => True) always waits rfl nested status rfl parent trivial trivial unrun unseeded)
  have room := nested_room always always' nested enters.strict unrun unseeded ⟨0, rfl⟩ rfl fun key signal at_ => named s always key signal (good.claims (.signal key signal) at_)
  exact moved_plain (nested_moved always waits rfl nested status rfl parent (begins t _ _ (fun same => by have := congrArg (·.segments.length) same; simp [State.root] at this) stands nested.uncalled) (rooms t _ _ _ room rfl) unrun unseeded)

/-! ## A Sub-Process completed -/

theorem closes_acts (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (good : Good ctx Cls s) {entry : ScopeOccurrence} {o : Occurrence} (idle : Idling s entry) (room : Room ctx Loose entry.id entry v o s) {header : Header} {payload : ScopePayload} {type_ : String} {writes : List (String × Value)} {flows : List FlowId}
    (model : Model ctx o header payload type_ writes flows) (onward : Lands Cls v (queued ctx false flows)) : Acts ctx Loose Cls v (.idle entry) s :=
  .writes rfl room model fun _ ran =>
    have closes := (room.pends good.always asked idle.1).closes
    have ran := (idle_run room.unit).mp ran
    homed_moved good.always room idle (K5bLanes.closer_homes wired model closes ran) (closer_parks wired model closes ran) fun i flow inside => onward _ _ _ i flow inside

end K5bAlways

#print axioms K5bAlways.through_acts
#print axioms K5bAlways.begins_acts
#print axioms K5bAlways.halts_acts
#print axioms K5bAlways.nests_acts
#print axioms K5bAlways.closes_acts
