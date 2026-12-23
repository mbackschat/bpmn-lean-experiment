module

public import Hung
import all Kernel.State
import all Kernel.State.Items
import all Kernel.State.Wait
import all Kernel.Hooks
import all Kernel.Registry
import all Kernel.IL.Types
import all Kernel.IL.Reads
import all Kernel.Laws.IL.Reads
import all Kernel.IL.Footprint
import all Kernel.Feature.Subscriptions
import all Kernel.Feature.Subscriptions.Conditions

/-! Scratch (K5b Q3, second half): `openBegun`, the boundaries, the arms and the Event Sub-Process starts a begin opens.

The hook is one run of openings (`K5bOpens.openAll`), each picked by what its subscription waits for as the names around the host
read. `Hooks.openRoot` needs nothing here: only the instance's start runs it (`Step.openRootStart`), before any unit. -/

@[expose] public section

namespace K5bHosted

open Kernel Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge K5bOffered K5bWaking K5bQueues K5bLeaves K5bOpens K5bHung
open Kernel.Laws.State hiding ordered HangsOn
open Kernel.Laws.IL (SameAt)
open Kernel.Laws.Flow (WorkUnit Walked Visit Anchors ProgramCatching)
open Kernel.Feature.Subscriptions
open K5bAccuracy (Wired)

local instance : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s : State} {v : UnitKey}

/-! ## The run -/

/-- An opening that waits for what its subscription names, armed in the state it opens in. -/
def waitPick (ctx : Ctx) (arming : State → Arming) (subscription : Subscription) : Pick := fun s =>
  (waitKind ctx (arming s) subscription).map (·.map (·, none))

theorem subscribe_step (arming : State → Arming) (subscription : Subscription) (element : ElementId) (scope : ScopeOccurrenceId) (site : ItemSite) (t : State) :
    subscribe ctx (arming t) t subscription element scope site = Opened.step ⟨element, scope, site, waitPick ctx arming subscription⟩ t := by
  unfold subscribe Opened.step waitPick
  dsimp only
  cases waitKind ctx (arming t) subscription with
  | error => rfl
  | ok kind => cases kind <;> rfl

/-- What a boundary of `host` is armed by: its value in the host's own frame, its name in the frame around it. -/
def boundaryArming (ctx : Ctx) (host : Occurrence) (boundary : Boundary) (s : State) : Arming :=
  { values := s.evalContext ctx.program (s.ownScope host.id host.scope), names := s.evalContext ctx.program host.scope
    repeats := !boundary.interrupting, jobPriority := ctx.program.jobPrioritySource boundary.id false }

def boundaryOne (ctx : Ctx) (host : Occurrence) (boundary : Boundary) : Opened :=
  ⟨boundary.id, host.scope, .boundary host.id, waitPick ctx (boundaryArming ctx host boundary) boundary.subscription⟩

def armArming (ctx : Ctx) (host : Occurrence) (element : ElementId) (s : State) : Arming :=
  { values := s.evalContext ctx.program host.scope, jobPriority := ctx.program.jobPrioritySource element false }

/-- The catch Event an arm's flow reaches. -/
def armOf (ctx : Ctx) (flow : FlowId) : Option (ElementId × Subscription) :=
  (ctx.program.target? flow).bind ctx.program.element? |>.bind fun target =>
    target.event?.bind fun (header, event) => event.catch?.map (header.id, ·)

def armOne (ctx : Ctx) (host : Occurrence) (flow : FlowId) : Opened :=
  match armOf ctx flow with
  | some (element, subscription) => ⟨element, host.scope, .arm host.id, waitPick ctx (armArming ctx host element) subscription⟩
  | none => ⟨host.element, host.scope, .arm host.id, fun _ => .error (.unsupported "gateway-event-based-receive-arm")⟩

/-- What a begin opens on its host. -/
def hostRun (ctx : Ctx) (host : Occurrence) (boundaries : Bool) : List Opened :=
  if !boundaries then [] else
  match (ctx.program.element? host.element).bind (·.envelope?) with
  | none =>
    match (ctx.program.element? host.element).bind (·.gateway?) with
    | some (_, payload) => payload.outgoing.map (armOne ctx host)
    | none => [⟨host.element, host.scope, .arm host.id, fun _ => .error (.semanticFailure .invariant "arm-without-envelope")⟩]
  | some envelope => envelope.boundaries.map (boundaryOne ctx host)

def startArming (ctx : Ctx) (scope : ScopeOccurrenceId) (start : Option ElementId) (interrupting : Bool) (s : State) : Arming :=
  { values := s.evalContext ctx.program scope, names := enclosingContext ctx.program s scope
    repeats := !interrupting, jobPriority := start.bind (ctx.program.jobPrioritySource · false) }

/-- An Event Sub-Process's start in `scope`; one without a start Event opens none, or fails. -/
def startOne (ctx : Ctx) (scope : ScopeOccurrenceId) (eventSubProcess : ElementId) (subscription : Subscription) (interrupting : Bool) : Opened :=
  match startEvent? ctx eventSubProcess with
  | some start => ⟨start, scope, .start, waitPick ctx (startArming ctx scope (some start) interrupting) subscription⟩
  | none => ⟨eventSubProcess, scope, .start, fun s => match waitKind ctx (startArming ctx scope none interrupting s) subscription with
    | .error e => .error e
    | .ok none => .ok none
    | .ok (some _) => .error (.semanticFailure .invariant "event-subprocess-without-start")⟩

/-- The Event Sub-Process an element of a level is, with its start. -/
def startOf (ctx : Ctx) (child : Element) : Option (ElementId × Subscription × Bool) :=
  child.scope?.bind fun (header, payload) => (ctx.eventStart payload).map (header.id, ·)

def startsRun (ctx : Ctx) (scope : ScopeOccurrenceId) (level : List Element) : List Opened :=
  level.filterMap fun child => (startOf ctx child).map fun (eventSubProcess, subscription, interrupting) => startOne ctx scope eventSubProcess subscription interrupting

/-- A pass over a list that opens at most one subscription for each element is the run of those openings. -/
theorem fold_run {α : Type} (f : State → α → Outcome) (g : α → Option Opened) (same : ∀ t a, f t a = match g a with | none => .ok t | some one => one.step t) :
    ∀ (list : List α) (t : State), list.foldlM f t = openAll (list.filterMap g) t
  | [], t => rfl
  | a :: rest, t => by
    rw [List.foldlM_cons, same]
    cases picked : g a with
    | none => rw [List.filterMap_cons_none picked]; exact fold_run f g same rest t
    | some one =>
      rw [List.filterMap_cons_some picked, openAll, List.foldlM_cons]
      dsimp only
      cases one.step t with
      | error => rfl
      | ok mid => exact fold_run f g same rest mid

theorem openHost_run (host : Occurrence) (boundaries : Bool) (t : State) : openHost ctx host boundaries t = openAll (hostRun ctx host boundaries) t := by
  unfold openHost hostRun
  cases boundaries with
  | false => rfl
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    cases (ctx.program.element? host.element).bind (·.envelope?) with
    | some envelope =>
      dsimp only
      rw [← List.filterMap_eq_map]
      exact fold_run _ _ (fun t boundary => subscribe_step (boundaryArming ctx host boundary) ..) _ _
    | none =>
      dsimp only
      cases (ctx.program.element? host.element).bind (·.gateway?) with
      | none => rfl
      | some found =>
        dsimp only [gatewayArms]
        rw [← List.filterMap_eq_map]
        refine fold_run _ _ (fun t flow => ?_) _ _
        show _ = (armOne ctx host flow).step t
        unfold armOne armOf
        dsimp only
        cases (((ctx.program.target? flow).bind ctx.program.element?).bind fun target =>
          target.event?.bind fun (header, event) => event.catch?.map (header.id, ·)) with
        | none => rfl
        | some found => exact subscribe_step (armArming ctx host found.1) ..

theorem openStarts_run (scope : ScopeOccurrenceId) (t : State) : openStarts ctx scope t = openAll (startsRun ctx scope (t.childrenOf ctx.program scope)) t := by
  unfold openStarts startsRun
  refine fold_run _ _ (fun t child => ?_) _ _
  unfold startOf
  cases child.scope?.bind fun (header, payload) => (ctx.eventStart payload).map (header.id, ·) with
  | none => rfl
  | some found =>
    obtain ⟨eventSubProcess, subscription, interrupting⟩ := found
    show openStart ctx scope t (startEvent? ctx eventSubProcess) subscription interrupting = (startOne ctx scope eventSubProcess subscription interrupting).step t
    unfold openStart startOne
    cases startEvent? ctx eventSubProcess with
    | none =>
      dsimp only
      show (waitKind ctx (startArming ctx scope none interrupting t) subscription >>= _) = _
      unfold Opened.step
      dsimp only
      cases waitKind ctx (startArming ctx scope none interrupting t) subscription with
      | error => rfl
      | ok kind => cases kind <;> rfl
    | some start =>
      dsimp only
      rw [← subscribe_step]
      show (waitKind ctx (startArming ctx scope (some start) interrupting t) subscription >>= fun _ => subscribe ctx (startArming ctx scope (some start) interrupting t) t subscription start scope .start) = _
      unfold subscribe
      cases waitKind ctx (startArming ctx scope (some start) interrupting t) subscription with
      | error => rfl
      | ok => rfl

/-! ## What each opening is of the element that begins -/

theorem waitPick_waits {arming : State → Arming} {subscription : Subscription} {t : State} {kind : OpenKind} {released : Option FlowSource}
    (picked : waitPick ctx arming subscription t = .ok (some (kind, released))) : ∃ arming, waitKind ctx arming subscription = .ok (some kind) := by
  unfold waitPick at picked
  refine ⟨arming t, ?_⟩
  cases made : waitKind ctx (arming t) subscription with
  | error => rw [made] at picked; cases picked
  | ok found => rw [made] at picked; cases found with
    | none => cases picked
    | some => cases picked; rfl

/-- Every opening on the host is a subscription of the host's element. -/
theorem hostRun_of (wired : Wired ctx) {host : Occurrence} {boundaries : Bool} {owner : Element} (declared : ctx.program.element? host.element = some owner)
    (keyed : host.id.element = host.element) (waits : boundaries = true → owner.envelope? = none → Laws.Flow.WaitsGateway owner) :
    ∀ one ∈ hostRun ctx host boundaries, ∀ t kind released, one.pick t = .ok (some (kind, released)) → ∃ subscription visit, K5bHung.Of ctx owner one subscription visit := by
  intro one inside t kind released picked
  have references := Laws.AdmissionRegistry.references_of_admit wired.stage.admitted
  have member := Laws.IL.element?_mem declared
  have header := Laws.IL.element?_header declared
  unfold hostRun at inside
  cases boundaries with
  | false => cases inside
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ite_false, declared, Option.bind_some] at inside
    cases has : owner.envelope? with
    | some envelope =>
      simp only [has] at inside
      obtain ⟨boundary, within, rfl⟩ := List.mem_map.mp inside
      obtain ⟨⟨host', found⟩, located⟩ := Option.isSome_iff_exists.mp (Laws.IL.boundary?_isSome member has within)
      obtain ⟨member', envelope', has', within', same⟩ := Laws.IL.boundary?_declared located
      obtain ⟨rfl, rfl⟩ := Laws.Admission.Flow.boundaryIds_of_references references _ member' _ member _ _ has' has _ within' _ within same
      cases has.symm.trans has'
      refine ⟨found.subscription, .fires found, ?_⟩
      constructor
      · exact .boundary has within
      · show Kernel.subscription? ctx found.id = _
        unfold Kernel.subscription?; rw [located]
      · exact fun picks holds => ⟨host', member, .attached has within holds⟩
      · intro item _ site
        have := HangsOn.boundary (program := ctx.program) site
        rwa [keyed, ← header] at this
      · intro item element site id hangs
        refine ⟨host', found, located, ?_⟩
        cases hangs with
        | boundary at_ => rw [site] at at_; cases at_; rw [keyed, ← header]
        | wait at_ | arm at_ | start at_ | called at_ => rw [site] at at_; cases at_
      · exact fun s kind released picked => waitPick_waits picked
    | none =>
      simp only [has] at inside
      obtain ⟨gateHeader, payload, instantiation, gated, routes⟩ := waits rfl has
      simp only [gated] at inside
      obtain ⟨flow, out, rfl⟩ := List.mem_map.mp inside
      have gate := waits rfl has
      unfold armOne at picked ⊢
      cases arm : armOf ctx flow with
      | none => simp only [arm] at picked; cases picked
      | some found =>
        obtain ⟨element, subscription⟩ := found
        simp only [arm]
        unfold armOf at arm
        obtain ⟨target, located, arm⟩ := Option.bind_eq_some_iff.mp arm
        obtain ⟨to, targeted, located⟩ := Option.bind_eq_some_iff.mp located
        obtain ⟨⟨armHeader, event⟩, evented, arm⟩ := Option.bind_eq_some_iff.mp arm
        obtain ⟨caught, catches, same⟩ := Option.map_eq_some_iff.mp arm
        cases same
        have named : armHeader = target.header := Laws.Step.event?_header evented
        have out' : flow ∈ owner.outgoing := by cases owner <;> simp_all [Element.gateway?, Element.outgoing]
        have found := wired.admits.named _ (Laws.IL.element?_mem located)
        refine ⟨subscription, .completes target, ?_⟩
        constructor
        · exact .arm gate out' ⟨to, targeted, located⟩ evented catches
        · show Kernel.subscription? ctx armHeader.id = _
          unfold Kernel.subscription?
          rw [named, wired.admits.unbound _ (by rw [found]; rfl)]
          simp only [found, Option.bind_some, evented, catches]
          rfl
        · exact fun picks holds => ⟨target, Laws.IL.element?_mem located, .caught evented catches holds⟩
        · intro item _ site
          have := HangsOn.arm (program := ctx.program) site
          rwa [keyed, ← header] at this
        · intro item element site id hangs
          cases hangs with
          | arm at_ =>
            rw [site] at at_; cases at_
            have source := Laws.Admission.Flow.outgoing_of_references references declared out'
            unfold Program.source? at source
            unfold Program.target? at targeted
            obtain ⟨record, first, source⟩ := Option.map_eq_some_iff.mp source
            rw [first] at targeted
            refine .inr ⟨record, List.mem_of_find?_eq_some first, ?_, by rw [keyed]; exact source, owner, by rw [keyed]; exact declared, gate⟩
            rw [Laws.IL.element?_header located]; exact Option.some.inj targeted
          | wait at_ | boundary at_ | start at_ | called at_ => rw [site] at at_; cases at_
        · exact fun s kind released picked => waitPick_waits picked

/-- Every start of the level the element's entry opens is a subscription of the element. -/
theorem startsRun_of (wired : Wired ctx) {scope : ScopeOccurrenceId} {owner : Element} {level : List Element} (opens : Laws.Flow.OpensLevel ctx.program owner level)
    (hung : ∀ child ∈ level, child ∈ ctx.program.elements ∧ ((child.header.parent = some owner.header.id) ∨
      child.header.parent = none ∧ ∃ process, ctx.program.processOf child.header = some process ∧ Laws.Flow.Calls ctx.program owner process)) (member : owner ∈ ctx.program.elements) :
    ∀ one ∈ startsRun ctx scope level, ∀ t kind released, one.pick t = .ok (some (kind, released)) → ∃ subscription visit, K5bHung.Of ctx owner one subscription visit := by
  intro one inside t kind released picked
  unfold startsRun at inside
  obtain ⟨child, listed, made⟩ := List.mem_filterMap.mp inside
  obtain ⟨⟨eventSubProcess, subscription, interrupting⟩, start, rfl⟩ := Option.map_eq_some_iff.mp made
  unfold startOf at start
  obtain ⟨⟨header, payload⟩, typed, start⟩ := Option.bind_eq_some_iff.mp start
  obtain ⟨⟨_, _⟩, begins, same⟩ := Option.map_eq_some_iff.mp start
  cases same
  have named : child.header = header := Laws.Step.scope?_header typed
  subst named
  have ofKind := wired.starts begins
  obtain ⟨inProgram, above⟩ := hung child listed
  have located := wired.admits.named _ inProgram
  dsimp only at picked ⊢
  unfold startOne at picked ⊢
  cases event : startEvent? ctx child.header.id with
  | none =>
    simp only [event] at picked
    cases made : waitKind ctx (startArming ctx scope none interrupting t) subscription with
    | error => simp only [made] at picked; cases picked
    | ok found => cases found <;> (simp only [made] at picked; cases picked)
  | some first =>
    dsimp only
    obtain ⟨element, inElements, firstNamed, parented⟩ := Laws.Subscriptions.startEvent_under event
    have found := wired.admits.named _ inElements
    rw [firstNamed] at found
    obtain ⟨⟨startHeader, startPayload⟩, begun, parented⟩ := Option.bind_eq_some_iff.mp parented
    have startNamed := Laws.Step.start?_header begun
    dsimp only at parented
    rw [← startNamed] at parented
    refine ⟨subscription, .enters child, ?_⟩
    constructor
    · exact .start opens listed ⟨_, _, typed, ofKind⟩
    · show Kernel.subscription? ctx first = _
      unfold Kernel.subscription?
      rw [wired.admits.unbound _ (by rw [found]; rfl)]
      simp only [found, Option.bind_some, unstarted_event begun, Option.bind_none, begun, ← startNamed, parented, located, typed, begins, Option.map_some]
      rfl
    · exact fun picks holds => ⟨child, inProgram, .started ⟨_, _, typed, ofKind⟩ holds⟩
    · intro item element site
      rcases above with above | ⟨above, process, processed, calls⟩
      · exact .start site (element ▸ found) ⟨_, _, parented, located, above⟩
      · exact .called site (element ▸ found) parented located above processed member calls
    · intro item element site id hangs
      cases hangs with
      | start _ found' under =>
        obtain ⟨_, _, one, two, three⟩ := under
        rw [element, found] at found'; cases found'
        rw [parented] at one; cases one
        rw [located] at two; cases two
        exact .inl three
      | called _ found' one two three four five six =>
        rw [element, found] at found'; cases found'
        rw [parented] at one; cases one
        rw [located] at two; cases two
        exact .inr ⟨three, _, _, four, five, six, rfl⟩
      | wait at_ | boundary at_ | arm at_ => rw [site] at at_; cases at_
    · exact fun s kind released picked => waitPick_waits picked

/-! ## What each opening is picked by -/

/-- What the openings of a begin in `scope` read around it: the names `names` holds, and what names the scopes there. -/
inductive PickReads (v : UnitKey) (scope : ScopeOccurrenceId) (names : String → Prop) : Cell → Prop where
  | own {c} : Owns v c → PickReads v scope names c
  | clock : PickReads v scope names .clock
  | scope {x} : Above scope x → PickReads v scope names (.scope x)
  | binding {x name} : Above scope x → names name → PickReads v scope names (.binding x name)

/-- The frame `x` is `scope` or one the unit entered directly below it. -/
def Within (v : UnitKey) (scope x : ScopeOccurrenceId) : Prop := x = scope ∨ ∃ name index, x = scope.child name (.fresh v index)

theorem eval_reads {scope x : ScopeOccurrenceId} {names : String → Prop} {found : NameSet} (within : Within v scope x) (covers : ∀ name, Laws.IL.Holds found name → names name)
    {s' : State} (agree : ∀ c, PickReads v scope names c → c.Agree s s') : ∀ c, EvalAt x found c → c.Agree s s' := by
  intro c reads
  cases reads with
  | clock => exact agree _ .clock
  | seen reads =>
    rcases within with rfl | ⟨name, index, rfl⟩
    · cases reads with
      | scope above => exact agree _ (.scope above)
      | binding above held => exact agree _ (.binding above (covers _ held))
    · cases reads with
      | scope above => exact (above_child above).elim (fun same => by subst same; exact agree _ (.own (.scope ⟨_, rfl⟩))) fun above => agree _ (.scope above)
      | binding above held => exact (above_child above).elim (fun same => by subst same; exact agree _ (.own (.binding _ ⟨_, rfl⟩))) fun above => agree _ (.binding above (covers _ held))

/-- An opening changes no evaluation. -/
theorem still_eval {t : State} (still : Still s t) (program : Program) (x : ScopeOccurrenceId) : t.evalContext program x = s.evalContext program x := by
  obtain ⟨variables, same, alike⟩ := evalContext_sameAt (program := program) (scope := x) (names := { all := true }) (s := s) (s' := t) fun c reads => by
    cases reads with
    | clock => exact still.clock
    | seen reads =>
      cases reads with
      | scope => simp only [Cell.Agree, still.scopes]
      | binding => simp only [Cell.Agree, still.variables]
  rw [same, alike.every rfl]

theorem still_own {t : State} (still : Still s t) (host : OccurrenceId) (scope : ScopeOccurrenceId) : t.ownScope host scope = s.ownScope host scope := by
  unfold State.ownScope State.localScope? State.ownedBy
  rw [still.owners, still.scopes]

/-- What the state holds of the begin: the unit runs, the frames its host owns are its own entry's, and the scope occurrence the entry
entered, whose starts it opens, stands directly below the host's. -/
structure Site (v : UnitKey) (host : Occurrence) (boundaries : Bool) (opened : Option ScopeOccurrenceId) (s : State) : Prop where
  opening : Opening v s
  framing : boundaries = true → Framing host v s
  entered : ∀ x, opened = some x → (∃ name index, x = host.scope.child name (.fresh v index)) ∧ ∃ entry, s.scopeMap[x]? = some entry ∧
    entry.occurrence = some host.id ∧ entry.element = some host.element ∧ entry.parent = some host.scope ∧ entry.calledInstance = none

theorem Site.still {host : Occurrence} {boundaries : Bool} {opened : Option ScopeOccurrenceId} {t : State} (site : Site v host boundaries opened s) (at_ : Opening v t) (still : Still s t) :
    Site v host boundaries opened t where
  opening := at_
  framing asked := by unfold Framing; rw [still.owners, still.scopes]; exact site.framing asked
  entered := by rw [still.scopes]; exact site.entered

theorem armed_alike (wired : Wired ctx) {scope x y : ScopeOccurrenceId} {names : String → Prop} {subscription : Subscription} {repeats : Bool} (inner : Within v scope x) (outer : Within v scope y)
    (covers : ∀ name, Laws.IL.Holds (armingReads subscription.trigger) name → names name) {s' : State} (agree : ∀ c, PickReads v scope names c → c.Agree s s') :
    waitKind ctx { values := s'.evalContext ctx.program x, names := s'.evalContext ctx.program y, repeats, jobPriority := none } subscription =
      waitKind ctx { values := s.evalContext ctx.program x, names := s.evalContext ctx.program y, repeats, jobPriority := none } subscription := by
  obtain ⟨own, inside, alike⟩ := evalContext_sameAt (program := ctx.program) (eval_reads inner covers agree)
  obtain ⟨around, outside, alike'⟩ := evalContext_sameAt (program := ctx.program) (eval_reads outer covers agree)
  rw [inside, outside]
  exact Laws.Subscriptions.waitKind_reads wired.declared alike alike' ⟨(fun every => by cases every), fun name held => (by rcases held with held | held <;> cases held)⟩

end K5bHosted

#print axioms K5bHosted.openHost_run
#print axioms K5bHosted.openStarts_run
#print axioms K5bHosted.hostRun_of
#print axioms K5bHosted.startsRun_of
#print axioms K5bHosted.armed_alike
#print axioms K5bHosted.still_eval
