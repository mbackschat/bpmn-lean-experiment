module

public import Leads
public import Writes
import all Kernel.State
import all Kernel.State.Items
import all Kernel.State.Wait
import all Kernel.State.Busy
import all Kernel.Hooks
import all Kernel.IL.Types
import all Kernel.IL.Reads
import all Kernel.IL.Types.Work
import all Kernel.IL.Footprint
import all Kernel.Laws.IL.Reads
import all Kernel.Feature.Work
import all Kernel.Feature.Work.Call
import all Kernel.Feature.Scopes

/-! Scratch (K5b Q3, second half): the hooks that enter a frame or a Scope with the inputs of the begun element, or hold it.

They run on the occurrence of the begin, which the unit made or goes on with (`Mine`). -/

@[expose] public section

namespace K5bEnters

open Kernel Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge K5bOffered K5bWaking K5bWrites K5bLeaves K5bOpens K5bHosted K5bJobs K5bBegins
open Kernel.Laws.State hiding ordered HangsOn
open Kernel.Laws.IL (SameAt)
open Kernel.Laws.Hooks (Declared)
open Kernel.Laws.Flow (WorkUnit Walked Visit VisitRun)
open K5bAccuracy (Wired)

local instance : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t : State} {v : UnitKey}

/-! ## The frame -/

/-- What entering a frame of `name` for `occurrence` reads: the mappings evaluated in its scope occurrence, what names it in the
journal, and what it writes. -/
inductive FrameReads (name : ElementId) (occurrence : Occurrence) (names : NameSet) (s : State) : Cell → Prop where
  | evaluated {c} : EvalAt occurrence.scope names c → FrameReads name occurrence names s c
  | chain {x} : Above occurrence.scope x → FrameReads name occurrence names s (.scope x)
  | instanceId : FrameReads name occurrence names s .instanceId
  | entered {c} : EnterWrites name occurrence.scope (some occurrence.id) s c → FrameReads name occurrence names s c

def frameCells (name : ElementId) (occurrence : Occurrence) (names : NameSet) (s : State) : Kernel.Proofs.Concurrency.Equal.Footprint :=
  ⟨FrameReads name occurrence names s, EnterWrites name occurrence.scope (some occurrence.id) s⟩

theorem frame_covers {name : ElementId} {occurrence : Occurrence} {names : NameSet} (c : Cell) (written : (frameCells name occurrence names s).writes c) (_ : ¬ c.Scan) :
    (frameCells name occurrence names s).reads c := .entered written

theorem frame_key {name : ElementId} {occurrence : Occurrence} {names : NameSet} {s' : State} (agree : ∀ c, FrameReads name occurrence names s c → c.Agree s s') :
    s'.keyOf occurrence = s.keyOf occurrence :=
  keyOf_seen (fun c seen => by cases seen with | scope above => exact agree _ (.chain above)) (agree _ .instanceId)

/-- Entering the frame, with the inputs journalled as its owner's. -/
theorem owned_runs (name : ElementId) (occurrence : Occurrence) (names : NameSet) (locals : List (String × Value)) (frame : Bool) :
    Runs Any (fun u => .ok ((u.recordOwned occurrence locals).enterScope name occurrence.scope locals (some occurrence.id) frame)) (frameCells name occurrence names s) s := by
  have record : Runs Any (fun u => .ok (u.recordOwned occurrence locals, ())) (frameCells name occurrence names s) s := by
    refine ⟨LocalAt.step frame_covers fun s' _ agree => ⟨rfl, fun c => ?_⟩, fun _ _ _ _ failed => by cases failed⟩
    have run := agree _ (.entered .running)
    simp only [Cell.Agree, runningOf, Prod.mk.injEq] at run
    obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := run
    cases c
    case running => exact .inl ⟨.running, fun _ => by simp [Cell.Agree, runningOf, State.recordOwned, State.recordWrites, r1, r2, r3, r4, r5, r6, r7, frame_key agree]⟩
    all_goals exact .inr ⟨rfl, rfl⟩
  refine Runs.next (Then := Any) (g := fun _ u => .ok (u.enterScope name occurrence.scope locals (some occurrence.id) frame)) frame_covers record trivial (fun t _ ran => ?_) fun _ _ _ _ _ _ => trivial
  cases ran
  have entering := runs_of_local (enterScope_local (Holds := Any) name occurrence.scope locals (some occurrence.id) frame) (s := s.recordOwned occurrence locals) trivial
  have same : ∀ c, EnterWrites name occurrence.scope (some occurrence.id) (s.recordOwned occurrence locals) c → EnterWrites name occurrence.scope (some occurrence.id) s c := fun c written => by
    cases written with
    | running => exact .running
    | scope => exact .scope
    | binding => exact .binding _
    | bound => exact .bound
    | issue => exact .issue
    | position => exact .position
    | idled => exact .idled
    | owners moved => exact .owners moved
    | left listed => exact .left listed
  exact entering.widen (fun c written => .entered (same c written)) same frame_covers

/-! ## What a frame tells -/

theorem unentered {program : Program} (formed : WellFormed program s) (parent : ScopeOccurrenceId) (name : ElementId) :
    s.scopeMap[parent.child name (.fresh s.issuing s.issueNext)]? = none := by
  cases found : s.scopeMap[parent.child name (.fresh s.issuing s.issueNext)]? with
  | none => rfl
  | some entry => exact absurd (formed.distinct.scopesKeyed _ entry found) (scopes_fresh formed (parent := parent) (element := name) entry (mem_scopeList.mpr ⟨_, found⟩))

/-- Entering a frame writes what the unit owns and the index of what the frame's owner owns. -/
theorem entered_mine {program : Program} (formed : WellFormed program s) (issuing : s.issuing = v) {name : ElementId} {parent : ScopeOccurrenceId} {host : OccurrenceId} {c : Cell}
    (written : EnterWrites name parent (some host) s c) : Owns v c ∨ c = .owners host := by
  have none_ := unentered formed parent name
  cases written with
  | running => exact .inl .running
  | scope => exact .inl (.scope ⟨_, by rw [issuing]⟩)
  | binding => exact .inl (.binding _ ⟨_, by rw [issuing]⟩)
  | bound => exact .inl (.bound ⟨_, by rw [issuing]⟩)
  | issue => exact .inl (.issued ⟨_, by rw [issuing]⟩)
  | position => exact .inl (.issued ⟨_, by rw [issuing]⟩)
  | idled => rw [issuing]; exact .inl .idled
  | owners moved =>
    rcases moved with old | new
    · simp [ownerIn, entered, none_] at old
    · cases new; exact .inr rfl
  | left listed => simp [State.calledAt, entered, none_] at listed

/-- What the entry of `owner` at `place` asks of an effect: it reads what the element reads as it begins, and lies there. -/
structure Entered (ctx : Ctx) (owner : Element) (place : Place) (effect : Effect) : Prop where
  reads : ∀ name, Laws.IL.Holds (beginReads ctx.program owner) name → ∀ scope, effect.reads (scope, name)
  places : effect.places place

theorem frame_told {names : ElementId → String → Prop} {occurrence : Occurrence} {owner : Element} {effect : Effect} (formed : WellFormed ctx.program s) (issuing : s.issuing = v)
    (stands : occurrence.scope ∈ s.scopeMap) (covers : Entered ctx owner ⟨occurrence.scope, occurrence.element⟩ effect) (mine : Mine ctx.program v s effect occurrence.id)
    (name : ElementId) : Told names ctx.program v s effect (frameCells name occurrence (beginReads ctx.program owner) s) where
  writes c written := (entered_mine formed issuing written).elim .own fun same => same ▸ mine.wrote .owners
  reads c read := by
    cases read with
    | evaluated evaluated =>
      cases evaluated with
      | clock => exact .clock
      | seen seen =>
        cases seen with
        | scope above => exact .placed covers.places stands (.scope above)
        | binding above held => exact .binding covers.places stands above (covers.reads _ held _)
    | chain above => exact .placed covers.places stands (.scope above)
    | instanceId => exact .instanceId
    | entered written => exact (entered_mine formed issuing written).elim .own fun same => same ▸ mine.read .owners

/-- What an entry does: it reads what its element reads as it begins, and goes on with the begun occurrence, an instance of a
loop alone in its scope occurrence. -/
def enteringEffect (ctx : Ctx) (owner : Element) (host : Occurrence) (isInstance : Bool) : Effect where
  opens _ := False
  uses _ := False
  ends _ := False
  reads cell := Laws.IL.Holds (beginReads ctx.program owner) cell.2
  writes _ := False
  removes _ := False
  places := (· = ⟨host.scope, host.element⟩)
  acts := (· = host.id)
  sole x := isInstance = true ∧ x = host.scope

theorem entering_entered {owner : Element} {host : Occurrence} {isInstance : Bool} : Entered ctx owner ⟨host.scope, host.element⟩ (enteringEffect ctx owner host isInstance) := ⟨fun _ held _ => held, rfl⟩

/-- **Every visit that enters the element is charged with what it reads as it begins**, whether the walk stops there or runs through. -/
theorem entering_sound {owner : Element} {host : Occurrence} {isInstance : Bool} {bounded : Laws.Flow.Region → (Place → Prop) → Prop} {unit : WorkUnit} {chain : List ElementId}
    (walked : Walked ctx.program unit (.enters owner) chain) : Kernel.Proofs.Concurrency.Bridge.Sound ctx.program bounded (unit.account ctx.program) (enteringEffect ctx owner host isInstance) where
  reads cell held := by
    by_cases stops : Laws.Flow.Stops unit.walk owner
    · exact ⟨_, ⟨_, _, walked, .inl (.inl ⟨stops, rfl⟩)⟩, held⟩
    · refine ⟨_, ⟨_, _, walked, .inl (.inr ⟨stops, rfl⟩)⟩, ?_⟩
      show Laws.IL.Holds (footprint ctx.program owner).reads cell.2
      unfold footprint
      exact Laws.IL.NameSet.union_holds (.inl (Laws.IL.NameSet.union_holds (.inl (Laws.IL.NameSet.union_holds (.inl held)))))
  writes _ written := written.elim
  opens _ opened := opened.elim
  uses _ used := used.elim
  ends _ ended := ended.elim
  withdraws _ removed := removed.elim

/-! ## `enterEvent` -/

/-- A step that asks the state a question which may fail, and answers it. -/
theorem runs_question {α : Type} {Holds : State → Prop} {F : Kernel.Proofs.Concurrency.Equal.Footprint} (covers : ∀ c, F.writes c → ¬ c.Scan → F.reads c) {pick : State → Except Failure α}
    (same : ∀ t', Holds t' → (∀ c, F.reads c → c.Agree t t') → pick t' = pick t) : Runs Holds (fun u => (pick u).map fun answer => (u, answer)) F t := by
  refine ⟨fun t' held agree u a done => ?_, fun t' held agree e failed => ?_⟩
  · cases picked : pick t with
    | error => rw [picked] at done; cases done
    | ok answer =>
      rw [picked] at done; cases done
      refine ⟨t', by rw [same t' held agree, picked]; rfl, fun c => ⟨fun written scan => ?_, fun _ => ⟨.refl c _, .refl c _⟩⟩⟩
      by_cases keyed : c.Scan
      · exact scan keyed
      · exact agree c (covers c written keyed)
  · rw [same t' held agree]
    cases picked : pick t with
    | error e' => exact ⟨e', rfl⟩
    | ok => rw [picked] at failed; cases failed

/-- Mappings an element evaluates as it begins read alike in states that agree there. -/
theorem mapped_seen (declared : Declared ctx) {names : NameSet} {x : ScopeOccurrenceId} {s s' : State} (agree : ∀ c, EvalAt x names c → c.Agree s s') {mappings : List Mapping}
    (covers : ∀ {left right}, SameAt names left right → SameAt (mappingReads mappings) left right) :
    ctx.evaluateMappings (s'.evalContext ctx.program x) mappings = ctx.evaluateMappings (s.evalContext ctx.program x) mappings ∧
      ctx.requireMappings (s'.evalContext ctx.program x) mappings = ctx.requireMappings (s.evalContext ctx.program x) mappings := by
  obtain ⟨variables, same, alike⟩ := evalContext_sameAt (program := ctx.program) agree
  rw [same]
  exact ⟨Laws.Hooks.evaluateMappings_reads declared (covers alike), Laws.Hooks.requireMappings_reads declared (covers alike)⟩

/-- Entering the inputs' frame, where there is one. -/
theorem inputs_runs (framed : Bool) (header : Header) (occurrence : Occurrence) (names : NameSet) (inputs : List (String × Value)) :
    Runs Any (fun u => .ok (Feature.Work.enterInputs framed header inputs occurrence u, ())) (frameCells header.id occurrence names s) s := by
  by_cases bare : (inputs.isEmpty && !framed) = true
  · refine (runs_answer frame_covers (q := fun _ => ()) fun _ _ _ => rfl).map id fun u => ?_
    rw [Laws.Work.enterInputs_eq, ite_eq_left bare]; rfl
  · refine (owned_runs header.id occurrence names inputs true).map (fun _ => ()) fun u => ?_
    rw [Laws.Work.enterInputs_eq, ite_eq_right bare]; rfl

/-- **The second half of Q3 for `enterEvent`.** -/
theorem enterEvent_held (wired : Wired ctx) {occurrence : Occurrence} {owner : Element} {header : Header} {payload : EventPayload} (typed : owner.event? = some (header, payload))
    (formed : WellFormed ctx.program s) (issuing : s.issuing = v) (stands : occurrence.scope ∈ s.scopeMap) :
    Runs Any (lift (Registry.hooks.enterEvent ctx header payload occurrence)) (frameCells header.id occurrence (beginReads ctx.program owner) s) s ∧
      (∀ effect, Entered ctx owner ⟨occurrence.scope, occurrence.element⟩ effect → Mine ctx.program v s effect occurrence.id →
        Told (conditionReads ctx) ctx.program v s effect (frameCells header.id occurrence (beginReads ctx.program owner) s)) ∧
      ∀ bounded unit chain, Walked ctx.program unit (.enters owner) chain →
        Kernel.Proofs.Concurrency.Bridge.Sound ctx.program bounded (unit.account ctx.program) (enteringEffect ctx owner occurrence false) := by
  refine ⟨?_, fun effect covers mine => frame_told formed issuing stands covers mine _, fun _ _ _ walked => entering_sound walked⟩
  refine (Runs.next (Then := Any) (g := fun inputs u => .ok (Feature.Work.enterInputs (ctx.program.framesElement (.event header payload)) header inputs occurrence u, ())) frame_covers
    (runs_question frame_covers fun t' _ agree => (mapped_seen wired.declared (fun c read => agree c (.evaluated read)) (Laws.IL.eventInputReads_begins typed)).2) trivial
    (fun t inputs ran => ?_) fun _ _ _ _ _ _ => trivial).map id fun u => ?_
  · cases picked : ctx.requireMappings (s.evalContext ctx.program occurrence.scope) payload.envelope.inputs with
    | error => rw [picked] at ran; cases ran
    | ok => rw [picked] at ran; cases ran; exact inputs_runs _ header occurrence _ inputs
  · rw [Laws.Registry.hooks_enterEvent]
    unfold lift andThen Feature.Work.enterEvent
    cases found : ctx.requireMappings (u.evalContext ctx.program occurrence.scope) payload.envelope.inputs <;> simp [bind, Except.bind, Except.map, found]

/-! ## The occurrence held -/

/-- What holding `occurrence` reads: what it writes but the scans, and what names it in the journal. -/
inductive KeepReads (occurrence : Occurrence) (v : UnitKey) : Cell → Prop where
  | running : KeepReads occurrence v .running
  | idled : KeepReads occurrence v (.idled v)
  | held : KeepReads occurrence v (.held occurrence.id)
  | chain {x} : Above occurrence.scope x → KeepReads occurrence v (.scope x)
  | instanceId : KeepReads occurrence v .instanceId

/-- What it writes: the unit's own cells, the held entry, and each scan that entry enters. -/
inductive KeepWrites (occurrence : Occurrence) (v : UnitKey) : Cell → Prop where
  | running : KeepWrites occurrence v .running
  | idled : KeepWrites occurrence v (.idled v)
  | held : KeepWrites occurrence v (.held occurrence.id)
  | scanned {p} : p occurrence.id { scope := occurrence.scope } = true → KeepWrites occurrence v (.heldWhere p)

/-- The begin as it enters: the unit runs, its occurrence stands and is not held, and what it owns is the unit's. -/
structure Entry (ctx : Ctx) (v : UnitKey) (occurrence : Occurrence) (s : State) : Prop where
  formed : WellFormed ctx.program s
  bound : VarsBound s
  issuing : s.issuing = v
  recorded : s.occurrenceMap[occurrence.id]? = some occurrence
  unheld : s.slots.heldMap[occurrence.id]? = none
  framing : Framing occurrence v s

theorem keep_runs {occurrence : Occurrence} (at_ : Entry ctx v occurrence s) :
    Runs (Entry ctx v occurrence) (fun u => .ok (u.hold occurrence, ())) ⟨KeepReads occurrence v, KeepWrites occurrence v⟩ s := by
  refine ⟨LocalAt.step (fun c written keyed => ?_) fun s' at' agree => ⟨rfl, fun c => ?_⟩, fun _ _ _ _ failed => by cases failed⟩
  · cases written with
    | running => exact .running
    | idled => exact .idled
    | held => exact .held
    | scanned => exact absurd trivial keyed
  have run := agree _ .running
  simp only [Cell.Agree, runningOf, Prod.mk.injEq] at run
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := run
  have report := agree _ .idled
  have absent := at_.unheld
  have absent' := at'.unheld
  simp only [Cell.Agree] at report
  have key : s'.keyOf occurrence = s.keyOf occurrence :=
    keyOf_seen (fun c seen => by cases seen with | scope above => exact agree _ (.chain above)) (agree _ .instanceId)
  rw [Laws.Hooks.hold_eq, Laws.Hooks.hold_eq, putHeld_eq, putHeld_eq, key, at_.issuing, at'.issuing]
  cases c
  case running => exact .inl ⟨.running, fun _ => by simp [Cell.Agree, runningOf, r2, r3, r4, r5, r6, r7]⟩
  case held id =>
    by_cases same : occurrence.id = id
    · subst same; exact .inl ⟨.held, fun _ => by simp [Cell.Agree]⟩
    · refine .inr ⟨?_, ?_⟩ <;> simp [Cell.Agree, Std.ExtTreeMap.getElem?_insert, same]
  case heldWhere p =>
    cases hit : p occurrence.id { scope := occurrence.scope } with
    | true => exact .inl ⟨.scanned hit, fun before => filter_insert_same _ _ (before trivial)⟩
    | false => exact .inr ⟨filter_insert_out _ _ hit fun o found => (by rw [absent] at found; cases found),
        filter_insert_out _ _ hit fun o found => by rw [absent'] at found; cases found⟩
  case idled unit =>
    by_cases same : v = unit
    · subst same; exact .inl ⟨.idled, fun _ => by simp only [Cell.Agree, absent, absent']; exact idleReport_congr _ report⟩
    · exact .inr ⟨idleReport_other _ _ same, idleReport_other _ _ same⟩
  all_goals exact .inr ⟨rfl, rfl⟩

theorem folded_holds {α : Type} (reads : α → NameSet) : ∀ (members : List α) (init : NameSet) {name : String}, Laws.IL.Holds init name →
    Laws.IL.Holds (members.foldl (fun found member => found.union (reads member)) init) name
  | [], _, _, held => held
  | _ :: rest, _, _, held => folded_holds reads rest _ (Laws.IL.NameSet.union_holds (.inl held))

theorem folded_all {α : Type} (reads : α → NameSet) : ∀ (members : List α) (init : NameSet), init.all = true →
    (members.foldl (fun found member => found.union (reads member)) init).all = true
  | [], _, every => every
  | _ :: rest, _, every => folded_all reads rest _ (by simp [NameSet.union, every])

/-- **What an element's release waits for it reads as it begins**: a Data Association's source is an input mapping's or a Call's copy's, and a
loop's begin is charged with every name. -/
theorem release_begins {program : Program} {owner : Element} {name : String} (held : Laws.IL.Holds (releaseReads program owner) name) : Laws.IL.Holds (beginReads program owner) name := by
  rcases Laws.IL.releaseReads_holds_iff.mp held with ⟨mapping, inside, -, reads⟩ | loop
  · rcases List.mem_append.mp inside with input | copied
    · unfold beginReads
      cases found : owner.envelope? with
      | none => simp [found] at input
      | some envelope =>
        rw [found] at input
        exact Laws.IL.NameSet.union_holds (.inl (Laws.IL.NameSet.union_holds (.inl (Laws.IL.mappingReads_holds_iff.mpr ⟨mapping, by simpa using input, reads⟩))))
    · unfold callInputs at copied
      cases active : owner.activity? with
      | none => simp [active] at copied
      | some activity =>
        cases called : activity.2.work.call? with
        | none => simp [active, called] at copied
        | some work =>
          simp only [active, called, Option.bind_some, Option.map_some, Option.getD_some] at copied
          refine Laws.IL.NameSet.union_holds (.inr (Laws.IL.NameSet.union_holds (.inl ?_)))
          unfold workReads
          refine Laws.IL.NameSet.union_holds (.inr (Laws.IL.NameSet.union_holds (.inr ?_)))
          simp only [active, called, Option.map_some, Option.bind_some, Option.getD_some, callReads]
          exact folded_holds _ _ _ (Laws.IL.NameSet.union_holds (.inl (Laws.IL.mappingReads_holds_iff.mpr ⟨mapping, copied, reads⟩)))
  · unfold heldLoopReads at loop
    cases found : owner.envelope?.bind (·.multiInstance) with
    | none => split at loop <;> simp [found] at loop
    | some characteristics =>
      obtain ⟨envelope, at_, looped⟩ := Option.bind_eq_some_iff.mp found
      refine Laws.IL.NameSet.union_holds (.inl ?_)
      simp only [at_, Option.map_some, Option.getD_some, looped, Option.isSome_some]
      exact Laws.IL.NameSet.union_holds (.inr (.inl rfl))

theorem keep_told {names : ElementId → String → Prop} {occurrence : Occurrence} {owner : Element} {effect : Effect} (at_ : Entry ctx v occurrence s) (declared : ctx.program.element? occurrence.element = some owner)
    (stands : occurrence.scope ∈ s.scopeMap) (covers : Entered ctx owner ⟨occurrence.scope, occurrence.element⟩ effect) (mine : Mine ctx.program v s effect occurrence.id) :
    Told names ctx.program v s effect ⟨KeepReads occurrence v, KeepWrites occurrence v⟩ where
  writes c written := by
    cases written with
    | running => exact .own .running
    | idled => exact .own .idled
    | held => exact mine.wrote .held
    | scanned hit =>
      refine .holding mine (fun name awaits scope => ?_) hit
      obtain ⟨element, found, held⟩ := awaits
      rw [at_.formed.owned.occurrenceElements _ (mem_occurrenceList.mpr ⟨_, at_.recorded⟩)] at found
      cases declared.symm.trans found
      exact covers.reads _ (release_begins held) _
  reads c read := by
    cases read with
    | running => exact .own .running
    | idled => exact .own .idled
    | held => exact mine.read .held
    | chain above => exact .placed covers.places stands (.scope above)
    | instanceId => exact .instanceId

/-! ## An instance of a loop, its own frame -/

/-- What the inputs bound in the scope occurrence of an instance read and write: every name there, and what names it in the journal. -/
inductive InstanceReads (occurrence : Occurrence) (s : State) : Cell → Prop where
  | running : InstanceReads occurrence s .running
  | record : InstanceReads occurrence s (.record occurrence.id)
  | chain {x} : Above occurrence.scope x → InstanceReads occurrence s (.scope x)
  | instanceId : InstanceReads occurrence s .instanceId
  | named {c} : NamedReads occurrence.scope s c → InstanceReads occurrence s c
  | binding (name) : InstanceReads occurrence s (.binding occurrence.scope name)

inductive InstanceWrites (occurrence : Occurrence) : Cell → Prop where
  | running : InstanceWrites occurrence .running
  | binding (name) : InstanceWrites occurrence (.binding occurrence.scope name)

theorem instance_runs {occurrence : Occurrence} (at_ : Entry ctx v occurrence s) (stands : occurrence.scope ∈ s.scopeMap) (inputs : List (String × Value)) :
    Runs (Entry ctx v occurrence)
      (fun u => .ok ((u.recordWrites (u.bindingFacts occurrence.scope inputs (u.occurrenceSource occurrence.id))).bindLocals occurrence.scope inputs, ()))
      ⟨InstanceReads occurrence s, InstanceWrites occurrence⟩ s := by
  refine ⟨LocalAt.step (fun c written _ => ?_) fun s' at' agree => ⟨rfl, fun c => ?_⟩, fun _ _ _ _ failed => by cases failed⟩
  · cases written with
    | running => exact .running
    | binding name => exact .binding name
  have run := agree _ .running
  simp only [Cell.Agree, runningOf, Prod.mk.injEq] at run
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := run
  have held : s'.variables.getD occurrence.scope ∅ = s.variables.getD occurrence.scope ∅ := frame_ext fun name => agree _ (.binding name)
  have key : s'.keyOf occurrence = s.keyOf occurrence :=
    keyOf_seen (fun c seen => by cases seen with | scope above => exact agree _ (.chain above)) (agree _ .instanceId)
  have facts : s'.bindingFacts occurrence.scope inputs (s'.occurrenceSource occurrence.id) = s.bindingFacts occurrence.scope inputs (s.occurrenceSource occurrence.id) := by
    unfold State.bindingFacts State.occurrenceSource State.occurrence?
    rw [at_.recorded, at'.recorded, held, scopeName_seen fun c reads => agree c (.named reads)]
    have itself : (some occurrence).filter (fun o => o.id == occurrence.id) = some occurrence := by simp
    rw [itself]
    show State.entryFacts _ (.occurrence (s'.keyOf occurrence)) _ _ = State.entryFacts _ (.occurrence (s.keyOf occurrence)) _ _
    rw [key]
  have there : occurrence.scope ∈ s'.scopeMap := by
    have := agree _ (.chain (List.suffix_refl _))
    simp only [Cell.Agree] at this
    exact Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [this]; exact Std.ExtTreeMap.mem_iff_isSome_getElem?.mp stands)
  have some_ := at_.bound.isSome stands
  have some' := at'.bound.isSome there
  rw [facts, bindLocals_eq, bindLocals_eq]
  cases c
  case running => exact .inl ⟨.running, fun _ => by simp [Cell.Agree, runningOf, State.recordWrites, r1, r2, r3, r4, r5, r6, r7]⟩
  case binding x name =>
    by_cases same : occurrence.scope = x
    · subst same; exact .inl ⟨.binding name, fun _ => by simp [Cell.Agree, State.recordWrites, held]⟩
    · refine .inr ⟨?_, ?_⟩ <;> simp [Cell.Agree, State.recordWrites, Std.ExtTreeMap.getElem?_insert, same]
  case bound x =>
    by_cases same : occurrence.scope = x
    · subst same; refine .inr ⟨?_, ?_⟩ <;> simp [Cell.Agree, State.recordWrites, some_, some']
    · refine .inr ⟨?_, ?_⟩ <;> simp [Cell.Agree, State.recordWrites, Std.ExtTreeMap.getElem?_insert, same]
  all_goals exact .inr ⟨rfl, rfl⟩

theorem instance_told {names : ElementId → String → Prop} {occurrence : Occurrence} {effect : Effect} (stands : occurrence.scope ∈ s.scopeMap) {element : ElementId} (places : effect.places ⟨occurrence.scope, element⟩)
    (free : ∀ x, s.slots.compensation.holders.getD x ∅ = ∅) (mine : Mine ctx.program v s effect occurrence.id) (alone : Solely v s effect occurrence.scope) :
    Told names ctx.program v s effect ⟨InstanceReads occurrence s, InstanceWrites occurrence⟩ where
  writes c written := by
    cases written with
    | running => exact .own .running
    | binding name => exact .solely alone ⟨name, rfl⟩
  reads c read := by
    cases read with
    | running => exact .own .running
    | record => exact mine.read .record
    | chain above => exact .placed places stands (.scope above)
    | instanceId => exact .instanceId
    | named named => exact .named places stands (List.suffix_refl _) (free _) named
    | binding name => exact .solely alone ⟨name, rfl⟩

/-! ## `enterActivity` -/

/-- The entry's cells: those of its inputs' frame and of the held occurrence, whichever it takes, and an instance's own scope occurrence's. -/
def entryCells (name : ElementId) (occurrence : Occurrence) (names : NameSet) (v : UnitKey) (isInstance : Bool) (s : State) : Kernel.Proofs.Concurrency.Equal.Footprint where
  reads c := FrameReads name occurrence names s c ∨ KeepReads occurrence v c ∨ Owns v c ∨ isInstance = true ∧ InstanceReads occurrence s c
  writes c := EnterWrites name occurrence.scope (some occurrence.id) s c ∨ KeepWrites occurrence v c ∨ isInstance = true ∧ InstanceWrites occurrence c

theorem entry_covers {name : ElementId} {occurrence : Occurrence} {names : NameSet} {isInstance : Bool} (c : Cell) (written : (entryCells name occurrence names v isInstance s).writes c)
    (keyed : ¬ c.Scan) : (entryCells name occurrence names v isInstance s).reads c := by
  rcases written with entered | kept | ⟨yes, bound⟩
  · exact .inl (.entered entered)
  · cases kept with
    | running => exact .inr (.inl .running)
    | idled => exact .inr (.inl .idled)
    | held => exact .inr (.inl .held)
    | scanned => exact absurd trivial keyed
  · cases bound with
    | running => exact .inr (.inl .running)
    | binding name => exact .inr (.inr (.inr ⟨yes, .binding name⟩))

/-- Entering the Activity's frame, its own or an instance's. -/
theorem local_runs {header : Header} {payload : ActivityPayload} {occurrence : Occurrence} (at_ : Entry ctx v occurrence s) (stands : occurrence.scope ∈ s.scopeMap) (names : NameSet) (inputs : List (String × Value)) :
    Runs (Entry ctx v occurrence) (fun u => .ok (Feature.Work.enterLocal ctx.program header payload inputs occurrence u, ()))
      (entryCells header.id occurrence names v (Feature.Work.instanceFrames payload) s) s := by
  unfold Feature.Work.enterLocal
  cases frames : Feature.Work.instanceFrames payload with
  | true =>
    simp only [ite_true]
    exact (instance_runs at_ stands inputs).widen (fun _ read => .inr (.inr (.inr ⟨rfl, read⟩))) (fun _ written => .inr (.inr ⟨rfl, written⟩)) entry_covers
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    have one := (inputs_runs (s := s) (ctx.program.framesElement (.activity header payload)) header occurrence names inputs).widen (G := entryCells header.id occurrence names v false s)
      (fun _ => .inl) (fun _ => .inl) entry_covers
    exact ⟨fun s' _ agree => one.located s' trivial agree, fun s' _ agree => one.fails s' trivial agree⟩

/-- Two states a run is told from agree, after it, wherever they agreed before. -/
theorem runs_carries {Holds : State → Prop} {f : State → State} {F : Kernel.Proofs.Concurrency.Equal.Footprint} (runs : Runs Holds (fun u => .ok (f u, ())) F s) {s' : State} (holds : Holds s')
    (agree : ∀ c, F.reads c → c.Agree s s') {c : Cell} (keyed : ¬ c.Scan) (same : c.Agree s s') : c.Agree (f s) (f s') := by
  obtain ⟨t', ran, cells⟩ := runs.located s' holds agree (f s) () rfl
  cases ran
  by_cases written : F.writes c
  · exact (cells c).1 written fun scan => absurd scan keyed
  · have kept := (cells c).2 written
    exact kept.1.symm.trans (same.trans kept.2)

theorem framing_entered {occurrence : Occurrence} (formed : WellFormed ctx.program s) (issuing : s.issuing = v) (framing : Framing occurrence v s) (name : ElementId) (locals : List (String × Value)) (frame : Bool) :
    Framing occurrence v ((s.recordOwned occurrence locals).enterScope name occurrence.scope locals (some occurrence.id) frame).1 := by
  subst issuing
  have none_ := unentered formed occurrence.scope name
  intro x inside
  rw [enterScope_eq] at inside ⊢
  simp only [State.recordOwned, State.recordWrites, ownerIn, none_, Option.bind_none, ownersDrop] at inside ⊢
  by_cases same : occurrence.scope.child name (.fresh s.issuing s.issueNext) = x
  · subst same
    exact ⟨⟨name, _, rfl⟩, fun entry found => by simp at found; rw [← found]⟩
  · have old : x ∈ s.owners.getD occurrence.id ∅ := by
      simpa [ownersPut, settled, Std.ExtTreeMap.getD_insert, Std.ExtTreeMap.mem_insert, same] using inside
    refine ⟨(framing x old).1, fun entry found => (framing x old).2 entry ?_⟩
    simpa [Std.ExtTreeMap.getElem?_insert, same] using found

theorem owned_unscanned {c : Cell} (own : Owns v c) : ¬ c.Scan := by cases own <;> exact id

/-- **The frame a Call's copies are read in reads alike after the entry**, whether it entered one or stays in its occurrence's scope occurrence. -/
theorem framed_seen {name : ElementId} {occurrence : Occurrence} {names : NameSet} {f : State → State} (runs : Runs Any (fun u => .ok (f u, ())) (frameCells name occurrence names s) s)
    (framing : Framing occurrence v (f s)) {s' : State} (agree : ∀ c, FrameReads name occurrence names s c ∨ Owns v c → c.Agree s s') :
    (f s').ownScope occurrence.id occurrence.scope = (f s).ownScope occurrence.id occurrence.scope ∧
      ∀ c, EvalAt ((f s).ownScope occurrence.id occurrence.scope) names c → c.Agree (f s) (f s') := by
  have after : ∀ {c : Cell}, ¬ c.Scan → FrameReads name occurrence names s c ∨ Owns v c → c.Agree (f s) (f s') := fun keyed read =>
    runs_carries runs trivial (fun c read => agree c (.inl read)) keyed (agree _ read)
  obtain ⟨same, inner⟩ := ownScope_framed (after id (.inl (.entered (.owners (.inr rfl))))) framing fun c owned => after (owned_unscanned owned) (.inr owned)
  refine ⟨same, fun c read => ?_⟩
  cases read with
  | clock => exact after id (.inl (.evaluated .clock))
  | seen read =>
    rcases inner with stays | ⟨inside, index, child⟩
    · rw [stays] at read
      cases read with
      | scope above => exact after id (.inl (.chain above))
      | binding above held => exact after id (.inl (.evaluated (.seen (.binding above held))))
    · rw [child] at read
      cases read with
      | scope above => exact (above_child above).elim (fun same => by subst same; exact after id (.inr (.scope ⟨_, rfl⟩))) fun above => after id (.inl (.chain above))
      | binding above held =>
        exact (above_child above).elim (fun same => by subst same; exact after id (.inr (.binding _ ⟨_, rfl⟩))) fun above => after id (.inl (.evaluated (.seen (.binding above held))))

/-- What a Call copies in is among what it reads as it begins. -/
theorem copies_begins {program : Program} {owner : Element} {header : Header} {payload : ActivityPayload} {work : CallWork} (typed : owner.activity? = some (header, payload)) (called : payload.work.call? = some work)
    {left right : List (String × Value)} (same : SameAt (beginReads program owner) left right) : SameAt (mappingReads (copiedMappings work.inputs)) left right :=
  (Laws.IL.callInputs_begins typed called same).of
    (fun every => folded_all _ _ _ (by simp [copyReads, NameSet.union, every]))
    fun _ held => folded_holds _ _ _ (Laws.IL.NameSet.union_holds (.inl held))

/-- Whether a Call's copies have a source, asked in the frame it entered. -/
def unavailable (ctx : Ctx) (header : Header) (payload : ActivityPayload) (occurrence : Occurrence) (inputs : List (String × Value)) (u : State) : Bool :=
  payload.work.call?.any (Feature.Work.Call.inputsUnavailable ctx · occurrence (Feature.Work.enterLocal ctx.program header payload inputs occurrence u))

theorem unavailable_seen (wired : Wired ctx) {occurrence : Occurrence} {owner : Element} {header : Header} {payload : ActivityPayload} (typed : owner.activity? = some (header, payload))
    (at_ : Entry ctx v occurrence s) (inputs : List (String × Value)) {s' : State}
    (agree : ∀ c, FrameReads header.id occurrence (beginReads ctx.program owner) s c ∨ Owns v c → c.Agree s s') :
    unavailable ctx header payload occurrence inputs s' = unavailable ctx header payload occurrence inputs s := by
  unfold unavailable
  cases called : payload.work.call? with
  | none => rfl
  | some work =>
    simp only [Option.any_some, Laws.Work.enterLocal_call called]
    have framing : Framing occurrence v (Feature.Work.enterInputs (ctx.program.framesElement (.activity header payload)) header inputs occurrence s) := by
      rw [Laws.Work.enterInputs_eq]
      split
      · exact at_.framing
      · exact framing_entered at_.formed at_.issuing at_.framing _ _ _
    obtain ⟨same, alike⟩ := framed_seen (inputs_runs _ header occurrence (beginReads ctx.program owner) inputs) framing agree
    unfold Feature.Work.Call.inputsUnavailable
    rw [same, (mapped_seen wired.declared alike (copies_begins typed called)).1]

/-- What the entry goes on with once its inputs are evaluated: it holds the occurrence, or enters its frame. -/
def entering (ctx : Ctx) (header : Header) (payload : ActivityPayload) (occurrence : Occurrence) : Option (List (String × Value)) → State → Except Failure (State × Option (List (String × Value)))
  | none, u => .ok (u.hold occurrence, none)
  | some inputs, u => if unavailable ctx header payload occurrence inputs u = true then .ok (u.hold occurrence, none)
      else .ok (Feature.Work.enterLocal ctx.program header payload inputs occurrence u, some inputs)

/-- **The second half of Q3 for `enterActivity`**, whose User Task properties admission refuses, so it writes nothing outward. -/
theorem enterActivity_held (wired : Wired ctx) {occurrence : Occurrence} {owner : Element} {header : Header} {payload : ActivityPayload} (declared : ctx.program.element? occurrence.element = some owner)
    (typed : owner.activity? = some (header, payload)) (at_ : Entry ctx v occurrence s) (stands : occurrence.scope ∈ s.scopeMap) (free : ∀ x, s.slots.compensation.holders.getD x ∅ = ∅) :
    Runs (Entry ctx v occurrence) (Registry.hooks.enterActivity ctx header payload occurrence)
        (entryCells header.id occurrence (beginReads ctx.program owner) v (Feature.Work.instanceFrames payload) s) s ∧
      (∀ effect, Entered ctx owner ⟨occurrence.scope, occurrence.element⟩ effect → Mine ctx.program v s effect occurrence.id →
        (Feature.Work.instanceFrames payload = true → Solely v s effect occurrence.scope) →
        Told (conditionReads ctx) ctx.program v s effect (entryCells header.id occurrence (beginReads ctx.program owner) v (Feature.Work.instanceFrames payload) s)) ∧
      ∀ bounded unit chain, Walked ctx.program unit (.enters owner) chain →
        Kernel.Proofs.Concurrency.Bridge.Sound ctx.program bounded (unit.account ctx.program) (enteringEffect ctx owner occurrence (Feature.Work.instanceFrames payload)) := by
  refine ⟨?_, fun effect covers mine alone => ⟨fun c written => ?_, fun c read => ?_⟩, fun _ _ _ walked => entering_sound walked⟩
  · have holds : ∀ answer : Option (List (String × Value)), Runs (Entry ctx v occurrence) (fun u => .ok (u.hold occurrence, answer))
        (entryCells header.id occurrence (beginReads ctx.program owner) v (Feature.Work.instanceFrames payload) s) s := fun answer =>
      ((keep_runs at_).widen (G := entryCells header.id occurrence (beginReads ctx.program owner) v (Feature.Work.instanceFrames payload) s) (fun _ read => .inr (.inl read)) (fun _ written => .inr (.inl written)) entry_covers).map (fun _ => answer) fun _ => rfl
    refine (Runs.next (Then := Entry ctx v occurrence) (g := entering ctx header payload occurrence) entry_covers
      (runs_question entry_covers fun t' _ agree => (mapped_seen wired.declared (mappings := payload.envelope.inputs) (fun c read => agree c (.inl (.evaluated read))) fun same => ?_).1) at_ (fun t inputs ran => ?_)
      fun s' t _ held _ ran => ?_).map id fun u => ?_
    · have envelope : owner.envelope? = some payload.envelope := by cases owner <;> simp_all [Element.activity?, Element.envelope?]
      have read := Laws.IL.SameAt.left same
      simp only [envelope, Option.map_some, Option.getD_some] at read
      exact Laws.IL.SameAt.left read
    · cases picked : ctx.evaluateMappings (s.evalContext ctx.program occurrence.scope) payload.envelope.inputs with
      | error => rw [picked] at ran; cases ran
      | ok =>
        rw [picked] at ran; cases ran
        cases inputs with
        | none => exact holds none
        | some inputs =>
          refine runs_branch at_ (fun t' _ agree => unavailable_seen wired typed at_ inputs fun c read => agree c (read.imp id fun own => .inr (.inl own))) (fun _ => holds none) fun _ => ?_
          exact (local_runs at_ stands _ inputs).map (fun _ => some inputs) fun _ => rfl
    · cases picked : ctx.evaluateMappings (s'.evalContext ctx.program occurrence.scope) payload.envelope.inputs with
      | error => rw [picked] at ran; cases ran
      | ok => rw [picked] at ran; cases ran; exact held
    · have bare : (payload.work.user?.map (·.properties)).getD [] = [] := by
        cases user : payload.work.user? with
        | none => rfl
        | some task =>
          have isUser : payload.work = .user task := by cases work : payload.work <;> simp_all [Work.user?]
          have member : Element.activity header payload ∈ ctx.program.elements := by
            have inside := List.mem_of_find?_eq_some declared
            cases owner <;> simp_all [Element.activity?]
          exact Laws.AdmissionRegistry.unpropertied_of_admit wired.stage.admitted member isUser
      rw [Laws.Registry.hooks_enterActivity]
      unfold andThen Feature.Work.enterActivity
      cases found : ctx.evaluateMappings (u.evalContext ctx.program occurrence.scope) payload.envelope.inputs with
      | error => simp [bind, Except.bind, Except.map, found, bare]
      | ok inputs =>
        cases inputs with
        | none => simp [bind, Except.bind, Except.map, found, bare, entering]
        | some inputs =>
          simp only [bind, Except.bind, Except.map, found, bare, entering, List.isEmpty_nil, ite_true, unavailable]
          split <;> simp_all
  · rcases written with entered | kept | ⟨yes, bound⟩
    · exact (frame_told at_.formed at_.issuing stands covers mine _).writes c entered
    · exact (keep_told at_ declared stands covers mine).writes c kept
    · exact (instance_told stands covers.places free mine (alone yes)).writes c bound
  · rcases read with frame | kept | own | ⟨yes, bound⟩
    · exact (frame_told at_.formed at_.issuing stands covers mine _).reads c frame
    · exact (keep_told at_ declared stands covers mine).reads c kept
    · exact .own own
    · exact (instance_told stands covers.places free mine (alone yes)).reads c bound

end K5bEnters

#print axioms K5bEnters.enterActivity_held

#print axioms K5bEnters.enterEvent_held
