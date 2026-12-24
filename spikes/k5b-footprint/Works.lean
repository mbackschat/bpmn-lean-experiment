module

public import Thrown
import all Kernel.State
import all Kernel.State.Items
import all Kernel.State.Wait
import all Kernel.State.Busy
import all Kernel.Hooks
import all Kernel.Registry
import all Kernel.IL.Types.Options
import all Kernel.IL.Types
import all Kernel.IL.Types.Work
import all Kernel.IL.Reads
import all Kernel.IL.Footprint
import all Kernel.Laws.IL.Reads
import all Kernel.Laws.Flow.Walk
import all Kernel.Feature.Subscriptions
import all Kernel.Feature.Subscriptions.Conditions
import all Kernel.Feature.Data
import all Kernel.Feature.Decision
import all Kernel.Feature.Work
import all Kernel.Feature.Work.UserTask

/-! Scratch (K5b Q3, second half): `behaveActivity` for every work but a Call's, which `Calls` proves. The occurrence may be one an earlier
unit issued: a release and a loop's next instance go on with one.

A task that waits opens its one item with what it evaluated; one that waits for nothing queues its completion; a decision journals its
evaluation and writes its result, at once where a loop's instance has to offer it before the loop goes on. -/

@[expose] public section

namespace K5bWorks

open Kernel Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge K5bOffered K5bWaking K5bQueues K5bLeaves K5bHosted K5bJobs K5bBegins K5bEnters K5bWrites K5bRaised K5bThrown K5bContests
open Kernel.Laws.State hiding ordered HangsOn
open Kernel.Laws.IL (SameAt)
open K5bAccuracy (Wired)
open Kernel.Laws.Flow (WorkUnit Walked Visit Region Stops)
open Kernel.Feature.Subscriptions (conditionOf?)
open Kernel.Feature.Work

local instance : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s : State} {v : UnitKey}

/-! ## A decision reads its table's inputs -/

theorem mapM_same {α β ε : Type} {f g : α → Except ε β} : ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.mapM f = l.mapM g
  | [], _ => rfl
  | a :: rest, same => by
    rw [List.mapM_cons, List.mapM_cons, same a (List.mem_cons_self ..), mapM_same fun b inside => same b (List.mem_cons_of_mem _ inside)]

theorem runDecision_reads {program : Program} {owner : Element} {header : Header} {payload : ActivityPayload} {work : RuleWork} (typed : owner.activity? = some (header, payload))
    (rule : payload.work = .rule work) {left right : List (String × Value)} (same : SameAt (beginReads program owner) left right) :
    Feature.Decision.runDecision program (program.caller header) work right = Feature.Decision.runDecision program (program.caller header) work left := by
  unfold Feature.Decision.runDecision Program.decisionFor?
  cases found : program.decisionSelected? (program.caller header) work with
  | none => rfl
  | some pair =>
    obtain ⟨resource, decision⟩ := pair
    simp only [Option.map_some]
    cases logic : decision.logic with
    | literalExpression | foreign => rfl
    | table table =>
      have equal : Feature.Decision.tableResults table right = Feature.Decision.tableResults table left := by
        unfold Feature.Decision.tableResults
        rw [mapM_same (f := Feature.Decision.readInput right) (g := Feature.Decision.readInput left) fun input listed => ?_]
        unfold Feature.Decision.readInput
        cases reads : input.expression with
        | foreign => rfl
        | «variable» name =>
          have shape : owner = .activity header { work := .rule work, envelope := payload.envelope } := by
            obtain ⟨work', envelope⟩ := payload
            cases owner <;> simp_all [Element.activity?]
          rw [shape] at same
          have found := same.named name (Laws.IL.beginReads_rule program header work payload.envelope found logic listed reads)
          cases input.typeRef with
          | none => rfl
          | some => dsimp only; rw [found]
      simp only [equal]

/-- A decision writes its result variable alone. -/
theorem runDecision_writes {program : Program} {caller : CallerRef} {work : RuleWork} {variables writes : List (String × Value)} {evaluation : DecisionEvaluation}
    (ran : Feature.Decision.runDecision program caller work variables = .ok (writes, evaluation)) : ∀ entry ∈ writes, entry.1 ∈ (Work.rule work).results := by
  unfold Feature.Decision.runDecision at ran
  simp only [bind, Except.bind] at ran
  repeat' split at ran
  all_goals first | (cases ran; done) | (cases ran; intro entry inside; simp_all [Work.results])

/-! ## What the work does -/

/-- What a task's behaviour decides from what it reads. -/
inductive Doing where
  | opens (kind : OpenKind)
  | queues (signals : List Signal)
  /-- A decision's evaluation, the writes that apply at once and what it queues. -/
  | decides (fact : DecisionFact) (now : List (String × Value)) (signals : List Signal)

def decided (fact : DecisionFact) : Writer := { rule := .outward, source := .occurrence fact.occurrence }

def Doing.act (ctx : Ctx) (occurrence : Occurrence) : Doing → State → Outcome
  | .opens kind, u => .ok (u.openItem kind occurrence)
  | .queues signals, u => .ok (queue signals u)
  | .decides fact now signals, u => (Feature.Data.writeOutputs ctx occurrence.scope now (decided fact) (u.recordDecision fact)).bind fun t => .ok (queue signals t)

def inner (ctx : Ctx) (occurrence : Occurrence) (u : State) : EvalContext := u.evalContext ctx.program (u.ownScope occurrence.id occurrence.scope)

/-- Whether a token, a loop's body or a compensation run began the occurrence. -/
def tokened (payload : ActivityPayload) (occurrence : Occurrence) (arrived : State) : Bool :=
  occurrence.incoming.isSome || payload.envelope.multiInstance.isSome || (scopeRole arrived occurrence.scope == .compensationHandler)

def deciding (ctx : Ctx) (header : Header) (work : RuleWork) (occurrence : Occurrence) (u : State) : Except Failure Doing :=
  (ctx.requireFrame u occurrence.element occurrence.id).bind fun _ =>
    (Feature.Decision.runDecision ctx.program (ctx.program.caller header) work (inner ctx occurrence u).variables).map fun (writes, evaluation) =>
      let fact : DecisionFact := { occurrence := u.keyOf occurrence, evaluation }
      let leave : Signal := .complete occurrence.id .outgoing (.activity .activityLocals writes []) .outward
      if occurrence.continuation.body?.isSome then .decides fact writes [leave]
      else .decides fact [] ((if writes.isEmpty then [] else [.write (u.ownScope occurrence.id occurrence.scope) writes (decided fact)]) ++ [leave])

def doing (ctx : Ctx) (header : Header) (payload : ActivityPayload) (occurrence : Occurrence) (inputs : List (String × Value)) (begun : Bool) (u : State) : Except Failure Doing :=
  match payload.work with
  | .none | .manual => .ok (.queues [.complete occurrence.id .outgoing (.activity .outputSet [] []) .outward])
  | .user task => (userTaskDetail ctx (inner ctx occurrence u) task inputs).map fun detail => .opens (.userTask detail)
  | .receive work => if !begun then .error (.unsupported "scope-implicit-start") else
    .ok (.opens (.message { channel := work.message.channel, payload := !work.dataOutputs.isEmpty }))
  | .service work => .ok (.opens (.effect { protocol := work.protocol, operation := work.operation, arguments := inputs, issuer := ctx.issuer, priority := none }))
  | .send _ => .error (.unsupported "work-send")
  | .script _ => .ok (.opens (.effect { protocol := scriptProtocol, operation := "javascript", issuer := ctx.issuer
                                        arguments := ((inner ctx occurrence u).variables.foldl (fun (kept : Variables) entry => kept.insertIfNew entry.1 entry.2) ∅).toList }))
  | .rule work => deciding ctx header work occurrence u
  | .call _ => .error (.unsupported "scope-implicit-start")

theorem behave_picks (wired : Wired ctx) {header : Header} {payload : ActivityPayload} (uncalled : payload.work.call? = none) (occurrence : Occurrence) (inputs : List (String × Value))
    (arrived u : State) (unframed : occurrence.continuation.body?.isSome = true → u.ownScope occurrence.id occurrence.scope = occurrence.scope) :
    behaveActivity Registry.workHooks Feature.Data.writeOutputs ctx header payload occurrence inputs arrived u =
      (doing ctx header payload occurrence inputs (tokened payload occurrence arrived) u).bind fun does => does.act ctx occurrence u := by
  have quiet : asyncBefore ctx u occurrence = false := behind_unmarked (unmarked wired) _
  have issued : ctx.recordedIssuer u false = .ok ctx.issuer := issuer_recorded wired false u
  unfold behaveActivity doing
  cases kind : payload.work with
  | none | manual => rfl
  | user task =>
    dsimp only [inner]
    cases userTaskDetail ctx (u.evalContext ctx.program (u.ownScope occurrence.id occurrence.scope)) task inputs <;> rfl
  | receive work =>
    dsimp only
    have same : (occurrence.incoming.isSome || payload.envelope.multiInstance.isSome || (scopeRole arrived occurrence.scope == .compensationHandler)) = tokened payload occurrence arrived := rfl
    rw [same]
    cases tokened payload occurrence arrived <;> rfl
  | service work =>
    dsimp only
    rw [quiet, issued, K5bPriced.untasked wired.stage.admitted, crossJob_unmarked (unmarked wired)]
    simp only [bind, Except.bind, jobPriority, ite_self]
    rfl
  | send => rfl
  | script work =>
    dsimp only
    rw [quiet, issued, crossJob_unmarked (unmarked wired)]
    rfl
  | rule work =>
    dsimp only
    unfold evaluateDecision deciding
    have hook : Registry.workHooks.runDecision = Feature.Decision.runDecision := rfl
    rw [hook]
    cases ctx.requireFrame u occurrence.element occurrence.id with
    | error => rfl
    | ok =>
      simp only [bind, Except.bind, inner]
      cases Feature.Decision.runDecision ctx.program (ctx.program.caller header) work (u.evalContext ctx.program (u.ownScope occurrence.id occurrence.scope)).variables with
      | error => rfl
      | ok made =>
        obtain ⟨writes, evaluation⟩ := made
        have keyed : ∀ fact, (u.recordDecision fact).keyOf occurrence = u.keyOf occurrence := fun fact => by
          unfold State.keyOf; rw [instanceOf_congr (s := u) (t := u.recordDecision fact) rfl rfl]
        simp only [Except.map, keyed]
        by_cases looping : occurrence.continuation.body?.isSome = true
        · rw [ite_eq_left looping, unframed looping, ite_eq_left looping]
          cases writes with
          | nil => simp only [List.isEmpty_nil, ite_true]; rfl
          | cons entry rest =>
            simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false]
            show _ = (Feature.Data.writeOutputs ctx occurrence.scope (entry :: rest) { rule := .outward, source := .occurrence (u.keyOf occurrence) } (u.recordDecision { occurrence := u.keyOf occurrence, evaluation })).bind _
            cases Feature.Data.writeOutputs ctx occurrence.scope (entry :: rest) { rule := .outward, source := .occurrence (u.keyOf occurrence) } (u.recordDecision { occurrence := u.keyOf occurrence, evaluation }) <;> rfl
        · rw [ite_eq_right looping, ite_eq_right looping]
          cases writes with
          | nil => simp only [List.isEmpty_nil, ite_true]; rfl
          | cons entry rest => simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false]; rfl
  | call work => rw [kind] at uncalled; cases uncalled

/-! ## What it reads -/

/-- What a task's behaviour finds: its occurrence begun, waiting for nothing and owning no frame but its own entry's, a loop's instance none. -/
structure Behaving (v : UnitKey) (occurrence : Occurrence) (s : State) : Prop where
  begun : Begun occurrence v s
  framing : Framing occurrence v s
  unwaiting : ∀ index, s.openItems[(⟨occurrence.id, .wait, .fresh v index⟩ : ItemKey)]? = none
  sound : Sound s
  unframed : occurrence.continuation.body?.isSome = true → s.ownScope occurrence.id occurrence.scope = occurrence.scope

abbrev WorkReads (ctx : Ctx) (v : UnitKey) (owner : Element) (occurrence : Occurrence) (c : Cell) : Prop :=
  PickReads v (· = occurrence.id) occurrence.scope (Laws.IL.Holds (beginReads ctx.program owner)) c ∨ c = .instanceId

theorem doing_seen (wired : Wired ctx) {header : Header} {payload : ActivityPayload} {owner : Element} (typed : owner.activity? = some (header, payload)) {occurrence : Occurrence}
    {inputs : List (String × Value)} {begun : Bool} (framing : Framing occurrence v s) {s' : State}
    (agree : ∀ c, WorkReads ctx v owner occurrence c → c.Agree s s') : doing ctx header payload occurrence inputs begun s' = doing ctx header payload occurrence inputs begun s := by
  have picked := fun c read => agree c (.inl read)
  obtain ⟨same, within⟩ := ownScope_framed (picked _ (.host rfl)) framing fun c owned => picked c (.own owned)
  obtain ⟨variables, inside, alike⟩ := evalContext_sameAt (program := ctx.program) (eval_reads within (fun _ => id) picked)
  unfold doing
  cases kind : payload.work with
  | none | manual | receive | service | send | call => rfl
  | user task =>
    dsimp only [inner]
    rw [same, inside, Laws.Work.userTaskDetail_reads wired.declared (Laws.IL.userReads_begins typed (by rw [kind]; rfl) alike)]
  | script work =>
    dsimp only [inner]
    have all : (beginReads ctx.program owner).all = true := by
      have work : ((owner.activity?.map (·.2.work)).bind Work.reader?) = some (.inl work) := by rw [typed]; simp only [Option.map_some, Option.bind_some, kind]; rfl
      unfold beginReads workReads
      simp only [work, NameSet.union, Bool.true_or, Bool.or_true]
    rw [same, inside]
    dsimp only
    rw [alike.every all]
  | rule work =>
    dsimp only
    have keyed : s'.keyOf occurrence = s.keyOf occurrence := by
      unfold State.keyOf
      rw [instanceOf_seen (fun c seen => by cases seen with | scope above => exact picked _ (.scope above)) (agree _ (.inr rfl))]
    have framed : ctx.requireFrame s' occurrence.element occurrence.id = ctx.requireFrame s occurrence.element occurrence.id := by
      unfold Ctx.requireFrame State.localScope?
      rw [ownedBy_seen (picked _ (.host rfl)) fun k inside => ?_]
      obtain ⟨⟨name, issue, rfl⟩, _⟩ := framing k (Std.ExtTreeMap.mem_keys.mp inside)
      exact picked _ (.own (.scope ⟨issue, rfl⟩))
    unfold deciding
    dsimp only [inner]
    rw [framed, same, inside, keyed, runDecision_reads typed kind alike]

/-! ## Its run -/

def Doing.cells (v : UnitKey) (occurrence : Occurrence) (s : State) : Doing → Kernel.Proofs.Concurrency.Equal.Footprint
  | .opens kind => ⟨ReaderReads v occurrence.scope {} s, ItemWrites v occurrence (· = kind)⟩
  | .queues _ => ⟨(· = .running), (· = .running)⟩
  | .decides _ now _ => writeCells occurrence.scope (targets now) s

def behaveCells (ctx : Ctx) (v : UnitKey) (owner : Element) (header : Header) (payload : ActivityPayload) (occurrence : Occurrence) (inputs : List (String × Value)) (begun : Bool) (s : State) :
    Kernel.Proofs.Concurrency.Equal.Footprint where
  reads c := WorkReads ctx v owner occurrence c ∨ ∃ does, doing ctx header payload occurrence inputs begun s = .ok does ∧ (does.cells v occurrence s).reads c
  writes c := ∃ does, doing ctx header payload occurrence inputs begun s = .ok does ∧ (does.cells v occurrence s).writes c

theorem write_covers {base : ScopeOccurrenceId} {names : NameSet} (c : Cell) (written : (writeCells base names s).writes c) (_ : ¬ c.Scan) : (writeCells base names s).reads c :=
  NameWrites.read written

theorem act_runs {occurrence : Occurrence} (at_ : Behaving v occurrence s) (does : Doing) :
    Runs (Behaving v occurrence) (lift (does.act ctx occurrence)) (does.cells v occurrence s) s := by
  cases does with
  | opens kind =>
    exact ⟨(openItem_at (s := s) (names := {}) kind at_.begun (kinds := (· = kind)) rfl at_.unwaiting).weaken fun _ held => held.begun, fun _ _ _ _ failed => by cases failed⟩
  | queues signals => exact batched_run (batched_queue signals)
  | decides fact now signals =>
    have recorded : Batched fun u : State => u.recordDecision fact := by
      refine ⟨fun c other u => ?_, fun u u' run => ?_⟩
      · cases c <;> first | exact (other rfl).elim | rfl
      · simp only [Cell.Agree, runningOf, Prod.mk.injEq] at run
        simp only [Cell.Agree, runningOf, State.recordDecision, run]
    have cells : writeCells occurrence.scope (targets now) (s.recordDecision fact) = writeCells occurrence.scope (targets now) s := by
      unfold writeCells; rw [writeCells_congr (s := s) (t := s.recordDecision fact) rfl rfl rfl]
    have kept : ∀ {u : State}, Sound u → Sound (u.recordDecision fact) := fun sound => ⟨sound.keyed, sound.root, sound.variables, sound.bound⟩
    have plain : Plain (decided fact) := ⟨rfl, rfl, rfl⟩
    have writes := runs_of_local (writeOutputs_local ctx occurrence.scope plain (names := targets now) fun entry inside => held_targets.mpr (List.mem_map_of_mem inside)) (kept at_.sound)
    rw [cells, Laws.Registry.hooks_writeOutputs] at writes
    have ends : ∀ t : State, Runs Any (lift fun u => .ok (queue signals u)) (writeCells occurrence.scope (targets now) s) t := fun t =>
      (batched_run (batched_queue signals)).widen (G := writeCells occurrence.scope (targets now) s) (fun c same => same ▸ .running) (fun c same => same ▸ .running) write_covers
    have second : Runs Sound (andThen (lift (Feature.Data.writeOutputs ctx occurrence.scope now (decided fact))) fun _ => lift fun u => .ok (queue signals u))
        (writeCells occurrence.scope (targets now) s) (s.recordDecision fact) :=
      Runs.next (Then := Any) write_covers writes (kept at_.sound) (fun t _ _ => ends t) fun _ _ _ _ _ _ => trivial
    refine (Runs.next (Then := Sound) (f := lift fun u => .ok (u.recordDecision fact)) (g := fun _ => andThen (lift (Feature.Data.writeOutputs ctx occurrence.scope now (decided fact))) fun _ => lift fun u => .ok (queue signals u))
      write_covers ((batched_run recorded).widen (fun c same => same ▸ .running) (fun c same => same ▸ .running) write_covers) at_ (fun t _ ran => ?_) fun s' t _ held _ ran => ?_).map id fun u => ?_
    · cases ran; exact second
    · cases ran; exact kept held.sound
    · unfold lift andThen Doing.act
      dsimp only
      simp only [Except.map]
      cases Feature.Data.writeOutputs ctx occurrence.scope now (decided fact) (u.recordDecision fact) <;> rfl

theorem behaveActivity_runs (wired : Wired ctx) {header : Header} {payload : ActivityPayload} {owner : Element} (typed : owner.activity? = some (header, payload)) (uncalled : payload.work.call? = none)
    {occurrence : Occurrence} (inputs : List (String × Value)) (arrived : State) (at_ : Behaving v occurrence s) :
    Runs (Behaving v occurrence) (lift (Registry.hooks.behaveActivity ctx header payload occurrence inputs arrived))
      (behaveCells ctx v owner header payload occurrence inputs (tokened payload occurrence arrived) s) s := by
  rw [Laws.Registry.hooks_behaveActivity]
  exact runs_picked at_ (fun u held => behave_picks wired uncalled occurrence inputs arrived u held.unframed) (fun s' _ agree => doing_seen wired typed at_.framing agree)
    fun does _ => act_runs at_ does

/-- The hook reads the state its begin started from only for the role of its scope occurrence. -/
theorem behaveActivity_arrived {header : Header} {payload : ActivityPayload} {occurrence : Occurrence} {inputs : List (String × Value)} {arrived arrived' : State}
    (role : scopeRole arrived' occurrence.scope = scopeRole arrived occurrence.scope) :
    Registry.hooks.behaveActivity ctx header payload occurrence inputs arrived' = Registry.hooks.behaveActivity ctx header payload occurrence inputs arrived := by
  rw [Laws.Registry.hooks_behaveActivity]
  funext u
  unfold behaveActivity
  rw [role]

/-! ## Its effect -/

/-- What a task's behaviour does at `place`: it reads what the element reads as it begins, opens what hangs on it, and an instance of a loop
writes its work's results at once. -/
def behavingEffect (ctx : Ctx) (owner : Element) (payload : ActivityPayload) (occurrence : Occurrence) : Effect where
  opens thing := thing = .subscriptions owner.header.id
  uses _ := False
  ends _ := False
  reads cell := Laws.IL.Holds (beginReads ctx.program owner) cell.2
  writes cell := occurrence.continuation.body?.isSome = true ∧ Above occurrence.scope cell.1 ∧ cell.2 ∈ payload.work.results
  removes _ := False
  places := (· = ⟨occurrence.scope, occurrence.element⟩)
  acts := (· = occurrence.id)

/-- An effect covers a task's. -/
structure Works (ctx : Ctx) (owner : Element) (payload : ActivityPayload) (occurrence : Occurrence) (effect : Effect) : Prop where
  opens : effect.opens (.subscriptions owner.header.id)
  reads : ∀ name, Laws.IL.Holds (beginReads ctx.program owner) name → ∀ scope, effect.reads (scope, name)
  writes : ∀ cell, (behavingEffect ctx owner payload occurrence).writes cell → effect.writes cell
  places : effect.places ⟨occurrence.scope, occurrence.element⟩

/-- What a decision writes at once is its result, an instance's alone. -/
theorem decides_results {header : Header} {payload : ActivityPayload} {occurrence : Occurrence} {inputs : List (String × Value)} {begun : Bool} {fact : DecisionFact} {now : List (String × Value)}
    {signals : List Signal} (does : doing ctx header payload occurrence inputs begun s = .ok (.decides fact now signals)) :
    ∀ entry ∈ now, occurrence.continuation.body?.isSome = true ∧ entry.1 ∈ payload.work.results := by
  intro entry inside
  unfold doing at does
  cases kind : payload.work with
  | none | manual | service | script | send | call => rw [kind] at does; cases does
  | receive => rw [kind] at does; dsimp only at does; split at does <;> cases does
  | user task =>
    rw [kind] at does
    dsimp only at does
    cases made : userTaskDetail ctx (inner ctx occurrence s) task inputs <;> rw [made] at does <;> cases does
  | rule work =>
    rw [kind] at does
    dsimp only at does
    unfold deciding at does
    cases framed : ctx.requireFrame s occurrence.element occurrence.id with
    | error => rw [framed] at does; cases does
    | ok =>
      rw [framed] at does
      cases ran : Feature.Decision.runDecision ctx.program (ctx.program.caller header) work (inner ctx occurrence s).variables with
      | error => rw [ran] at does; cases does
      | ok made =>
        obtain ⟨writes, evaluation⟩ := made
        rw [ran] at does
        simp only [Except.bind, Except.map] at does
        by_cases looping : occurrence.continuation.body?.isSome = true
        · rw [ite_eq_left looping] at does
          cases does
          exact ⟨looping, runDecision_writes ran entry inside⟩
        · rw [ite_eq_right looping] at does
          cases does
          cases inside

/-- No Activity waits for a Signal. -/
theorem opens_unsignalled {header : Header} {payload : ActivityPayload} {occurrence : Occurrence} {inputs : List (String × Value)} {begun : Bool} {kind : OpenKind}
    (does : doing ctx header payload occurrence inputs begun s = .ok (.opens kind)) : kind.view.signal = none := by
  unfold doing at does
  cases work : payload.work with
  | none | manual | send | call => rw [work] at does; cases does
  | service | script => rw [work] at does; cases does; rfl
  | receive => rw [work] at does; dsimp only at does; split at does <;> cases does; rfl
  | user task =>
    rw [work] at does
    dsimp only at does
    cases made : userTaskDetail ctx (inner ctx occurrence s) task inputs <;> rw [made] at does <;> cases does
    rfl
  | rule work' =>
    rw [work] at does
    dsimp only at does
    unfold deciding at does
    cases framed : ctx.requireFrame s occurrence.element occurrence.id with
    | error => rw [framed] at does; cases does
    | ok =>
      rw [framed] at does
      cases ran : Feature.Decision.runDecision ctx.program (ctx.program.caller header) work' (inner ctx occurrence s).variables with
      | error => rw [ran] at does; cases does
      | ok => rw [ran] at does; simp only [Except.bind, Except.map] at does; split at does <;> cases does

theorem behave_told (wired : Wired ctx) {header : Header} {payload : ActivityPayload} {occurrence : Occurrence} {owner : Element} {inputs : List (String × Value)} {begun : Bool}
    (declared : ctx.program.element? occurrence.element = some owner) (typed : owner.activity? = some (header, payload)) (stands : occurrence.scope ∈ s.scopeMap)
    (free : ∀ x, s.slots.compensation.holders.getD x ∅ = ∅) {effect : Effect} (covers : Works ctx owner payload occurrence effect) (mine : Mine ctx.program v s effect occurrence.id) :
    Told (conditionReads ctx) ctx.program v s effect (behaveCells ctx v owner header payload occurrence inputs begun s) := by
  have place := covers.places
  have named : occurrence.element = owner.header.id := (Laws.IL.element?_header declared).symm
  refine ⟨fun c written => ?_, fun c read => ?_⟩
  · obtain ⟨does, picked, written⟩ := written
    cases does with
    | queues => cases written; exact .own .running
    | decides fact now signals =>
      cases written with
      | running => exact .own .running
      | binding above held =>
        obtain ⟨entry, inside, rfl⟩ := List.mem_map.mp (held_targets.mp held)
        obtain ⟨looping, result⟩ := decides_results picked entry inside
        exact .binding place stands above (covers.writes _ ⟨looping, above, result⟩)
    | opens kind =>
      cases written with
      | own owned => exact .own owned
      | @scanned p item anchored name site made hit =>
        obtain ⟨_, suspended, rfl, made⟩ := made
        refine .opened (anchored ▸ mine) (fun detail waits => ?_) ⟨_, .wait site, by rw [name, named]; exact covers.opens⟩ (fun name' minds => ?_) hit
        · rw [made] at waits
          have := (opens_unsignalled picked).symm.trans (K5bHung.created_signal waits)
          cases this
        · obtain ⟨trigger, condition, _⟩ := minds
          unfold conditionOf? Kernel.subscription? at condition
          rw [name, wired.admits.unbound _ (by rw [declared]; rfl)] at condition
          simp only [declared, Option.bind_some] at condition
          cases owner <;> simp_all [Element.start?, Element.event?, Element.activity?]
  · rcases read with (read | rfl) | ⟨does, picked, read⟩
    · cases read with
      | own owned => exact .own owned
      | clock => exact .clock
      | scope above => exact .placed place stands (.scope above)
      | binding above held => exact .binding place stands above (covers.reads _ held _)
      | host hosted => subst hosted; exact mine.read .owners
    · exact .instanceId
    · cases does with
      | queues => cases read; exact .own .running
      | decides fact now signals =>
        cases read with
        | running => exact .own .running
        | transients => exact .transients
        | named above named => exact .named place stands above (free _) named
        | landing landing =>
          cases landing with
          | calls above => exact .placed place stands (.calls above)
          | chain reads =>
            cases reads with
            | scope above => exact .placed place stands (.scope above)
            | binding above held =>
              obtain ⟨entry, inside, rfl⟩ := List.mem_map.mp (held_targets.mp held)
              obtain ⟨looping, result⟩ := decides_results picked entry inside
              exact .rewritten place stands above (covers.writes _ ⟨looping, above, result⟩)
      | opens kind =>
        cases read with
        | own owned => exact .own owned
        | placed placed => exact .placed place stands placed
        | suspension above => exact .placed place stands (.calls above)
        | source read =>
          cases read with
          | clock => exact .clock
          | seen read => cases read with
            | scope above => exact .placed place stands (.scope above)
            | binding _ held => simp [Laws.IL.Holds] at held

/-- **Entering the element is charged with what its behaviour does.** A walk never stops at an instance that writes its result as it begins. -/
theorem behaving_sound {owner : Element} {header : Header} {payload : ActivityPayload} {occurrence : Occurrence} (typed : owner.activity? = some (header, payload))
    {bounded : Region → (Place → Prop) → Prop} {unit : WorkUnit} {chain : List ElementId} (walked : Walked ctx.program unit (.enters owner) chain)
    (through : occurrence.continuation.body?.isSome = true → payload.work.results ≠ [] → ¬ Stops unit.walk owner) :
    Kernel.Proofs.Concurrency.Bridge.Sound ctx.program bounded (unit.account ctx.program) (behavingEffect ctx owner payload occurrence) where
  reads cell held := (entering_sound (host := occurrence) (isInstance := false) (bounded := bounded) walked).reads cell held
  writes cell held := by
    obtain ⟨looping, -, result⟩ := held
    refine ⟨_, ⟨_, _, walked, .inl (.inr ⟨through looping (fun none => by rw [none] at result; cases result), rfl⟩)⟩, ?_⟩
    unfold Laws.Flow.runFootprint
    refine Laws.IL.NameSet.union_holds (.inr (.inr ?_))
    unfold writes
    simp only [typed, Option.map_some, Option.getD_some, List.mem_append]
    exact .inl (.inl (.inl (.inl result)))
  opens _ opened := by cases opened; exact ⟨owner, rfl, _, walked⟩
  uses _ used := used.elim
  ends _ ended := ended.elim
  withdraws _ removed := removed.elim

/-- **The second half of Q3 for `behaveActivity`**, for every work but a Call's. -/
theorem behaveActivity_held (wired : Wired ctx) {header : Header} {payload : ActivityPayload} {occurrence : Occurrence} {owner : Element} (inputs : List (String × Value)) (arrived : State)
    (declared : ctx.program.element? occurrence.element = some owner) (typed : owner.activity? = some (header, payload)) (uncalled : payload.work.call? = none)
    (stands : occurrence.scope ∈ s.scopeMap) (free : ∀ x, s.slots.compensation.holders.getD x ∅ = ∅) (at_ : Behaving v occurrence s) :
    Runs (Behaving v occurrence) (lift (Registry.hooks.behaveActivity ctx header payload occurrence inputs arrived))
        (behaveCells ctx v owner header payload occurrence inputs (tokened payload occurrence arrived) s) s ∧
      ∀ effect, Works ctx owner payload occurrence effect → Mine ctx.program v s effect occurrence.id → Told (conditionReads ctx) ctx.program v s effect (behaveCells ctx v owner header payload occurrence inputs (tokened payload occurrence arrived) s) :=
  ⟨behaveActivity_runs wired typed uncalled inputs arrived at_, fun _ covers mine => behave_told wired declared typed stands free covers mine⟩

end K5bWorks

#print axioms K5bWorks.behaveActivity_held
#print axioms K5bWorks.behaving_sound
