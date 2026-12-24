module

public import Works
import all Kernel.State
import all Kernel.State.Items
import all Kernel.State.Wait
import all Kernel.State.Busy
import all Kernel.State.Called
import all Kernel.Hooks
import all Kernel.Registry
import all Kernel.IL.Types
import all Kernel.IL.Types.Work
import all Kernel.IL.Reads
import all Kernel.IL.Footprint
import all Kernel.Laws.IL.Reads
import all Kernel.Laws.Flow.Walk
import Kernel.Laws.Admission.Scopes
import all Kernel.Feature.Subscriptions
import all Kernel.Feature.Work
import all Kernel.Feature.Work.Call

/-! Scratch (K5b Q3, second half): a Call's `behaveActivity`.

It evaluates its copies and its business key in its own frame, enters the called instance's root there, opens the called process's Event
Sub-Process starts in it and queues its none start's begin. What it enters is the unit's own; of anything else it writes only the index of
what the Call owns and the scans its items enter. -/

@[expose] public section

namespace K5bCalls

open Kernel Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge K5bOffered K5bWaking K5bQueues K5bLeaves K5bOpens K5bHung K5bHosted K5bJobs K5bBegins K5bEnters K5bWrites K5bRaised K5bThrown K5bContests K5bWorks
open Kernel.Laws.State hiding ordered HangsOn
open Kernel.Laws.IL (SameAt)
open K5bAccuracy (Wired)
open Kernel.Laws.Flow (WorkUnit Walked Visit Region OpensLevel)
open Kernel.Feature.Subscriptions
open Kernel.Feature.Work

local instance : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s : State} {v : UnitKey}

/-! ## What a Call reads -/

theorem foldlM_same {α β ε : Type} {f g : β → α → Except ε β} : ∀ {l : List α} (init : β), (∀ a ∈ l, ∀ b, f b a = g b a) → l.foldlM f init = l.foldlM g init
  | [], _, _ => rfl
  | a :: rest, init, same => by
    rw [List.foldlM_cons, List.foldlM_cons, same a (List.mem_cons_self ..) init]
    cases g init a with
    | error => rfl
    | ok next => exact foldlM_same next fun b inside => same b (List.mem_cons_of_mem _ inside)

/-- A copy list reads the names of its copies, and what its whole entries splice. -/
theorem spliceCopies_same (declared : Laws.Hooks.Declared ctx) {copies : List VariableCopy} {context : EvalContext} {variables : List (String × Value)} {all all' : Bool → List (String × Value)}
    (same : SameAt (copyReads copies) context.variables variables) (spliced : ∀ scopeLocal, .allVariables scopeLocal ∈ copies → all' scopeLocal = all scopeLocal) :
    ctx.spliceCopies { context with variables } all' copies = ctx.spliceCopies context all copies := by
  unfold Ctx.spliceCopies
  rw [foldlM_same _ fun copy inside made => ?_]
  cases copy with
  | copy mapping =>
    have part := Laws.IL.copied_part same (part := [.copy mapping]) fun _ held => by rw [List.mem_singleton.mp held]; exact inside
    rw [Laws.IL.copiedMappings_copy] at part
    simp only [Laws.Hooks.evaluateMappings_reads declared part]
  | allVariables scopeLocal => simp only [spliced _ inside]

theorem ownVariables_seen {x : ScopeOccurrenceId} {s' : State} (agree : ∀ name, (Cell.binding x name).Agree s s') : s'.ownVariables x = s.ownVariables x := by
  unfold State.ownVariables
  have same : s'.variables.getD x ∅ = s.variables.getD x ∅ := Std.ExtTreeMap.ext_getElem? fun name => by
    rw [binding_getD, binding_getD]; exact agree name
  rw [same]

/-- What a Call decides before it enters the called instance. -/
structure Calling where
  process : CalledProcess
  variables : List (String × Value)
  key : Option String
  start : ElementId

def calling (ctx : Ctx) (header : Header) (work : CallWork) (occurrence : Occurrence) (u : State) : Except Failure Calling := do
  let process ← Call.calledProcess ctx header work
  let some inputs ← Call.inputCopies ctx u occurrence work | .error (.semanticFailure .invariant "call-inputs-unavailable")
  let key ← ctx.evaluateBusinessKey (inner ctx occurrence u) "call-business-key-type" work.businessKeys.getLast?
  match ctx.program.calledStart? process with
  | none => .error (.semanticFailure .invariant "called-process-without-none-start")
  | some start => do
    let initiator ← Call.calledInitiator ctx u occurrence process
    .ok ⟨process, initiator ++ inputs, key, start.id⟩

/-- The top level of the process a called root runs. -/
def callLevel (program : Program) (process : CalledProcess) : List Element := ((program.processes.find? (·.definition == process.definition)).map program.processChildren).getD []

/-- What the entry of the called instance writes past `State.enterScope`. -/
def binds (called : Calling) (name : InstanceName) (key : OccurrenceKey) (id : ScopeOccurrenceId) (u : State) : State :=
  { u with
    scopeMap := u.scopeMap.modify id fun occurrence => { occurrence with calledInstance := some name }
    calledIn := countMark u.calledIn [name]
    slots := { u.slots with instances := u.slots.instances.insert id { businessKey := called.key, definition := some called.process.definition } }
    draft := { u.draft with
      writes := u.draft.writes ++ State.entryFacts (.instance name) (.instance name) ∅ (Variables.ofBindings called.variables).toList
      instances := u.draft.instances ++ [{ processInstanceId := name, definition := some called.process.definition, businessKey := called.key, caller := some key }] } }

def naming (program : Program) (call : Occurrence) (u : State) : InstanceName × OccurrenceKey :=
  ((u.instanceOf call.scope).calledBy (program.publicId call.element) call.activation, u.keyOf call)

/-- The called instance's entry. -/
def entering (program : Program) (call : Occurrence) (called : Calling) (u : State) : State × ScopeOccurrenceId :=
  u.enterCalled program call called.variables called.process.definition called.key

/-- What a Call does once it decided. -/
def Calling.act (ctx : Ctx) (occurrence : Occurrence) (called : Calling) (u : State) : Outcome :=
  (openAll (startsRun ctx (entering ctx.program occurrence called u).2 (callLevel ctx.program called.process)) (entering ctx.program occurrence called u).1).map fun t =>
    t.signal (.begin { element := called.start, scope := (entering ctx.program occurrence called u).2 })

theorem entering_level (program : Program) (call : Occurrence) (called : Calling) (u : State) :
    (entering program call called u).1.childrenOf program (entering program call called u).2 = callLevel program called.process := by
  unfold entering State.childrenOf State.scopeOf? callLevel
  rw [enterCalled_eq]
  simp [Option.filter]

theorem call_picks (wired : Wired ctx) (numbered : ctx.numbersExact = false) {header : Header} {payload : ActivityPayload} {work : CallWork} (called : payload.work.call? = some work)
    (occurrence : Occurrence) (inputs : List (String × Value)) {arrived : State} (token : tokened payload occurrence arrived = true) (u : State) :
    behaveActivity Registry.workHooks Feature.Data.writeOutputs ctx header payload occurrence inputs arrived u =
      (calling ctx header work occurrence u).bind fun called => called.act ctx occurrence u := by
  have shape : payload.work = .call work := by cases kind : payload.work <;> rw [kind] at called <;> cases called; rfl
  have same : (occurrence.incoming.isSome || payload.envelope.multiInstance.isSome || (scopeRole arrived occurrence.scope == .compensationHandler)) = true := token
  unfold behaveActivity
  simp only [shape, same, Bool.not_true, Bool.false_eq_true, ite_false]
  unfold Call.invoke calling
  simp only [Laws.Hooks.nameFits_open numbered, Bool.not_true, Bool.false_eq_true, ite_false, bind, Except.bind]
  cases processed : Call.calledProcess ctx header work with
  | error => rfl
  | ok process =>
    dsimp only
    cases Call.inputCopies ctx u occurrence work with
    | error => rfl
    | ok copied =>
      cases copied with
      | none => rfl
      | some copies =>
        dsimp only [inner]
        cases ctx.evaluateBusinessKey (u.evalContext ctx.program (u.ownScope occurrence.id occurrence.scope)) "call-business-key-type" work.businessKeys.getLast? with
        | error => rfl
        | ok key =>
          dsimp only
          cases begins : ctx.program.calledStart? process with
          | none => rfl
          | some start =>
            dsimp only
            cases Call.calledInitiator ctx u occurrence process with
            | error => rfl
            | ok initiator =>
              have unstood := wired.admits.unstood process (Laws.Work.calledProcess_mem processed) start begins
              have opened : Registry.workHooks.openCalled = openStarts := rfl
              have level := entering_level ctx.program occurrence ⟨process, initiator ++ copies, key, start.id⟩ u
              simp only [unstood, Bool.false_eq_true, ite_false, opened, openStarts_run, Calling.act]
              unfold entering at level ⊢
              dsimp only at level ⊢
              rw [level]
              cases openAll (startsRun ctx _ _) _ <;> rfl

theorem calling_seen (wired : Wired ctx) {header : Header} {payload : ActivityPayload} {work : CallWork} {owner : Element} (typed : owner.activity? = some (header, payload))
    (called : payload.work.call? = some work) {occurrence : Occurrence} (framing : Framing occurrence v s) {s' : State}
    (agree : ∀ c, WorkReads ctx v owner occurrence c → c.Agree s s') : calling ctx header work occurrence s' = calling ctx header work occurrence s := by
  have picked := fun c read => agree c (.inl read)
  obtain ⟨same, within⟩ := ownScope_framed (picked _ (.host rfl)) framing fun c owned => picked c (.own owned)
  have evals := eval_reads within (fun _ => id) picked
  obtain ⟨variables, inside, alike⟩ := evalContext_sameAt (program := ctx.program) evals
  have reads := Laws.IL.callInputs_begins typed called alike
  have copies : SameAt (copyReads work.inputs) _ variables := reads.of (folded_all _ _ _) fun _ held => folded_holds _ _ _ held
  have copied : Call.inputCopies ctx s' occurrence work = Call.inputCopies ctx s occurrence work := by
    unfold Call.inputCopies
    dsimp only
    rw [same, inside]
    refine spliceCopies_same wired.declared copies fun scopeLocal whole => ?_
    have equal : variables = (s.evalContext ctx.program (s.ownScope occurrence.id occurrence.scope)).variables := Laws.IL.copied_whole copies whole
    cases scopeLocal with
    | true =>
      simp only [ite_true]
      have every : ∀ name, Laws.IL.Holds (beginReads ctx.program owner) name := fun name => .inl (by
        have listed : (allVariables work.inputs).isEmpty = false := by simp [List.ne_nil_of_mem (Laws.IL.mem_allVariables.mpr whole)]
        have all : (callReads work).all = true := folded_all _ _ _ (by simp [copyReads, NameSet.union, listed])
        unfold beginReads workReads
        simp only [typed, Option.map_some, Option.bind_some, called, Option.getD_some, NameSet.union, all, Bool.or_true, Bool.true_or])
      exact ownVariables_seen fun name => evals _ (.seen (.binding (List.suffix_refl _) (every name)))
    | false =>
      have seen := congrArg EvalContext.variables inside
      simp only [Bool.false_eq_true, ite_false]
      exact seen.trans equal
  have initiated : ∀ process, Call.calledInitiator ctx s' occurrence process = Call.calledInitiator ctx s occurrence process := fun process => by
    unfold Call.calledInitiator
    simp only [issuer_recorded wired]
    simp only [behind_unmarked (unmarked wired)]
  unfold calling inner
  simp only [copied, initiated, same, inside, Laws.Hooks.evaluateBusinessKey_reads wired.declared (Laws.IL.businessKey_call reads)]

/-! ## The entry of the called instance -/

/-- A state a Call's behaviour runs in: its occurrence stands and owns no frame but its own entry's. -/
structure Invoking (v : UnitKey) (occurrence : Occurrence) (s : State) : Prop where
  opening : Opening v s
  recorded : s.occurrenceMap[occurrence.id]? = some occurrence
  framing : Framing occurrence v s

/-- The scans the starts of the called process enter. -/
def Started (ctx : Ctx) (v : UnitKey) (owner : Element) (p : OpenItem → Bool) : Prop :=
  ∃ (one : Opened) (subscription : Subscription) (visit : Visit) (arming : Arming) (kind : OpenKind) (item : OpenItem) (suspended : JobDefinitionRef → Bool),
    Subscribes ctx owner one subscription visit ∧ waitKind ctx arming subscription = .ok (some kind) ∧ Of v item.id.occurrence.ordinal ∧ item.element = one.element ∧ item.site = one.site ∧
      item.kind = kind.created suspended one.element ∧ p item = true

inductive InvokeReads (ctx : Ctx) (v : UnitKey) (owner : Element) (occurrence : Occurrence) (s : State) : Cell → Prop where
  | begun {c} : WorkReads ctx v owner occurrence c → InvokeReads ctx v owner occurrence s c
  | arming {c} : PickReads v (fun _ => False) occurrence.scope (armingNames ctx owner) c → InvokeReads ctx v owner occurrence s c
  | placed {c} : Placed s occurrence.scope c → InvokeReads ctx v owner occurrence s c
  | record : InvokeReads ctx v owner occurrence s (.record occurrence.id)

inductive InvokeWrites (ctx : Ctx) (v : UnitKey) (owner : Element) (occurrence : Occurrence) : Cell → Prop where
  | own {c} : Owns v c → InvokeWrites ctx v owner occurrence c
  | owners : InvokeWrites ctx v owner occurrence (.owners occurrence.id)
  | started {p} : Started ctx v owner p → InvokeWrites ctx v owner occurrence (.itemsWhere p)

def invokeCells (ctx : Ctx) (v : UnitKey) (owner : Element) (occurrence : Occurrence) (s : State) : Kernel.Proofs.Concurrency.Equal.Footprint :=
  ⟨InvokeReads ctx v owner occurrence s, InvokeWrites ctx v owner occurrence⟩

theorem invoke_covers {owner : Element} {occurrence : Occurrence} (c : Cell) (written : (invokeCells ctx v owner occurrence s).writes c) (keyed : ¬ c.Scan) :
    (invokeCells ctx v owner occurrence s).reads c := by
  cases written with
  | own owned => exact .begun (.inl (.own owned))
  | owners => exact .begun (.inl (.host rfl))
  | started => exact absurd trivial keyed

theorem entering_shape (program : Program) (call : Occurrence) (called : Calling) (u : State) :
    entering program call called u = (binds called (naming program call u).1 (naming program call u).2 (entered call.element call.scope u)
      (u.enterScope call.element call.scope called.variables (some call.id)).1, entered call.element call.scope u) := by
  unfold entering State.enterCalled binds naming entered
  rw [enterScope_eq]

theorem binds_runs {owner : Element} {occurrence : Occurrence} (called : Calling) (name : InstanceName) (key : OccurrenceKey) (index : Nat) (t : State) :
    Runs Any (fun u => .ok (binds called name key (occurrence.scope.child occurrence.element (.fresh v index)) u, ())) (invokeCells ctx v owner occurrence s) t := by
  refine ⟨LocalAt.step invoke_covers fun u _ agree => ⟨rfl, fun c => ?_⟩, fun _ _ _ _ failed => by cases failed⟩
  have run := agree _ (.begun (.inl (.own .running)))
  simp only [Cell.Agree, runningOf, Prod.mk.injEq] at run
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := run
  cases c
  case running => exact .inl ⟨.own .running, fun _ => by simp [Cell.Agree, runningOf, binds, r1, r2, r3, r4, r5, r6, r7]⟩
  case scope x =>
    by_cases same : occurrence.scope.child occurrence.element (.fresh v index) = x
    · subst same
      have before := agree _ (.begun (.inl (.own (.scope (parent := occurrence.scope) (element := occurrence.element) ⟨index, rfl⟩))))
      simp only [Cell.Agree] at before
      exact .inl ⟨.own (.scope ⟨index, rfl⟩), fun _ => by simp only [Cell.Agree, binds, Std.ExtTreeMap.getElem?_modify, before]⟩
    · refine .inr ⟨?_, ?_⟩ <;> simp [Cell.Agree, binds, Std.ExtTreeMap.getElem?_modify, same]
  case calls x =>
    by_cases same : occurrence.scope.child occurrence.element (.fresh v index) = x
    · subst same; exact .inl ⟨.own (.calls ⟨index, rfl⟩), fun _ => by simp [Cell.Agree, binds]⟩
    · refine .inr ⟨?_, ?_⟩ <;> simp [Cell.Agree, binds, Std.ExtTreeMap.getElem?_insert, same]
  all_goals exact .inr ⟨rfl, rfl⟩

theorem naming_seen {owner : Element} {occurrence : Occurrence} {s' : State} (agree : ∀ c, (invokeCells ctx v owner occurrence s).reads c → c.Agree s s') :
    naming ctx.program occurrence s' = naming ctx.program occurrence s := by
  have chain : ∀ c, Chain occurrence.scope c → c.Agree s s' := fun c read => by cases read with | scope above => exact agree _ (.begun (.inl (.scope above)))
  have named := agree _ (.begun (.inr rfl))
  unfold naming
  rw [instanceOf_seen chain named, keyOf_seen chain named]

theorem entering_runs {owner : Element} {occurrence : Occurrence} (called : Calling) (formed : WellFormed ctx.program s) (at_ : Invoking v occurrence s) :
    Runs (Invoking v occurrence) (fun u => .ok (entering ctx.program occurrence called u)) (invokeCells ctx v owner occurrence s) s := by
  have issuing := at_.opening.issuing
  have mine : ∀ c, EnterWrites occurrence.element occurrence.scope (some occurrence.id) s c → (invokeCells ctx v owner occurrence s).writes c := fun c written =>
    (entered_mine formed issuing written).elim .own fun same => same ▸ .owners
  have two : ∀ name key, Runs Any (andThen (fun u => .ok (u.enterScope occurrence.element occurrence.scope called.variables (some occurrence.id)))
      fun id u => .ok (binds called name key id u, id)) (invokeCells ctx v owner occurrence s) s := fun name key => by
    refine Runs.next (Then := Any) invoke_covers ((runs_of_local (enterScope_local (Holds := Any) occurrence.element occurrence.scope called.variables (some occurrence.id)) trivial).widen
      (fun c read => ?_) mine invoke_covers) trivial (fun t id ran => ?_) fun _ _ _ _ _ _ => trivial
    · exact (entered_mine formed issuing read).elim (fun own => .begun (.inl (.own own))) fun same => same ▸ .begun (.inl (.host rfl))
    · rw [enterScope_eq] at ran
      cases ran
      rw [issuing]
      exact (binds_runs called name key s.issueNext _).map (fun _ => _) fun _ => rfl
  refine (Runs.next (Then := Any) (g := fun named => andThen (fun u => .ok (u.enterScope occurrence.element occurrence.scope called.variables (some occurrence.id)))
      fun id u => .ok (binds called named.1 named.2 id u, id)) invoke_covers
    (runs_answer invoke_covers (q := naming ctx.program occurrence) fun t' _ agree => naming_seen agree) at_ (fun t named ran => by cases ran; exact two _ _) fun _ _ _ _ _ _ => trivial).map id fun u => ?_
  rw [entering_shape]
  unfold andThen
  dsimp only
  rw [enterScope_eq]
  rfl

/-! ## The called instance's root -/

/-- A state the called process's starts open in: `id` is the root the unit entered below the Call's scope occurrence. -/
structure Rooted (v : UnitKey) (occurrence : Occurrence) (id : ScopeOccurrenceId) (t : State) : Prop where
  opening : Opening v t
  child : ∃ name index, id = occurrence.scope.child name (.fresh v index)
  root : ∃ entry, t.scopeOf? id = some entry ∧ entry.calledInstance.isSome = true

theorem entering_id {occurrence : Occurrence} (called : Calling) (u : State) :
    (entering ctx.program occurrence called u).2 = occurrence.scope.child occurrence.element (.fresh u.issuing u.issueNext) := by
  unfold entering; rw [enterCalled_eq]

theorem entering_rooted {occurrence : Occurrence} (called : Calling) {u : State} (at_ : Invoking v occurrence u) :
    Rooted v occurrence (entering ctx.program occurrence called u).2 (entering ctx.program occurrence called u).1 := by
  obtain ⟨⟨issuing, unheld, unwaited, unowning, unissued⟩, recorded, -⟩ := at_
  refine ⟨?_, ⟨_, u.issueNext, by rw [entering_id, issuing]⟩, ?_⟩
  · unfold entering
    rw [enterCalled_eq]
    refine ⟨issuing, fun id index above named => unheld id index (by dsimp only at above; omega) named, fun key index above named => unwaited key index (by dsimp only at above; omega) named,
      fun x entry o index above found owned named => ?_, fun index above => ?_⟩
    · dsimp only at above found
      rw [Std.ExtTreeMap.getElem?_insert] at found
      split at found
      · cases found; cases owned
        rw [unheld _ index (by omega) named] at recorded; cases recorded
      · exact unowning x entry o index (by omega) found owned named
    · dsimp only at above ⊢
      have one_ : ¬ Issue.fresh u.issuing u.issueNext = Issue.fresh v index := fun same => by cases same; omega
      have two_ : ¬ Issue.fresh u.issuing (u.issueNext + 1) = Issue.fresh v index := fun same => by cases same; omega
      simp only [Std.ExtTreeMap.getElem?_insert, Std.compare_eq_iff_eq, one_, two_, ite_false]
      exact unissued index (by omega)
  · unfold entering State.scopeOf?
    rw [enterCalled_eq]
    simp [Option.filter]

theorem Rooted.still {occurrence : Occurrence} {id : ScopeOccurrenceId} {t t' : State} (at_ : Rooted v occurrence id t) (opening : Opening v t') (still : K5bOpens.Still t t') : Rooted v occurrence id t' :=
  ⟨opening, at_.child, by rw [still_scope still]; exact at_.root⟩

/-- Around a called root there is nothing to read. -/
theorem enclosing_root {program : Program} {id : ScopeOccurrenceId} {t : State} (root : ∃ entry, t.scopeOf? id = some entry ∧ entry.calledInstance.isSome = true) :
    enclosingContext program t id = { variables := [], nowMs := t.logicalTimeMs, bounds := program.options.bounds } := by
  obtain ⟨entry, found, called⟩ := root
  unfold enclosingContext State.calledRoot
  simp only [found, Option.bind_some, called, ite_true, Option.map_none, Option.getD_none]

theorem rooted_seen (wired : Wired ctx) {occurrence : Occurrence} {id : ScopeOccurrenceId} {owner : Element} {level : List Element} (opens : OpensLevel ctx.program owner level) :
    ∀ one ∈ startsRun ctx id level, one.Seen (Rooted v occurrence id) (PickReads v (fun _ => False) occurrence.scope (armingNames ctx owner)) ∧ one.scope = id ∧ one.site.host? = none := by
  refine startsRun_seen wired opens (fun covers start interrupting u u' site site' agree => ?_) fun start interrupting u t site still => ?_
  · have clock := agree _ .clock
    simp only [Cell.Agree] at clock
    obtain ⟨own, inside, alike⟩ := evalContext_sameAt (program := ctx.program) (eval_reads (.inr site.child) covers agree)
    simp only [startArming, enclosing_root site.root, enclosing_root site'.root, unpriced_start wired, inside, clock]
    exact Laws.Subscriptions.waitKind_reads (names := { variables := [], nowMs := u.logicalTimeMs, bounds := ctx.program.options.bounds }) (outer := []) wired.declared alike
      ⟨fun _ => rfl, fun _ _ => rfl⟩ ⟨(fun every => by cases every), fun name held => (by rcases held with held | held <;> cases held)⟩
  · have root : ∃ entry, t.scopeOf? id = some entry ∧ entry.calledInstance.isSome = true := by rw [still_scope still]; exact site.root
    simp only [startArming, enclosing_root site.root, enclosing_root root, unpriced_start wired, still_eval still, still.clock]

/-- What stands around the called root is the unit's own, the Call's record or what stands around the Call. -/
theorem placed_root {owner : Element} {occurrence : Occurrence} (called : Calling) (at_ : Invoking v occurrence s) {c : Cell}
    (placed : Placed (entering ctx.program occurrence called s).1 (entering ctx.program occurrence called s).2 c) : InvokeReads ctx v owner occurrence s c := by
  have issuing := at_.opening.issuing
  have scopes : ∃ entry : ScopeOccurrence, entry.occurrence = some occurrence.id ∧
      (entering ctx.program occurrence called s).1.scopeMap = s.scopeMap.insert (occurrence.scope.child occurrence.element (.fresh v s.issueNext)) entry := by
    unfold entering; rw [enterCalled_eq, issuing]; exact ⟨_, rfl, rfl⟩
  have records : (entering ctx.program occurrence called s).1.occurrenceMap = s.occurrenceMap := by unfold entering; rw [enterCalled_eq]
  obtain ⟨root, owned, scopes⟩ := scopes
  rw [entering_id, issuing] at placed
  have split : ∀ {x entry}, Above (occurrence.scope.child occurrence.element (.fresh v s.issueNext)) x → (entering ctx.program occurrence called s).1.scopeMap[x]? = some entry →
      entry.occurrence = some occurrence.id ∨ Above occurrence.scope x ∧ s.scopeMap[x]? = some entry := fun {x entry} above found => by
    rw [scopes, Std.ExtTreeMap.getElem?_insert] at found
    split at found
    · cases found; exact .inl owned
    · rename_i apart
      exact (above_child above).elim (fun same => absurd (Std.compare_eq_iff_eq.mpr same.symm) apart) fun above => .inr ⟨above, found⟩
  cases placed with
  | instanceId => exact .begun (.inr rfl)
  | scope above => exact (above_child above).elim (fun same => same ▸ .begun (.inl (.own (.scope ⟨_, rfl⟩)))) fun above => .placed (.scope above)
  | calls above => exact (above_child above).elim (fun same => same ▸ .begun (.inl (.own (.calls ⟨_, rfl⟩)))) fun above => .placed (.calls above)
  | owner above found names =>
    rcases split above found with mine | ⟨above, found⟩
    · rw [mine] at names; cases names; exact .record
    · exact .placed (.owner above found names)
  | home above found names record above' =>
    rw [records] at record
    rcases split above found with mine | ⟨above, found⟩
    · rw [mine] at names; cases names
      rw [at_.recorded] at record; cases record
      exact .placed (.scope above')
    · exact .placed (.home above found names record above')

/-! ## The hook -/

theorem callLevel_opens {program : Program} {header : Header} {payload : ActivityPayload} {work : CallWork} {owner : Element} (typed : owner.activity? = some (header, payload))
    (called : payload.work.call? = some work) {process : CalledProcess}
    (bound : process ∈ program.calledProcessFor program.options.calledElementResolution (program.caller header) work) :
    ∃ first ∈ program.processes, callLevel program process = program.processChildren first ∧ Laws.Flow.Calls program owner first ∧ OpensLevel program owner (callLevel program process) := by
  have named : owner.header = header := by cases owner <;> cases typed; rfl
  unfold Program.calledProcessFor at bound
  obtain ⟨listed, chosen⟩ := List.mem_filter.mp bound
  cases found : program.processes.find? (·.definition == process.definition) with
  | none => exact absurd (List.find?_eq_none.mp found process listed) (by simp)
  | some first =>
    have same : first.definition = process.definition := by simpa using List.find?_some found
    have inside := List.mem_of_find?_eq_some found
    have binds : first ∈ program.calledProcessFor program.options.calledElementResolution (program.caller owner.header) work := by
      rw [named]
      unfold Program.calledProcessFor
      exact List.mem_filter.mpr ⟨inside, by rw [same]; exact chosen⟩
    have level : callLevel program process = program.processChildren first := by unfold callLevel; rw [found]; rfl
    exact ⟨first, inside, level, ⟨header, payload, work, typed, called, first, binds, rfl⟩, .inr ⟨header, payload, work, first, typed, called, binds, level⟩⟩

theorem callLevel_hung (wired : Wired ctx) {owner : Element} {process first : CalledProcess} (listed : first ∈ ctx.program.processes)
    (level : callLevel ctx.program process = ctx.program.processChildren first) (calls : Laws.Flow.Calls ctx.program owner first) :
    ∀ child ∈ callLevel ctx.program process, child ∈ ctx.program.elements ∧ ((child.header.parent = some owner.header.id) ∨
      child.header.parent = none ∧ ∃ process, ctx.program.processOf child.header = some process ∧ Laws.Flow.Calls ctx.program owner process) := fun child inside => by
  rw [level] at inside
  have member := Laws.IL.mem_processChildren inside
  have belongs := Laws.AdmissionRegistry.processChildren_of_admit wired.stage.admitted listed inside
  rw [Laws.IL.processAt_element (wired.admits.named _ member)] at belongs
  obtain ⟨id, lists, found⟩ := Laws.IL.mem_processChildren_found inside
  exact ⟨member, .inr ⟨Laws.Admission.Scopes.membership_called (Laws.AdmissionRegistry.membership_of_admit wired.stage.admitted) listed lists found, first, belongs, calls⟩⟩

theorem act_runs (wired : Wired ctx) {occurrence : Occurrence} {owner : Element} (member : owner ∈ ctx.program.elements) (called : Calling)
    (opens : OpensLevel ctx.program owner (callLevel ctx.program called.process))
    (hung : ∀ child ∈ callLevel ctx.program called.process, child ∈ ctx.program.elements ∧ ((child.header.parent = some owner.header.id) ∨
      child.header.parent = none ∧ ∃ process, ctx.program.processOf child.header = some process ∧ Laws.Flow.Calls ctx.program owner process))
    (formed : WellFormed ctx.program s) (at_ : Invoking v occurrence s) :
    Runs (Invoking v occurrence) (lift (called.act ctx occurrence)) (invokeCells ctx v owner occurrence s) s := by
  have level := fun id => rooted_seen (v := v) (occurrence := occurrence) (id := id) wired opens
  have root := entering_rooted (ctx := ctx) called at_
  have second : Runs (Rooted v occurrence (entering ctx.program occurrence called s).2)
      (andThen (lift (openAll (startsRun ctx (entering ctx.program occurrence called s).2 (callLevel ctx.program called.process))))
        fun _ => lift fun u => .ok (queue [.begin { element := called.start, scope := (entering ctx.program occurrence called s).2 }] u))
      (invokeCells ctx v owner occurrence s) (entering ctx.program occurrence called s).1 := by
    refine Runs.next (Then := Any) invoke_covers ((openAll_runs (fun _ at_ => at_.opening) (fun _ _ at_ mid still => at_.still mid still) (fun one inside => (level _ one inside).1) root).widen
      (fun c read => ?_) (fun c written => ?_) invoke_covers) root (fun t _ _ => (batched_run (batched_queue _)).widen (fun c same => same ▸ .begun (.inl (.own .running))) (fun c same => same ▸ .own .running) invoke_covers)
      fun _ _ _ _ _ _ => trivial
    · cases read with
      | picks read => exact .arming read
      | opens inside read =>
        obtain ⟨-, there, none_⟩ := level _ _ inside
        cases read with
        | own owned => exact .begun (.inl (.own owned))
        | placed placed => exact placed_root called at_ (there ▸ placed)
        | hosted hangs => rw [none_] at hangs; cases hangs
    · obtain ⟨one, inside, kind, released, picked, written⟩ := written
      obtain ⟨-, there, none_⟩ := level _ one inside
      cases written with
      | own owned => exact .own owned
      | hosted hangs => rw [none_] at hangs; cases hangs
      | @scanned p item anchored element _ site made hit =>
        obtain ⟨subscription, visit, of⟩ := startsRun_of wired opens hung member one inside _ kind released picked
        obtain ⟨arming, waited⟩ := of.picks _ kind released picked
        obtain ⟨suspended, made⟩ := made
        exact .started ⟨one, subscription, visit, arming, kind, item, suspended, of, waited, anchored, element, site, made, hit⟩
  refine (Runs.next (Then := Rooted v occurrence (entering ctx.program occurrence called s).2)
    (g := fun id => andThen (lift (openAll (startsRun ctx id (callLevel ctx.program called.process)))) fun _ => lift fun u => .ok (queue [.begin { element := called.start, scope := id }] u))
    invoke_covers (entering_runs called formed at_) at_ (fun t id ran => ?_) fun s' t id held agree ran => ?_).map id fun u => ?_
  · cases ran; exact second
  · have run := agree _ (.begun (.inl (.own .running)))
    simp only [Cell.Agree, runningOf, Prod.mk.injEq] at run
    cases ran
    have same : (entering ctx.program occurrence called s').2 = (entering ctx.program occurrence called s).2 := by rw [entering_id, entering_id, run.1, run.2.1]
    exact same ▸ entering_rooted called held
  · unfold andThen lift Calling.act queue
    dsimp only
    cases openAll _ _ <;> rfl

/-- What a Call does at its occurrence: it reads what its element reads as it begins and what the called process's starts evaluate, and opens
those starts. -/
def callingEffect (ctx : Ctx) (owner : Element) (occurrence : Occurrence) : Effect where
  opens thing := thing = .subscriptions owner.header.id
  uses _ := False
  ends _ := False
  reads cell := Laws.IL.Holds (beginReads ctx.program owner) cell.2 ∨ (openingEffect ctx owner ⟨occurrence.scope, occurrence.element⟩).reads cell
  writes _ := False
  removes _ := False
  places := (· = ⟨occurrence.scope, occurrence.element⟩)
  acts := (· = occurrence.id)

/-- An effect covers a Call's. -/
structure Invokes (ctx : Ctx) (owner : Element) (occurrence : Occurrence) (effect : Effect) : Prop where
  covers : Covers ctx owner ⟨occurrence.scope, occurrence.element⟩ effect
  reads : ∀ name, Laws.IL.Holds (beginReads ctx.program owner) name → ∀ scope, effect.reads (scope, name)

theorem Invokes.self {owner : Element} {occurrence : Occurrence} : Invokes ctx owner occurrence (callingEffect ctx owner occurrence) :=
  ⟨⟨fun _ => id, fun _ => .inr, rfl⟩, fun _ held _ => .inl held⟩

theorem invoke_told {occurrence : Occurrence} {owner : Element} (stands : occurrence.scope ∈ s.scopeMap) {effect : Effect} (invokes : Invokes ctx owner occurrence effect)
    (mine : Mine ctx.program v s effect occurrence.id) : Told (conditionReads ctx) ctx.program v s effect (invokeCells ctx v owner occurrence s) where
  writes c written := by
    cases written with
    | own owned => exact .own owned
    | owners => exact mine.wrote .owners
    | started started =>
      obtain ⟨one, subscription, visit, arming, kind, item, suspended, of, waited, anchored, element, site, made, hit⟩ := started
      exact of.wrote invokes.covers waited anchored element site made hit
  reads c read := by
    have place := invokes.covers.places
    cases read with
    | begun read =>
      rcases read with read | rfl
      · cases read with
        | own owned => exact .own owned
        | clock => exact .clock
        | scope above => exact .placed place stands (.scope above)
        | binding above held => exact .binding place stands above (invokes.reads _ held _)
        | host same => exact same ▸ mine.read .owners
      · exact .instanceId
    | arming read =>
      cases read with
      | own owned => exact .own owned
      | clock => exact .clock
      | scope above => exact .placed place stands (.scope above)
      | binding above named =>
        obtain ⟨subscription, held, holds⟩ := named
        exact .binding place stands above (invokes.covers.reads _ ⟨subscription, held, .inl holds⟩)
      | host hosted => exact hosted.elim
    | placed placed => exact .placed place stands placed
    | record => exact mine.read .record

theorem calling_sound (wired : Wired ctx) {owner : Element} {occurrence : Occurrence} {bounded : Region → (Place → Prop) → Prop} {unit : WorkUnit} {chain : List ElementId}
    (walked : Walked ctx.program unit (.enters owner) chain) :
    Kernel.Proofs.Concurrency.Bridge.Sound ctx.program bounded (unit.account ctx.program) (callingEffect ctx owner occurrence) where
  reads cell held := held.elim (fun held => (entering_sound (host := occurrence) (isInstance := false) (bounded := bounded) walked).reads cell held)
    fun held => (opening_sound (bounded := bounded) wired walked).reads cell held
  writes _ written := written.elim
  opens _ opened := by cases opened; exact ⟨owner, rfl, _, walked⟩
  uses _ used := used.elim
  ends _ ended := ended.elim
  withdraws _ removed := removed.elim

def callCells (ctx : Ctx) (v : UnitKey) (owner : Element) (header : Header) (work : CallWork) (occurrence : Occurrence) (s : State) : Kernel.Proofs.Concurrency.Equal.Footprint where
  reads c := WorkReads ctx v owner occurrence c ∨ ∃ called, calling ctx header work occurrence s = .ok called ∧ (invokeCells ctx v owner occurrence s).reads c
  writes c := ∃ called, calling ctx header work occurrence s = .ok called ∧ (invokeCells ctx v owner occurrence s).writes c

/-- **The second half of Q3 for a Call's `behaveActivity`.** -/
theorem behaveCall_held (wired : Wired ctx) (numbered : ctx.numbersExact = false) (formed : WellFormed ctx.program s) {header : Header} {payload : ActivityPayload} {work : CallWork} {occurrence : Occurrence}
    {owner : Element} (inputs : List (String × Value)) (arrived : State) (declared : ctx.program.element? occurrence.element = some owner) (typed : owner.activity? = some (header, payload))
    (called : payload.work.call? = some work) (stands : occurrence.scope ∈ s.scopeMap) (at_ : Invoking v occurrence s) :
    Runs (Invoking v occurrence) (lift (Registry.hooks.behaveActivity ctx header payload occurrence inputs arrived)) (callCells ctx v owner header work occurrence s) s ∧
      (∀ effect, Invokes ctx owner occurrence effect → Mine ctx.program v s effect occurrence.id → Told (conditionReads ctx) ctx.program v s effect (callCells ctx v owner header work occurrence s)) ∧
      ∀ bounded unit chain, Walked ctx.program unit (.enters owner) chain →
        Kernel.Proofs.Concurrency.Bridge.Sound ctx.program bounded (unit.account ctx.program) (callingEffect ctx owner occurrence) := by
  refine ⟨?_, fun effect invokes mine => ⟨?_, ?_⟩, fun bounded unit chain walked => calling_sound wired walked⟩
  · rw [Laws.Registry.hooks_behaveActivity]
    cases token : tokened payload occurrence arrived with
    | false =>
      have fails : ∀ u, behaveActivity Registry.workHooks Feature.Data.writeOutputs ctx header payload occurrence inputs arrived u = .error (.unsupported "scope-implicit-start") := fun u => by
        have shape : payload.work = .call work := by cases kind : payload.work <;> rw [kind] at called <;> cases called; rfl
        have same : (occurrence.incoming.isSome || payload.envelope.multiInstance.isSome || (scopeRole arrived occurrence.scope == .compensationHandler)) = false := token
        unfold behaveActivity
        simp only [shape, same, Bool.not_false, ite_true]
      refine ⟨fun _ _ _ _ _ ran => ?_, fun s' _ _ e ran => ⟨_, by unfold lift; rw [fails]; rfl⟩⟩
      unfold lift at ran; rw [fails] at ran; cases ran
    | true =>
    refine runs_picked at_ (fun u _ => call_picks wired numbered called occurrence inputs token u) (fun s' _ agree => calling_seen wired typed called at_.framing agree) fun chosen picked => ?_
    have bound : chosen.process ∈ ctx.program.calledProcessFor ctx.program.options.calledElementResolution (ctx.program.caller header) work := by
      refine Laws.Work.calledProcess_bound ?_
      unfold calling at picked
      simp only [bind, Except.bind] at picked
      repeat' split at picked
      all_goals first | (cases picked; done) | skip
      cases picked; assumption
    obtain ⟨first, listed, level, calls, opens⟩ := callLevel_opens typed called bound
    exact act_runs wired (Laws.IL.element?_mem declared) chosen opens (callLevel_hung wired listed level calls) formed at_
  · rintro c ⟨-, -, written⟩; exact (invoke_told stands invokes mine).writes c written
  · rintro c (read | ⟨-, -, read⟩)
    · exact (invoke_told stands invokes mine).reads c (.begun read)
    · exact (invoke_told stands invokes mine).reads c read

end K5bCalls

#print axioms K5bCalls.behaveCall_held
