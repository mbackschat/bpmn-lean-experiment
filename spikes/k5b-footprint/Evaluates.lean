module

public import Waking
import all Kernel.State
import all Kernel.State.Items
import all Kernel.State.Wait
import all Kernel.Feature.Subscriptions
import all Kernel.Feature.Subscriptions.Conditions
import all Kernel.Laws.IL.Reads

/-! Scratch (K5b Q3, second half): the evaluate hooks that offer writes and then ask whether a firing takes the place the unit goes on in.

`evaluateTaken` and `evaluateBegun` make the same offer as `written` (`K5bOffered.offered_runs`), beside the items the begin opened,
and ask of what fired whether its withdrawal removes the occurrence or reaches a scope occurrence it works in. That question reads
one entry more than the offer, the asked scope occurrence's own (`K5bContests.region_seen`), which is the unit's place. -/

@[expose] public section

namespace K5bEvaluates

open Kernel Kernel.Proofs.Concurrency.Equal Kernel.Proofs.Concurrency.Bridge Kernel.Feature.Subscriptions K5bQ3.Offer K5bOffered K5bWaking K5bContests
open Kernel.Laws.State hiding ordered HangsOn
open Kernel.Laws.Flow (WorkUnit)
open K5bAccuracy (Wired)

local instance : K5bAccuracy.Waits := .all

variable {W : OpenItem → Bool} {scans : Prop} {ctx : Ctx} {s t : State} {skip : OpenItem → Bool} {names : List String}

theorem any_same {α : Type} {f g : α → Bool} : ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.any f = l.any g
  | [], _ => rfl
  | a :: l, same => by rw [List.any_cons, List.any_cons, same a (List.mem_cons_self ..), any_same fun b inside => same b (List.mem_cons_of_mem _ inside)]

theorem onward_same (onward : Onward s t) {u : State} (same : K5bAccuracy.Same u t) : Onward s u := by
  obtain ⟨_, _, rfl⟩ := same
  exact ⟨onward.scopes, onward.owners, onward.variables, onward.occurrences, onward.items⟩

/-- What an offer that leaves out the sleeping items leaves: a well-formed state, onward from the first, and firings of woken items. -/
theorem fold_kept (edge : ctx.program.options.conditionalRetrigger = .edge) : ∀ (writes : List WriteEvent) (earlier : List OpenItem) (t : State) {u : State}
    {later : List OpenItem}, (∀ a ∈ earlier, Known (wakes ctx names) s a) → Onward s t → WellFormed ctx.program t →
    offerFold (asleep skip ctx names) ctx writes earlier t = .ok (u, later) → WellFormed ctx.program u ∧ Onward s u ∧ ∀ a ∈ later, Known (wakes ctx names) s a
  | [], _, _, _, _, known, onward, formed, ran => by simp only [offerFold] at ran; cases ran; exact ⟨formed, onward, known⟩
  | write :: rest, earlier, t, u, later, known, onward, formed, ran => by
    simp only [offerFold, andThen] at ran
    cases stepped : offerStep (asleep skip ctx names) ctx earlier write t with
    | error => rw [stepped] at ran; cases ran
    | ok made =>
      rw [stepped] at ran
      obtain ⟨formed', onward', known'⟩ := offerStep_kept edge known onward formed stepped
      exact fold_kept edge rest made.2 made.1 known' onward' formed' ran

/-- What an offer fired, it woke, and it changed nothing the question reads. -/
theorem offered_kept (edge : ctx.program.options.conditionalRetrigger = .edge) [Std.TransCmp ctx.issuerOrder] (blind : ∀ item kind, skip { item with kind } = skip item)
    {writes : List WriteEvent} (formed : WellFormed ctx.program s) (ready : Readied skip ctx writes s) {fired : List OpenItem}
    (ran : offerBeside skip ctx writes s = .ok (t, fired)) : Onward s t ∧ ∀ a ∈ fired, Known (wakes ctx (writes.map (·.name))) s a := by
  obtain ⟨u, woken, same⟩ := (offer_woken edge blind formed ready).1 _ _ ran
  rw [offerBeside_eq] at woken
  obtain ⟨-, onward, known⟩ := fold_kept edge writes [] s (by simp) (.refl s) formed woken
  exact ⟨onward_same onward same, known⟩

/-! ## The question -/

/-- Whether a firing's withdrawal removes what `gone` names or reaches one of the scope occurrences `asked`. -/
def takes (ctx : Ctx) (gone : Withdrawal → Bool) (asked : List ScopeOccurrenceId) (s : State) (fired : List OpenItem) : Bool :=
  fired.any fun item => (withdrawal ctx item).any fun withdraw => gone withdraw || asked.any (withdraw.region s).contains

/-- An offer's cells and the scope occurrences asked about. -/
def askedCells (ctx : Ctx) (W : OpenItem → Bool) (scans : Prop) (asked : List ScopeOccurrenceId) (s : State) : Kernel.Proofs.Concurrency.Equal.Footprint :=
  ⟨fun c => OfferReads ctx W scans s c ∨ ∃ y ∈ asked, c = .scope y, OfferWrites W s⟩

theorem asked_covers {asked : List ScopeOccurrenceId} (c : Cell) (written : (askedCells ctx W scans asked s).writes c) (keyed : ¬ c.Scan) :
    (askedCells ctx W scans asked s).reads c := .inl (offer_covers c written keyed)

theorem takes_seen {gone : Withdrawal → Bool} {asked : List ScopeOccurrenceId} {fired : List OpenItem} (onward : Onward s t)
    (known : ∀ a ∈ fired, Known W s a) {t' : State} (agree : ∀ c, (askedCells ctx W scans asked s).reads c → c.Agree t t') :
    takes ctx gone asked t' fired = takes ctx gone asked t fired := by
  unfold takes
  refine any_same fun item inside => ?_
  cases withdraws : withdrawal ctx item with
  | none => rfl
  | some withdraw =>
    rw [Option.any_some, Option.any_some]
    refine congrArg _ (any_same fun y among => region_seen fun c reads => agree c ?_)
    exact (region_told onward (known item inside) withdraws reads).elim (fun own => .inr ⟨y, among, own⟩) .inl

/-- **An offer and its question** read the offer's cells and the asked scope occurrences, and write what the offer does. -/
theorem asked_runs (wired : Wired ctx) [Std.TransCmp ctx.issuerOrder] (blind : ∀ item kind, skip { item with kind } = skip item) (gone : Withdrawal → Bool)
    (asked : List ScopeOccurrenceId) (writes : List WriteEvent) (formed : WellFormed ctx.program s) (ready : Readied skip ctx writes s) :
    Runs (fun s => WellFormed ctx.program s ∧ Readied skip ctx writes s)
      (fun u => (offerBeside skip ctx writes u).map fun made => (made.1, takes ctx gone asked made.1 made.2)) (askedCells ctx (wakes ctx (writes.map (·.name))) True asked s) s := by
  have one := (offered_runs wired.declared wired.edge blind writes formed ready).widen (G := askedCells ctx (wakes ctx (writes.map (·.name))) True asked s)
    (fun _ => .inl) (fun _ => id) asked_covers
  refine (Runs.next (Then := fun _ => True) (g := fun fired u => .ok (u, takes ctx gone asked u fired)) asked_covers one ⟨formed, ready⟩ (fun t fired ran => ?_)
    fun _ _ _ _ _ _ => trivial).map id fun u => by unfold andThen; cases offerBeside skip ctx writes u <;> rfl
  obtain ⟨onward, known⟩ := offered_kept wired.edge blind formed ready ran
  refine ⟨fun t' _ agree u a done => ?_, fun _ _ _ _ failed => by cases failed⟩
  cases done
  refine ⟨t', by rw [takes_seen onward known agree], fun c => ⟨fun written scan => ?_, fun _ => ⟨.refl c _, .refl c _⟩⟩⟩
  by_cases keyed : c.Scan
  · exact scan keyed
  · exact agree c (asked_covers c written keyed)

/-! ## The registered hooks -/

theorem opensItem_blind (host : Occurrence) (opened : Option ScopeOccurrenceId) (item : OpenItem) (kind : OpenKind) :
    opensItem host opened { item with kind } = opensItem host opened item := by unfold opensItem OpenItem.attachedTo; rfl

/-- `evaluateTaken` is the offer and one question about the scope occurrence it is asked for. -/
theorem taken_eq (scope : ScopeOccurrenceId) (writes : List WriteEvent) (u : State) : Registry.hooks.evaluateTaken ctx scope writes u =
    (offerBeside (fun _ => false) ctx writes u).map fun made => (made.1, takes ctx (fun _ => false) [scope] made.1 made.2) := by
  rw [Laws.Registry.hooks_evaluateTaken]
  unfold evaluateTaken takes
  cases offerBeside (fun _ => false) ctx writes u with
  | error => rfl
  | ok => simp [bind, Except.bind, pure, Except.pure, Except.map]

/-- `evaluateBegun`, asked to evaluate nothing of its own, is the offer beside the occurrence's own items and one question. -/
theorem begun_eq (host : Occurrence) (writes : List WriteEvent) (u : State) : Registry.hooks.evaluateBegun ctx host false none writes u =
    (offerBeside (opensItem host none) ctx writes u).map fun made => (made.1, takes ctx (·.removes host.id) [host.scope] made.1 made.2) := by
  rw [Laws.Registry.hooks_evaluateBegun]
  unfold evaluateBegun takes interrupts
  cases offerBeside (opensItem host none) ctx writes u with
  | error => rfl
  | ok made =>
    obtain ⟨t, fired⟩ := made
    have nothing : (evaluateItems ctx [] t : Except Failure _) = .ok (t, []) := rfl
    have settled_ : resolveContests ctx t [] [] = .ok ([], []) := by
      unfold resolveContests overtakes; rfl
    simp only [bind, Except.bind, pure, Except.pure, Except.map, Option.any_none, Bool.or_false, Option.map_none, Option.getD_none, List.append_nil, Bool.false_eq_true,
      if_false, nothing, settled_, List.any_cons, List.any_nil, fireAll, List.foldl_nil, State.recordDropped]
    split <;> simp_all

/-! ## The three parts -/

/-- What an offer with a question does: the offer's effect, from where the unit's work stands. -/
def askingEffect (ctx : Ctx) (writes : List WriteEvent) (place : Place) (s : State) : Effect :=
  { wakingEffect ctx writes s with places := (· = place) }

/-- The offer with its question: its cells are told, and the account of any unit whose visits write the batch's names covers it. -/
theorem asked_held (wired : Wired ctx) {writes : List WriteEvent} (formed : WellFormed ctx.program s) (place : Place) (stands : place.scope ∈ s.scopeMap) :
    (∀ unit, Told (conditionReads ctx) ctx.program unit s (askingEffect ctx writes place s) (askedCells ctx (wakes ctx (writes.map (·.name))) True [place.scope] s)) ∧
      ∀ bounded unit, (∀ write ∈ writes, Charged ctx.program unit write.name) →
        Kernel.Proofs.Concurrency.Bridge.Sound ctx.program bounded (unit.account ctx.program) (askingEffect ctx writes place s) := by
  refine ⟨fun unit => ?_, fun bounded unit charged => ?_⟩
  · have offer : Told (conditionReads ctx) ctx.program unit s (askingEffect ctx writes place s) (offerCells ctx (wakes ctx (writes.map (·.name))) True s) :=
      offer_told formed (fun name inside => by
        obtain ⟨write, among, rfl⟩ := List.mem_map.mp inside
        exact ⟨write.scope, write, among, rfl⟩) fun _ woken => by
          have base := waking_wakes wired formed woken
          obtain ⟨one, two, three, four⟩ := base
          exact ⟨one, two, three, four.imp id fun first => first.sole.elim⟩
    refine ⟨fun c written => offer.writes c written, fun c read => ?_⟩
    rcases read with offered | ⟨y, among, rfl⟩
    · exact offer.reads c offered
    · rw [List.mem_singleton.mp among]
      exact .placed (place := place) rfl stands (.scope (List.suffix_refl _))
  · obtain ⟨reads, writes', opens, uses, ends, removes⟩ := waking_sound (bounded := bounded) wired charged formed
    exact ⟨reads, writes', opens, uses, ends, removes⟩

/-- **What Q3 asks of `evaluateTaken`**, asked about the scope occurrence a completed loop instance worked in. -/
theorem evaluateTaken_held (wired : Wired ctx) [Std.TransCmp ctx.issuerOrder] {writes : List WriteEvent} (formed : WellFormed ctx.program s)
    (ready : Readied (fun _ => false) ctx writes s) (place : Place) (stands : place.scope ∈ s.scopeMap) :
    Runs (fun s => WellFormed ctx.program s ∧ Readied (fun _ => false) ctx writes s) (Registry.hooks.evaluateTaken ctx place.scope writes)
        (askedCells ctx (wakes ctx (writes.map (·.name))) True [place.scope] s) s ∧
      (∀ unit, Told (conditionReads ctx) ctx.program unit s (askingEffect ctx writes place s) (askedCells ctx (wakes ctx (writes.map (·.name))) True [place.scope] s)) ∧
      ∀ bounded unit, (∀ write ∈ writes, Charged ctx.program unit write.name) →
        Kernel.Proofs.Concurrency.Bridge.Sound ctx.program bounded (unit.account ctx.program) (askingEffect ctx writes place s) :=
  ⟨by rw [funext (taken_eq (ctx := ctx) place.scope writes)]; exact asked_runs wired (fun _ _ => rfl) _ _ writes formed ready, asked_held wired formed place stands⟩

/-- **What Q3 asks of `evaluateBegun` where the begin opened nothing**: a caught raise's writes, a completion's, an instance start's. -/
theorem evaluateBegun_held (wired : Wired ctx) [Std.TransCmp ctx.issuerOrder] {writes : List WriteEvent} (formed : WellFormed ctx.program s) (host : Occurrence)
    (ready : Readied (opensItem host none) ctx writes s) (stands : host.scope ∈ s.scopeMap) :
    Runs (fun s => WellFormed ctx.program s ∧ Readied (opensItem host none) ctx writes s) (Registry.hooks.evaluateBegun ctx host false none writes)
        (askedCells ctx (wakes ctx (writes.map (·.name))) True [host.scope] s) s ∧
      (∀ unit, Told (conditionReads ctx) ctx.program unit s (askingEffect ctx writes ⟨host.scope, host.element⟩ s) (askedCells ctx (wakes ctx (writes.map (·.name))) True [host.scope] s)) ∧
      ∀ bounded unit, (∀ write ∈ writes, Charged ctx.program unit write.name) →
        Kernel.Proofs.Concurrency.Bridge.Sound ctx.program bounded (unit.account ctx.program) (askingEffect ctx writes ⟨host.scope, host.element⟩ s) :=
  ⟨by rw [funext (begun_eq (ctx := ctx) host writes)]; exact asked_runs wired (opensItem_blind host none) _ _ writes formed ready, asked_held wired formed ⟨host.scope, host.element⟩ stands⟩

end K5bEvaluates

#print axioms K5bEvaluates.evaluateTaken_held
#print axioms K5bEvaluates.evaluateBegun_held
