module

public import Queued
import all Queued
import all Broods
import all Growing
import all Born
import all Due
import all Heirs
import all Batch
import all Survive
import all Kinds
import all Tells
import all Bared
import all Cancels
import all Crosses
import all Fired
import all Passes
import all Strangers
import all Signalled
import all Stages
import all Unit
import all Arrived
import all Begun
import all Mixed
import all Lineage
import all Strands
import all Kernel.Laws.State
import all Kernel.Laws.Step
import all Kernel.Step
import all Kernel.Step.Order

/-! # Spike (K5b, second pilot): all that waits, kept by whatever is due

`Inv jobs s` says of a state that `jobs` is all that waits or is owed there, each known to the exchange and every two apart. `Inv.next` keeps it
over any known unit: a firing's two units are born from the row, a completion's tokens are new jobs that inherit its separation, and a
cancellation or an arrival leaves nothing. -/

@[expose] public section

namespace K5bTwins

open Kernel Kernel.Step Kernel.Laws.Step Kernel.Laws.State Kernel.Proofs.Concurrency.Equal
open K5bGeneral K5bSignalled K5bDue
open K5bStrands (ne_push)
open K5bAccuracy (Wired)
open K5bMixed (Mixed)

local instance : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t : State} {v w : UnitKey} {jobs : List Job}

/-! ## The program class -/

/-- A flow that leads to a plain User Task. -/
def Leads (ctx : Ctx) (flow : FlowId) : Prop :=
  ∃ task header payload work type_, ctx.program.target? flow = some task ∧ (ctx.program.element? task).any (·.jobBefore) = false ∧
    K5bBegun.PlainTask ctx task header payload work ∧ ctx.program.sourceType? task = some type_

/-- What a waiting unit of the case is, and what it owes. -/
inductive Shape (ctx : Ctx) (s : State) (jobs : List Job) : Job → Prop where
  | fire {v item fired host k o b flows type_} : Heir ctx item host k o b flows type_ s → (v.signalUnit 0, k) ∈ jobs → (v.signalUnit 1, .pass b flows type_) ∈ jobs → Shape ctx s jobs (v, .fire item fired host)
  | cancel {v id x o} : Shape ctx s jobs (v, .cancel id x o)
  | bare {v id o} : Shape ctx s jobs (v, .bare id o)
  | pass {v o flows type_} : (∀ flow ∈ flows, Leads ctx flow) → Shape ctx s jobs (v, .pass o flows type_)
  | enter {v flow scope source task header payload work type_} : Shape ctx s jobs (v, .enter flow scope source task header payload work type_)

/-- **All that waits.** -/
structure Inv (ctx : Ctx) (jobs : List Job) (s : State) : Prop where
  whole : Whole ctx s
  row : Row ctx s jobs
  shaped : ∀ job ∈ jobs, Shape ctx s jobs job
  signals : ∀ (k : UnitKey) sig, s.queuedSignals[k]? = some sig → ∃ kind, (k, kind) ∈ jobs ∧ kind.next = .signal sig
  tokens : ∀ (k : UnitKey) token, s.queuedTokens[k]? = some token → ∃ kind flow scope source, (k, kind) ∈ jobs ∧ kind.next = .token flow scope source ∧ token = .flow flow scope source
  parkless : ∀ i : OccurrenceId, s.slots.parkedMap[i]? = none

/-! ## The row does not mind its order -/

/-- What is owed to a waiting firing is not queued yet. -/
theorem owed_absent (mixed : Mixed ctx s) {a b : Job} (known : a.2.Known ctx a.1 s) (child : Child ctx s a b) : s.queuedSignals[b.1]? = none ∧ s.queuedTokens[b.1]? = none := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl | rfl⟩ := child
  · exact ⟨(childless mixed known.unseeded known.site.unrun 0).2.2, (childless mixed known.unseeded known.site.unrun 0).2.1⟩
  · exact ⟨(childless mixed known.unseeded known.site.unrun 1).2.2, (childless mixed known.unseeded known.site.unrun 1).2.1⟩

theorem known_queued {b : Job} (known : b.2.Known ctx b.1 s) : (∃ sig, b.2.next = .signal sig ∧ s.queuedSignals[b.1]? = some sig) ∨ ∃ flow scope source, b.2.next = .token flow scope source ∧ s.queuedTokens[b.1]? = some (.flow flow scope source) := by
  have queued := known.site.queued
  cases work : b.2.next with
  | signal sig => rw [work] at queued; exact .inl ⟨sig, rfl, queued⟩
  | token flow scope source => rw [work] at queued; exact .inr ⟨flow, scope, source, rfl, queued⟩

theorem unowed (mixed : Mixed ctx s) {a b : Job} (known : a.2.Known ctx a.1 s) (known' : b.2.Known ctx b.1 s) (child : Child ctx s a b) : False := by
  have ⟨one, two⟩ := owed_absent mixed known child
  rcases known_queued known' with ⟨_, _, there⟩ | ⟨_, _, _, _, there⟩
  · rw [one] at there; cases there
  · rw [two] at there; cases there

/-- A known unit may stand first in its row. -/
theorem _root_.K5bGeneral.Row.front {before after : List Job} {c : Job} (mixed : Mixed ctx s) (row : Row ctx s (before ++ c :: after)) (known : c.2.Known ctx c.1 s) : Row ctx s (c :: (before ++ after)) := by
  have same : ∀ {b : Job}, b ∈ before ++ c :: after ↔ b ∈ c :: (before ++ after) := fun {b} => by simp only [List.mem_append, List.mem_cons]; exact or_left_comm
  obtain ⟨first, rest, across⟩ := List.pairwise_append.mp row.apart
  obtain ⟨later, second⟩ := List.pairwise_cons.mp rest
  refine ⟨fun b inside => (row.status b (same.mpr inside)).imp id fun ⟨a, there, child⟩ => ⟨a, same.mp there, child⟩, .cons (fun b inside => ?_) (List.pairwise_append.mpr ⟨first, second, fun a inA b inB => across a inA b (.tail _ inB)⟩)⟩
  rcases List.mem_append.mp inside with one | two
  · rcases across b one c (.head _) with apart | child
    · exact .inl apart.symm
    · exact (unowed mixed (Row.parent row (List.mem_append_left _ one) child) known child).elim
  · exact later b two

/-- **Any two known units of a row lie apart.** -/
theorem _root_.K5bGeneral.Row.meets (mixed : Mixed ctx s) (row : Row ctx s jobs) {a b : Job} (inA : a ∈ jobs) (inB : b ∈ jobs) (known : a.2.Known ctx a.1 s) (known' : b.2.Known ctx b.1 s) (other : a.1 ≠ b.1) : Apart s a b := by
  obtain ⟨before, after, rfl⟩ := List.append_of_mem inA
  have front := row.front mixed known
  have there : b ∈ before ++ after := by
    rcases List.mem_append.mp inB with one | two
    · exact List.mem_append_left _ one
    · rcases List.mem_cons.mp two with rfl | two
      · exact (other rfl).elim
      · exact List.mem_append_right _ two
  exact ((List.pairwise_cons.mp front.apart).1 b there).resolve_right (unowed mixed known known')

/-- One key, one unit. -/
theorem _root_.K5bGeneral.Row.once {c b : Job} {rest : List Job} (row : Row ctx s (c :: rest)) (inside : b ∈ rest) : b.1 ≠ c.1 := by
  rcases (List.pairwise_cons.mp row.apart).1 b inside with apart | ⟨_, _, _, _, _, _, _, _, _, _, rfl | rfl⟩
  · exact apart.unrelated.1.symm
  · exact fun same => K5bStands.signalUnit_ne c.1 0 same
  · exact fun same => K5bStands.signalUnit_ne c.1 1 same

/-- **A queued unit of the row is known.** -/
theorem Inv.known (inv : Inv ctx jobs s) {b : Job} (inside : b ∈ jobs) (queued : b.2.next.Queued b.1 s) : b.2.Known ctx b.1 s := by
  refine (inv.row.status b inside).resolve_right fun ⟨a, there, child⟩ => ?_
  have ⟨one, two⟩ := owed_absent inv.whole.mixed (Row.parent inv.row there child) child
  cases work : b.2.next with
  | signal sig => rw [work] at queued; exact nomatch one.symm.trans queued
  | token flow scope source => rw [work] at queued; exact nomatch two.symm.trans queued

theorem known_unparked (wired : Wired ctx) {c : Job} (shape : Shape ctx s jobs c) (known : c.2.Known ctx c.1 s) (ran : c.2.next.run ctx c.1 s = .ok t) {i : OccurrenceId} (free : s.slots.parkedMap[i]? = none) :
    t.slots.parkedMap[i]? = none := by
  cases shape with
  | fire => have := known.still wired ran (c := .parked i) (fire_plain (.inl ⟨i, rfl⟩)); exact Eq.trans this free
  | cancel => obtain ⟨unseeded, site, ending, _, _⟩ := known; exact (K5bCancels.removal_fewer wired unseeded ending site ran).2.2.1 i free
  | bare => obtain ⟨unseeded, site, baring, _, _⟩ := known; rw [(K5bBared.bare_leaves wired unseeded baring site ran).2.1]; exact free
  | pass => rw [(K5bPasses.pass_leaves wired known.unseeded known.passer known.start ran).2.1]; exact free
  | enter => rw [(K5bArrived.arrive_leaves wired known.plain known.typed known.target known.unmarked known.unseeded known.start ran).2.1]; exact free

/-! ## What a unit leaves queued -/

/-- **The signals after a unit**: those before it but its own, and a firing's two. -/
theorem left_signals (wired : Wired ctx) (inv : Inv ctx jobs s) {c : Job} (inside : c ∈ jobs) (known : c.2.Known ctx c.1 s) (ran : c.2.next.run ctx c.1 s = .ok t) {k : UnitKey} {sig : Signal} (found : t.queuedSignals[k]? = some sig) :
    s.queuedSignals[k]? = some sig ∧ k ≠ c.1 ∨ ∃ i kind, k = c.1.signalUnit i ∧ (k, kind) ∈ jobs ∧ kind.next = .signal sig := by
  have erased : ∀ {m : TreeMap UnitKey Signal compare} {v : UnitKey}, (m.erase v)[k]? = some sig → m[k]? = some sig ∧ k ≠ v := fun {m v} found => by
    rw [Std.ExtTreeMap.getElem?_erase] at found
    split at found
    · cases found
    · rename_i other; exact ⟨found, fun same => other (by rw [same]; exact Std.ReflCmp.compare_self)⟩
  have inserted : ∀ {m : TreeMap UnitKey Signal compare} {v : UnitKey} {x : Signal}, (m.insert v x)[k]? = some sig → k = v ∧ x = sig ∨ m[k]? = some sig := fun {m v x} found => by
    rw [Std.ExtTreeMap.getElem?_insert] at found
    split at found
    · rename_i same; exact .inl ⟨(Std.LawfulEqCmp.eq_of_compare same).symm, Option.some.inj found⟩
    · exact .inr found
  cases inv.shaped c inside with
  | fire heir first second =>
    rw [fire_signals wired known heir ran] at found
    rcases inserted found with ⟨rfl, rfl⟩ | found
    · exact .inr ⟨1, _, rfl, second, rfl⟩
    · rcases inserted found with ⟨rfl, rfl⟩ | found
      · refine .inr ⟨0, _, rfl, first, ?_⟩
        rcases heir.cancels with ⟨_, rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
      · exact .inl (erased found)
  | cancel => rw [cancel_signals wired known ran] at found; exact .inl (erased found)
  | bare => rw [bare_signals wired known ran] at found; exact .inl (erased found)
  | pass => rw [(K5bSolo.pass_shape wired known.unseeded known.passer known.start ran).2.1] at found; exact .inl (erased found)
  | enter =>
    rw [enter_signals wired known ran] at found
    refine .inl ⟨found, fun same => ?_⟩
    subst same
    obtain ⟨kind, there, work⟩ := inv.signals _ _ found
    obtain ⟨before, after, rfl⟩ := List.append_of_mem inside
    refine (inv.row.front inv.whole.mixed known).once (b := (_, kind)) ?_ rfl
    rcases List.mem_append.mp there with one | two
    · exact List.mem_append_left _ one
    · rcases List.mem_cons.mp two with same | two
      · cases same; cases work
      · exact List.mem_append_right _ two

/-- The tokens after a unit that is no completion: some of those before it, its own gone. -/
theorem left_tokens (wired : Wired ctx) (inv : Inv ctx jobs s) {c : Job} (inside : c ∈ jobs) (known : c.2.Known ctx c.1 s) (ran : c.2.next.run ctx c.1 s = .ok t) (moves : ∀ o flows type_, c.2 ≠ .pass o flows type_)
    {k : UnitKey} {token : Token} (found : t.queuedTokens[k]? = some token) : s.queuedTokens[k]? = some token ∧ k ≠ c.1 := by
  have untokened : ∀ {c : Job}, s.queuedTokens[c.1]? = none → s.queuedTokens[k]? = some token → k ≠ c.1 := fun none_ found same => by rw [same, none_] at found; cases found
  cases inv.shaped c inside with
  | fire =>
    have := (K5bFired.fire_leaves wired known.1 known.2.start ran).2.2.2.2
    exact ⟨this ▸ found, untokened (c := (_, _)) known.2.untokened (this ▸ found)⟩
  | cancel =>
    have := (K5bCancels.removal_shrinks wired known.unseeded known.ending (Kind.CancelKnown.site known) ran).1 _ _ found
    exact ⟨this, untokened (c := (_, _)) known.untokened this⟩
  | bare =>
    have := (K5bBared.bare_leaves wired known.unseeded known.baring (Kind.BareKnown.site known) ran).2.2.1
    exact ⟨this ▸ found, untokened (c := (_, _)) known.untokened (this ▸ found)⟩
  | pass => exact (moves _ _ _ rfl).elim
  | enter =>
    rw [(K5bArrived.arrive_leaves wired known.plain known.typed known.target known.unmarked known.unseeded known.start ran).2.2.2.1, Std.ExtTreeMap.getElem?_erase] at found
    split at found
    · cases found
    · rename_i other; exact ⟨found, fun same => other (by rw [same]; exact Std.ReflCmp.compare_self)⟩

/-! ## The tokens of a completion -/

/-- A token on a flow that leads to a plain User Task, as a unit of the exchange. -/
def Begins (ctx : Ctx) (key : UnitKey) (flow : FlowId) (scope : ScopeOccurrenceId) (source : Option FlowSource) (job : Job) : Prop :=
  ∃ task header payload work type_, job = (key, .enter flow scope source task header payload work type_) ∧ ctx.program.target? flow = some task ∧ (ctx.program.element? task).any (·.jobBefore) = false ∧
    K5bBegun.PlainTask ctx task header payload work ∧ ctx.program.sourceType? task = some type_

theorem token_jobs (v : UnitKey) (scope : ScopeOccurrenceId) (source : Option FlowSource) : ∀ (flows : List FlowId) (n : Nat), (∀ flow ∈ flows, Leads ctx flow) →
    ∃ l : List Job, (∀ job ∈ l, ∃ i flow, flows[i]? = some flow ∧ Begins ctx (v.tokenUnit (n + i)) flow scope source job) ∧
      (∀ i flow, flows[i]? = some flow → ∃ job ∈ l, Begins ctx (v.tokenUnit (n + i)) flow scope source job) ∧ l.Pairwise fun a b => a.1 ≠ b.1
  | [], _, _ => ⟨[], ⟨fun _ no => (nomatch no), fun i _ no => (by rw [List.getElem?_nil] at no; cases no), List.Pairwise.nil⟩⟩
  | flow :: rest, n, leads => by
    obtain ⟨l, sound, whole, apart⟩ := token_jobs v scope source rest (n + 1) fun f inside => leads f (.tail _ inside)
    obtain ⟨task, header, payload, work, type_, target, unmarked, plain, typed⟩ := leads flow (.head _)
    refine ⟨(v.tokenUnit n, .enter flow scope source task header payload work type_) :: l, fun job inside => ?_, fun i f at_ => ?_, .cons (fun job inside same => ?_) apart⟩
    · rcases List.mem_cons.mp inside with rfl | inside
      · exact ⟨0, flow, rfl, _, _, _, _, _, rfl, target, unmarked, plain, typed⟩
      · obtain ⟨i, f, at_, begins⟩ := sound job inside
        exact ⟨i + 1, f, by simpa using at_, by rw [show n + (i + 1) = n + 1 + i by omega]; exact begins⟩
    · cases i with
      | zero => cases at_; exact ⟨_, .head _, _, _, _, _, _, rfl, target, unmarked, plain, typed⟩
      | succ i =>
        obtain ⟨job, inside, begins⟩ := whole i f (by simpa using at_)
        exact ⟨job, .tail _ inside, by rw [show n + (i + 1) = n + 1 + i by omega]; exact begins⟩
    · obtain ⟨i, _, _, _, _, _, _, _, rfl, _⟩ := sound job inside
      have := (Laws.State.UnitKey.tokenUnit_inj.mp same).2; omega

/-- Nothing below a unit that has not run is run or queued. -/
theorem tokenless (mixed : Mixed ctx s) (unseeded : v ≠ .ofRoot .seed) (unrun : s.transitions.contains v = false) (step : UnitStep) :
    s.transitions.contains (v.push step) = false ∧ s.queuedTokens[v.push step]? = none ∧ s.queuedSignals[v.push step]? = none := by
  have none_ : ¬ Hung s (v.push step) := fun hung => (hung v _ rfl).elim (fun ran => by rw [unrun] at ran; cases ran) unseeded
  refine ⟨Bool.eq_false_iff.mpr fun ran => none_ (mixed.rooted.ran _ (.inl ran)), ?_, ?_⟩
  · cases found : s.queuedTokens[v.push step]? with
    | none => rfl
    | some _ => exact (none_ (mixed.rooted.tokens _ (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [found]; rfl)))).elim
  · cases found : s.queuedSignals[v.push step]? with
    | none => rfl
    | some _ => exact (none_ (mixed.rooted.signals _ (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [found]; rfl)))).elim

/-- Two units one unit queued are unrelated. -/
theorem siblings_unrelated {a b : UnitStep} (other : v.push a ≠ v.push b) : Unrelated (v.push a) (v.push b) := by
  have deep : ∀ {x y z : UnitStep}, v.push x ≠ (v.push y).push z := fun same => by
    have := congrArg (·.path.length) same; simp at this
  exact ⟨other, fun _ => ⟨deep, deep, deep, deep⟩⟩

/-- **A unit just queued is unrelated to all that waited beside the one that queued it.** -/
theorem born_unrelated (mixed : Mixed ctx s) (unseeded : v ≠ .ofRoot .seed) (unrun : s.transitions.contains v = false) (step : UnitStep) {k : UnitKey} (apart : Unrelated v k) (fresh : k ≠ v.push step)
    (waits : Hung s k ∨ ∃ p i, k = p.push i ∧ p ≠ v.push step) : Unrelated k (v.push step) := by
  have never : ∀ i, k ≠ (v.push step).push i := fun i same => by
    rcases waits with hung | ⟨p, j, rfl, other⟩
    · exact (hung _ _ same).elim (fun ran => by rw [(tokenless mixed unseeded unrun step).1] at ran; cases ran) fun same => by
        have := congrArg (·.path) same; simp [UnitKey.ofRoot] at this
    · exact other (UnitKey.push_inj.mp same).1
  have back : ∀ i, v.push step ≠ k.push i := fun i same => apart.1 (UnitKey.push_inj.mp same).1
  exact ⟨fresh, fun i => ⟨never _, never _, back _, back _⟩⟩

/-- **The tokens a completion queues are born known, apart, and apart from all that waited.** They work where the completion worked and act on no
occurrence, so they inherit its separation. -/
theorem pass_born (wired : Wired ctx) (asked : Asked ctx.program) (whole : Whole ctx s) {rest : List Job} {o : Occurrence} {flows : List FlowId} {type_ : String} (row : Row ctx s ((v, .pass o flows type_) :: rest))
    (known : (Kind.pass o flows type_).Known ctx v s) (ran : (Kind.pass o flows type_).next.run ctx v s = .ok t) (leads : ∀ flow ∈ flows, Leads ctx flow) :
    ∃ l : List Job, (∀ job ∈ l, job.2.Known ctx job.1 t ∧ Shape ctx t (rest ++ l) job) ∧ l.Pairwise (Apart t) ∧ (∀ b ∈ rest, ∀ job ∈ l, Apart t b job) ∧
      ∀ (k : UnitKey) token, t.queuedTokens[k]? = some token → s.queuedTokens[k]? = some token ∨ ∃ kind flow scope source, (k, kind) ∈ l ∧ kind.next = .token flow scope source ∧ token = .flow flow scope source := by
  obtain ⟨l, sound, covers, distinct⟩ := token_jobs (ctx := ctx) v o.scope (Feature.Flow.leaveSource (K5bPasses.entered o)) (Feature.Flow.queued ctx false flows) 0 fun flow inside => leads flow (Laws.Flow.mem_queued.mp inside)
  simp only [Nat.zero_add] at sound covers
  obtain ⟨waits, -, -, stand⟩ := K5bBorn.pass_waits wired whole known ran
  have wholeT := whole.next wired asked known ran
  have restT := known.rested wired asked whole ran
  have unrun := known.start.site.unrun
  have bare := fun i => tokenless whole.mixed known.unseeded unrun (.token i)
  have owners : t.owners = s.owners := (K5bPasses.pass_leaves wired known.unseeded known.passer known.start ran).2.2.2.1
  have first := (List.pairwise_cons.mp row.apart).1
  have tokenOwn : ∀ {job : Job} {key flow scope source}, Begins ctx key flow scope source job → job.1 = key ∧ job.2.own = ⟨scope, none, false⟩ := fun ⟨_, _, _, _, _, same, _⟩ => by subst same; exact ⟨rfl, rfl⟩
  have beside : ∀ {a b : Job} {z}, a.2.own = ⟨z, none, false⟩ → b.2.own = ⟨z, none, false⟩ → Sep t a.2.own b.2.own := fun one two => by
    rw [one, two]; exact { acts := (fun _ no => nomatch no), clear := (fun _ ⟨_, no, _⟩ => nomatch no), clear' := (fun _ ⟨_, no, _⟩ => nomatch no) }
  refine ⟨l, fun job inside => ?_, ?_, fun b inB job inside => ?_, fun k token found => ?_⟩
  · obtain ⟨i, flow, at_i, task, header, payload, work, type', rfl, target, unmarked, plain, typed⟩ := sound job inside
    obtain ⟨token, there⟩ := stand i flow at_i
    have same : token = .flow flow o.scope (Feature.Flow.leaveSource (K5bPasses.entered o)) := by
      rcases waits _ _ there with ⟨j, flow', at_j, keyed, rfl⟩ | ⟨_, no⟩
      · cases (Laws.State.UnitKey.tokenUnit_inj.mp keyed).2; rw [at_i] at at_j; cases at_j; rfl
      · exact (no i rfl).elim
    subst same
    refine ⟨⟨fun same => ?_, target, unmarked, plain, typed, ⟨⟨restT, there, journals_own asked whole.mixed known.start.site.queued ran (fun same => ?_) (fun same => ?_) (bare i).1⟩, wholeT.bound, ?_⟩⟩, .enter⟩
    · have := congrArg (·.path) same; simp [UnitKey.ofRoot] at this
    · exact ne_push v (.token i) same.symm
    · have := congrArg (·.path) same; simp [UnitKey.ofRoot] at this
    · exact Std.ExtTreeMap.ext_getElem? fun name => (Proofs.Concurrency.Absence.no_run (wholeT.mixed.absent.2 asked.plain) name).trans (by simp)
  · refine List.Pairwise.imp_of_mem (fun {a b} inA inB other => ?_) distinct
    obtain ⟨i, _, _, one⟩ := sound a inA
    obtain ⟨j, _, _, two⟩ := sound b inB
    refine ⟨beside (tokenOwn one).2 (tokenOwn two).2, ?_⟩
    rw [(tokenOwn one).1, (tokenOwn two).1] at other ⊢
    exact siblings_unrelated other
  · obtain ⟨i, _, _, one⟩ := sound job inside
    have parted : Apart s (v, .pass o flows type_) b := (first b inB).resolve_right fun ⟨_, _, _, _, _, _, _, _, no, _⟩ => nomatch no
    refine ⟨?_, ?_⟩
    · rw [(tokenOwn one).2]
      refine { acts := fun _ _ no => (nomatch no), clear := fun x ⟨id, acts, there⟩ => ⟨(parted.sep.clear' x ⟨id, acts, owners ▸ there⟩).1, fun _ ⟨_, no, _⟩ => (nomatch no)⟩, clear' := fun _ ⟨_, no, _⟩ => (nomatch no) }
    · rw [(tokenOwn one).1]
      refine born_unrelated whole.mixed known.unseeded unrun (.token i) parted.unrelated (fun same => (parted.unrelated.2 i).2.2.1 same) ?_
      · rcases row.status b (.tail _ inB) with there | ⟨a, inA, child⟩
        · rcases known_queued there with ⟨_, _, found⟩ | ⟨_, _, _, _, found⟩
          · exact .inl (whole.mixed.rooted.signals _ (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [found]; rfl)))
          · exact .inl (whole.mixed.rooted.tokens _ (Std.ExtTreeMap.mem_iff_isSome_getElem?.mpr (by rw [found]; rfl)))
        · have knownA := Row.parent row inA child
          have other : a.1 ≠ v.push (.token i) := fun same => by
            rcases known_queued knownA with ⟨_, _, found⟩ | ⟨_, _, _, _, found⟩
            · rw [same, (bare i).2.2] at found; cases found
            · rw [same, (bare i).2.1] at found; cases found
          obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl | rfl⟩ := child
          · exact .inr ⟨a.1, .signal 0, rfl, other⟩
          · exact .inr ⟨a.1, .signal 1, rfl, other⟩
  · rcases waits _ _ found with ⟨i, flow, at_i, rfl, rfl⟩ | ⟨old, _⟩
    · obtain ⟨job, inside, _, _, _, _, _, rfl, _⟩ := covers i flow at_i
      exact .inr ⟨_, _, _, _, inside, rfl, rfl⟩
    · exact .inl old

/-! ## One step -/

/-- **Any known unit of the row may run, and all that waits then is known again.** -/
theorem Inv.next (wired : Wired ctx) (asked : Asked ctx.program) (inv : Inv ctx jobs s) {c : Job} (inside : c ∈ jobs) (known : c.2.Known ctx c.1 s) (ran : c.2.next.run ctx c.1 s = .ok t) : ∃ jobs', Inv ctx jobs' t := by
  have mixed := inv.whole.mixed
  have shape := inv.shaped c inside
  have signals := fun {k sig} => left_signals wired inv inside known ran (k := k) (sig := sig)
  have tokens := fun moves {k token} => left_tokens wired inv inside known ran moves (k := k) (token := token)
  have parkless := fun i => known_unparked wired shape known ran (inv.parkless i)
  obtain ⟨before, after, rfl⟩ := List.append_of_mem inside
  have front := inv.row.front mixed known
  have shaped : ∀ b ∈ before ++ after, Shape ctx s (before ++ c :: after) b := fun b there => inv.shaped b (by
    rcases List.mem_append.mp there with one | two
    · exact List.mem_append_left _ one
    · exact List.mem_append_right _ (.tail _ two))
  have stays : ∀ {b : Job}, b ∈ before ++ c :: after → b ≠ c → b ∈ before ++ after := fun {b} there other => by
    rcases List.mem_append.mp there with one | two
    · exact List.mem_append_left _ one
    · exact List.mem_append_right _ ((List.mem_cons.mp two).resolve_left other)
  generalize before ++ after = rest at front shaped stays
  have wholeT := inv.whole.next wired asked known ran
  have waiting : Waiting ctx (c :: rest) [] s := ⟨inv.whole, front, ⟨fun _ no => (nomatch no), .nil⟩, fun _ _ _ no => (nomatch no)⟩
  have rowT := (waiting.next wired asked ran).left
  -- what a firing beside owes it owes still
  have kept : ∀ {more : List Job}, ∀ b ∈ rest, Shape ctx t (rest ++ more) b := fun {more} b there => by
    have was := shaped b there
    cases was with
    | @fire v item fired host k o bear flows type_ heir first second =>
      have child : Child ctx s (v, .fire item fired host) (v.signalUnit 0, k) := ⟨_, _, _, _, _, _, _, _, rfl, heir, .inl rfl⟩
      have child' : Child ctx s (v, .fire item fired host) (v.signalUnit 1, .pass bear flows type_) := ⟨_, _, _, _, _, _, _, _, rfl, heir, .inr rfl⟩
      have knownB := Row.parent front (.tail _ there) child
      have apart := ((List.pairwise_cons.mp front.apart).1 _ there).resolve_right fun no => no.childless child
      refine .fire (heir.survives wired asked inv.whole knownB known apart.symm.sep apart.symm.unrelated ran) (List.mem_append_left _ (stays first fun same => ?_)) (List.mem_append_left _ (stays second fun same => ?_))
      · subst same; exact unowed mixed knownB known child
      · subst same; exact unowed mixed knownB known child'
    | cancel => exact .cancel
    | bare => exact .bare
    | pass leads => exact .pass leads
    | enter => exact .enter
  have listed : ∀ {k sig}, t.queuedSignals[k]? = some sig → ∃ kind, (k, kind) ∈ rest ∧ kind.next = .signal sig := fun {k sig} found => by
    rcases signals found with ⟨old, other⟩ | ⟨i, kind, rfl, there, work⟩
    · obtain ⟨kind, there, work⟩ := inv.signals _ _ old
      exact ⟨kind, stays there fun same => other (congrArg Prod.fst same), work⟩
    · exact ⟨kind, stays there fun same => K5bStands.signalUnit_ne c.1 i (congrArg Prod.fst same), work⟩
  have older : ∀ {k token}, s.queuedTokens[k]? = some token → k ≠ c.1 → ∃ kind flow scope source, (k, kind) ∈ rest ∧ kind.next = .token flow scope source ∧ token = .flow flow scope source := fun {k token} old other => by
    obtain ⟨kind, flow, scope, source, there, work, same⟩ := inv.tokens _ _ old
    exact ⟨kind, flow, scope, source, stays there fun same => other (congrArg Prod.fst same), work, same⟩
  by_cases moves : ∃ o flows type_, c.2 = .pass o flows type_
  · obtain ⟨o, flows, type_, same⟩ := moves
    obtain ⟨v, kind⟩ := c
    dsimp only at same known ran
    subst same
    have leads : ∀ flow ∈ flows, Leads ctx flow := by cases shape with | pass leads => exact leads
    obtain ⟨l, born, apart, across, moved⟩ := pass_born wired asked inv.whole front known ran leads
    refine ⟨rest ++ l, wholeT, ⟨fun b there => ?_, List.pairwise_append.mpr ⟨rowT.apart, apart.imp .inl, fun b inB job inL => .inl (across b inB job inL)⟩⟩, fun b there => ?_, fun k sig found => ?_, fun k token found => ?_, parkless⟩
    · rcases List.mem_append.mp there with one | two
      · exact (rowT.status b one).imp id fun ⟨a, inA, child⟩ => ⟨a, List.mem_append_left _ inA, child⟩
      · exact .inl (born b two).1
    · rcases List.mem_append.mp there with one | two
      · exact kept b one
      · exact (born b two).2
    · obtain ⟨kind, there, work⟩ := listed found; exact ⟨kind, List.mem_append_left _ there, work⟩
    · rcases moved k token found with old | ⟨kind, flow, scope, source, there, work, same⟩
      · obtain ⟨kind, flow, scope, source, there, work, same⟩ := older old fun same => by rw [same, known.untokened] at old; cases old
        exact ⟨kind, flow, scope, source, List.mem_append_left _ there, work, same⟩
      · exact ⟨kind, flow, scope, source, List.mem_append_right _ there, work, same⟩
  · refine ⟨rest, wholeT, rowT, fun b there => by simpa using kept (more := []) b there, fun k sig found => listed found, fun k token found => ?_, parkless⟩
    obtain ⟨old, other⟩ := tokens (fun o flows type_ same => moves ⟨o, flows, type_, same⟩) found
    exact older old other

end K5bTwins
