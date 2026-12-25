module

public import Turns

/-! # Spike (K5b, checkpoint point 3): an attempt that fails

A unit the exchange knows may still fail as it runs: a task whose two boundary Conditions hold at once is refused as `conditions-simultaneous`. Then
no order of what waits beside it commits. `fails_beside` says it for two units: the one that fails still fails once the other has run. `fails_through`
says it after any units that waited with it, in any order, `batch_refuses` that no order of the whole batch ends, and `turns_refuse` the same of two
stretches whose units queue more. Which failure is reported is not said, as `Agreement` leaves it to the order. -/

@[expose] public section

namespace K5bGeneral

open Kernel Kernel.Step Kernel.Laws.State Kernel.Laws.Step Kernel.Proofs.Concurrency Kernel.Proofs.Concurrency.Equal
open K5bAccuracy (Wired)

local instance : K5bAccuracy.Waits := .all

variable {ctx : Ctx} {s t : State} {v w : UnitKey}

theorem lift_error {f : State → Outcome} {s : State} {e : Failure} : lift f s = .error e ↔ f s = .error e := by
  unfold lift
  cases f s with
  | error e' => exact ⟨fun h => congrArg Except.error (Except.error.inj h), fun h => congrArg Except.error (Except.error.inj h)⟩
  | ok x => exact ⟨fun h => (nomatch h), fun h => (nomatch h)⟩

theorem path_split {γ α : Type} {S : K5bExchange.Sys γ α} {m : γ} : ∀ {as bs : List α} {c : γ}, K5bExchange.Path S c (as ++ bs) m → ∃ mid, K5bExchange.Path S c as mid ∧ K5bExchange.Path S mid bs m
  | [], _, c, path => ⟨c, .nil, path⟩
  | _ :: _, _, _, path => by
    cases path with
    | cons ran rest => obtain ⟨mid, one, two⟩ := path_split rest; exact ⟨mid, .cons ran one, two⟩

/-- **A unit that fails still fails after another unit apart from it has run.** -/
theorem Kind.Known.fails_beside (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (whole : Whole ctx s) {k j : Kind} (a : k.Known ctx v s) (b : j.Known ctx w s) (sep : Sep s k.own j.own) (unrelated : Unrelated v w)
    (ran : k.next.run ctx v s = .ok t) {e : Failure} (failed : j.next.run ctx w s = .error e) : ∃ e', j.next.run ctx w t = .error e' := by
  have rest := a.site.rest
  obtain ⟨cells, -⟩ := tells_apart rest.formed (Kind.idle_of rest) whole.called (a.tells wired) (b.tells wired) sep unrelated a.seat b.seat
  have atT := b.survives wired asked whole.mixed whole.called whole.bound a sep.symm (K5bGeneral.Unrelated.symm unrelated) ran
  have restT := a.rested wired asked whole ran
  obtain ⟨_, _, kept⟩ := (a.runs wired).located s a.holds (fun c _ => .refl c s) t () (lift_ok.mpr ran)
  obtain ⟨e', failed'⟩ := (b.runs wired).fails t atT.2 (fun c reads => by
    by_cases own : c = .running
    · subst own; exact restT.running.trans rest.running.symm
    · exact ((kept c).2 fun writes => (cells c writes own).1 (.inl reads)).1) e (lift_error.mpr failed)
  exact ⟨e', lift_error.mp failed'⟩

/-- **Neither order of the two ends**: the first of one order fails, and the second of the other. -/
theorem pair_refuses (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (whole : Whole ctx s) {a b : Job} (known : a.2.Known ctx a.1 s) (known' : b.2.Known ctx b.1 s) (apart : Apart s a b) {e : Failure}
    (failed : b.2.next.run ctx b.1 s = .error e) :
    (∀ m, ¬ K5bExchange.Path (works ctx) s [a.act, b.act] m) ∧ ∀ m, ¬ K5bExchange.Path (works ctx) s [b.act, a.act] m := by
  refine ⟨fun m path => ?_, fun m path => ?_⟩
  · cases path with
    | cons ran rest =>
      cases rest with
      | cons ran' _ =>
        obtain ⟨e', still⟩ := known.fails_beside wired asked whole known' apart.sep apart.unrelated (work_iff.mp ran) failed
        cases (work_iff.mp ran').symm.trans still
  · cases path with
    | cons ran _ => cases (work_iff.mp ran).symm.trans failed

/-- **A real attempt that fails.** Two tokens wait together; the one begins a task whose boundary Conditions refuse it, the other a plain User Task. No
order of the two ends. Nothing is asked but that both are known and no batch of one queued the other. -/
theorem tokens_refuse (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) (whole : Whole ctx s) {flow flow' : FlowId} {scope scope' : ScopeOccurrenceId} {source source' : Option FlowSource} {task task' : ElementId} {header header' : Header}
    {payload payload' : ActivityPayload} {work work' : UserWork} {name name' : String} (known : (Kind.enter flow scope source task header payload work name).Known ctx v s)
    (known' : (Kind.guard flow' scope' source' task' header' payload' work' name').Known ctx w s) (unrelated : Unrelated v w) {code : String}
    (failed : tokenUnit Registry.hooks ctx w (.flow flow' scope' source') s = .error (.failure (.unsupported code))) :
    (∀ m, ¬ K5bExchange.Path (works ctx) s [Job.act (v, .enter flow scope source task header payload work name), Job.act (w, .guard flow' scope' source' task' header' payload' work' name')] m) ∧
      ∀ m, ¬ K5bExchange.Path (works ctx) s [Job.act (w, .guard flow' scope' source' task' header' payload' work' name'), Job.act (v, .enter flow scope source task header payload work name)] m :=
  pair_refuses wired asked whole (a := (v, .enter flow scope source task header payload work name)) (b := (w, .guard flow' scope' source' task' header' payload' work' name')) known known'
    ⟨Sep.mk (fun _ no => nomatch no) (fun _ inside => by obtain ⟨_, no, _⟩ := inside; cases no) (fun _ inside => by obtain ⟨_, no, _⟩ := inside; cases no), unrelated⟩ failed

/-- **It fails after any of what waited beside it**, in any order. -/
theorem fails_through (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) {job : Job} : ∀ {ran rest : List Job} {s m : State} {e : Failure}, Pending ctx (job :: ran ++ rest) s → job.2.next.run ctx job.1 s = .error e →
    K5bExchange.Path (works ctx) s (ran.map Job.act) m → Pending ctx (job :: rest) m ∧ ∃ e', job.2.next.run ctx job.1 m = .error e'
  | [], _, _, _, e, pending, failed, path => by cases path; exact ⟨pending, e, failed⟩
  | first :: later, rest, s, m, e, pending, failed, path => by
    cases path with
    | cons one onward =>
      have one := work_iff.mp one
      have known := pending.known first (by simp)
      have apart := (List.pairwise_cons.mp pending.apart).1 first (by simp)
      obtain ⟨e', still⟩ := known.fails_beside wired asked pending.whole (pending.known job (by simp)) apart.symm.sep apart.symm.unrelated one failed
      exact fails_through wired asked (pending.next (before := [job]) (after := later ++ rest) wired asked one) still onward

/-- **No order of a batch one unit of which fails ends.** -/
theorem batch_refuses (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) {job : Job} {before after : List Job} (pending : Pending ctx (job :: before ++ after) s) {e : Failure} (failed : job.2.next.run ctx job.1 s = .error e) {m : State} :
    ¬ K5bExchange.Path (works ctx) s ((before ++ job :: after).map Job.act) m := fun path => by
  rw [List.map_append] at path
  obtain ⟨mid, first, second⟩ := path_split path
  obtain ⟨_, _, still⟩ := fails_through wired asked pending failed first
  cases second with
  | cons one _ => cases (work_iff.mp one).symm.trans still

/-- **A stretch that cannot end where two wait cannot end after the other**, whatever the units of either queue in turn. -/
theorem turns_refuse (wired : Wired ctx) (asked : K5bDue.Asked ctx.program) {P Q : Job → Prop} {one two : List Job} (at_ : Abreast ctx P Q one two s)
    (first : K5bExchange.Path (works ctx) s (one.map Job.act) t) (stuck : ∀ n, ¬ K5bExchange.Path (works ctx) s (two.map Job.act) n) (m : State) : ¬ K5bExchange.Path (works ctx) t (two.map Job.act) m := fun second =>
  have ⟨n, other, _⟩ := turns_meet wired asked at_ first second
  stuck n other

end K5bGeneral
