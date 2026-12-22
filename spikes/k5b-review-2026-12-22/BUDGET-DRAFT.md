# K5b budget draft (root, 2026-12-22, not yet brought to the owner)

K5b is P6's settle agreement: step order never changes a committed result. Figures are raw agent wall-clock hours, from one dependency table (`budget/cut.py` in the root's scratch, reproduced below). It replaces the withdrawn 245 h proposal of 2026-12-21; the independent review of 2026-12-22 proposed 310 h (150–485 h).

## Totals

| Part | Low | High | Midpoint |
|---|---:|---:|---:|
| Proof rows | 117 | 327.5 | 222.25 |
| Rework reserve, 25–40% of proof rows | 29.25 | 131 | 72.23 |
| Landing rows | 19.25 | 62 | 40.62 |
| **Total** | **165.5** | **520.5** | **335.1** |

PLAN's ×2.5 factor on the proof midpoint gives about 556 h. The critical path runs Q1 > Q3 > Q2 > Q4 > Q9 > Q11 > L2 > L6, for 87 h at the low end and 237.5 h at the high end.

## Dependency table

| Row | Low | High | Depends on | Content |
|---|---:|---:|---|---|
| L4 | 0.5 | 1.5 | – | landing prerequisite of G1 |
| G1 | 0 | 0 | L4 | group square (gate 1, met in part) |
| S1 | 3 | 12 | – | shared setup |
| S2 | 1 | 4 | S1 | shared setup |
| S3 | 2 | 6 | S1, S2 | shared setup |
| S4 | 0.75 | 3 | S3 | shared setup |
| S5 | 0.25 | 1.3 | S3, S4 | shared setup |
| Q1 | 1 | 3 | – | closure relation correction (B8, B9) |
| Q3 | 27 | 61 | Q1 | hook soundness: Acc† invariant, behaviour-neutral Data gate, Subscriptions-owned commutation law |
| Q2 | 4 | 14 | Q3, L4 | |
| Q4 | 30 | 82.5 | Q2, Q3, S1 | disjoint-square applicability. It includes reason C's measured fills (8–18.5 h) and C1, the compensation-context edge, at 4–10 h. That C1 figure is now stale: see the open item below |
| Q5 | 4.5 | 15.5 | Q2, S4 | |
| Q12 | 3 | 9 | Q3 | |
| Q6 | 6 | 11.5 | S3, Q2, Q12 | large pipeline (G2) and held reader (G3) |
| Q7 | 1.5 | 5.7 | Q2, Q6 | |
| Q8 | 6 | 18 | G1, Q2, Q3 | |
| Q9 | 12 | 35 | Q4, Q3 | #393 exclusion |
| Q10 | 3 | 14 | Q4, S3 | |
| Q13 | 10 | 26 | Q4, Q6 | |
| Q11 | 2 | 6 | every S and Q row | assembly of the main theorem |
| L1 | 0.5 | 2 | Q1 | landing |
| L2 | 5 | 20 | Q11 | restatement on the base |
| L3 | 2 | 6 | Q11 | landing |
| L5 | 2 | 6 | L4, Q3 | landing |
| L7 | 1.5 | 4 | – | landing |
| L8 | 1 | 4 | Q3 | landing |
| L9 | 0.5 | 1.5 | Q11 | landing |
| L10 | 0.25 | 1 | Q6 | landing |
| L6 | 6 | 16 | L1–L10 | combined review and hosted lanes |

## Open item that can move Q4: the compensation-context edge (#422)

Reason C places a compensation handler's context by an edge, "a Compensation-owned run in the holder holds it". Three calibrations on 2026-12-22 found that this edge needs to change:

- `NestedInv` carried no schedule premise and is false on CIB-profile programs, where a Compensation throw stands its own frame. The root restricted it to `branchSchedule = orderInvariant`, K5b's domain.
- On `orderInvariant` with `interruptedScopeEnd = completed`, an interrupting catch drops a running handler's run (`dropWithin`) while its context still stands. The result is an orphan at a reachable closure state. The Lean witness is in `spikes/k5b-ctxedge/CtxEdge.lean`, namespace `K5bCtxEdge.Drop`.
- Rejected cures:
  - an admission refusal, because it narrows Product 2;
  - a Propagation premise, because it is a hub;
  - Cure B, where `dropWithin` also leaves the held contexts. It changes observables, regresses 3 CIB-profile scenarios to `semanticFailure`, and makes a registered invariant check reachable (H8);
  - a thrower field on the run, because its preservation needs a premise on the `.compensate` producers (form 4).
- In calibration now: an IL-static edge (M2a), where the child's element is a handler the IL lists for the holder, read from the child's own `element` and `parent` with no state change. Alongside it, the remover of orphaned contexts (M2b): if an existing removal case that does not read `begun` covers them, `Begun` is needed only while a run holds the context, and comes from the run's non-optional `trigger`.

Until M2 reports, C1 is unmeasured. Its earlier 4–10 h is not a calibrated figure.

## Other costly items disclosed

- Q3 (27–61 h) touches every feature's `Laws` module.
- Reason C's fills, inside Q4: the Compensation slot invariant has two routes. D2' strengthens the existing `beginHandler` check (56-module cone, 1–2 h, preferred). D1 adds a `WellFormed` clause (kernel-shape, 222-module cone, 2–5 h).
- Two `HookContract` fields (`openBegun`, `outflow`) over-quantify relative to Step's call contexts. They are false as typed, a pattern seen twice, so restating them is a design choice.
- `LeavesFrom`'s named-complete branch lacks `Lists`. Route L′ is proved at arriveLink, fireJob and the boundary; its integration is 4–7.5 h, unmeasured. The `occur` branch has the same gap, unmeasured.
- `jobBegin`/`jobHandler` need `intoBody = false` for `.before` and `.handler` in `JobPhase.Stands`, an edit on a hub-path file (`Kernel/State/Wait.lean`).
