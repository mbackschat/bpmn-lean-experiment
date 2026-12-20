# Why our process missed the external review's findings (root, 2026-12-20)

| Finding | Who missed it | Mechanism of the miss |
|---|---|---|
| B1 capacity off-by-one | every earlier track, the K5b draft, stage C's cold review | The tail witness pair was calibrated against observed behavior ("moving the bound one micro-step either way"), so the test encoded the defect. No test exercised the bound at tiny values (0, 1, 2) or across closure-ending shapes. The draft's `CapacityStop` was never run against the executable. The documented meaning (Lean docstrings) and the register's meaning disagreed, and nothing compares them. |
| B2 catch-write order | stage C's cold review, the differential corpus | Reviews are scoped to a change's diff; the defect sits in pre-existing propagation code outside `orderInvariant`. The corpus has per-feature witnesses, not interaction witnesses (Error catch variables x a surviving Conditional subscription under an interrupt). R-69 verified the begin pipeline's order against CIB, but not the raise micro-step feeding it. |
| D1 (my error) | root | I verified the executable mechanism the inventory named, but not whether it lies inside the theorem's domain: the admission premise (`standards_of_admit`) excludes `.incident`. I checked the finding's premise, not the theorem's. |
| D2 / B4 (my error) | root, inventory agent | I adopted the agent's proposed statement after checking its contradiction, without enumerating the executable's charged actions (joins and root completion are outside `Enabled`). I double-checked the diagnosis, not the proposed cure. |
| M6 held catcher | probe agent (flagged it), root, builder suites | The probe agent named the profile-pairing premise as unverified; I routed it to the builder as a check instead of treating it as an open counterexample search. The suites were green because no witness combines a holding Event Sub-Process with carried offers under a non-CIB but admitted option mix. Admitted option combinations beyond the CIB profile have no systematic witnesses. |

Common causes:

1. Expectations derived from the implementation (B1): a test calibrated to observed behavior protects the defect.
2. Review by reading, scoped to the diff (B1, B2): the external reviewer compiled the kernel and ran small adversarial programs; our cold reviews read code and cite lines.
3. Verifying the diagnosis but not the domain or the cure (D1, D2): my double-check covered whether a claimed mechanism exists, not whether it is in scope and whether the proposed replacement matches the executable.
4. Feature-local witnesses (B2, M6): interactions across features and admitted option combinations outside the CIB profile are not covered systematically.

Countermeasures:

| # | Measure | Class it closes | Status |
|---|---|---|---|
| C1 | Every cold review and every statement design runs adversarial executable probes on the compiled TS kernel (boundary values, each ending shape, mixed admitted options) and reports counterexamples, not only cited lines | 2 | Add to CLAUDE.md's Reviews section and to the design briefs |
| C2 | Root decisions on an agent's claim check: the theorem's admission premise (domain), the executable's full case set for a proposed statement (cure), and the finding's mechanism | 3 (seen twice) | BRIEF-RULES updated; applies to my own decisions |
| C3 | Bound and limit tests assert the documented meaning at 0, 1 and the boundary for every ending shape; a witness pair is calibrated against the documented meaning, never by moving the bound until behavior flips | 1 | B1's new tests do this; brief rule |
| C4 | A property-based test over small generated models in the TS kernel, across admitted option combinations, checking exactly-once offer of every write and no silent drop of carried notifications | 4 | Proposed; calibrate cost first |
| C5 | Unverified premises an agent names become counterexample searches before a fix is built on them | 3 | Brief rule |
