# Release of a held occurrence

This directory serves [PC-DATA-09](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list)'s absent required source at Activity entry, under PLAN A5 (issue #200): an Activity whose InputSet is unavailable is held in BPMN's Ready state and released when a write may make its InputSet available (BPMN 2.0.2 §10.4.2: an implementation waits "for the sources of data associations to become available and then re-evaluate the InputSets"). The release reads the input then, arms the Activity's boundaries then, and opens the Activity. The [model](held-input-release.bpmn) is project-authored MIT source for the `bpmn-2.0.2` profile; every schedule is answer-free.

A Parallel fork starts two branches. The User Task *Review with context* reads the Property `Property_ReviewContext` through a required Data Input, and no step has written that Property yet, so its InputSet is unavailable and the Activity is held. It carries an interrupting `PT1M` Timer boundary `Deadline` that leads to the User Task `Escalate`. On the other branch, the `PT30S` Timer catch `Wait` leads to the User Task *Prepare the context*, whose Data Output `DataOutput_Context` writes the Property through a Data Output Association. That write releases *Review with context*.

| Schedule | Case it exercises |
|---|---|
| [release-after-preparation](release-after-preparation.scenario.json) | `Wait` fires at 30 s and *Prepare the context* completes with its Data Output. This releases *Review with context*, which reads the written context, opens and completes, and the instance completes. |
| [held-review-not-open](held-review-not-open.scenario.json) | A completion of *Review with context* while it is held is refused, since the held Activity is no open wait. The schedule then releases it as above and completes it. |
| [deadline-counts-from-release](deadline-counts-from-release.scenario.json) | *Review with context* is released at 30 s, so its `Deadline` is armed then and falls due at 90 s, not at 60 s. A firing at 60 s is refused, the firing at 90 s interrupts the Activity, and `Escalate` completes. |

The schedules carry no expected route, open wait or Process state, and each is `kernel-only`. They name no CIB revision (`not-applicable`) because CIB holds no InputSet: it ignores an Activity's Data Associations ([CIB-LIM-0013](../../../docs/CIB-BPMN-RELATION-REGISTER.md#cib-lim-0013-pinned-cib-ignores-the-data-input-and-output-associations-of-an-activity-or-a-catch-event)). The differential compares the Lean kernel with the TypeScript kernel on them.
