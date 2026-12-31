# JavaScript Script Tasks

Answer-free schedules for [PC-AUTO-05](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list) and [PC-AUTO-06](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list): the Script Task with `scriptFormat="javascript"` under the [owner decision](../../../docs/kernel/ARCHITECTURE-SPEC.md#owner-decisions-on-the-path) (a read-only context, no host objects, the result recorded like an effect result), the data transformations it must support and the nearest forbidden accesses. The [work semantics](../../../docs/kernel/semantics/WORK-SEMANTICS-SPEC.md#script-and-business-rule-tasks) own the meaning; the retained CIB Seven `2.2.0` answer is the target. The profile is `cibseven-2.2.0` with no source overlay.

A Script Task here carries its script in the model and writes its value to a `camunda:resultVariable`; no schedule supplies a script result. A script reads Process variables by bare name, never through `execution`, except in the probe that does. Every script that returns a number returns an integer, except in the two models about number types. The numeric inputs are Strings that a script parses.

[script-probes.bpmn](script-probes.bpmn) holds one JavaScript Script Task per probe behind an Exclusive Gateway whose JUEL conditions test the start variable `probe`; all branches merge into the User Task *Inspect result*. The JUEL probe has a model of its own, [script-other-language.bpmn](script-other-language.bpmn), since a refused language refuses the whole model and would hide every other probe. Every schedule of these two models starts the Process with `price = "6"`, `quantity = "7"`, `firstName = "ada"`, `lastName = "lovelace"` and its probe, and has no other stimulus.

| Schedule | Probe | Case it separates |
|---|---|---|
| [probe-arithmetic-total](probe-arithmetic-total.scenario.json) | `Total` | The product of two numeric Strings parsed with `parseInt`, into `total`. |
| [probe-text-label](probe-text-label.scenario.json) | `Label` | A String transformation (`toUpperCase` and concatenation) into `fullName`. |
| [probe-other-language-juel](probe-other-language-juel.scenario.json) | `OtherLanguage` | A Script Task whose `scriptFormat` is `juel`, the one language other than JavaScript that CIB runs without an added engine, over the same numeric Strings. |
| [probe-host-mutation](probe-host-mutation.scenario.json) | `MutateHost` | A script that writes a Process variable through the host object `execution`. |
| [probe-randomness](probe-randomness.scenario.json) | `Randomness` | A script that calls `Math.random()` and returns a result that does not depend on its value. |
| [probe-wall-clock](probe-wall-clock.scenario.json) | `WallClock` | A script that calls `Date.now()` and returns a result that does not depend on its value. |
| [probe-unknown-name](probe-unknown-name.scenario.json) | `UnknownName` | A script that reads a name no variable or host binding declares. |
| [probe-thrown-error](probe-thrown-error.scenario.json) | `ThrownError` | A script that throws an `Error`. |

[script-negative-result.bpmn](script-negative-result.bpmn) holds one Script Task whose result is below zero. Its source occurs in no other model and runs once, with fixed variables, because the Java type CIB stores for a whole number can depend on earlier runs of the same source ([CIB-LIM-0052](../../../docs/CIB-BPMN-RELATION-REGISTER.md#cib-lim-0052--the-profile-binds-no-host-object-and-types-a-script-result-by-its-value)).

| Schedule | Case it separates |
|---|---|
| [negative-result](negative-result.scenario.json) | The difference of two parsed Strings and a literal, −5, stored in `balance` as a whole number. The runner reports Java's `Integer`, `Long` and `Short` alike, so the answer proves only that CIB stored no `Double`. |

[script-number-types.bpmn](script-number-types.bpmn) holds seven Script Tasks, one after the other in a Sub-Process, whose numbers pass through a fraction. The task *Inspect results* shows each result as text (`4` or `4.0`), whether a List of Integers contains it, and the text of its product with `1.0`, because an Integer and a Double of one number differ there. No two scripts have the same source, for the reason given above.

| Schedule | Case it separates |
|---|---|
| [number-types](number-types.scenario.json) | The Java type CIB stores for `6 / 2`, `7 / 2`, `Math.round(2.5)`, a choice between two whole numbers by a Double, a Double times two, and `0.5` times 8 and times 7. |
| [number-types-agreeing](number-types-agreeing.scenario.json) | [script-number-types-agreeing.bpmn](script-number-types-agreeing.bpmn): the same kinds of script with other numbers, without the texts of the two results whose Java type the kernel does not keep. Predicted CIB answer: `8 / 2`, `Math.round(3.5)` and the choice are Integers, `9 / 2` and `0.5` times 9 are Doubles, and every product with `1.0` is one. |

Four models hand a Script Task an Integer beyond Java's `int`, which a formula computes into the Sub-Process around it. Every script that computes catches its own error and returns its name, so that one failure hides no other answer. A script that returns the number unchanged has a model of its own.

| Schedule | Case it separates |
|---|---|
| [long-read](long-read.scenario.json) | [script-long.bpmn](script-long.bpmn): `typeof`, the text and the successor of the `Long` 5000000000. Predicted CIB answer: a number, `5000000000` and `5000000001`. |
| [long-returned](long-returned.scenario.json) | [script-long-returned.bpmn](script-long-returned.bpmn): the `Long` 3000000000 returned unchanged, shown as text. Predicted CIB answer: CIB stores the same `Long`, `3000000000`; the kernel keeps no class of a script's number and stores a Double, `3.0E9` (CIB-LIM-0052). |
| [long-beyond-safe-read](long-beyond-safe-read.scenario.json) | [script-long-beyond-safe.bpmn](script-long-beyond-safe.bpmn): `typeof`, the text, the successor and the comparison with 2^53 of the `Long` 2^53 + 1, which no JavaScript number holds. CIB's answer: a number whose text is exact, `9007199254740993`, but which equals 2^53 and has the successor `9007199254740992`. |
| [long-beyond-safe-returned](long-beyond-safe-returned.scenario.json) | [script-long-beyond-safe-returned.bpmn](script-long-beyond-safe-returned.bpmn): the same number returned unchanged, shown as text. CIB's answer: `9007199254740993`, exactly. |

Two models place a Script Task in a scope, one each, so that a refusal of one context hides nothing of the other. In [scoped-script-subprocess.bpmn](scoped-script-subprocess.bpmn) *Apply discount* runs in the Sub-Process *Pricing*, which declares the local `lineTotal` from the String `price`, parses it in the script and copies the result out as `total`. In [scoped-script-body.bpmn](scoped-script-body.bpmn) *Label each body* is a sequential Multi-Instance body with a cardinality of two, whose script reads the body's `loopCounter`. Both start with `price = "100"` and wait in the User Task *Inspect result*.

| Schedule | Case it separates |
|---|---|
| [nested-scope-write](nested-scope-write.scenario.json) | A result written to a Sub-Process local that has no namesake at the root. |
| [multi-instance-body](multi-instance-body.scenario.json) | A body whose result variable each iteration rewrites. |

Three models hand a Script Task a `java.util.Date`, 1,500 ms after the clock's start, which `dateTime()` computes into the Sub-Process around it.

| Schedule | Case it separates |
|---|---|
| [date-read](date-read.scenario.json) | [script-date.bpmn](script-date.bpmn): what a script sees of the Date. Predicted CIB answer: an `object` that is no JavaScript `Date`, with the text `Thu Jan 01 00:00:01 UTC 1970` and 1500 from `getTime()`; no source settles the comparison with a number, predicted `true`. CIB's answer (run 52244382387) differs in the text, which is `1500`, the milliseconds and not Java's date text; the kind, `getTime()` and the comparison are as predicted. |
| [date-unchanged](date-unchanged.scenario.json) | [script-date-unchanged.bpmn](script-date-unchanged.bpmn): the Date returned unchanged. Predicted CIB answer: the same Date is stored. |
| [date-made](date-made.scenario.json) | [script-date-made.bpmn](script-date-made.bpmn): a JavaScript `Date` as the result. Predicted CIB answer: the start is rolled back, since the value reaches CIB as a script object that no serializer takes; no source settles it. |

Two models start with `price = "6"` and a variable that has the name of something JavaScript has already, whose value is `held`.

| Schedule | Case it separates |
|---|---|
| [name-undefined](name-undefined.scenario.json) | [script-name-undefined.bpmn](script-name-undefined.bpmn): a variable named `undefined`, which the global object of JavaScript refuses to redefine, beside a script that never mentions the name. The manual task before it has `asyncAfter`, so that the script runs in a job. The script fails before it runs. CIB's answer (Verify run 52898491977): the job's run fails and the job stays at the manual task with two of its three retries. The model asks for one attempt, but CIB reads a `camunda:failedJobRetryTimeCycle` at no Manual Task (`DefaultFailedJobParseListener`). The kernel runs the script as an effect of its own, which fails three times before the incident stands at the script (CIB-EXT-0049). Run in the starting command, the script answers nothing in CIB: GraalJS throws an exception of its own there, which the runner reports as a harness failure (Verify run 52896419425). |
| [name-object](name-object.scenario.json) | [script-name-object.bpmn](script-name-object.bpmn): a variable named `Object`, which a script may redefine. The first script never mentions the name and doubles the price into `total`; the second answers in `named` what the name stands for, its kind and its text. The kernel's host answers `string held`, and so does CIB (Verify run 52898491977). |

One model asks what a rejected promise means that no part of the script handles. It starts without a variable, and each script goes on after the rejection to a text of its own.

| Schedule | Case it separates |
|---|---|
| [unhandled-rejection](unhandled-rejection.scenario.json) | [script-unhandled-rejection.bpmn](script-unhandled-rejection.bpmn): `Promise.reject(…)` and a call of an async function that reads a missing name. The kernel's host answers `after the rejection` and `after the call`. CIB answers the same (Verify run 52898491977), since GraalJS does not track such rejections unless its option `js.unhandled-rejections` says so, and CIB does not set it. |

One model puts a Script Task beside nine texts of 4,000 letters each, which is as much as CIB's text column takes (`TEXT_ varchar(4000)`, `activiti.h2.create.engine.sql:237`). Each letter takes two bytes, so that the nine texts are 72,000 bytes, more than the 65,536 that this host hands to one Script. Each text is one letter repeated, another in each text. No single input may take all nine: the start brings `text1` to `text5`, and the completion of *Enter the remaining texts* brings `text6` to `text9`. The start variable `probe` selects the Script.

| Schedule | Case it separates |
|---|---|
| [long-texts-one-named](long-texts-one-named.scenario.json) | [script-long-texts.bpmn](script-long-texts.bpmn): a Script that names one of the nine, which came with the completion, and answers with its last letter and its length. CIB's answer (Verify run 52909198371): `è 4000`, as the kernel's host. |
| [long-texts-one-named-in-job](long-texts-one-named-in-job.scenario.json) | The same of a text that came with the start, in the run of a job. The job is the `asyncAfter` of the manual task before the Script, since the runner reads no `asyncBefore` of a Script Task. CIB's answer (Verify run 52909198371): `à 4000`, as the kernel's host. |
| [long-texts-all-named](long-texts-all-named.scenario.json) | A Script that names all nine and answers with their last letters and the sum of their lengths. The kernel has no bound on this and runs it. The host refuses the completion that leads to it (`host.capacity.scriptRequest`), but only where it evaluates Scripts itself and not in this comparison, where the result is an input. CIB commits the completion and answers `àáâãäåæçè 36000` (Verify run 52909198371), so the refusal is a difference that the comparison does not show (CIB-EXT-0048). |

Notes for the target runners:

- The CIB runner evaluates JavaScript through GraalJS `21.3.12` and JUEL natively, and reports each completed Script Task as an execution of the command that reached it; no schedule supplies a Script's result, which the differential records once with the host evaluator and folds into that command.
- `probe-unknown-name` and `probe-thrown-error` have an engine step that can fail inside the starting command, and `probe-host-mutation` may do so under an engine that denies host access; the runner must record such a step as the command outcome rather than as a harness failure. A failing synchronous script is CIB-EXT-0049's, `execution` and `Java` CIB-LIM-0052's.
- Lost local ownership of an asynchronous script result is not authored: the scenario schema has no input that executes a Script Task's job, and `effectResult` answers delegated effects only.
