# Business Rule Tasks over DMN decision tables

Answer-free schedules for [PC-AUTO-07](../../../docs/PRACTICAL-CIB7-COVERAGE-TARGET.md#delivery-task-list), the finite decision contract of the Business Rule Task under the [owner decision](../../../docs/kernel/ARCHITECTURE-SPEC.md#owner-decisions-on-the-path) (DMN decision tables evaluated in the kernel, the hit policies UNIQUE, FIRST, ANY, COLLECT and RULE ORDER, and the FEEL unary-test subset of literals, comparisons, ranges, lists and negation). The [decision semantics](../../../docs/kernel/semantics/DECISION-SEMANTICS-SPEC.md) own the meaning, and their witness plan names every schedule here; the retained CIB Seven `2.2.0` answer is the target. DMN is the decision language here and never a replacement for JUEL: the Exclusive Gateway that selects a decision uses JUEL conditions. The profile is `cibseven-2.2.0` with no source overlay.

## Models and the DMN binding

Every scenario binds the DMN resource [decisions.dmn](decisions.dmn) by its exact bytes in `bpmn.decisions` ([scenario schema](../../../contracts/schemas/scenario.schema.json)); a target runner deploys each bound resource in the model's deployment and never discovers DMN files by directory. Every Business Rule Task references its decision by `camunda:decisionRef` with the default binding.

- [hit-policies.bpmn](hit-policies.bpmn): one Exclusive Gateway selects a Business Rule Task by the start variable `policy`; all branches merge into the User Task *Inspect result*.
- [decision-contexts.bpmn](decision-contexts.bpmn): `gradeUnique` (mapped `singleEntry` to `grade`) reached in three contexts the gateway selects: inside a Sub-Process whose input parameter binds a local `grade`, after an `asyncBefore` Service Task's effect result, and after a `PT10S` Timer.
- [unknown-decision.bpmn](unknown-decision.bpmn): one Business Rule Task whose `decisionRef` `noSuchDecision` no bound resource declares.
- [forms.bpmn](forms.bpmn): one Business Rule Task per table of [forms.dmn](forms.dmn), selected by `policy` as in `hit-policies.bpmn`; the schedules on it bind `forms.dmn` instead of `decisions.dmn`.
- [value-outputs.bpmn](value-outputs.bpmn): one Business Rule Task per table of [value-outputs.dmn](value-outputs.dmn), selected by `policy` as in `hit-policies.bpmn` and mapped `singleEntry` to `result`; the schedules on it bind `value-outputs.dmn` instead of `decisions.dmn`.
- [result-bounds.bpmn](result-bounds.bpmn): two Business Rule Tasks over the table `manyMatches` of [result-bounds.dmn](result-bounds.dmn), mapped `collectEntries` and `resultList` to `result` and selected by `policy` (`collect-entries`, `result-list`); the schedules on it bind `result-bounds.dmn`.
- [negative-output.bpmn](negative-output.bpmn): one Business Rule Task over the table `minusOne` of [negative-output.dmn](negative-output.dmn), mapped `singleEntry` to `result`, then *Inspect result*; the schedule on it binds `negative-output.dmn`.
- [double-input.bpmn](double-input.bpmn): one Business Rule Task over `gradeUnique`, mapped `singleEntry` to `grade`, whose input parameter `score` is the quotient `${6 / 2}`, then the User Task *Inspect result*.
- [output-class.bpmn](output-class.bpmn): four Business Rule Tasks over the tables of [output-class.dmn](output-class.dmn), selected by `probe` and mapped to `result` (`number-contains` and `collect-contains` and `map-contains-value` over `numberThree` as `singleEntry`, `collectEntries` and `singleResult`, `text-contains` over `textThree` as `singleEntry`), then *Hold the stored result across a wait*, then one *Read the stored result* task whose input `hit` reads `result` with Java `equals`: `${ids.contains(result)}`, `${result.contains(id)}` or `${result.containsValue(id)}`; the schedules on it bind `output-class.dmn`.
- [long-columns.bpmn](long-columns.bpmn) and [double-columns.bpmn](double-columns.bpmn): in a Sub-Process, one Business Rule Task collects every test of an input column of type `long` or `double` that the start variable `amount` meets, and a second gives the output of the same type for the `region`. *Inspect results* shows one Boolean per test and the output as text, so that a `Long` (`5`) and a `Double` (`5.0`) differ, and for a `Long` whether a List of Longs contains it. The schedules bind [long-columns.dmn](long-columns.dmn) or [double-columns.dmn](double-columns.dmn). An output the kernel refuses at deployment stands in a resource of its own, [long-fraction-output.dmn](long-fraction-output.dmn) and [double-negative-zero-output.dmn](double-negative-zero-output.dmn), because one refused entry refuses the whole resource.
- [long-large-columns.bpmn](long-large-columns.bpmn) and [long-large-computed.bpmn](long-large-computed.bpmn): the same over the tests and outputs beyond 2^53 of [long-large-columns.dmn](long-large-columns.dmn). The second computes its `amount` by a formula, because no input of a scenario holds so large an Integer.
- [double-any-outputs.bpmn](double-any-outputs.bpmn): one Business Rule Task over the table `doubleAny` of [double-any-outputs.dmn](double-any-outputs.dmn), alone, so that a failure hides no other answer.
- [date-columns.bpmn](date-columns.bpmn) and [date-text-columns.bpmn](date-text-columns.bpmn): the same shape over the columns of type `date` of [date-columns.dmn](date-columns.dmn), with the `moment` a Date or a text; the output is also the due date of *Inspect results*.
- [date-forms.bpmn](date-forms.bpmn) and [date-unmet-tests.bpmn](date-unmet-tests.bpmn): in a Sub-Process, one Business Rule Task collects every test of [date-forms.dmn](date-forms.dmn) or [date-unmet-tests.dmn](date-unmet-tests.dmn) that the start variable `moment` meets. *Inspect results* shows one Boolean per test. The second holds the limits the kernel refuses, so that they end no other schedule.
- [date-any.bpmn](date-any.bpmn) and [date-output-forms.bpmn](date-output-forms.bpmn): one Business Rule Task each over the table of the same name, [date-any.dmn](date-any.dmn) mapped `singleEntry` to `chosen`, which is the due date of *Inspect the result*, and [date-output-forms.dmn](date-output-forms.dmn) mapped `collectEntries` to `dates`. The kernel refuses both tables, as it does [date-columns.dmn](date-columns.dmn), for an output that names no zone or is a text.
- [date-zoned-outputs.bpmn](date-zoned-outputs.bpmn): a Business Rule Task for each table of [date-zoned-outputs.dmn](date-zoned-outputs.dmn), whose dates all name a zone, as the kernel asks of an output; `dateZonedAny` gives `chosen`, the due date of *Inspect the result*, and `dateZonedForms` the list `dates`.

Except in the column schedules, every number below is a numeric String that the decision's `integer` type reference converts.

## Decision tables

The tables `gradeUnique`, `gradeFirst`, `gradeAnyAgree`, `gradeAnyConflict`, `gradeCollect`, `gradeRuleOrder` and `gradeDefault` (no declared hit policy) read the Integer-typed input `score` and share three rules on it, in this order: `< 50`, `[40..70]` and `> 60`, so the tests overlap on part of the range. Their outputs are the Strings `low`, `mid` and `high`; in `gradeAnyAgree` they are `fail`, `ok` and `ok`. `gradeBadOutput` declares an Integer output and gives one rule a String entry. `fee` reads the String `channel` with the tests `"branch"`, `"web","app"` and `not("branch","web","app")`.

| Table | Hit policy | Input | Rules (test → output) |
|---|---|---|---|
| `rating` | UNIQUE | `score` | `< 50` → `grade "low"`, `points 1`; `>= 50` → `"high"`, `2` |
| `ratingRuleOrder` | RULE ORDER | `score` | `< 50` → `"low"`, `1`; `[40..70]` → `"mid"`, `2`; `> 60` → `"high"`, `3` |
| `gradeFirstBadLater` | FIRST | `score` | `< 70` → Integer `1`; `> 50` → `"many"` under `integer` |
| `bands` | COLLECT | `score` | `[40..70]`, `]40..70[`, `(40..70]`, `[40..70)` → `closed`, `open`, `leftOpen`, `rightOpen` |
| `vipLabel` | UNIQUE | Boolean `vip` | `true` → `"vip"`; `false` → `"regular"` |
| `channelNull` | UNIQUE | `channel` | `null` → `"none"`; `"branch"` → `"branch"` |
| `notBranch` | UNIQUE | `channel` | `not("branch")` → `"other"`; `"branch"` → `"branch"` |
| `notSmall` | UNIQUE | `score` | `not(< 5)` → `"big"` |
| `fiveish` | COLLECT | `score` | `5.0` → `"exact"`; `[4.5..5.5]` → `"near"` |
| `signs` | UNIQUE | `score` | `7` → `"seven"`; `0` → `"zero"` |
| `numberText` | UNIQUE | `score` | `-` → `5` under `string` |
| `dashes` | UNIQUE | `score`, `channel` | `-` and an empty `<text/>` → `"both"` |

The tables of [forms.dmn](forms.dmn) witness the remaining admitted FEEL forms; each reads the Integer `score` unless it names another input.

| Table | Hit policy | Input | Rules (test → output) |
|---|---|---|---|
| `atMost` | COLLECT | `score` | `<= 10` → `"atMost10"`; `< 10` → `"below10"`; `>= 10` → `"atLeast10"` |
| `negatives` | COLLECT | `score` | `-5` → `"minusFive"`; `[-7..-3]` → `"minusRange"`; `< -10` → `"belowMinusTen"`; `> -1` → `"aboveMinusOne"` |
| `halves` | COLLECT | `score` | `< .5` → `"belowHalf"`; `> -.5` → `"aboveMinusHalf"`; `.5` → `"half"` |
| `inverted` | COLLECT | `score` | `[70..40]` → `"inverted"`; `-` → `"any"` |
| `escapes` | UNIQUE | String `channel` | `"a\"b"` → `"quote"`; `"a\\b"` → `"backslash"` |
| `flags` | UNIQUE | `score` | `< 50` → Boolean `approved` `false`, String `note` `null`; `>= 50` → `true`, `"ok"` |

The tables of [value-outputs.dmn](value-outputs.dmn) witness output values of each kind under ANY and an output with no declared type; each reads the Integer `score`.

| Table | Hit policy | Input | Rules (test → output) |
|---|---|---|---|
| `anyBoolean` | ANY | `score` | `< 50` → Boolean `approved` `true`; `[40..70]` → `true` |
| `anyInteger` | ANY | `score` | `< 50` → Integer `points` `1`; `[40..70]` → `1` |
| `anyNull` | ANY | `score` | `< 50` → String `note` `null`; `[40..70]` → `null` |
| `untyped` | UNIQUE | `score` | `< 50` → `label` `"seen"`, an output with no `typeRef` |

[result-bounds.dmn](result-bounds.dmn) witnesses a result outside the kernel's value domain ([CIB-LIM-0140](../../../docs/CIB-BPMN-RELATION-REGISTER.md#cib-lim-0140--a-decision-result-outside-the-value-domain-is-refused-or-unsupported)), and [negative-output.dmn](negative-output.dmn) a negative Integer inside it; each reads the Integer `score`.

| Table | Hit policy | Input | Rules (test → output) |
|---|---|---|---|
| `manyMatches` | COLLECT | `score` | 33 rules `-` → Integer `n` `1` to `33` |
| `minusOne` | UNIQUE | `score` | `-` → Integer `points` `-1` |

[output-class.dmn](output-class.dmn) separates the Java class of an `integer` output, which `IntegerDataTypeTransformer` always makes an `Integer` ([CIB-EXT-0032](../../../docs/CIB-BPMN-RELATION-REGISTER.md#cib-ext-0032--a-business-rule-task-evaluates-a-dmn-13-decision-table)); each table reads the Integer `score`.

| Table | Hit policy | Input | Rules (test → output) |
|---|---|---|---|
| `numberThree` | UNIQUE | `score` | `-` → Integer `n` from the number `3` |
| `textThree` | UNIQUE | `score` | `-` → Integer `n` from the text `"3"` |

## Schedules

Every schedule starts the process; the two on `decision-contexts.bpmn` that reach the decision through an effect result or a Timer add that one stimulus.

| Schedule | Decision, mapping and input | Case it separates |
|---|---|---|
| [unique-single-match](unique-single-match.scenario.json) | `gradeUnique` `singleEntry`, `score = "55"` | One matching rule. After the start `grade` is `"mid"`, which separates a decision that matched and wrote its output from one that did not run or wrote nothing. Every hit policy returns the single match, so the result does not separate UNIQUE from FIRST or ANY; [unique-overlap](unique-overlap.scenario.json), [first-overlap](first-overlap.scenario.json) and [any-conflicting-overlap](any-conflicting-overlap.scenario.json) separate the policies. |
| [unique-overlap](unique-overlap.scenario.json) | `gradeUnique`, `score = "65"` | UNIQUE with the inputs of two rules. |
| [unique-no-match](unique-no-match.scenario.json) | `gradeUnique`, `score` a present Null | No rule can test true. After the start `grade` is a present Null, which separates a single-result policy's Null from no write and from a list policy's empty list. Every single-result policy gives Null on no match, so the result does not separate UNIQUE from FIRST or ANY. |
| [unique-wrong-type-input](unique-wrong-type-input.scenario.json) | `gradeUnique`, `score = "n/a"` | An input value that is not numeric text, for the declared Integer type. |
| [unique-absent-input](unique-absent-input.scenario.json) | `gradeUnique`, no `score` | An input variable that does not exist. |
| [first-overlap](first-overlap.scenario.json) | `gradeFirst`, `score = "65"` | FIRST with two matching rules. |
| [any-agreeing-overlap](any-agreeing-overlap.scenario.json) | `gradeAnyAgree`, `score = "65"` | ANY with two matching rules that give the same output. |
| [any-conflicting-overlap](any-conflicting-overlap.scenario.json) | `gradeAnyConflict`, `score = "65"` | ANY with two matching rules that give different outputs. |
| [collect-overlap](collect-overlap.scenario.json) | `gradeCollect` `collectEntries`, `score = "65"` | Two matching rules, mapped to a list. After the start `grades` is `["mid","high"]` in rule order, which separates a list policy from a single-result one (one value under `grade`). COLLECT and RULE ORDER give the same list for this table, so the result does not separate them. |
| [collect-no-match](collect-no-match.scenario.json) | `gradeCollect`, `score` a present Null | No rule can test true, mapped to a list. After the start `grades` is the empty list, which separates a list policy from a single-result policy's Null. COLLECT and RULE ORDER give the same empty list, so the result does not separate them. |
| [rule-order-overlap](rule-order-overlap.scenario.json) | `gradeRuleOrder` `collectEntries`, `score = "65"` | Two matching rules, mapped to a list. After the start `grades` is `["mid","high"]` in rule order, which separates a list policy from a single-result one. RULE ORDER and COLLECT give the same list for this table, so the result does not separate them. |
| [default-hit-policy](default-hit-policy.scenario.json) | `gradeDefault`, `score = "65"` | An absent hit policy with two matches fails as UNIQUE. |
| [bad-output-type](bad-output-type.scenario.json) | `gradeBadOutput`, `score = "55"` | A matching rule whose output entry does not fit the declared output type. |
| [first-later-output-fails](first-later-output-fails.scenario.json) | `gradeFirstBadLater`, `score = "60"` | FIRST converts every matching rule's outputs before selecting, so a later rule's bad output fails. |
| [single-result-map](single-result-map.scenario.json) | `rating` `singleResult`, `score = "55"` | `singleResult` with two outputs writes a map. |
| [single-result-overlap](single-result-overlap.scenario.json) | `ratingRuleOrder` `singleResult`, `score = "65"` | `singleResult` over two matches fails. |
| [result-list-default](result-list-default.scenario.json) | `ratingRuleOrder`, no `mapDecisionResult`, `score = "65"` | The default `resultList` writes a list of maps. |
| [single-entry-two-outputs](single-entry-two-outputs.scenario.json) | `rating` `singleEntry`, `score = "55"` | `singleEntry` with two outputs fails. |
| [collect-entries-two-outputs](collect-entries-two-outputs.scenario.json) | `ratingRuleOrder` `collectEntries`, `score = "65"` | `collectEntries` across two outputs fails. |
| [no-result-variable](no-result-variable.scenario.json) | `gradeUnique` without `resultVariable`, `score = "55"` | Nothing is written: after the start the variables are only `policy` and `score`, where the same decision with a result variable would add `grade`. A path that skips the decision writes nothing either, so the result does not show that the decision evaluated. |
| [interval-endpoints-40](interval-endpoints-40.scenario.json), [interval-endpoints-70](interval-endpoints-70.scenario.json) | `bands`, `score = "40"` and `"70"` | Which interval end points are closed. |
| [boolean-tests-true](boolean-tests-true.scenario.json), [boolean-tests-false](boolean-tests-false.scenario.json) | `vipLabel`, Boolean `vip` | Boolean literal tests. |
| [boolean-from-string](boolean-from-string.scenario.json) | `vipLabel`, `vip = "TRUE"` | Conversion of text to `boolean`. |
| [null-test](null-test.scenario.json) | `channelNull`, `channel` a present Null | `null` matches a null input and a String literal does not. |
| [not-null-input](not-null-input.scenario.json) | `notBranch`, `channel` a present Null | A negated literal matches a null input. |
| [not-compare-null-input](not-compare-null-input.scenario.json) | `notSmall`, `score` a present Null | A negated comparison does not match a null input. |
| [decimal-literal](decimal-literal.scenario.json) | `fiveish`, `score = "5"` | Decimal literals against an Integer input. |
| [integer-from-string-plus](integer-from-string-plus.scenario.json), [integer-from-string-minus-zero](integer-from-string-minus-zero.scenario.json) | `signs`, `score = "+7"` and `"-0"` | Signed numeric text under `integer`. |
| [string-from-number](string-from-number.scenario.json) | `numberText`, `score = "1"` | A number output literal under `string`. |
| [dash-and-empty-entries](dash-and-empty-entries.scenario.json) | `dashes`, `score = "1"`, `channel = "web"` | `-` and an empty entry both match. |
| [fee-literal](fee-literal.scenario.json) | `fee`, `channel = "branch"` | A String literal test. |
| [fee-list](fee-list.scenario.json) | `fee`, `channel = "app"` | A list of String literals. |
| [fee-negation](fee-negation.scenario.json) | `fee`, `channel = "phone"` | A negated list. |
| [result-shadowed-in-subprocess](result-shadowed-in-subprocess.scenario.json) | `decision-contexts.bpmn`, root `grade = "root"`, `score = "55"` | The nearest-owner write when a Sub-Process binds the result name. |
| [after-effect-failure](after-effect-failure.scenario.json) | `decision-contexts.bpmn`, `score = "65"`, then the effect result | A UNIQUE overlap reached by an effect result. |
| [after-timer-failure](after-timer-failure.scenario.json) | `decision-contexts.bpmn`, `score = "65"`, then the Timer | A UNIQUE overlap reached by a Timer firing. |
| [form-at-most](form-at-most.scenario.json) | `atMost` `collectEntries`, `score = "10"` | `<=` and `>=` include their bound, `<` excludes it. |
| [form-negative-numbers](form-negative-numbers.scenario.json) | `negatives` `collectEntries`, `score = "-5"` | Negative literals as a test, interval ends and comparison bounds. |
| [form-fraction-without-whole-part](form-fraction-without-whole-part.scenario.json) | `halves` `collectEntries`, `score = "0"` | The `.5` and `-.5` number forms against an Integer input. |
| [form-inverted-interval](form-inverted-interval.scenario.json) | `inverted` `collectEntries`, `score = "55"` | An interval whose low end exceeds its high end matches nothing. |
| [form-escaped-quote](form-escaped-quote.scenario.json), [form-escaped-backslash](form-escaped-backslash.scenario.json) | `escapes` `singleEntry`, `channel` the text `a"b` and `a\b` | The `\"` and `\\` escapes of a String literal. |
| [form-boolean-output-true](form-boolean-output-true.scenario.json), [form-boolean-and-null-output](form-boolean-and-null-output.scenario.json) | `flags` `singleResult`, `score = "60"` and `"10"` | `true`, `false` and `null` output literals under `boolean` and `string`. |
| [unknown-decision](unknown-decision.scenario.json) | `noSuchDecision`, `score = "55"` | A Business Rule Task that names a decision no deployment contains. |
| [integer-from-large-decimal](integer-from-large-decimal.scenario.json) | `gradeUnique`, `score` the Decimal `3000000000` | A Decimal input beyond Java's `int` under an `integer` type. Predicted CIB answer: the decision fails and the start is rolled back, since `IntegerDataTypeTransformer` accepts a `Number` only when it equals its `int` narrowing. |
| [double-input](double-input.scenario.json) | `gradeUnique`, `score` the quotient `${6 / 2}` | A whole Double, 3.0, under an `integer` type. Predicted CIB answer: the input reads as 3 and `grade` is `"low"`, since `IntegerDataTypeTransformer` accepts a `Number` that equals its `int` narrowing. The answer does not separate 3 from 3.0, since both are below 50. |
| [double-fraction-input](double-fraction-input.scenario.json) | `gradeUnique`, `score` the Double `3.5` | A Double with a fraction under an `integer` type. Predicted CIB answer: the decision fails and the start is rolled back, since 3.5 does not equal its `int` narrowing; cut to 3 it would grade `"low"`. |
| [boolean-from-false-text](boolean-from-false-text.scenario.json) | `vipLabel`, `vip = "false"` | The text `false` under a `boolean` type. Predicted CIB answer: the `false` rule matches and `label` is `"regular"`. |
| [boolean-from-integer](boolean-from-integer.scenario.json) | `vipLabel`, `vip` the Integer `1` | An Integer input under a `boolean` type. Predicted CIB answer: the decision fails and the start is rolled back, since `BooleanDataTypeTransformer` takes only a Boolean or text. |
| [boolean-from-decimal](boolean-from-decimal.scenario.json) | `vipLabel`, `vip` the Decimal `0.5` | A Decimal input under a `boolean` type. Predicted CIB answer: the decision fails and the start is rolled back, since `BooleanDataTypeTransformer` takes only a Boolean or text. |
| [string-from-boolean](string-from-boolean.scenario.json) | `fee`, `channel` the Boolean `false` | A Boolean input under a `string` type. Predicted CIB answer: the input reads as the text `false`, which only the negated rule matches, since `StringDataTypeTransformer` is `String.valueOf`. |
| [first-no-match](first-no-match.scenario.json) | `gradeFirst` `singleEntry`, `score` a present Null | No rule can test true under FIRST. Predicted CIB answer: no rule matches and `grade` is null. After the start `grade` is a present Null, which separates a single-result policy's Null from no write and from a list policy's empty list; the result does not separate FIRST from ANY or UNIQUE. |
| [any-no-match](any-no-match.scenario.json) | `gradeAnyAgree` `singleEntry`, `score` a present Null | No rule can test true under ANY. Predicted CIB answer: no rule matches and `grade` is null. After the start `grade` is a present Null, which separates a single-result policy's Null from no write and from a list policy's empty list; the result does not separate ANY from FIRST or UNIQUE. |
| [any-boolean-outputs](any-boolean-outputs.scenario.json) | `anyBoolean` `singleEntry`, `score = "45"` | ANY over Boolean outputs that agree. Predicted CIB answer: ANY accepts two matching rules that give the same Boolean, and `result` is `true`. |
| [any-integer-outputs](any-integer-outputs.scenario.json) | `anyInteger` `singleEntry`, `score = "45"` | ANY over Integer outputs that agree. Predicted CIB answer: ANY accepts two matching rules that give the same Integer, and `result` is `1`. |
| [any-null-outputs](any-null-outputs.scenario.json) | `anyNull` `singleEntry`, `score = "45"` | ANY over null outputs that agree. Predicted CIB answer: ANY accepts two matching rules that both give null, and `result` is null. |
| [untyped-output](untyped-output.scenario.json) | `untyped` `singleEntry`, `score = "45"` | An output column with no `typeRef`. Predicted CIB answer: `result` is `"seen"`, the output literal as CIB holds an untyped text. |
| [collect-beyond-members-entries](collect-beyond-members-entries.scenario.json) | `manyMatches` `collectEntries`, `score = "1"` | 33 matching rules mapped to a list one member longer than the kernel's `containerMembers` of 32. Predicted CIB answer: `result` is the list of the 33 Integers, which the kernel answers `unsupported` (`decision-result-outside-domain`). |
| [collect-beyond-members-list](collect-beyond-members-list.scenario.json) | `manyMatches` `resultList`, `score = "1"` | The same mapped to a list of 33 entry maps. Predicted CIB answer: `result` is that list; the kernel answers `unsupported`. |
| [negative-integer-output](negative-integer-output.scenario.json) | `minusOne` `singleEntry`, `score = "1"` | A negative output under `integer`. Predicted CIB answer: `result` is the Integer `-1`. |
| [output-number-contains-integer](output-number-contains-integer.scenario.json) | `numberThree` `singleEntry`, `ids` the list of the Integer 3 of class `Integer`, `score = "1"` | `${ids.contains(result)}` after the wait, against a start Integer of the output's class. Predicted CIB answer: `hit` is `true`. |
| [output-number-contains-long](output-number-contains-long.scenario.json) | `numberThree` `singleEntry`, `ids` the list of the Integer 3 of class `Long`, `score = "1"` | The same against a `Long`, which Java `equals` tells from the output's `Integer`. Predicted CIB answer: `hit` is `false`. |
| [output-text-contains-integer](output-text-contains-integer.scenario.json) | `textThree` `singleEntry`, `ids` the list of the Integer 3 of class `Integer`, `score = "1"` | `${ids.contains(result)}` after the wait, against a start Integer of the output's class. Predicted CIB answer: `hit` is `true`. |
| [output-text-contains-long](output-text-contains-long.scenario.json) | `textThree` `singleEntry`, `ids` the list of the Integer 3 of class `Long`, `score = "1"` | The same against a `Long`, which Java `equals` tells from the output's `Integer`. Predicted CIB answer: `hit` is `false`. |
| [output-collect-contains-integer](output-collect-contains-integer.scenario.json) | `numberThree` `collectEntries`, `id` the Integer 3 of class `Integer`, `score = "1"` | `${result.contains(id)}` after the wait, against a start Integer of the output's class. Predicted CIB answer: `hit` is `true`. |
| [output-collect-contains-long](output-collect-contains-long.scenario.json) | `numberThree` `collectEntries`, `id` the Integer 3 of class `Long`, `score = "1"` | The same against a `Long`, which Java `equals` tells from the output's `Integer`. Predicted CIB answer: `hit` is `false`. |
| [output-map-contains-value-integer](output-map-contains-value-integer.scenario.json) | `numberThree` `singleResult`, `id` the Integer 3 of class `Integer`, `score = "1"` | `${result.containsValue(id)}` after the wait, against a start Integer of the output's class. Predicted CIB answer: `hit` is `true`. |
| [output-map-contains-value-long](output-map-contains-value-long.scenario.json) | `numberThree` `singleResult`, `id` the Integer 3 of class `Long`, `score = "1"` | The same against a `Long`, which Java `equals` tells from the output's `Integer`. Predicted CIB answer: `hit` is `false`. |
| [long-column-integer](long-column-integer.scenario.json) | `longTests` and `longOutputs`, `amount` the Integer 3000000000, `north` | A number beyond Java's `int` under `long`. Predicted CIB answer: `equal` alone, and the output is the `Long` 5000000000. |
| [long-column-text](long-column-text.scenario.json) | the same, `amount = "3000000001"`, `south` | A text under `long`. Predicted CIB answer: `above`, and the output is the `Long` 7. |
| [long-column-double](long-column-double.scenario.json) | the same, `amount` the Double 3000000000.0, `west` | A whole Double under `long`, and the text `"41"` as an output. Predicted CIB answer: `equal`, and the output is the `Long` 41. |
| [long-column-double-fraction](long-column-double-fraction.scenario.json) | the same, `amount` the Double 2.5 | Predicted CIB answer: the decision fails and the start is rolled back, since `LongDataTypeTransformer` takes only a whole number. |
| [long-column-decimal](long-column-decimal.scenario.json) | the same, `amount` the Decimal 3000000000 | A whole Decimal under `long`. Predicted CIB answer: `equal`. |
| [long-column-decimal-near-whole](long-column-decimal-near-whole.scenario.json) | the same, `amount` the Decimal 4503599627370497.4 | A fraction no Double holds. Predicted CIB answer: `above`, because FEEL hands the number on as its nearest Double, which is whole; an exact check would roll the start back. |
| [long-column-fraction-output](long-column-fraction-output.scenario.json) | `long-fraction-output.dmn`, `north` | The output `2.5` under `long`. Predicted CIB answer: the start is rolled back. |
| [long-column-large-text](long-column-large-text.scenario.json) | `long-large-columns.dmn`, `amount = "9007199254740993"`, `north` | Whether a test tells 2^53 + 1 from its even neighbour. Predicted CIB answer: `exact` alone, and the output is 9007199254740993. |
| [long-column-large-integer](long-column-large-integer.scenario.json) | the same, `amount` computed by a formula | The same for an Integer variable, which reaches the column another way than a text. Predicted CIB answer: as there. |
| [long-column-large-double](long-column-large-double.scenario.json) | the same, `amount` the Double 2^63, `south` | The least number beyond `Long`. Predicted CIB answer: `greatest`, because the check compares two rounded numbers and `longValue` gives 2^63 − 1. |
| [long-column-text-beyond-long](long-column-text-beyond-long.scenario.json) | the same, `amount = "9223372036854775808"` | Predicted CIB answer: the start is rolled back, since `Long.parseLong` refuses the text. |
| [double-column-tenth](double-column-tenth.scenario.json) | `doubleTests` and `doubleOutputs`, `amount` the Double 0.1, `north` | Whether the Double 0.1 meets the test `0.1`. Predicted CIB answer: `tenth` alone, since FEEL takes a Double by its shortest text, and the output `5` is the Double 5.0. |
| [double-column-sum](double-column-sum.scenario.json) | the same, `amount` the Double 0.30000000000000004, `south` | The sum of 0.1 and 0.2. Predicted CIB answer: `aboveThreeTenths` without `threeTenths`, and the output is 2.5. |
| [double-column-integer](double-column-integer.scenario.json) | the same, `amount` the Integer 3, `west` | An Integer under `double`, and the text `"1e3"` as an output. Predicted CIB answer: `three`, `threePointZero` and `aboveThreeTenths`, and the output is 1000.0. |
| [double-column-decimal](double-column-decimal.scenario.json) | the same, `amount` the Decimal 0.1 | Predicted CIB answer: `tenth` alone. |
| [double-column-spaced-text](double-column-spaced-text.scenario.json) | the same, `amount = " 2.5 "` | `Double.parseDouble` drops the spaces. Predicted CIB answer: `twoAndHalf` and `aboveThreeTenths`. |
| [double-column-exponent-text](double-column-exponent-text.scenario.json) | the same, `amount = "1e3"` | Predicted CIB answer: `thousand` and `aboveThreeTenths`. |
| [double-column-nan-text](double-column-nan-text.scenario.json) | the same, `amount = "NaN"` | `Double.parseDouble` reads a NaN, which FEEL's decimal numbers do not hold. CIB's answer: `none` alone, the test `null`, with the output as usual. |
| [double-column-nan](double-column-nan.scenario.json) | the same, `amount` the Double NaN | The same for a variable that holds the NaN. Predicted CIB answer: `none` alone. |
| [double-column-negative-zero-output](double-column-negative-zero-output.scenario.json) | `double-negative-zero-output.dmn`, `north` | The output text `"-0.0"`, which no value of the kernel can be. Predicted CIB answer: the Double −0.0. |
| [double-column-any-outputs](double-column-any-outputs.scenario.json) | `doubleAny`, `amount` the Double 2.5 | ANY over two rules that both give 2.5. Predicted CIB answer: they agree, and the output is 2.5. |
| [date-column-date](date-column-date.scenario.json) | `dateTests` and `dateOutputs`, `moment` a Date one day after the clock's start, `north` | A `java.util.Date` under `date`, and an output `date and time(…)`. Predicted CIB answer: `equal` alone, and the output is a Date, due `1970-01-03T00:00:00Z`. |
| [date-column-text](date-column-text.scenario.json) | the same, `moment = "1970-01-02T00:00:00"`, `south` | A text without an offset under `date`, as input and as output. Predicted CIB answer: `equal` alone, and due `1970-01-04T00:00:00Z`. |
| [date-form-instant](date-form-instant.scenario.json) | `dateForms`, `moment` the Date `1970-01-02T00:00:00.500Z` | Intervals open and closed at that instant, `not(…)`, a list, and fractions of one and three digits. Predicted CIB answer: `fromHere`, `toHere`, `notMidnight`, `notBeforeMidnight`, `listed`, `shortFraction` and `beforeNextMillisecond`. |
| [date-form-null](date-form-null.scenario.json) | the same, `moment` Null | Predicted CIB answer: `notHere`, `notMidnight` and `none`. An equal test of a Null is false, so its negation holds; a comparison is null, and so is its negation. |
| [date-form-text-utc](date-form-text-utc.scenario.json) | the same, `moment = "1970-01-02T00:00:00.000Z"` | The text a JavaScript date writes. Predicted CIB answer: midnight, so `toHere`, `beforeHere`, `notHere`, `notBeforeMidnight` and `beforeNextMillisecond`: `SimpleDateFormat` reads the first 19 characters in the server's zone, UTC here, and ignores the rest. |
| [date-form-text-offset](date-form-text-offset.scenario.json) | the same, `moment = "1970-01-02T00:00:00+02:00"` | Whether the offset is read. Predicted CIB answer: ignored, so the same five as `date-form-text-utc`; read, the moment would lie before midnight, with `notMidnight` and without `notBeforeMidnight`. |
| [date-form-number](date-form-number.scenario.json) | the same, `moment` the Integer 86400000 | A number under `date`. Predicted CIB answer: the decision fails and the start is rolled back, since `DateDataTypeTransformer` takes no number. |
| [date-unmet-tests](date-unmet-tests.scenario.json) | `dateUnmetTests`, `moment` the Date `1970-01-02T00:00:00Z` | Tests with a zone, with `date(…)` and with a text. Predicted CIB answer: `always` alone. FEEL reads the Date as a date and time without a zone, which it compares with no other kind: each such test is null, negated or not. |
| [date-any-equal](date-any-equal.scenario.json) | `dateAny`, `region = "north"` | ANY over one instant written without a zone, as a text and with an offset. Predicted CIB answer: the three agree; `chosen` is the Date `1970-01-03T00:00:00Z`, and so is the due date. |
| [date-output-forms](date-output-forms.scenario.json) | `dateOutputForms`, `region = "north"` | A `Z`, an offset and a fraction in outputs. Predicted CIB answer: `dates` is the list of the Dates of 172800000, 165600000 and 172800250 milliseconds. |
| [date-zoned-outputs](date-zoned-outputs.scenario.json) | `dateZonedAny` and `dateZonedForms`, `region = "north"` | ANY over one instant written with `Z` and with an offset, then a fraction, the largest offset and `null` as outputs. Predicted CIB answer: `chosen` is the Date `1970-01-03T00:00:00Z`, which is also the due date, and `dates` the list of the Dates of 172800250 and 237600000 milliseconds and Null. |

## Question for the next CIB run

Does CIB read an infinity as null before it converts an input? No witness asks yet. The Double Infinity as an input under `integer`, over a table with a rule that tests `null`, separates the two orders: if FEEL gives null first, as `DecisionTableEvaluationHandler.java:125-126` states, the `null` rule matches and the start commits; if the conversion came first, `IntegerDataTypeTransformer` would refuse the number and the start would be rolled back. The kernel answers the first.

## Observation boundary

- A failure inside a command (an overlap under UNIQUE, ANY or `singleResult`, a conversion failure, a mapper over two outputs) is the command's outcome, never a harness failure.
- A schedule's result carries the values and failures its input produces, not which table or entry form produced them when another gives the same value for that input: `unique-absent-input` and `not-compare-null-input` cannot tell the table that ran from another table returning the same Null, and the four `output-*-contains-*` schedules separate the output's Java class, not whether it came from a number entry or a text entry, which both make an Integer by design ([CIB-EXT-0032](../../../docs/CIB-BPMN-RELATION-REGISTER.md#cib-ext-0032--a-business-rule-task-evaluates-a-dmn-13-decision-table)).
- CIB stores a decision's `HashMap` and `List` results through Java serialization. The runner projects a map with its entries sorted by name, as the kernel writes them. It projects a root list of Strings, the empty list included, as a String List, where the kernel writes a list of Strings; until the comparator equates the two, `collect-overlap`, `collect-no-match`, `rule-order-overlap`, `interval-endpoints-*` and `decimal-literal` differ in that kind alone.
