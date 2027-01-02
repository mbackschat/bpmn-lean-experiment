# What the operations reference leaves out

For contributors and reviewers. [The operations reference](OPERATIONS-REFERENCE-GUIDE.md) lists what a person who runs the product can meet; everything else of the same sets stands here with its reason. [The guard](../scripts/operations-reference.test.ts) reads each set from the code or the register and requires every entry in exactly one of the two documents, and no row for an entry that is gone. A new limit, code, setting, log line or time therefore makes the guard fail until it has a row in one of them.

A time here is a constant whose name says that it is one. A name with two values stands with the value in parentheses, and one written in two places with `(×2)`.

## Limits

| Reason | Entries |
|---|---|
| Only the author of a model meets it: a form of a model is refused, ignored or read in a way of its own, which shows at deployment or in what the model does. Each is a heading of [the register](CIB-BPMN-RELATION-REGISTER.md). | CIB-LIM-0001, CIB-LIM-0002, CIB-LIM-0004, CIB-LIM-0005, CIB-LIM-0007, CIB-LIM-0008, CIB-LIM-0009, CIB-LIM-0011, CIB-LIM-0012, CIB-LIM-0013, CIB-LIM-0194, CIB-LIM-0199, CIB-LIM-0201, CIB-LIM-0202, CIB-LIM-0203, CIB-LIM-0204, CIB-LIM-0017, CIB-LIM-0018, CIB-LIM-0019, CIB-LIM-0021, CIB-LIM-0022, CIB-LIM-0023, CIB-LIM-0024, CIB-LIM-0026, CIB-LIM-0027, CIB-LIM-0032, CIB-LIM-0033, CIB-LIM-0034, CIB-LIM-0035, CIB-LIM-0041, CIB-LIM-0043, CIB-LIM-0044, CIB-LIM-0051, CIB-LIM-0056, CIB-LIM-0059, CIB-LIM-0060, CIB-LIM-0061, CIB-LIM-0062, CIB-LIM-0063, CIB-LIM-0064, CIB-LIM-0065, CIB-LIM-0066, CIB-LIM-0067, CIB-LIM-0068, CIB-LIM-0069, CIB-LIM-0070, CIB-LIM-0072, CIB-LIM-0073, CIB-LIM-0074, CIB-LIM-0075, CIB-LIM-0076, CIB-LIM-0077, CIB-LIM-0078, CIB-LIM-0079, CIB-LIM-0080, CIB-LIM-0085, CIB-LIM-0086, CIB-LIM-0087, CIB-LIM-0096, CIB-LIM-0097, CIB-LIM-0100, CIB-LIM-0101, CIB-LIM-0102, CIB-LIM-0120, CIB-LIM-0121, CIB-LIM-0166, CIB-LIM-0167, CIB-LIM-0168, CIB-LIM-0172, CIB-LIM-0173, CIB-LIM-0174, CIB-LIM-0175, CIB-LIM-0176, CIB-LIM-0177, CIB-LIM-0178, CIB-LIM-0179, CIB-LIM-0186, CIB-LIM-0191, CIB-LIM-0192, CIB-LIM-0193, CIB-LIM-0216, CIB-LIM-0219, CIB-LIM-0098, CIB-LIM-0025 |
| A limitation of CIB Seven that the product does not share: nothing of it is refused or stops here. | CIB-LIM-0038, CIB-LIM-0040, CIB-LIM-0042, CIB-LIM-0045, CIB-LIM-0046, CIB-LIM-0047, CIB-LIM-0049, CIB-LIM-0050, CIB-LIM-0180, CIB-LIM-0181, CIB-LIM-0207, CIB-LIM-0058 |
| No limit any more: superseded or resolved. | CIB-LIM-0048, CIB-LIM-0145 |

## Codes from the engine

| Reason | Codes |
|---|---|
| No code: the beginning of the capacity codes, which the engine completes with the name of the bound. | `host.capacity.` |

## Times

| Reason | Constants |
|---|---|
| A part of a time that has a row in the reference: it changes nothing that can be seen beside that row. | `dispensableWaitMs`, `confirmationLimitMs`, `attemptEndMs`, `scriptReportMs`, `besideVerdictMs`, `sentLongerMs`, `registrationAskedMs`, `keylessAskedMs`, `hostingAskedMs`, `hostsAskedWithinMs`, `versionsAskedMs`, `recordAskedMs`, `messageStepMs`, `stepMs`, `roundMs`, `storesWithinMs`, `waitMs`, `threadMs`, `defaultAnswerWaitMs`, `endsEarlierMs` |
| A pause between two tries or looks inside the product, or how long one answer serves several askers: too short to notice, or within a longer time that has a row. | `longestPollMs`, `unansweredLookMs`, `againMs`, `pausesMs`, `lastTryMs`, `longestReadMs` (×2), `oneMoreAfterMs`, `refreshAfterMs`, `patienceMs`, `turnForEachMs`, `confirmedAnewAfterMs`, `heartbeatMs`, `missingRowsRestMs`, `shortBackMs`, `dailyBackMs`, `lastWordsMs`, `answerWithinMs`, `longestRereadDelayMs`, `oldForLongMs`, `listedInstancesSharedForMs`, `listReadingSharedForMs`, `failingInstancesSharedForMs`, `emitWakeMs`, `wakeDeadlineMs`, `longestSleepMs`, `rankMs`, `questionMs`, `reasonMs`, `writtenWithinMs`, `goneWithinMs`, `neverForgottenWithinMs`, `readingNotedWithinMs`, `pairMs`, `quickMs`, `lateAfterMs` (500 ms), `lookEveryMs` (1 s), `everyMs`, `aloneEveryMs`, `longestDeletionRestMs`, `retentionKnownForMs` |
| No time that passes: an instant, a number, a code of Temporal's or a function of another time. | `latestMs`, `firstPublicInstantMs`, `lastPublicInstantMs`, `heartbeatTimeout`, `waitsSinceMs`, `pausedSinceMs`, `maximumHistoryDays`, `dayMs` (×2) |
