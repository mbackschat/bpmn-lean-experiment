# Failure log

`@bpmn-lean/platform-failure-log` writes the operator log's line about a failure, for the platform server, the recovery worker and the migration command alike. It owns the one list of what such a line may tell of an error: its class, a listed code, locations in installed files and Node's modules, the message of a failure the platform [diagnoses itself](../../contracts/src/diagnosed-failure.ts), the id of the Process instance concerned, which no user chooses, and the identity of a stored entry that cannot be read (`entry`: its kind, process, version and planned start). Every other message stays out, because it can quote a stored business value.

`writeFailureLine` writes one line for each call. `createFailureReporter` is for failures that are answered with a value and tried again, which an engine that is down repeats for hours:

| Rule | Value |
|---|---|
| The same failure of a family (class, listed code and first location) | one line in five minutes; the next one says in `repeated` how many were not told since |
| Different failures of a family told apart at a time | 16 |
| Failures beyond that | share one line in five minutes, which counts the ones not told in `others` |
| A stored entry that cannot be read | one line for each entry since the start, for the first 1,000 entries; further ones follow the rules above |

Apart from those entries a family therefore writes at most 17 lines in five minutes, whatever fails. The recovery Worker alone writes further ones, one for each [item it gives up for good](../../apps/recovery-worker/README.md#items-given-up-for-good) and one for each [instance that both lists tell as unreadable](../../apps/recovery-worker/README.md#what-the-worker-writes). A failing sink never reaches the caller.

```bash
./scripts/pnpm.sh --filter @bpmn-lean/platform-failure-log test
```
