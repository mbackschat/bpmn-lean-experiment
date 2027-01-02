# Architecture decision records

One file for each relevant decision: what was decided, by whom, why, and which alternatives were not taken. The records are for whoever wants to change something and has to know why it is as it is.

## Which decisions get a record

One that fits at least one of these, whether the owner made it or the root, the agent in charge, under the owner's delegation:

- It is costly to take back: it shapes stored data, a public contract, a dependency, or what people rely on.
- It binds more than one part of the product.
- An alternative that looks obvious was not taken, so somebody will propose it again.
- The owner decided against a recommendation, or a decision replaced an earlier one.

No record for the value of a limit, a wording, the order of work, a measurement or its bar. Other collections own these:

| What | Where |
|---|---|
| What a BPMN construct means, and each difference from CIB Seven | [relation register](../CIB-BPMN-RELATION-REGISTER.md) |
| What the owner wants and how agents work | [owner intents](../OWNER-INTENTS-REGISTER.md) |
| What holds today: behaviour, limits, settings | the specifications, for operators the [operations specification](../OPERATIONS-SPEC.md) |

A record says **why**; the document that it names under "In force at" says **what holds today**. So neither repeats the other.

## How a record is written

- **File:** `0000-short-title.md`, with the next free number, in the same commit as the change that it decides, or alone where nothing is built.
- **An accepted record is not rewritten.** Who decides anew writes a new record that links the old one and says what changed. In the old one only the status line changes, to `Superseded by [0000](file)`. Broken links and typing errors may be corrected.
- **Only what was really weighed.** An alternative or reason that no source shows is not invented; a record then says that none was written down.
- **The owner's words** are quoted where they decided.
- One page at most. [The check](../../scripts/decision-records.test.ts) holds names, numbers, parts and the index, but not the truth.

```md
# 0000 The decision in one short sentence

- **Status:** Accepted
- **Date:** YYYY-MM-DD
- **Decided by:** Owner, or Root
- **In force at:** links to the specification or the code

## Context

What made a decision necessary, with the facts known then.

## Decision

What holds from now on.

## Alternatives not taken

| Alternative | Why not |
|---|---|

## Consequences

What it costs, what it rules out, and what would make us decide anew.
```

## The records

| Number | Decision | Status |
|---|---|---|
| [0001](0001-decisions-have-records-of-their-own.md) | Relevant decisions have records of their own | Accepted |
