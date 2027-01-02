# 0001 Relevant decisions have records of their own

- **Status:** Accepted
- **Date:** 2027-01-02
- **Decided by:** Owner
- **In force at:** [the rules of this collection](README.md)

## Context

Reasons stood in many places: a table in the architecture document, sections on alternatives in specifications, separate decision documents, approval records in proposals, and the register of the owner's intents. Some alternatives stood nowhere in the repository. Whoever wanted to change something had to know where to look, and a specification that carries its own history is harder to read.

## Decision

"Besides the spec, establish (if not exits) a ADR with the recorded rationals (and alternatives not taken), you should make it a proper ADR collection", "Just for the relevant decisions, from me or even from you (when you are in charge)", and "Should be a folder with single md docs."

So each relevant decision has one file in this folder. What earlier documents say about reasons and alternatives moves here and is replaced by a link there.

## Alternatives not taken

| Alternative | Why not |
|---|---|
| Leave the reasons in the specifications | A specification says what holds. Its reader looks for that, and a replaced decision would have to stay in it or be lost |
| One document with all decisions | The owner asked for single documents. Each can be linked, and replaced by a later one, without touching the others |
| Record every decision | Most are values, wordings or the order of work. They would hide the few that matter |

## Consequences

- A change that rests on a relevant decision has one more file to write, in the same commit.
- Decisions made before this date are written down afterwards, from the sources that exist. Where none shows an alternative, the record says so.
