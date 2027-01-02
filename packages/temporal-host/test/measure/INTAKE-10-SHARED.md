# One Worker for everything: limits before the run

2 January 2027, written before any of these courses ran. In the courses of INTAKE-9 the parts always answered in 30 ms. In the product one Worker process serves the instances, the parts and the commands, so a stop holds them together. Here one line of turns serves all: each Workflow Task of an instance, a part, a command or a room is one turn, and so is each question that is answered. The part, command and room Workflows are the real ones; the instances are stubs that keep an entry in a part as an instance does: a new wait is stored there and confirmed, and when it ends its entry is removed. Each Message is taken by one instance, which then ends. So in each second ten waits begin, ten Messages are sent and ten waits end, over 20 names. Waits begin 60 s before their Message. An Activity does not go on while the Worker stands, though its time does.

**The use** is what a course without a stop and with a Worker that is never busy needs in turns for a second, divided by the turns that the Worker has. It is read first, once for one instance that may match and once for three, and both ways below get the same Worker.

| Way | What happens to a look that a part does not answer |
|---|---|
| D, `gives way` | As version 8: the look gives way, comes again, and the command begins anew |
| D 7, `left` | One question for the ten seconds that the server keeps it, in 24 places that nobody has to give up. Who has no place or no question to join within a quarter of a second, or hears nothing, leaves the look at the part as a stored word |

**The lines are those of INTAKE-9**, for 10 Messages a second over 240 s and a stop from second 30 to 50:

1. Open Messages fall in each whole minute after the return (seconds 50, 110, 170, 230), or are at most five above their number before the stop.
2. None sent before the return is open at second 170. Judged at 50 and 75 % only, as the jam needs 180 s at 90 % even without any waste.
3. Beside 1,000 silent instances, met at ten a second, 95 % of five healthy Messages a second take at most 1.2 times and 500 ms longer than without them.

Besides, in every course each Message is taken exactly once.

**D 7 is left out** if D meets lines 1 and 2 without it at 50, 75 and 90 %, with one instance that may match and with three. **The design is handed back** if D with D 7 misses a line. I expect D without it to miss the first line at 75 %.

Added after the courses with 20 names at 50 and 75 % and before any with 200: with 20 names one process never has more than 20 looks under way, since those of one name go together, so nobody ever had to give way in them. **The same courses therefore run with 200 names too,** and D 7 is left out only if D meets the lines without it there as well. The need was read as 120 turns a second with one that may match and as 190 with three.

Read afterwards, open Messages at seconds 50 / 110 / 170 / 230, 11 before the stop. Each Message was taken once in each course, and line 2 held in each.

| | D, looks give way | D 7, looks left |
|---|---|---|
| One, 20 names, 50 / 75 / 90 % | 11 from second 110 on in all three | the same, but 31 at second 110 at 90 % |
| One, 200 names, 75 % | 201 / 30 / 11 / 11 | 201 / 22 / 11 / 11 |
| One, 200 names, 90 % | 201 / 275 / 119 / 31, line 1 missed | 201 / 189 / 104 / 21 |
| Three, 20 names, 50 % | 11 from second 110 on | the same |
| Three, 20 names, 75 % | 201 / 144 / 11 / 11 | 201 / 297 / 191 / 20, line 1 missed |
| Three, 20 names, 90 % | 201 / 420 / 433 / 746, line 1 missed | 201 / 476 / 631 / 785, line 1 missed |
| Three, 200 names, 50 % | not run | 11 from second 110 on |
| Three, 200 names, 75 % | 201 / 335 / 291 / 202, line 1 missed | 201 / 425 / 461 / 496, line 1 missed |
| Three, 200 names, 90 % | not run | 201 / 531 / 787 / 1,010, line 1 missed |
| 95 % of the healthy ones beside 1,000 silent, one that may match; 55 ms without them | 13,618 ms, line 3 missed | 17,225 ms, line 3 missed |

So the design with D 7 misses lines 1 and 3 and is handed back. One that may match, 200 names at 50 %, and three beside silent instances were not run.

**Before any of this code goes to a mainline** two red guards have to be cured at their cause: `packages/temporal-host/src/population-port.ts` line 133 (guard 1, a kernel tag compared as a string outside its owner) and line 11 (guard 4, `orderedEntries` taken from the kernel's state, outside the host surface). They are red on every branch of these trials and stay so here.

Added later the same day, and before any of these ran: **the same questions to version 9's places.** The courses above asked only the two forms of D, so nobody knows whether what refuted them refutes version 9 too. The Worker is the one that D got, 160 turns a second for one that may match and 253 for three, both at 75 % of D's need; the lines are the same three. The course with a stop ends at second 240, since a growing jam costs more than one run may compute here, so line 2 is read but not when the last Message ended. I expect version 9 to miss line 1 in both, and line 3 beside 1,000 silent instances.

Read afterwards. Open at seconds 50 / 110 / 170 / 230, 11 before the stop:

| Version 9's places, 20 names, the Worker that D got | | The same with D, looks give way / left |
|---|---|---|
| One that may match, 75 % | 201 / 385 / 597 / 799, line 1 missed | 201 / 11 / 11 / 11 in both |
| Three, 75 % | 201 / 801 / 1,358 / 1,899, lines 1 and 2 missed | 201 / 144 / 11 / 11 and 201 / 297 / 191 / 20 |
| 95 % of the healthy ones beside 1,000 silent, one that may match; 61 ms without them | 112 ms, **line 3 held** | 13,618 ms and 17,225 ms, missed |

So what refuted D in the jam refutes version 9 more, and the 1,000 silent instances are a fault of D alone: my expectation there was wrong. Version 9's rooms wait for 24 places and took 2,678 turns; D's rooms wait for nobody and took 10,636.

**Before the next run: D's room reads once a minute.** In D the instance itself tells its room that it can answer again (the summons), so the room needs the server's word only to count the silence, for which two readings may be three minutes apart. Instead of after 1, 2, 4, 8, 16 and 30 s it then reads at once and every 60 s. Asked is D with D 7, one that may match, beside 1,000 silent instances; the limit is line 3, 566 ms. It is no cure if a Message to a silent instance then hears its refusal later than 11 minutes and 35 s after it was sent.

Read afterwards: with rooms that read once a minute 95 % of the healthy ones took **75 ms**, line 3 held, and the three Messages in the line of a silent key (INTAKE-12) had their refusal 661 s after they were sent.

**The course with three that may match beside 1,000 silent instances does not ask what its name says.** Its Messages to the silent ones search by a variable, and the healthy entries there hold a key and no variable, so every one of them has to be asked, 20 to 60 for each Message. Both ways miss line 3: version 9 took all 550 healthy Messages, 95 % within 15.9 s; D with D 7 took 190 and had 360 open at second 170, after 47,821 stored questions. Version 9's questions to one instance go together, a stored one goes alone. So **where many entries show too little, D with D 7 is the worse of the two under load.**

Before the next runs: the same with the silent ones met by key as well, so that three may match and no more, by both ways, each with its own course without silent ones; line 3 as before. I expect both to hold it.

Read afterwards, all by key, three that may match beside 1,000 silent instances; 61 ms without them by both ways, so the limit is 573 ms: version 9 94 ms, D with D 7 393 ms. Both held line 3.
