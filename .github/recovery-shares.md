# What decides how several recovery Workers share the readings

This branch is never merged. The bars below were written before the first run and are not changed afterwards. A bar that falls is a result and no fault of the trial.

## The question

One recovery Worker reads at most four instances at once. The design gives the work to several Workers by three parts: a pause in the instance's own row, shares of the places, and the number of places as a setting. The trial measures today's program beside them and beside a cheaper form, so that only what is needed is built.

## The forms

- **today**: the program of `c4af01abe`, unchanged.
- **row**: today's program, and an instance whose question stayed unanswered has the end of its pause in its own row. The list of what is due leaves it out until then. This is the first part of the design alone.
- **shares**: the design's text. The pause in the row, a list of its own for the news, for those that did not answer last time, for the re-reading after an update and for the rests of histories, and places for each. Of eight places over all Workers the silent have one and never a second one. At most half of the places of a Worker hold a question older than two seconds; the oldest is ended and its instance counts as silent.
- **beside**: the cheaper form. No new column, as the lease of the instance already holds the pause and is found by key. Lists of its own for the news, the silent, the re-reading and the rests. A question older than half a second gives its place back and goes on beside the places, as many at most as there are places; beyond that the oldest is ended. A known silent one is asked beside from the start, one at a time. Every second claim of news takes what became due last.

In both new forms a list is asked for again while places are free, instead of only after the last question of a batch has ended.

## The load

- **The course of 30 minutes**: 450,000 open instances, 67 steps a second told by pages of Temporal's list, four recovery Workers of today's program with four places each, an engine stand-in that answers after 60 ms, and 20 instances that never answer. Once without a backup. Once with one, `pg_dump` of the whole database, which is read so slowly that it lasts 20 of the 30 minutes.
- **The forms against each other**: 100,000 open instances, two recovery Workers with four places each, which are the eight places of the design's table. Either 600 instances are always due, which shows how many are read at most, or 33 steps come in a second, which shows how long each waits from the page that told it until its reading is stored. An instance that still waits at the end counts with the time it has waited.

## The bars

| | What is measured | Holds if |
|---|---|---|
| L | the load itself | at least 95 % of the steps that were to come were told and read; otherwise the part measured nothing |
| a1 | each list of due instances as the Workers themselves ask for it, no backup | in every slice of 5 minutes at least 99 of 100 took under 20 ms |
| a2 | the same while the backup runs | the same |
| a3 | its course | half of the last 5 minutes took at most twice as long as half of the first 5 minutes, plus 1 ms |
| b | readings of two Workers against those of one | at least 1.8 times as many |
| c1 | 20 fall silent at the same time, the 3 minutes from then on, 600 always due | the others are read at least 6/7 as often as with none silent |
| c2 | 300 fall silent at the same time | the same |
| c3 | 20 fall silent, 33 steps a second | of the others, 95 % wait at most 1 s longer than 95 % did with none silent, and the longest at most 2 s longer than the longest did |
| c4 | 300 fall silent, 33 steps a second | the same |
| c5 | 5,000 are silent for long and pause, 33 steps a second | the same |
| c6 | 40,000 are to be read again after an update, 33 steps a second | 95 % of the steps are read within 10 s, which is what the whole path may take |

Four Workers against one, and one Worker with eight places against one with four, have no bar: the design names none. Their figures are told.

## What follows

- **The setting for places** is needed on its own if one Worker with eight places reads clearly less than two with four, or if two with four miss bar b for a reason other than the processors. It is worth little if one with eight reads as much: then more places in one Worker do what a second Worker does.
- **The pause in the row** is needed if *row* holds a bar that *today* misses, or if *shares* holds one that *beside* misses for the lack of it. If *beside* holds c5, the column is not needed.
- **The shares of the design** are needed in its form if *shares* holds c1 to c6. Where *beside* holds what *shares* misses, *beside* is built.
- If a2 falls, the index over what is due has to be read in another way whatever C2 is. The trial times one such way beside it: only what was told in the last minute, by the time at which it was told.

## What reading and arithmetic expect

These are expectations and no bars. They are here so that a surprise is seen as one.

- **today** loses far more than a seventh to 20 silent ones: it lists anew only after the last question of a batch, and a silent one holds its place for 7.5 s. The others wait up to that long.
- **row** changes nothing of it. With fewer silent ones than a page holds, which are 1,000, the pause in the lease already keeps them from a claim, and a page of pausing instances ends its batch at once.
- **shares** is close to the bar with 20: one of eight places is 12.5 %, and the first round of the 20, which nobody knows as silent yet, comes on top. It cannot hold c2: at most half of the places are free of a question older than 2 s, so 300 cost minutes. With four places in all, one place for the silent is a quarter and not a seventh.
- **shares** cannot hold c4 either: what moves after 300 fell silent stands behind them, as nobody knows of them yet.
- **today** and **row** cannot hold c6: one page follows the other by key through all that is due, so a step waits until the cycle comes to it.
- a2 is likely to fall: a step gives its row an entry for "due" in the index and its reading takes it away, and PostgreSQL cannot clear such entries while a backup that began before them runs.

## What the trial does not show

- The real engine: an answer takes 60 ms whatever is asked at once. So it does not show how many questions one Worker of the engine bears, and nothing of the risk that *beside* sends up to twice as many questions as there are places while the engine is slow.
- The other fifteen families of a recovery Worker and the servers, which share the processors and connections in an installation.
- Services under way, which are asked again after a pause, and long rests of histories. Both lists exist in the sketch or as today, and nothing fills them.
- A network between the Workers and PostgreSQL. All run on one computer with four processors.
- More than 30 minutes, and a backup that takes hours.
- Workers that end in the middle of an attempt.
