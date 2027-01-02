# What each step costs on a real Worker: what counts, before the run

2 January 2027, written before any of it ran. In INTAKE-10 every Workflow Task and every question was one turn, all of the same length, and the turns of a Worker were divided by a need read in the same stand-in. So the 50, 75 and 90 % there are not those of a real Worker. This trial measures what they are. Nothing here decides for or against a design; the limits below say when a number may be used.

## K, the cost of one step

Two Workers with one whole processor each: one serves the instances alone, the other the parts, keys, commands and rooms. Temporal and PostgreSQL stand on the same machine, which has nothing else to do. One thing is done, then nothing for 300 ms, then the next.

**What is measured.** The time begins right before the client sends its request and ends 300 ms after the client has its answer. Read at both ends is the processor time of the control group of each container: both Workers, Temporal, PostgreSQL. What the container uses while nothing is asked of it is read in a control row and taken off by the time. The time of this program itself is not in it. A second span of 300 ms behind each shows whether something came late.

**Warm** is a Workflow that the Worker holds in memory and that was touched before. **Rebuilt** is the first touch after the Worker ended and began again, 20 s after it is ready, each time another Workflow, so its history is read and replayed. An instance that only waits has a short history, and that of a part stands in the middle of its Run; both are printed.

| Row | What it is |
|---|---|
| a question | `intakeAskTogether` for one Message that the instance accepts |
| hears "stored" | the word of a part with an identifier that the instance does not wait for, so the step alone |
| a question as a stored word, takes a Message as a stored word | the instance's side of D, and its answer, heard by a Workflow that nobody serves |
| takes a Message | the delivery of version 9. The small instance ends with it, and its entry is removed, which the other Worker's column shows |
| a look, an entry comes, an entry goes | a part with 20 and with 700 entries with three variables each |
| a whole Message | from its acceptance to the command's result, for a receiver that ends with it, and for nobody; by version 9's places and by D's stored word |
| a command hears a word | the smallest step of a command, which waits in the line of its key |
| a room reads | the way of D: what Temporal shows of the instance. Spans that hold one reading alone, by the history |

The small model waits for one Message. The large one has 57 elements and sixteen open waits, ten of them Timers, the largest of our collection that waits for a Message and that one deployment holds. The prototype's index refuses an instance with a called Process, so a User Task stands in the place of its call, and its Timers are hours instead of seconds. Nothing is said about an instance with a called Process.

**When a number counts.** The control row has a median within 0.5 ms of nothing for the Workers. What comes late is at most a tenth of the row's median or 0.5 ms. Two jobs on two machines measure the same; their medians, divided by the time that each machine needs for the same sum, differ by at most a third. A row that misses one of these is named as uncertain, with both numbers. The median, the 95 % and the mean are all printed; what a Worker needs for a load is calculated with the mean.

## U, how busy one Worker is

One Worker with one whole processor serves everything. Real instances come at 75, 150, 225, 300, 450 and 600 a minute, each rate for 45 s and then measured for 120 s.

**The short model** is a Start, a User Task, a Message by business key, a Service Task and an End. The prototype cannot begin a Process by a Message. In its place a Message is sent before each start that finds nobody, by a variable, so its search is paid and then the start; the one thing missing is the command's own start of the instance. People look for their task at the rate of patient ones, as in the trials before. **The ordinary model** is that of all trials before, with one Message by key, so that the 0.145 s for an instance of version 9 can be compared.

**When a rate counts.** At least 95 % of what was begun is finished, by the rules of the earlier trials, and the machine is at most 85 % busy. The first rate that misses ends the course. Server and database need about 0.41 s of a processor for one instance, so a machine with four processors should be full near 400 a minute, and **600 a minute will very likely not be measured but calculated**. I expect 300 to be the last that counts, and the Worker then to be 60 to 80 % busy.

**What follows.** The price of an instance is the Worker's use divided by the finished ones. If the prices of the rates that count differ by at most 15 %, the use at 600 and the rates at which one, two and four Workers are 50, 75 and 90 % busy are calculated from their mean; if they differ more, from the one of the highest rate and the range is said. Two and four Workers are calculated as if each did its share and a second one cost nothing more. That is not measured here. Version 9's yardstick stands: above 0.28 s for an instance there is no reserve for 600 a minute, above 0.56 s the design stops.

## T, the same stop on the server

One Worker for everything; small real instances over 20 names begin 60 s before their Message; 5 Messages a second. The need is read with a whole processor for 60 s, then the Worker gets the share of a processor at which that need is the wanted use. It stands still for 20 s and the Messages go on for 240 s. Open Messages are counted in Temporal's list at the return and 60, 120, 180 and 240 s after it.

The long courses are not in the first run: at which use they have to be is said by the model of INTAKE-10 with the costs of K. **They come in a second run, at the lowest use at which the model says that the jam keeps itself going and one step below it.** The steps are 50, 60, 70, 75, 80, 85 and 90 %. Here the small round alone runs, for version 9's places, D, and D with D 7, so that every step of it is known to work.

**The model may be used for a decision** if at both uses it says the same as the server about whether the open Messages fall in each whole minute, or stand within five of their number before the stop, and if its number of open Messages is at no minute both more than twice or less than half of the server's and more than 20 away from it. Otherwise it may not, and the server's courses stand alone. A course says nothing if the Worker's use before the stop is more than ten points from the wanted one, or the machine is more than 85 % busy.

A missing RESULT line is NOT MEASURED. No limit is changed after the run.
