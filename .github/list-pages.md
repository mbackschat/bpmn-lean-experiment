# Do the lists, the readings and the claims keep their bars on a quick and on a slow disk?

This branch is never merged. The bars and the meaning of each result were written on 2 January 2027 before the first run, and nobody changes them afterwards. A bar that falls is told with its number.

## The questions

1. Which of three ways to store readings keeps the bars on a slow disk: four places for each recovery Worker as today, six places, or four places whose lease and stored reading do not wait for the disk?
2. What does it bring that the server of the people keeps the plans of its statements?
3. Do two servers carry 1.7 times the people of one, and does a look cost the same with 450,000 open instances as with 20,000?
4. What does a page wait for when the computer is not full?
5. Whose are the 0.27 of a processor that no program of trial 10 had?

## The bars

They are those of the third cold reading of trials 9 and 10. Each holds only if it holds on the quick and on the slow disk. Times of single statements are told and belong to no bar.

| | What | Holds if |
|---|---|---|
| P1 | the whole look at the server, with the wait for a connection: pages, and apart from them claimed tasks | 99 of 100 within 500 ms, and none fails |
| P2 | the whole claim of a free task | 99 of 100 within 1 s, and none is refused |
| P3 | the first reading after the platform was told: a person's act, a start, or a step that Temporal's list shows | 95 of 100 stored within 5 s |
| P3 | the whole way from a person's act, a start, or an end that the engine made by itself | 95 of 100 stored within 10 s, and the same for those ends alone |
| K1 | the processor time of a whole look, the server and planning included: of the servers and of PostgreSQL for them, divided by the looks | at most 20 ms |
| K2 | what is read every 5 s for everybody, from its first statement to the end of its last | 99 of 100 within 1 s |
| K3 | two servers with 340 people beside one with 200 | 1.7 times the looks a second (2 % less is counting), and P1 holds there |
| K3 | the cost of a look at 450,000 open instances beside that at 20,000, on the same computer | at most 1.5 times |
| I1 | at 80 readings a second | 72 stored |
| I1 | at 35 and at 67 a second | the queue does not grow: in the last third of the time it is longer than in the first by at most one second of work |
| I2 | the processors, with what the computer did not get from the one that it runs on | used to at most 85 % |

The 20 ms in the source (growth design, measurement 3) are read here as processor time, which is K1. The source does not say which it means. Bars 4, 5 and 6 of trials 9 and 10 stay recorded as missed.

**The disk.** A quick one takes 0.4 to 0.65 ms for a flush on average over a part, a slow one 2.3 to 2.8 ms, which are the numbers of the computers that trials 10 and its twin got by chance. Here the log of PostgreSQL lies in memory, and a stand-in lets each flush take 0.5 or 2.5 ms (`flush.c`). So both disks are measured on the same computer, one part after the other. Where a part had another mean, its bars say that it decides nothing.

**A first reading** is the first one that began after the event and was stored. Every other reading is counted apart, and of an event without one the wait is endless. Trials 9 and 10 counted the repeats in and gave 218 to 352 s for 99 of 100. That number says nothing and is told to nobody. Events of the last ten seconds of a part are left out.

## The parts

Every part has 450,000 open instances beside 1,000,000 ended ones, three recovery Workers of the product over an engine stand-in that answers after 60 ms, 200 people who each look every 5 seconds, of whom 10 operate the server and look at claimed tasks every second time, and five claims of free tasks a second. It begins with an empty queue, or says with what it begins, behind a checkpoint and with a new whole look at Temporal's list, which goes on for the whole part. That is the state in which the whole look costs the most. Each is measured for 150 seconds.

| Job | Parts |
|---|---|
| small | 20,010 open, one part. Then 45,000 open and 25 seconds for each kind of part |
| readings, quick disk | 80 a second with 4 places, 6 places, 4 places without a flush, then 67 a second with the same three from the last to the first |
| readings, slow disk | the same on the slow disk |
| people, quick disk | 20,010 open at 35 a second. Then 450,000: 35 a second, and at 67 a second nobody looks, each plan anew, the server keeps its plans, each plan anew once more, and two servers with 340 people |
| waits | 35 a second on the quick and on the slow disk, and both once more while every 5 ms somebody looks at what the long statements wait for |

The mixture is that of the trials before, in proportion: of 80 readings a second 33 are tasks that somebody completes, of which half end their instance, 16.5 are starts, 29.5 are steps that Temporal's list shows, and one is an end that nobody made. 67 a second are the reserve of 600 instances a minute, 35 are 300 a minute. Six places take up to 120 questions at the same time, 20 for each place as in the product.

The near look at ends is that of the product and asks every 5 seconds. Its question to Temporal is answered by the trial, which shows an end after one second.

## What each result means

| Result | It means |
|---|---|
| 4 places keep P1, P2, P3 and I1 on the slow disk | nothing has to be changed for the disk |
| they miss one of them there, and 6 places keep them all | six places, and every commit goes on waiting for the disk |
| only 4 places without a flush keep them | the way without a flush, and then the seven conditions of the reading are all musts |
| none of the three keeps them | neither is the cure. Then the row that numbers the recorded actions is looked at first: what its holder waits for is told for each part |
| the server keeps its plans: K1 and the processors are lower than in both parts beside it, and P1 and P2 hold | it goes into the product. If it is not lower than in both, it does not |
| a look costs more than 1.5 times as much at 450,000 | the list grows with the instances, and the dearest statements of both sizes say where |
| long pages stood ready without a processor | the computer is the cause, though it is not full on average |
| long pages waited for a lock, for the log or for the disk | that one is the cause. PostgreSQL's own plans of them are told beside it |
| less than 0.05 of a processor is without a name | the 0.27 were the calls of disk and network and programs that live for less than 2 seconds, which trial 10 did not count |

## What the trial does not show

- **Temporal, its database and the Workers of the engine are not there.** Its PostgreSQL alone takes 4.45 ms of a processor for a step, 0.3 of one at 67 a second. I2 is told without it, and beside it stands what it would be with it, calculated. Where that is above 85 %, the guide has to say that Temporal's database needs another computer.
- **Steps that the engine makes by itself are counted from when Temporal's list shows them to a look.** How long a whole look takes to come to them, up to 449 s at 450,000, is not in any number here. Part B is about that.
- **A real disk does not take the same time for each flush.** It is slower while a checkpoint writes, and now and then much slower. Here only the tables are on a real disk.
- What a flush itself costs in processor time is missing, since none is made.
- Starts that the engine makes by itself, HTTP and the web page, the search, a backup beside it, an outage and servers that start are not in it.
- Two servers with 340 people show that they carry them. Where one server ends is not looked for.
- PostgreSQL may have 150 connections, not 100, because the programs of the trial take their own beside those of the product.
- The statements without a flush are a wrapper of the trial around those of the product. None of the seven conditions is built.

## What keeps the large jobs from beginning

Only what would make their numbers worthless, in the small job: a part that was cut off or failed, a number of the fill that differs, a program that ended by itself, a flush that does not take what the stand-in was told, or a part in which one of the kinds of events was never read or nobody looked or claimed. Everything else is told as RESULT or as TOO LITTLE.

## What runs beside it

The suites, the platform tests, the types and the test of the near look at a real Temporal wait for nothing and check out `018a945b749628fa256cd578ec62a62257d638d1`, which is the branch of the lists (`1d6e55d13b`) joined with the bundle that goes before it (`97ea9c6ec9`: the shorter numbering of the actions and the cure of the deadlock between two recovery Workers among others). The measured programs are the same version. So PostgreSQL's tests of this branch run in the version that is to go live.

PostgreSQL is the image that the product ships, 18.7.
