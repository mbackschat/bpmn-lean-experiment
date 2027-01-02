# What a search in the lists of open tasks costs at 450,000 open

This branch is never merged. The bars below were written before the first run and are not changed afterwards. A bar that falls is told with its number and is no fault of the trial.

## The question

The database shall answer a search in the list of tasks: each word is a part of one of a task's texts, all tasks of the reader's groups are searched, the matches stand in the order of the list and are counted up to 1,000. Somebody who searches for one order needs all tasks of their groups to be looked at, as the answer says that no other matches. Does that end within 300 ms, and is the text beside each task enough for it, or does it need an index of its own? And may an open page with a search ask again every 5 seconds, as every other list does?

## The two forms

- **row**: the text stands in the row of the task, as migration 0067 has it. Nothing is added but a small index of the tasks that lack a key.
- **index**: an index in the order of the list holds the text as well, so that the rows are not read. A text of more than about 2,000 bytes stays in its row.

**The rule for the form:** `row` is built if it keeps l1 to l4 and l6. Otherwise `index` is built if it keeps l1 to l6. If neither does, nothing is built before somebody has decided.

**The rule for the rhythm:** if r5 holds for the form that is built, an open page with a search asks again every 5 seconds. Otherwise the search through everything runs every 30 seconds and at once when the person types, turns the page or reloads, while the shown tasks are still read every 5 seconds by their keys.

## The parts

**small** has 6,000 tasks and both forms. Some 90 searches each of seven people and of the list of claimed tasks have to find the same as the product's own search finds over the same texts, in the same order and with the same number. Then it runs all other parts for a short time. The large ones begin only if nothing of that was otherwise than expected. Its bars decide nothing.

**row** and **index** then run with 450,000 tasks, each on a computer of its own. A third of the tasks belongs to one group and the rest to 20 others, one group has ten tasks. The rows are made by the product's own function, with names, steps, digests as instance IDs, forms and business keys as they look like, so a text has about 300 bytes. One task in a thousand has a text of more than 2,000. Twelve processes have tasks, one of them 100,000. One task in five is of a called process, every second has a form, one in eight is held, by 500 people, and five tasks lack a key. PostgreSQL has one processor for each statement.

20 people search: four are in 20 groups, eight in the largest one and two others, eight in three others. Seven look for a whole business key, three for the last four digits of one, and two each for a whole instance ID, a word that nobody has, two words, a word of many tasks, and the word of the process with 100,000 tasks.

- **quiet**: one search after the other and nothing beside it, 50 of each of the seven kinds, for somebody in three groups, the largest among them, and for somebody in 20. The very first search is told by itself.
- **work**: for 3 minutes each of the 20 people has a page with a search open that asks again every 5 seconds, each at another moment. That are 200 people of whom a tenth search. Meanwhile three recovery Workers of the product store 80 readings a second, each of which replaces a task at the front of the list.
- **together**: the same people press the key at the same moment, twelve times, beside the same 80 readings a second.
- **backup**: as work, for 8 minutes, while another connection holds a snapshot open, so that nothing deleted can be cleared away and the index has to ask the rows more and more often.
- **claimed**: the list of all held tasks, searched by the holder, by a word that nobody has, by a word of many tasks and by both, beside the same 80 readings a second.
- **writing**: the time of 1,200 readings of the product, each of which replaces a task, before the second form's index is there and with it.

## The bars

| | What is measured | Holds if |
|---|---|---|
| l1 | quiet: each kind of search of both people | 99 of 100 within 300 ms |
| l2 | work: all searches | 99 of 100 within 300 ms |
| l3 | backup: the same, in its last 2 minutes | 99 of 100 within 300 ms |
| l4 | claimed: each kind, with the names of all holders | 99 of 100 within 300 ms |
| l5 | index, writing: the mean time of a reading with the index | at most 1.25 times as long as without it. The pages already made a reading up to 1.15 times as long, and 1.5 is what both may take together |
| l6 | together: each of 20 searches at the same moment | 99 of 100 within 1 s. 300 ms is the promise to one person, and 20 on four processors wait for each other |
| r5 | work and backup: the searches of 20 people every 5 seconds | l2, l3 and l6 hold, and in both parts the times of all searches together are at most half of the time that passes, so half of one processor |

The times are those that a server sees, from the question to the last row, the wait for one of its 16 connections among them.

## What reading and an earlier trial expect

These are expectations and no bars. The earlier trial took 81 ms for a word that nobody has over the rows and 33 ms over a narrow table, one at a time in the largest group alone, with texts of about 50 bytes and short rows. With forms and real identities a row has about 2,000 bytes and the table about 1 GB, far more than the 128 MB that PostgreSQL keeps in its own memory here. Somebody in three groups needs nearly every page of it. So **row** should take several hundred milliseconds and fall, and **index**, which has about 250 MB, should take about 100 ms for three groups and 200 to 350 ms for 20. **l1 for the 20 groups, l3 and r5 are the bars in danger.**

The last four digits of a key also stand in the digests of some hundred instance IDs. That is so today.

## What the trial does not show

- How the page beside the found tasks is read, which another trial measures, and the reason of a match by a key in between.
- How the looks without a search get on beside the searches.
- More than 450,000 open tasks. The time of a rare word grows with the tasks of the reader's groups, so it can be calculated.
- A database whose tables are not in the memory of the computer, after a restart for example.
- Other databases than PostgreSQL 18.4 on a computer that it shares with the trial.

## Added on 2 January 2027, after run 53268533858 and before the next one

In that run both forms found the same as the product's search in 712 searches each, and the small part was not whole, so the large ones did not begin. The bars stay as they are.

**What was repaired.** The engine stand-in of a new Worker began to count the steps of an instance anew and so contradicted what an earlier part had stored. Such a reading is given up for good, which happened 658 and 60 times, and the searches had less work beside them than they say: the times of "row, together" and "index, work" of that run are not used. The step now follows what is stored, also where the trial itself reads. The searches of the claimed tasks in the small part were over before the Workers had begun, and now go on for at least 15 seconds.

**PostgreSQL's version.** That run, and the one of the trial of the pages before this one, used `postgres:18.4`. The product ships 18.7, and from here on the trial uses the same image as the product. Nothing known changes a plan between the two, and nothing proves it.

**A search's time and waiting for a processor.** The bars are for the whole time, as people wait for the whole time. Where more than 70 % of all processors were used or taken away, a fallen bar stays fallen and says ON A FULL COMPUTER: it is then the time of too few processors and not of the statement alone. Each part tells for how much of the searches' time PostgreSQL had a processor and for how much it waited for one, from Linux's own count, and how much of a processor each program used: PostgreSQL's processes by whom they work for, each recovery Worker with its engine stand-in, and the trial itself. Where the rule for the form meets a bar that fell on a full computer, somebody decides with these numbers.

**What can keep the large parts from beginning**

| The small part stops where | It holds because |
|---|---|
| a part is cut off or fails | none was in the last run, and only the claimed tasks take longer, by 15 seconds for each form |
| a reading is given up, or more than one failure in a hundred | see above |
| fewer than 9/10 of the readings were stored | the parts with work last at least 15 seconds, which gave 78 a second of 80 wherever no reading was given up |
| a search finds another number than its kind can have | none did in the last run, and nothing of the tasks is another |
| the two forms or the order are another than what the product's own search finds | they were the same in the last run |
