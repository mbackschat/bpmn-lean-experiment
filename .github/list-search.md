# What a search in the lists of open tasks costs at 450,000 open

This branch is never merged. The bars below were written before the first run and are not changed afterwards. A bar that falls is told with its number and is no fault of the trial.

## The question

The database shall answer a search in the list of tasks: each word is a part of one of a task's texts, all tasks of the reader's groups are searched, the matches stand in the order of the list and are counted up to 1,000. Somebody who searches for one order needs all tasks of their groups to be looked at, as the answer says that no other matches. Does that end within 300 ms, and is the text beside each task enough for it, or does it need an index of its own?

## The two forms

- **row**: the text stands in the row of the task, as migration 0067 has it. Nothing is added but a small index of the tasks that lack a key.
- **index**: an index in the order of the list holds the text as well, so that the rows are not read. A text of more than about 2,000 bytes stays in its row.

**The rule:** `row` is built if it keeps l1 to l4. Otherwise `index` is built if it keeps l1 to l5. If neither does, nothing is built before somebody has decided.

## The parts

**small** has 6,000 tasks and both forms. Some hundred searches of seven people and of the list of claimed tasks have to find the same as the product's own search finds over the same texts, in the same order and with the same number. Nothing else begins unless they do. Its bars decide nothing.

**row** and **index** then run with 450,000 tasks, each on a computer of its own. A third of the tasks belongs to one group and the rest to 20 others, one group has ten tasks. The rows are made by the product's own function, with names, steps, digests as instance IDs and business keys as they look like, so a text has about 300 bytes. One task in five is of a called process, every second has a form, one in ten is held, by 500 people. Nine texts have more than 2,000 bytes, and five tasks lack a key.

- **quiet**: one search after the other, 50 of each kind, for somebody whose three groups include the largest and for somebody in 20 groups. In **index** also the search over the rows is not measured again.
- **work**: for 3 minutes 7 searches a second by 200 people, as when each of them leaves a search open that reads again every 30 seconds. Four of ten look for a whole business key, two for its last digits, one for an instance ID, one for a word that nobody has, one and a half for a kind of task, half a one for both. Meanwhile 33 tasks a second at the front of the list are replaced, every other one by a task at its end, and 33 anywhere.
- **backup**: the same for 8 minutes while another connection holds a snapshot open, so that nothing deleted can be cleared away and the index has to ask the rows more and more often.
- **claimed**: the list of all 45,000 held tasks, searched by the holder, by a key and by a word that nobody has.
- **writing**: the time of a statement that replaces three tasks, 1,000 times, before the second form's index is there and with it.

## The bars

| | What is measured | Holds if |
|---|---|---|
| l1 | quiet: each kind of search of both people | 99 of 100 within 300 ms |
| l2 | work: all searches together | 99 of 100 within 300 ms |
| l3 | backup: the same, in its last 2 minutes | 99 of 100 within 300 ms |
| l4 | claimed: each kind, with the names of all holders | 99 of 100 within 300 ms |
| l5 | index, writing: the mean time with the index | at most 1.5 times as long as without it |

The times are those that the server sees, from the question to the last row.

## What reading and an earlier trial expect

These are expectations and no bars. The earlier trial took 81 ms for a word that nobody has over the rows and 33 ms over a narrow table, one at a time in the largest group alone, with texts of about 50 bytes and nothing else going on. Longer texts and 20 groups should make that 100 to 400 ms over the rows and 60 to 200 ms in the index. **l1 for the 20 groups and l3 are the bars in danger.**

## What the trial does not show

- How the page beside the found tasks is read, which another trial measures, and the reason of a match by a key in between.
- How the looks without a search get on beside the searches.
- More than 450,000 open tasks. The time of a rare word grows with the tasks of the reader's groups, so it can be calculated.
- A database whose tables are not in the memory of the computer, after a restart for example. The first search of each part is told by itself.
- Other databases than PostgreSQL 18.4 on a computer that it shares with the trial.
