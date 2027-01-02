# Whether the database can pick the page of open tasks at 450,000 open

This branch is never merged. The bars below were written before the first run and are not changed afterwards. A bar that falls is a result and no fault of the trial.

## The question

Today every look at the list of open tasks and at the incidents reads all open instances, and the server sorts out who may see what. At 50,000 open instances beside a million ended ones a look took 2.4 to 5.9 s. The design lets the database pick one page by an index that begins with the group. Does that stay fast at 450,000 open tasks, with 200 people who look every 5 seconds, while work goes on, and while a backup holds on to what was deleted? And how much can one server give, and two?

The pages are a sketch. The trial adds its columns, its indexes and its statements itself and stores through none of the product's writers. What is stored of an instance, the reading of whole lists that the pages are compared with, and the decision who may see a task are the product's.

## The parts

- **today**, 50,000 open beside 1,000,000 ended: what a look at each of the two lists consists of. The database alone, the counting of all registrations alone, the time of the newest listing alone, and the server's own work.
- **people**, 450,000 open beside 1,000,000 ended: 200 people look every 5 seconds for 10 minutes, each at a first page of 500 with the count up to 1,000. Meanwhile 33 tasks a second are done, those at the front of a group, and as many come; 5 a second are claimed.
- **backup**: the same for 10 minutes while another connection holds a snapshot open all the time, as a backup does.
- **depth**: next pages down to the 100,000th task, the list of all claimed tasks, the count without an end, and the search for a word in the largest group: a common one, a rare one and one that nobody has.
- **servers**, 450,000 open: as many looks as one server gives, then two and three, without a pause between them. Pages of 500, pages of 100, and pages of 500 where a server keeps what it has decoded.
- **same**, 20,000 open and one instance with 437 tasks: for 40 people all pages in a row, compared with the list that the product gives them today.

A third of all tasks belongs to one group and the rest to 29 others, one more group has ten tasks. Most people are in three groups, ten are in 20, five are in the small one alone, and two are operators. One task in a hundred is claimed.

## The bars

| | What is measured | Holds if |
|---|---|---|
| s1 | same: all pages of a person in a row, without the rule for more than 20 tasks of one instance | the same tasks in the same order as today, for all 40 |
| s2 | same: with that rule | the same tasks as today, each once, and no page of 500 has more than 20 tasks of one instance where others of the same priority are left |
| p1 | people: a first page with its count, from the question to the last row, asked 10 times a second by a process that does nothing else | 99 of 100 within 20 ms |
| p2 | backup: the same, in its last 2 minutes | 99 of 100 within 20 ms |
| p3 | people: what the second check, by the product's own decision, finds in the pages | no task that the person may not see |
| d1 | depth: every next page down to the 100,000th | the slowest of each depth's 20 within 20 ms |
| d2 | depth: the search in the largest group | each of the three words within 300 ms, in one of its two forms: the text beside the task, or in a narrow table of its own |
| v1 | servers: pages of 500 | two servers give 1.7 times the looks of one |
| v2 | servers: the thread of one server with 200 people who look every 5 s, calculated from the time that a look takes of it | at most half of it, in at least one of the three forms |

## What reading and arithmetic expect

These are expectations and no bars.

- **today**: decoding 50,000 tasks took 1.85 s on the development computer, and deciding, sorting and answering took less than 0.05 s. The same for the incidents took 0.44 s. The rest of the 2.9 and 2.4 s should be the database's.
- **p2** is the bar in danger. Tasks are done at the front of the list, and a deleted row costs every look for as long as a snapshot may still need it: 20,000 after 10 minutes, spread over 30 groups and most of them in the largest.
- **v2**: on the development computer a look at 500 tasks took 24 ms of a server's thread, one at 100 tasks 4.7 ms, and one at 500 where the decoded tasks were kept 6.8 ms. 200 people ask 40 times a second. So the first form should need all of the thread and fall, and the other two a fifth to a quarter.

## What the trial does not show

- The writers: that a claim, a completion and a reading keep the new columns right, also when they meet. That is for tests.
- The pages in the browser, business keys in the search, and the incidents by pages.
- An update from an earlier release, which has to fill the columns while work goes on.

## The second form, added on 2 January 2027 before its first run

The small job of the first form (hosted run 53245216309) took 46 ms of a server's thread for a look at 500 tasks, so one server could not serve 200 people and the large jobs did not begin. The second form has pages of 100, and the server decodes no task at a look:

- **The reading stores the public text of each task** beside it, with the number of the form in which it was written and a checksum over the text, the task's identity, its group and the person whom the model names. A look checks both, decides by the group, the person and the claim who may see the task, adds the claim and joins the texts. A text of another form, or one that is damaged, is not used.
- **The statement takes the groups as a list** and reads at most one page from each, so it is the same text for somebody without a group and for somebody in 300.

What that changes in the parts, told openly:

- **people** and **backup**: the 200 people look at pages of 100 in the second form, all at one server, as it is meant to carry them. In the first form they would need four servers, for which the computer has no room. So p1 and p2, which speak of pages of 500, are measured beside a lighter load than they were written for. They stay as they are.
- **servers**: the three forms as before, then pages of 100 and of 500 in the second form.
- **same**: also somebody without a group, somebody without a group whom the model of some tasks names, and somebody in 300 groups, of which 270 have no task.

| | What is measured | Holds if |
|---|---|---|
| s3 | same: all pages of 100 in the second form, each read as the browser reads it, without the rule for more than 20 tasks of one instance | the same tasks in the same order and with the same content as today, for everybody |
| x1 | same: a text that was changed, a group that was changed, and a text of another form | each of the three is recognized and not used, and no other one |
| p1a | people: a first page of 100 with its count in the second form | 99 of 100 within 20 ms |
| p2a | backup: the same, in its last 2 minutes | 99 of 100 within 20 ms |
| d1a | depth: every next page of 100 in the second form down to the 100,000th | the slowest of each depth's 20 within 20 ms |
| v1a | servers: pages of 100 in the second form | two servers give 1.7 times the looks of one |
| v2a | servers: the thread of one server with 200 people who look every 5 s at pages of 100 in the second form | at most half of it |

p3 is measured with the second form, as that is what the people look at then.

**v1 and v1a are in danger, and for a reason that says little of the design.** The database, its servers and the trial share four processors, which are two cores. In the small job the same look took 46 ms of a processor with one server and 59 ms with two, so the computer was full and not the database. Where they fall, the line of each form tells by the time for one look whether that was so again.

**Expected, and no bar:** on the development computer the server's own part of a look at 100 tasks took 0.15 ms in the second form against 4.1 ms with decoding, and at 500 tasks 0.75 ms against 21 ms. What is left of a look is the driver's work with the rows. So v2a should hold with at most a fifth of a thread. The part **same** also tells for which letters the lower case of PostgreSQL differs from that of the search, since the migration would fill in the searched texts by it.

The second form does not show what the writers pay for the longer rows, nor business keys: these belong into the stored text, and today each look asks for them by a statement of its own, which the first form left out as well.
