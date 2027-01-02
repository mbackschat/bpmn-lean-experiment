# How a command learns what an instance says: limits before the run

2 January 2027, written before any of these courses ran. All run over the stand-in for Temporal with the compiled command and room Workflows; the instances and their one Worker are stubs that do the same for each way. Each Message goes to an instance of its own, unless the case says otherwise, and changes nothing there, so a Message costs the instances' Worker one turn where nothing is wasted. Sending lasts 240 s at ten Messages a second. The Worker stands still from second 30 to second 50, as in the cold reading of version 8.

| Way | What a command does |
|---|---|
| A, `places` | As version 8: questions of five seconds in 24 places, which give way, and 24 further ones; a room that asks again |
| B, `summons` | One question of five seconds, no places. Without an answer the command enters the room, which leaves one stored word "say when you can answer"; then the command asks anew |
| B2, `question` | One question of five seconds, no places. Without an answer the same question is left as a stored word, whose answer counts |
| D, `word` | Where one entry alone may match the Message itself is the stored word. Where several may, one question to each that is listened to for the ten seconds the server keeps it, one second at most for a place, and then the same question as a stored word |

**NOT REFUTED** at 75 % use (14 turns a second for 10 Messages) only if all hold:

1. The number of open Messages falls in each whole minute after the return (seconds 50, 110, 170, 230) while sending goes on, or is no more than five above its value just before the stop.
2. None that was sent before the return is open two minutes after it (second 170).
3. With 1,000 silent instances, met at ten a second, 95 % of the healthy Messages beside them (five a second, the Worker half used) take at most 1.2 times and 500 ms longer than without the silent ones.

Otherwise **REFUTED**. At 50 and at 90 % use the same numbers are read. At 90 % the jam needs 180 s even without any waste (20 s × 0.9 / 0.1), so there only the first line is judged. I expect A refuted at 75 %, B refuted, B2 not worse for ever but standing still at a jam of five to ten seconds, and D not refuted.
