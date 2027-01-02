# Is a Message that was answered ever gone?

Written on 2 January 2027, before anything ran. The code measured is the mainline's, commit `5fc715bf9f8f8086d11feee071260c4e34988111`.

**Why.** In the first measurement (`RESTART-1.md`), in the arm with an eighth of a processor under load, three instances whose Messages had been answered as committed were still running when they were looked at a second time, five seconds later. The program called that lost. It had not read whether the Message is there.

**What runs.** The same arm once, and before it the small round that proves the arrangement. At the end, while the limit still holds, the program reads the server's own history of every instance whose Message was answered, which needs no Worker. Then the limit is lifted, all senders stop, and it waits at most three minutes for those instances to end.

**What counts.**

- **LOST:** the history of an instance whose Message was answered holds no completed delivery with the word `committed`. One is enough, and it goes before everything else.
- **STORED, but did not end:** the delivery is there, and the instance still runs after three minutes without a limit. That is a stuck instance, and the Activity that it waits for is named.
- **STORED, and every one ended:** the instances were only slow. This answers the question only if some had not ended while the limit held, which the line before the result tells; otherwise the case was not met again, and only the histories speak.

**What this cannot show.** One Worker, one machine, small instances; a server whose database loses what it had acknowledged.
