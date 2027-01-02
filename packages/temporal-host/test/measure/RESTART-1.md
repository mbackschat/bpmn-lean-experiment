# What a customer notices when the engine's Worker is restarted

Written on 2 January 2027, before anything ran. The code measured is the mainline's, commit `5fc715bf9f8f8086d11feee071260c4e34988111`, with nothing of the new intake.

**Why.** A trial of something else found a Worker that answered no Message and no start for three minutes after its restart. That Worker had an eighth of a processor, and its senders kept no reason. Nobody knew whether a customer meets this.

**The arrangement.** One Worker in a container of its own, which `docker stop -t 10` ends and `docker start` begins again, as `docker compose restart` does with the evaluation distribution: no limit on its processors, ten seconds to stop. Temporal 1.31.2 and PostgreSQL 18.4 run on the same machine of four processors. Each instance waits for one Message. A start and a Message for an instance that waits are sent all the time, and each is repeated under its identifier until it is answered, as the platform does.

| Arm | Processor | Waiting instances | The Message finds its instance by |
|---|---|---|---|
| key, few | no limit | 30 | the business key |
| key, many | no limit | 300 | the business key |
| variable, few | no limit | 30 | a variable |
| variable, many | no limit | 300 | a variable |
| an eighth | an eighth from the start of the container on | 30 | a variable |

Each arm restarts the Worker in turn with little to do (one start and one Message every two seconds) and **under load** (two of each a second), twice each where the time suffices. With an eighth of a processor each of the two is a job of its own, once.

**The bar, for the arms without a limit.** The first answer to a Message and to a start comes within **30 s** of the Worker being ready, and **nothing that was answered is lost**: an instance whose start was answered is there and waits, and one whose Message was answered has ended. A Message that is told "nobody waits" counts as lost, since each goes to an instance that waits. One restart beyond it misses the bar. The eighth has no bar; it stands beside the former trial.

**Read beside it, without a bar:** seconds from `docker stop` to the first answered Message and start; how long the longest one waited; what was refused and how often attempts failed, by reason; the time of the stop, the exit code and the time of the start; the processor time of the start and up to the first answers; every Workflow Task of the population's ingress from the stop on, also one that is still open; what the Worker wrote; what the ingress said of itself meanwhile.

**What holds the long arms back** are only facts about the arrangement: the servers run, both kinds of Message and a start are answered before the stop, the server counts as many waiting instances as this program does, the reading of an instance tells one that waits, one that ended and one that never was, and the processor time can be read. How long anything takes holds nothing back.

**What this cannot show.** One machine of four processors carries everything, so times are longer than with servers of their own. One Worker alone: with two, the other goes on. The instances are small. A machine that fails is not a Worker that is stopped.
