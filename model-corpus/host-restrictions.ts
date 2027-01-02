/**
 * What the hosted engine refuses of what the kernel executes: the stable `host.` code the engine API answers with, what
 * it refuses and the bound it enforces. A restriction names the open issue that tracks it ([kernel status map, Host
 * restrictions](../docs/kernel/KERNEL-STATUS-MAP.md#host-restrictions)); an error in the caller's request, a refusal
 * that ends on its own and what the operator did not set up name none, since no issue lifts them.
 *
 * Product 2 may not import the host, so each limit restates its value from one of the host's capacity tables under that
 * table's key: `chainCapacity` in `packages/temporal-host/src/capacity.ts`, `populationCapacity`, and the registry and
 * key shards' tables. `packages/engine-api/test/host-restriction-disclosures.test.ts` fails when a value differs, when a
 * `host.population.` or `host.capacity.` code the host's sources hold or a status-map host restriction has no row here,
 * or when a row names a code none of them holds.
 */
export const HostLimitUnit = {
  Bytes: "bytes",
  Count: "count",
} as const;

export type HostLimitUnit = typeof HostLimitUnit[keyof typeof HostLimitUnit];

/** The host table a limit restates, by its exported name. */
export const HostLimitTable = {
  Chain: "chainCapacity",
  Population: "populationCapacity",
  RegistryShard: "registryCapacity",
  KeyShard: "keyShardCapacity",
  History: "historyBudget",
} as const;

export type HostLimitTable = typeof HostLimitTable[keyof typeof HostLimitTable];

export type HostLimit = Readonly<{
  table: HostLimitTable;
  /** The key of `table` the value restates. */
  capacity: string;
  value: number;
  unit: HostLimitUnit;
}>;

/**
 * What a row discloses: a limit an issue tracks, an error in the caller's request, a refusal that ends on its own, or
 * what the operator did not set up: a capability the Workers were configured not to serve, or the engine's population. Each has its own remedy, which the About page names.
 */
export const HostRestrictionKind = {
  Restriction: "restriction",
  CallerError: "callerError",
  Transient: "transient",
  Configuration: "configuration",
} as const;

export type HostRestrictionKind = typeof HostRestrictionKind[keyof typeof HostRestrictionKind];

/** A row: a restriction names the issue that tracks it; a caller error or a transient refusal names none. */
export type HostRestriction = Readonly<{
  code: string;
  restriction: string;
  limit: HostLimit | null;
}> & (
  | Readonly<{ kind: typeof HostRestrictionKind.Restriction; issue: number }>
  | Readonly<{ kind: Exclude<HostRestrictionKind, typeof HostRestrictionKind.Restriction>; issue: null }>
);

const KiB = 1_024;
const capacityIssue = 125;

const bytes = (capacity: string, value: number, table: HostLimitTable = HostLimitTable.Chain): HostLimit =>
  Object.freeze({ table, capacity, value, unit: HostLimitUnit.Bytes });
const count = (capacity: string, value: number, table: HostLimitTable = HostLimitTable.Chain): HostLimit =>
  Object.freeze({ table, capacity, value, unit: HostLimitUnit.Count });
const population = HostLimitTable.Population;
const restriction = (code: string, text: string, limit: HostLimit | null, issue: number): HostRestriction =>
  Object.freeze({ kind: HostRestrictionKind.Restriction, code, restriction: text, limit, issue });
const callerError = (code: string, text: string): HostRestriction =>
  Object.freeze({ kind: HostRestrictionKind.CallerError, code, restriction: text, limit: null, issue: null });
/** What the operator did not set up; `text` says what to do. */
const configuration = (code: string, text: string): HostRestriction =>
  Object.freeze({ kind: HostRestrictionKind.Configuration, code, restriction: text, limit: null, issue: null });
/** A refusal that ends on its own; `text` says how to retry. */
const transient = (code: string, text: string, limit: HostLimit | null): HostRestriction =>
  Object.freeze({ kind: HostRestrictionKind.Transient, code, restriction: text, limit, issue: null });

export const hostRestrictions: ReadonlyArray<HostRestriction> = Object.freeze([
  restriction("host.capacity.program", "A deployment or start whose compiled process program exceeds the limit; nothing starts.", bytes("programBytes", 192 * KiB), capacityIssue),
  restriction("host.capacity.elementIdentifier", "A deployment or start whose process has an element identifier longer than the limit, counted in UTF-8 bytes; nothing starts.", bytes("elementIdentifierBytes", 255), capacityIssue),
  restriction("host.capacity.commandIdentifier", "A command, such as a task completion, a Message, a Signal or a cancellation, under an identifier longer than the limit, counted in UTF-8 bytes; it is refused before it is sent. A Message, broadcast or Conditional evaluation that the engine already holds under such an identifier is answered when it is sent again.", bytes("commandIdentifierBytes", 1_024), capacityIssue),
  restriction("host.capacity.start", "A start whose input data exceeds the limit; nothing starts.", bytes("startBytes", 64 * KiB), capacityIssue),
  restriction("host.capacity.stimulus", "An input to a running instance, such as a task completion or a Message, whose data exceeds the limit; it is refused before it is applied.", bytes("stimulusBytes", 64 * KiB), capacityIssue),
  restriction("host.capacity.state", "A step that would leave the instance's committed state, its variables and open work, larger than the limit; the step commits nothing.", bytes("stateBytes", 256 * KiB), capacityIssue),
  restriction("host.capacity.publicationBatch", "A step whose execution and occurrence records together exceed the limit, such as a long automatic burst, or whose records of a single micro-step exceed 64 KiB, such as an End Event that terminates more than about 400 open steps; the step commits nothing. A cancellation is taken up to 1 MiB.", bytes("inputPublicationBytes", 160 * KiB), capacityIssue),
  restriction("host.capacity.pendingTimers", "A step that would leave more Timers waiting at once than the limit.", count("pendingTimers", 64), capacityIssue),
  restriction("host.capacity.effectRequest", "A step whose request to one piece of service work exceeds the limit. The step commits nothing; without a caller, as after a Timer or service work, it is held until one more attempt is allowed.", bytes("effectRequestBytes", 64 * KiB), capacityIssue),
  restriction("host.capacity.scriptRequest", "A step that leads to a Script Task whose request exceeds the limit. A Script Task whose variables together exceed it is handed the values of those alone whose names stand in its script, so about seven texts of 8,192 bytes are the most a script may read; one that contains this, globalThis, eval, Function, constructor or \\u, even in a comment, can read any variable, so with more in sight it is refused. Write out the name of every variable the script reads, and avoid those words. The step commits nothing; without a caller, as after a Timer or service work, it is held until one more attempt is allowed.", bytes("effectRequestBytes", 64 * KiB), capacityIssue),
  restriction("host.capacity.handOff", "A step that throws a Signal whose variables, with the longest identity a receiver may have beside them, exceed the limit, which seven texts of 8,192 bytes keep to and eight do not. The step commits nothing, whether an instance waits for the Signal or not; without a caller, as after a Timer or service work, it is held until one more attempt is allowed, and an instance that another instance's Signal would lead to such a step goes on waiting, which that other instance is not told and the population remembers.", bytes("stimulusBytes", 64 * KiB), capacityIssue),
  restriction("host.capacity.handlerKey", "A step that reaches service work whose protocol and operation, an External Task's topic among them, are together longer than the limit, counted as JSON text in UTF-8 bytes; the step commits nothing.", bytes("handlerKeyBytes", 720), capacityIssue),
  restriction("host.capacity.effectResult", "A service-work result larger than the limit: the result is not kept, and its step is held until one more attempt is allowed.", bytes("effectResultBytes", 64 * KiB), capacityIssue),
  restriction("host.capacity.continuation", "Instance data carried into the next Workflow Run beyond the limit: the step that would need it is refused. A population whose queued commands or rollover leave no room in its own carried state refuses a new command or deployment only until they settle; retry it as a transport failure is retried, as a Timer start firing does.", bytes("continuationBytes", 448 * KiB), capacityIssue),
  transient("host.capacity.history", "A command to an instance whose current Workflow Run already recorded the limit's size of Event History, or 16,000 Events, or so many steps that rebuilding the Run would take long, beside a large state sooner (17 MiB of weight: what each step published, a sixteenth of the state after it and half a KiB for each Event), refused until the instance continues in its next Run, which waits for the service work under way; one that ends the instance, such as its cancellation, or a service step under way is taken all the same. Retry it as a transport failure is retried. A Message or a Signal is taken up to 32 MiB, whatever the Events, or 21 MiB of that weight, and then refused for good under its identifier, unless it ends the instance or a service step that is under way; send it again under a new one once that service has answered.", bytes("callerHistoryBytes", 16 * 1_024 * KiB)),
  transient("host.capacity.updates", "A command to an instance whose current Workflow Run already accepted the limit's number of commands, refused until the instance continues in its next Run; one that ends the instance, such as its cancellation, or a service step under way is taken all the same. Retry it as a transport failure is retried. A Message or a Signal is taken up to 1,900 and then refused for good under its identifier, unless it ends the instance or a service step that is under way; send it again under a new one once that service has answered.", count("updatesPerRun", 1_500)),
  transient("host.capacity.updatesInFlight", "A command to an instance while the limit's number of commands to it are still in progress. Retry it as a transport failure is retried, once one of them answers.", count("updatesInFlight", 8)),
  restriction("host.population.fanOutCapacity", "A broadcast to more than 1,000 receivers, or to more than its answer has room for within the limit, is refused before any receiver. What cannot be known before the receivers are reached stops a Signal or other fan-out part way, at the receiver whose answer would exceed the limit or past 1,000: the Signals its receivers throw, and receivers that fail; a process that starts itself again by a Signal without waiting reaches it after about 750 instances. So does a Signal that a receiver threw before and that is delivered first to keep its order: in a Workflow Run nearly out of Updates it can stop such a broadcast, and stop part way itself, of which the instance that threw it is not told. A broadcast beside a nearly full command queue is refused with it before any receiver when more than 945 receivers would have to be reached before the population's Workflow can continue as new.", bytes("queryBytes", 192 * KiB), capacityIssue),
  restriction("host.population.historyBudget", "A population scan whose pages would take the population's Event History past the limit, even after it continues as new: a publication, broadcast or Conditional evaluation is refused before any receiver, and a Signal cascade stops at the receiver its snapshot would reach first. A cascade's snapshot records only the receivers of its reach, so a cascade meets it only through its own reach and emissions (CIB-LIM-0158).", bytes("bytes", 40 * 1_024 * KiB, HostLimitTable.History), capacityIssue),
  transient("host.population.queueFull", "A population command while the limit's number of commands wait in the population's queue, refused before acceptance. Retry it as a transport failure is retried: the queue empties as its commands settle.", count("queue", 256, population)),
  transient("host.population.handOffsWaiting", "A population command while Signal hand-offs wait for room the next drain frees, refused before acceptance. Retry it as a transport failure is retried: the refusal ends once the hand-offs are taken.", null),
  transient("host.population.nextRun", "A population command or deployment the population's current Workflow Run does not take, refused before it took effect: the Run is ending, or keeps the Updates and the Event History it has left for the fan-out in progress, which may take minutes. The client repeats it for about forty seconds; after that, retry it as a transport failure is retried.", null),
  transient("host.population.actionFailed", "A population command or deployment while the population stands, because Temporal refused a request of its own as invalid or an operator failed one of its Activities; refused before acceptance. The population makes that request again each minute and goes on once it succeeds. Retry the command as a transport failure is retried; while the refusal lasts, an operator must remove its cause.", null),
  transient("host.chain.movedOn", "A command to an instance that continued in a new Workflow Run three times in turn before a Run accepted the command, and that remembers no commit of it; the command changed nothing. Retry it as a transport failure is retried.", null),
  transient("host.worker.inputSkipped", "A command to an instance, a population command, a deployment or an order to a timer that the engine Worker's Temporal SDK skipped each time, up to four times in turn; it changed nothing. The client sends a skipped one again by itself before it tells of it. Retry it as a transport failure is retried.", null),
  transient("host.population.shardLost", "A population command or deployment while the population stands, because Temporal no longer runs a Workflow that holds part of the population's registry; refused before acceptance. The population looks for it again each minute and goes on once it is back. Retry the command as a transport failure is retried; while the refusal lasts, an operator must bring the Workflow back, as by a Reset that leaves no Update out while Temporal retains it; after that time the population stands for good.", null),
  callerError("host.population.receiverUnanswered", "A Message or broadcast that had to ask a running instance what it waits for, which had not answered for ten minutes, as one that the engine's present version cannot run on, or which failed twice to answer after another instance had not for so long; refused before it reaches any instance, and the requests behind it go on. An operator must let that instance run again, best with an engine version that can, and then a new request is taken. Its Workflow is named in the failure of the population's pending Activity while a request waits. Ending the instance also lets requests go on, but loses it and every Signal it threw that is not handed over yet. A Signal that an instance throws is not refused for this: it passes such an instance over, which then needs the Signal once more. The population's own Workflow and those that hold its registry must never be ended for this."),
  callerError("host.deployment.programChanged", "A new start, Message start publication, Timer occurrence listing or Schedule of a definition version that the engine now compiles to another program than the registered one, as an engine or profile update can cause; the refused request stores and starts nothing, and the registration stays. Deploy the document again and start the new version. Called instances, reserved Schedules and published Messages keep running the registered program."),
  callerError("host.population.deploymentLost", "A Message, broadcast or Conditional evaluation that a start of a deployed version may decide whose own Workflow Temporal no longer holds, or a start or new Schedule of that version; a command is refused before it reaches any instance. Deploy the document again and send a new request. Running instances of the lost version go on."),
  callerError("host.population.configurationConflict", "A deployment or population command naming a chain configuration other than the one the population runs with, so no instance runs under settings its caller did not give; send the population's configuration."),
  restriction("host.population.deploymentCapacity", "A deployment request beyond the limit's number of deployments to one population; nothing is deployed.", count("deployments", 4_096, population), capacityIssue),
  callerError("host.population.deploymentRequestConflict", "A deployment request whose identifier the population already holds with another definition digest; nothing is deployed. Another definition needs a new request identifier."),
  callerError("host.population.calledOvertaken", "A deployment of a process that calls a process of another file, while other files were deployed between the engine's reading of the newest versions and each of its three tries; nothing is deployed, and no version number of the engine is used. Send the same deployment again."),
  restriction("host.population.deploymentRequestIdBound", "A deployment request whose identifier is longer than the limit, counted in UTF-8 bytes; nothing is deployed.", bytes("deploymentRequestIdBytes", 255, population), capacityIssue),
  restriction("host.population.deploymentDigestBound", "A deployment request whose definition digest is longer than the limit, counted in UTF-8 bytes; nothing is deployed.", bytes("deploymentDigestBytes", 64, population), capacityIssue),
  restriction("host.population.processKeyBound", "A deployment with a process key longer than the limit, counted in UTF-8 bytes; nothing is deployed.", bytes("processKeyBytes", 255, population), capacityIssue),
  restriction("host.population.messageStartNameBound", "A deployment with a root Message start name longer than the limit, counted in UTF-8 bytes; nothing is deployed.", bytes("messageStartNameBytes", 255, population), capacityIssue),
  restriction("host.population.deploymentKeysBound", "A deployment whose definitions hold more distinct process keys than the limit; nothing is deployed (CIB-LIM-0141).", count("deploymentKeys", 16, population), capacityIssue),
  restriction("host.population.deploymentMessageStartsBound", "A deployment with more distinct root Message start names than the limit; nothing is deployed (CIB-LIM-0141).", count("deploymentMessageStarts", 4, population), capacityIssue),
  restriction("host.population.messageStartSubscribersBound", "A deployment that would make more process keys than the limit subscribe one root Message start name; nothing is deployed (CIB-LIM-0141).", count("messageStartSubscribers", 64, population), capacityIssue),
  restriction("host.population.registryKeysFull", "A deployment whose process key, Message start name or request records the population's key shard has no room for; nothing is deployed. Records spread over 1,024 key shards by a hash of those caller-chosen identifiers, so the deployment count holds for identifiers not chosen to collide; identifiers chosen to share a shard fill it after about 200 deployments.", bytes("bytes", 160 * KiB, HostLimitTable.KeyShard), capacityIssue),
  callerError("host.population.instanceIdentityInUse", "A population start whose instance identity an instance started directly already holds; nothing starts, and the start is never attached to that instance."),
  callerError("host.population.registrationSuperseded", "An instance begins waiting on a Message or Signal while its population still holds the waits of an earlier instance of the same identity, which was ended outside the engine, such as by an operator who terminated or cancelled its Workflow, and which Temporal removed since; the instance halts with this code, never left with a wait no Message or Signal can reach. Start it under another identity."),
  restriction("host.population.instanceIdentityBound", "A Timer start, or a Message or Signal registration, naming an instance identity longer than the largest identity bound of the population's deployments: a start records a failed entry without starting, a registration halts its instance. An instance that a Message, a Signal or a condition starts gets a name of at most 255 bytes, which only a lower bound refuses.", null, capacityIssue),
  restriction("host.population.registrationCapacity", "An instance that would begin waiting on a Message or Signal while the limit's number of instances wait in its population halts with this code, never left with a wait no Message or Signal can reach (CIB-LIM-0143).", count("registrations", 8_192, population), capacityIssue),
  restriction("host.population.addressKeyCapacity", "An instance whose distinct Message and Signal wait addresses would make the population hold more than the limit halts with this code, never left with a wait no Message or Signal can reach (CIB-LIM-0143).", count("addressKeys", 65_536, population), capacityIssue),
  restriction("host.population.registryShardFull", "An instance that would begin waiting on a Message or Signal while the limit's number of instances wait in its registry shard halts with this code. Instances spread over 256 registry shards by a hash of their caller-chosen identities, so the population's counts hold for identities not chosen to collide; identities chosen to share a shard meet this code at the limit, far below 8,192.", count("registrations", 1_024, HostLimitTable.RegistryShard), capacityIssue),
  restriction("host.population.timerLedgerCapacity", "A Timer start of a current deployment whose occurrence would make the population's record of started dates pass the limit; that occurrence does not start. The record holds one entry for each Timer start that ever fired and one for each gap a start left between its started dates, whatever their number.", count("timerOccurrences", 4_096, population), capacityIssue),
  restriction("host.population.timerOccurrenceClosed", "A Timer start's date before one that already started, once the start left more gaps between its started dates than the limit: the oldest gap closes, and of the dates up to its end the engine no longer knows which ones started. This date started earlier or was passed over, and nothing starts now. When more dates of one start than the limit arrive out of order, such as after an outage of all Workers, some can be refused this way that never started.", count("timerGapsPerStart", 64, population), capacityIssue),
  configuration("host.population.absent", "Any request to an engine whose population nobody created; nothing starts and nothing is deployed. First check the address, the Namespace and the Task Queue, since a wrong one of them leads here too. If they are right and no version was ever registered, create it once with the Worker's command `create-population`, then send the request again. Otherwise a new one knows neither the versions nor the instances: put back Temporal together with the database of whatever uses the engine, each from its backup, Temporal's from the newer one."),
  configuration("host.population.ended", "Any request to an engine whose population ended because an operator ended its Workflow or that Workflow failed; nothing starts and nothing is deployed, and the instances that wait get no Message or Signal. It does not begin again. First check the address, the Namespace and the Task Queue. If they are right and no version was ever registered, set the engine up on another Task Queue, or create the population anew once Temporal has removed everything of the earlier one. Otherwise a new one knows neither the versions nor the instances: put back Temporal together with the database of whatever uses the engine, each from its backup, Temporal's from the newer one."),
  configuration("host.timers", "A start of a program that needs Timers, on an engine whose Workers its operator configured not to serve Timers; nothing starts. Configure the Workers to serve Timers, or run the program where they do."),
  configuration("host.messages", "A start of a program that needs Messages, on an engine whose Workers its operator configured not to serve Messages, or a Message published to it; nothing starts. Configure the Workers to serve Messages, or run the program where they do."),
  configuration("host.effects", "A start of a program that needs service work, on an engine whose Workers its operator configured not to serve service work; nothing starts. Configure the Workers to serve service work, or run the program where they do."),
  configuration("host.userTasks", "A start of a program that needs User Tasks, on an engine whose Workers its operator configured not to serve User Tasks; nothing starts. Configure the Workers to serve User Tasks, or run the program where they do."),
  configuration("host.calls", "A start of a program that needs Call Activities, on an engine whose Workers its operator configured not to serve Call Activities; nothing starts. Configure the Workers to serve Call Activities, or run the program where they do."),
  restriction("host.requestLoop", "A start of a program that declares an execution listener: the hosted engine runs no loop that answers a listener inside its transaction yet, so nothing starts; the kernel runs it.", null, 221),
  restriction("host.admission.noVerdict", "A model the engine cannot finish checking within 10 seconds, or within the memory one check may take, such as 28 Parallel Gateways with a Sequence Flow from each to every later one; nothing is deployed, which is no judgement of the model (CIB-LIM-0215). The same model gets this answer for 10 minutes and is then checked again. A version that is already registered starts all the same.", null, capacityIssue),
  restriction("host.call.binding", "A Call that names a fixed version or version tag of a process in another file, or a process of its own deployment that its file does not contain; nothing is deployed. The engine calls the newest version of another file's process: bind the Call to the latest one, or put both processes into one file.", null, 94),
  restriction("host.call.namespace", "A Call whose process stands in a later deployment under the same key and another namespace, in a profile that tells processes apart by both; nothing is deployed. Give one of the two another key.", null, 94),
  restriction("host.call.messageId", "A deployment in which one Message identifier would stand for two different Messages, of the calling process and of one it calls, or of two that it calls; nothing is deployed, since a Message sent by that identifier could reach the wrong one. The answer names both and what to deploy again or to rename.", null, 94),
  callerError("host.call.options", "A Call to a process whose newest version was deployed under other profile options than the calling process has now, by another profile or before an update of the engine; nothing is deployed, since one program runs by one set of options. Deploy the called process again under the caller's profile, then the caller."),
  callerError("host.call.deploymentLost", "A Call to a process whose newest version Temporal no longer holds; nothing is deployed, and never an older version called instead. Deploy the called process again, then the caller. Callers deployed before keep their copy of it and run on."),
]);
