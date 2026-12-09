/**
 * What the hosted engine refuses although the kernel executes it: the stable `host.` code the engine API answers with,
 * what it refuses, the bound it enforces and the open issue that tracks it ([kernel status map, Host
 * restrictions](../docs/kernel/KERNEL-STATUS-MAP.md#host-restrictions)).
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
} as const;

export type HostLimitTable = typeof HostLimitTable[keyof typeof HostLimitTable];

export type HostLimit = Readonly<{
  table: HostLimitTable;
  /** The key of `table` the value restates. */
  capacity: string;
  value: number;
  unit: HostLimitUnit;
}>;

export type HostRestriction = Readonly<{
  code: string;
  restriction: string;
  limit: HostLimit | null;
  issue: number;
}>;

const KiB = 1_024;
const capacityIssue = 125;

const bytes = (capacity: string, value: number, table: HostLimitTable = HostLimitTable.Chain): HostLimit =>
  Object.freeze({ table, capacity, value, unit: HostLimitUnit.Bytes });
const count = (capacity: string, value: number, table: HostLimitTable = HostLimitTable.Chain): HostLimit =>
  Object.freeze({ table, capacity, value, unit: HostLimitUnit.Count });
const population = HostLimitTable.Population;
const restriction = (code: string, text: string, limit: HostLimit | null, issue: number): HostRestriction =>
  Object.freeze({ code, restriction: text, limit, issue });

export const hostRestrictions: ReadonlyArray<HostRestriction> = Object.freeze([
  restriction("host.capacity.program", "A deployment or start whose compiled process program exceeds the limit; nothing starts.", bytes("programBytes", 192 * KiB), capacityIssue),
  restriction("host.capacity.elementIdentifier", "A deployment or start whose process has an element identifier longer than the limit, counted in UTF-8 bytes; nothing starts.", bytes("elementIdentifierBytes", 255), capacityIssue),
  restriction("host.capacity.start", "A start whose input data exceeds the limit; nothing starts.", bytes("startBytes", 64 * KiB), capacityIssue),
  restriction("host.capacity.stimulus", "An input to a running instance, such as a task completion or a Message, whose data exceeds the limit; it is refused before it is applied.", bytes("stimulusBytes", 64 * KiB), capacityIssue),
  restriction("host.capacity.state", "A step that would leave the instance's committed state, its variables and open work, larger than the limit; the step commits nothing.", bytes("stateBytes", 256 * KiB), capacityIssue),
  restriction("host.capacity.publicationBatch", "A step whose execution and occurrence records together exceed the limit, such as a long automatic burst; the step commits nothing.", bytes("publicationBatchBytes", 64 * KiB), capacityIssue),
  restriction("host.capacity.pendingActivities", "A step that would leave more service work pending at once than the limit.", count("pendingActivities", 32), capacityIssue),
  restriction("host.capacity.pendingTimers", "A step that would leave more Timers waiting at once than the limit.", count("pendingTimers", 64), capacityIssue),
  restriction("host.capacity.effectRequest", "A step whose request to one piece of service work exceeds the limit.", bytes("effectRequestBytes", 64 * KiB), capacityIssue),
  restriction("host.capacity.effectResult", "A service-work result larger than the limit: the work fails without retry, and such a result that still arrives halts the instance.", bytes("effectResultBytes", 64 * KiB), capacityIssue),
  restriction("host.capacity.effectFailure", "A service-work failure message longer than the limit: the instance halts with this code in place of the message.", bytes("effectFailureBytes", 16 * KiB), capacityIssue),
  restriction("host.capacity.continuation", "Instance data carried into the next Workflow Run beyond the limit: the step that would need it is refused, and an instance that would exceed it when it continues halts. While a Signal hand-off waits for room in the population's own carried state, every new population command is refused; a Timer start refused that way is not retried, so that occurrence does not start.", bytes("continuationBytes", 448 * KiB), capacityIssue),
  restriction("host.capacity.runs", "An instance that needs more Workflow Runs than the limit halts.", count("runs", 128), capacityIssue),
  restriction("host.capacity.updates", "A command to an instance whose current Workflow Run already accepted the limit's number of commands; it is refused until the instance continues in its next Run.", count("updatesPerRun", 1_500), capacityIssue),
  restriction("host.capacity.updatesInFlight", "A command to an instance while the limit's number of commands to it are still in progress.", count("updatesInFlight", 8), capacityIssue),
  restriction("host.population.fanOutCapacity", "A Signal or other fan-out to several instances stops at the receiver whose answer would exceed the limit, or past 1,000 receivers; a cascade of Signal starts reaches it early (#126).", bytes("queryBytes", 192 * KiB), capacityIssue),
  restriction("host.population.queueFull", "A population command while the limit's number of commands wait in the population's queue; it is refused before acceptance, and a caller retries it as it retries transport.", count("queue", 256, population), capacityIssue),
  restriction("host.population.handOffsWaiting", "A population command while Signal hand-offs wait for room the next drain frees; it is refused before acceptance, and a caller retries it as it retries transport.", null, capacityIssue),
  restriction("host.population.configurationConflict", "A deployment or population command naming a chain configuration other than the one the population runs with; no instance runs under settings its caller did not give.", null, capacityIssue),
  restriction("host.population.deploymentCapacity", "A deployment request beyond the limit's number of deployments to one population; nothing is deployed.", count("deployments", 4_096, population), capacityIssue),
  restriction("host.population.deploymentRequestConflict", "A deployment request whose identifier the population already holds with another definition digest; nothing is deployed.", null, capacityIssue),
  restriction("host.population.deploymentRequestIdBound", "A deployment request whose identifier is longer than the limit, counted in UTF-8 bytes; nothing is deployed.", bytes("deploymentRequestIdBytes", 255, population), capacityIssue),
  restriction("host.population.deploymentDigestBound", "A deployment request whose definition digest is longer than the limit, counted in UTF-8 bytes; nothing is deployed.", bytes("deploymentDigestBytes", 64, population), capacityIssue),
  restriction("host.population.processKeyBound", "A deployment with a process key longer than the limit, counted in UTF-8 bytes; nothing is deployed.", bytes("processKeyBytes", 255, population), capacityIssue),
  restriction("host.population.messageStartNameBound", "A deployment with a root Message start name longer than the limit, counted in UTF-8 bytes; nothing is deployed.", bytes("messageStartNameBytes", 255, population), capacityIssue),
  restriction("host.population.deploymentKeysBound", "A deployment whose definitions hold more distinct process keys than the limit; nothing is deployed (CIB-LIM-0141).", count("deploymentKeys", 16, population), capacityIssue),
  restriction("host.population.deploymentMessageStartsBound", "A deployment with more distinct root Message start names than the limit; nothing is deployed (CIB-LIM-0141).", count("deploymentMessageStarts", 4, population), capacityIssue),
  restriction("host.population.messageStartSubscribersBound", "A deployment that would make more process keys than the limit subscribe one root Message start name; nothing is deployed (CIB-LIM-0141).", count("messageStartSubscribers", 64, population), capacityIssue),
  restriction("host.population.registryKeysFull", "A deployment whose process key, Message start name or request records the population's key shard has no room for, which the other limits make improbable; nothing is deployed.", bytes("bytes", 160 * KiB, HostLimitTable.KeyShard), capacityIssue),
  restriction("host.population.instanceIdentityInUse", "A population start whose instance identity an instance started directly already holds; nothing starts.", null, capacityIssue),
  restriction("host.population.instanceIdentityBound", "A population start or Message or Signal registration naming an instance identity longer than the largest identity bound of the population's deployments: a start records a failed entry without starting, a registration halts its instance.", null, capacityIssue),
  restriction("host.population.registrationCapacity", "An instance that would begin waiting on a Message or Signal while the limit's number of instances wait in its population halts with this code, never left with a wait no Message or Signal can reach (CIB-LIM-0143).", count("registrations", 8_192, population), capacityIssue),
  restriction("host.population.addressKeyCapacity", "An instance whose distinct Message and Signal wait addresses would make the population hold more than the limit halts with this code, never left with a wait no Message or Signal can reach (CIB-LIM-0143).", count("addressKeys", 65_536, population), capacityIssue),
  restriction("host.population.registryShardFull", "An instance that would begin waiting on a Message or Signal while the limit's number of instances wait in its registry shard, which the population's count makes improbable, halts with this code.", count("registrations", 1_024, HostLimitTable.RegistryShard), capacityIssue),
  restriction("host.population.timerLedgerCapacity", "A Timer start of a current deployment whose occurrence would pass the limit, such as an unbounded cycle's 4,097th; that occurrence does not start.", count("timerOccurrences", 4_096, population), capacityIssue),
  restriction("host.call.crossDeployment", "A Call that only a process of another deployment answers: the host compiles each deployment's own document. A Call that no deployment answers keeps the kernel's work.call.calledProcessMissing.", null, 94),
]);
