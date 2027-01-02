/**
 * The capacities that running instances and populations were built on, held here beside what breaks when one changes
 * ([capacity table](../../../docs/TEMPORAL-PROCESS-LIFECYCLE-SPEC.md#workflow-chain-capacity)). No Run carries them: a new
 * release applies its own to everything it finds. A value changes here only in the commit that also says what becomes of
 * what is stored; a raise of the chain's table is the owner's decision besides.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

const load = async <Module>(name: string): Promise<Module> => await import(new URL(`../dist/${name}.js`, import.meta.url).href) as Module;
const { chainCapacity } = await load<typeof import("../src/capacity.ts")>("capacity");
const { populationCapacity } = await load<typeof import("../src/population.ts")>("population");
const { registryCapacity } = await load<typeof import("../src/population-registry.ts")>("population-registry");
const { keyShardCapacity } = await load<typeof import("../src/population-keys.ts")>("population-keys");

const KiB = 1_024;
const MiB = KiB * KiB;

const everyStep = "an instance whose state asks for more has every step refused that does not bring it below";
const nextStep = "an instance whose next step needs more can never take it";
const cuts = "it says where the publication of an input is cut, so with another value a Run that is replayed publishes other batches than Product 2 stored of it, whose reading of that instance then stops as contradictory";
const programs = "a registered program above it starts no instance any more";
const laterOnly = "nothing stored is above it for good: it judges one request or the end of a Run";
const spreads = "a record is looked for in the shard its hash names among this number, so with another number the population no longer finds what it wrote: waits no Message reaches, deployments nobody can start";

/** Each retained value, and what becomes of what is stored once it falls, or, for a number of shards and the cut of a publication, once it changes at all. */
type Retained = Readonly<Record<string, readonly [value: number, consequence: string]>>;

const retained = {
  chain: {
    stateBytes: [256 * KiB, everyStep],
    pendingTimers: [64, everyStep],
    effectRequestBytes: [64 * KiB, everyStep],
    handlerKeyBytes: [720, everyStep],
    continuationBytes: [448 * KiB, "an instance or ingress whose argument is above it can never continue as new: its step fails again and again"],
    elementIdentifierBytes: [255, programs],
    programBytes: [192 * KiB, programs],
    historyEvents: [8_000, laterOnly],
    historyBytes: [8 * MiB, laterOnly],
    callerHistoryEvents: [16_000, laterOnly],
    callerHistoryBytes: [16 * MiB, laterOnly],
    retainedPublicationBytes: [2 * MiB, laterOnly],
    runWeightBytes: [7 * MiB, laterOnly],
    callerWeightBytes: [17 * MiB, laterOnly],
    populationWeightBytes: [21 * MiB, laterOnly],
    updatesPerRun: [1_500, laterOnly],
    populationUpdatesPerRun: [1_900, laterOnly],
    populationHistoryBytes: [32 * MiB, laterOnly],
    updatesInFlight: [8, laterOnly],
    pendingActivities: [32, laterOnly],
    commandIdentifierBytes: [1_024, laterOnly],
    startBytes: [64 * KiB, laterOnly],
    stimulusBytes: [64 * KiB, laterOnly],
    publicationBatchBytes: [64 * KiB, cuts],
    inputPublicationBytes: [160 * KiB, nextStep],
    cancellationPublicationBytes: [1 * MiB, "an instance whose end takes more cannot be cancelled until some of its steps are done"],
    closureUnits: [10_000, nextStep],
    queryBytes: [192 * KiB, laterOnly],
    effectResultBytes: [64 * KiB, nextStep],
  },
  population: {
    registrations: [8_192, "a population above it takes no new instance that waits until enough of them ended"],
    addressKeys: [65_536, "in a population above it no instance can register a further wait"],
    deployments: [4_096, "a population above it takes no deployment ever again, since their number only grows"],
    timerOccurrences: [4_096, "a population above it starts no instance by a Timer until it holds fewer starts and gaps"],
    timerGapsPerStart: [64, "a Timer start with more gaps closes its oldest ones as it next fires, so the dates in them never start"],
  },
  registryShards: {
    shards: [256, spreads],
    registrations: [1_024, "a shard above it takes no new instance until enough of its own ended"],
  },
  keyShards: {
    shards: [1_024, spreads],
    bytes: [163_840, "a shard above it takes no record that leaves it there, so the deployments whose keys it holds are refused"],
  },
} as const satisfies Readonly<Record<string, Retained>>;

/** The population's other bounds, by name: each judges a new request alone, or how much an answer or a wait takes, and nothing stored. */
const judgesNewAlone = {
  population: ["receivers", "ledger", "queue", "commandsWaiting", "deploymentsJudged", "answerUnreadMs", "deploymentRequestIdBytes", "deploymentDigestBytes",
    "processKeyBytes", "messageStartNameBytes", "deploymentKeys", "deploymentMessageStarts", "messageStartSubscribers"],
  registryShards: ["pageEntries"],
} as const;

const replay = "A Run that is open and decided something by the old value may also fail its replay.";

/** What is wrong with `current` beside `held`, each finding with what breaks and what to do. */
function changes(table: string, held: Retained, current: Readonly<Record<string, number>>): string[] {
  return Object.entries(held).flatMap(([name, [value, consequence]]) => {
    const now = current[name];
    if (now === value) return [];
    const told = `${table}.${name} was ${String(value)} and is ${String(now)}`;
    if (consequence === spreads) return [`${told}: it may never change for a population that exists. Why: ${spreads}. Put it back.`];
    if (consequence === cuts) return [`${told}: it may never change for an instance whose history is stored. Why: ${cuts}. Put it back.`];
    if (now === undefined || now < value) {
      return [`${told}: it fell. What is stored was built on the old value: ${consequence}. ${replay} Put it back, or first give every chain a value of its own (HD7) and change the retained one in the same commit.`];
    }
    return [`${told}: it rose. Nothing stored is stranded by that. ${replay} With the owner's decision (OD3) and its hosted witness, change the retained one in the same commit.`];
  });
}

test("no capacity that stored instances and populations rest on has changed", () => {
  assert.deepEqual([
    ...changes("chainCapacity", retained.chain, chainCapacity),
    ...changes("populationCapacity", retained.population, populationCapacity),
    ...changes("registryCapacity", retained.registryShards, registryCapacity),
    ...changes("keyShardCapacity", retained.keyShards, keyShardCapacity),
  ], []);
});

test("every capacity is retained here or named as one that judges new requests alone", () => {
  const names = (...of: readonly (readonly string[])[]): readonly string[] => of.flat().sort();
  assert.deepEqual(names(Object.keys(chainCapacity)), names(Object.keys(retained.chain)));
  assert.deepEqual(names(Object.keys(populationCapacity)), names(Object.keys(retained.population), judgesNewAlone.population));
  assert.deepEqual(names(Object.keys(registryCapacity)), names(Object.keys(retained.registryShards), judgesNewAlone.registryShards));
  assert.deepEqual(names(Object.keys(keyShardCapacity)), names(Object.keys(retained.keyShards)));
});

test("a value that fell, one that may change neither way and a raise are told apart, with what breaks", () => {
  const of = (name: keyof typeof chainCapacity, value: number) => changes("chainCapacity", retained.chain, { ...chainCapacity, [name]: value });
  assert.match(of("continuationBytes", 1).join("\n"), /^chainCapacity\.continuationBytes was 458752 and is 1: it fell\. .*can never continue as new.*Put it back/u);
  assert.match(of("stateBytes", 1 * MiB).join("\n"), /: it rose\. .*OD3/u);
  for (const pair of [32 * KiB, 128 * KiB]) assert.match(of("publicationBatchBytes", pair).join("\n"), /it may never change .*stored.*Put it back\.$/u);
  for (const shards of [128, 512]) {
    assert.match(changes("registryCapacity", retained.registryShards, { ...registryCapacity, shards }).join("\n"), /it may never change .*Put it back\.$/u);
    assert.match(changes("keyShardCapacity", retained.keyShards, { ...keyShardCapacity, shards }).join("\n"), /it may never change/u);
  }
});
