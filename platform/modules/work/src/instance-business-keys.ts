import { cutText, DiagnosedFailure, FailureDiagnosis, findTextMatcher, findTextWords, maximumBusinessKeyLength, missingWords } from "@bpmn-lean/platform-contracts";
import type { PublicEntryBusinessKeys, PublicInstanceBusinessKey } from "@bpmn-lean/platform-contracts";

type HostedInstance = Readonly<{ hostingProcessInstanceId: string; processInstanceId: string }>;

/** Where the business keys of instances are kept. `damaged` counts those that could not be read. */
export interface BusinessKeyReader {
  readBusinessKeys(instances: readonly HostedInstance[]): Promise<Readonly<{
    keys: readonly (HostedInstance & Readonly<{ processId: string; businessKey: string }>)[];
    damaged: number;
  }>>;
}

type FoundKeys = ReadonlyMap<string, PublicInstanceBusinessKey>;

/** One entry of a list as a search sees it: the instance it belongs to, the started one that hosts that, and the texts of its row. */
export type SearchedEntry = HostedInstance & Readonly<{ texts: readonly (string | null | undefined)[] }>;

/** Which of `entries` match, by their places, and whether the business keys of all others could be searched as well. */
export type EntrySearch = (entries: readonly SearchedEntry[]) => Promise<Readonly<{ matches: readonly boolean[]; hasAllKeys: boolean }>>;

/**
 * The business keys of the instances that the entries of a list belong to. A key only helps to recognize an entry: where the keys
 * cannot be read, the list goes on without them, which is reported once for each outage. A damaged key is reported once, since only
 * some lists have it and would otherwise report it by turns.
 */
export class InstanceBusinessKeys {
  #isAwayTold = false;
  #isDamageTold = false;

  constructor(private readonly options: Readonly<{
    reader: BusinessKeyReader;
    callersWithin: CallersWithin;
    reportFailure(failure: DiagnosedFailure): void;
  }>) {}

  /**
   * The search for `find`. An entry matches by the whole key also where its row shows only the beginning, and by the keys of all the
   * instances that its own was reached through. The keys are read only of entries that do not match without them, and only of those
   * that the search is given, so that it must be given none that the reader may not see. Without the keys it goes on by the other
   * texts and says so.
   */
  searchFor(find: string): EntrySearch {
    const matches = findTextMatcher(find);
    return async (entries) => {
      const byTexts = entries.map(({ texts }) => matches(texts));
      const reached = entries.map((entry, index) => byTexts[index] === true ? [] : this.#reached(entry));
      if (reached.every((instances) => instances.length === 0)) return { matches: byTexts, hasAllKeys: true };
      const read = await this.#read(reached.flat());
      return {
        matches: entries.map(({ texts }, index) => byTexts[index] === true || (read !== null &&
          matches([...texts, ...reached[index]!.flatMap((instance) => textsOf(read.found.get(keyOf(instance))))]))),
        hasAllKeys: read?.isWhole ?? false,
      };
    };
  }

  /** The key of each entry's own instance and that of the started one, whatever is searched for. */
  async ownAndOriginal(entries: readonly HostedInstance[]): Promise<readonly (PublicEntryBusinessKeys | undefined)[]> {
    const read = entries.length === 0 ? null : await this.#read(entries.flatMap((entry) => [entry, hostOf(entry)]));
    return entries.map((entry) => {
      const { own, original } = keysOf(entry, read?.found);
      return named(own, [], original);
    });
  }

  /**
   * Why each of the found `entries` matches `find`, as far as its keys are the reason: of its own key, the original one and those
   * between, in this order, the ones with a word that nothing before has. With `areShown` the first two are in the row anyway.
   */
  async reasonsFor(find: string, entries: readonly SearchedEntry[], areShown = false): Promise<readonly (PublicEntryBusinessKeys | undefined)[]> {
    const words = entries.map(({ texts }) => missingWords(findTextWords(find), texts));
    const asked = entries.flatMap((entry, index) => words[index]!.length > 0 ? this.#reached(entry) : areShown ? [entry, hostOf(entry)] : []);
    const read = asked.length === 0 ? null : await this.#read(asked);
    return entries.map((entry, index) => {
      let missing = words[index]!;
      const explains = (key: PublicInstanceBusinessKey | undefined): boolean => {
        const left = missingWords(missing, textsOf(key));
        const isReason = left.length < missing.length;
        missing = left;
        return isReason;
      };
      const { own, original } = keysOf(entry, read?.found);
      const [isOwn, isOriginal] = [explains(own), explains(original)];
      const between = this.options.callersWithin(entry.hostingProcessInstanceId, entry.processInstanceId).slice(0, -1).flatMap((processInstanceId) => {
        const key = read?.found.get(keyOf({ ...entry, processInstanceId }));
        return key !== undefined && explains(key) ? [key] : [];
      });
      return named(areShown || isOwn ? own : undefined, between, areShown || isOriginal ? original : undefined);
    });
  }

  #reached(entry: HostedInstance): readonly HostedInstance[] {
    return reachedThrough(entry, this.options.callersWithin);
  }

  /** The keys of `asked`, each instance read once, `null` where none can be read. */
  async #read(asked: readonly HostedInstance[]): Promise<Readonly<{ found: FoundKeys; isWhole: boolean }> | null> {
    const instances = new Map(asked.map(({ hostingProcessInstanceId, processInstanceId }) => {
      const instance = { hostingProcessInstanceId, processInstanceId };
      return [keyOf(instance), instance] as const;
    }));
    try {
      const { keys, damaged } = await this.options.reader.readBusinessKeys([...instances.values()]);
      const found = new Map(keys.map(({ processId, businessKey, ...instance }) => [keyOf(instance), { processId, businessKey }] as const));
      this.#isAwayTold = false;
      if (damaged > 0 && !this.#isDamageTold) {
        this.#isDamageTold = true;
        this.options.reportFailure(new DiagnosedFailure(FailureDiagnosis.BusinessKeysUnreadable));
      }
      return { found, isWhole: damaged === 0 };
    } catch (cause: unknown) {
      if (!this.#isAwayTold) {
        this.#isAwayTold = true;
        this.options.reportFailure(new DiagnosedFailure(FailureDiagnosis.BusinessKeysUnreadable, { cause }));
      }
      return null;
    }
  }
}

/** What is stored beside an entry of its keys: the two that its row shows, the texts of all that a search looks at, and whether one of these could not be read. */
export type StoredEntryKeys = Readonly<{ shown: PublicEntryBusinessKeys | undefined; texts: readonly string[]; isWhole: boolean }>;

/**
 * The keys of each of `entries` for a list that stores them beside its rows. Unlike a search it fails where the keys cannot be asked for, since
 * it runs within the transaction that stores the rows.
 */
export async function readStoredKeys(entries: readonly HostedInstance[], reader: BusinessKeyReader, callersWithin: CallersWithin): Promise<readonly StoredEntryKeys[]> {
  const reached = entries.map((entry) => reachedThrough(entry, callersWithin));
  const instances = new Map(reached.flat().map((instance) => [keyOf(instance), instance] as const));
  if (instances.size === 0) return [];
  const { keys, damaged } = await reader.readBusinessKeys([...instances.values()]);
  const found: FoundKeys = new Map(keys.map(({ processId, businessKey, ...instance }) => [keyOf(instance), { processId, businessKey }] as const));
  return entries.map((entry, index) => {
    const { own, original } = keysOf(entry, found);
    const keysOfReached = reached[index]!.map((instance) => found.get(keyOf(instance)));
    return { shown: named(own, [], original), texts: keysOfReached.flatMap(textsOf), isWhole: damaged === 0 || !keysOfReached.includes(undefined) };
  });
}

/** The instances that a called one was reached through, its caller first and the hosting one last. */
export type CallersWithin = (hostingProcessInstanceId: string, processInstanceId: string) => readonly string[];

/** The instance of the entry itself and all that it was reached through. */
function reachedThrough({ hostingProcessInstanceId, processInstanceId }: HostedInstance, callersWithin: CallersWithin): readonly HostedInstance[] {
  return [...new Set([processInstanceId, ...callersWithin(hostingProcessInstanceId, processInstanceId), hostingProcessInstanceId])]
    .map((reached) => ({ hostingProcessInstanceId, processInstanceId: reached }));
}

const hostOf = ({ hostingProcessInstanceId }: HostedInstance): HostedInstance => ({ hostingProcessInstanceId, processInstanceId: hostingProcessInstanceId });

const keyOf = ({ hostingProcessInstanceId, processInstanceId }: HostedInstance): string => JSON.stringify([hostingProcessInstanceId, processInstanceId]);

const textsOf = (key: PublicInstanceBusinessKey | undefined): readonly string[] => key === undefined ? [] : [key.processId, key.businessKey];

function keysOf(entry: HostedInstance, found: FoundKeys | undefined) {
  const isStarted = entry.processInstanceId === entry.hostingProcessInstanceId;
  return { own: found?.get(keyOf(entry)), original: isStarted ? undefined : found?.get(keyOf(hostOf(entry))) };
}

function named(
  own: PublicInstanceBusinessKey | undefined, between: readonly PublicInstanceBusinessKey[], original: PublicInstanceBusinessKey | undefined,
): PublicEntryBusinessKeys | undefined {
  const [first, ...rest] = between.map(shown);
  if (own === undefined && first === undefined && original === undefined) return undefined;
  return {
    ...(own === undefined ? {} : { thisProcess: shown(own) }), ...(first === undefined ? {} : { between: [first, ...rest] }),
    ...(original === undefined ? {} : { originalProcess: shown(original) }),
  };
}

/** A key that a Call Activity computes can have 1,024 bytes. */
const shown = ({ processId, businessKey }: PublicInstanceBusinessKey): PublicInstanceBusinessKey => ({ processId, businessKey: cutText(businessKey, maximumBusinessKeyLength) });
