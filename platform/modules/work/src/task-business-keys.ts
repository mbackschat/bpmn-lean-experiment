import { DiagnosedFailure, FailureDiagnosis, findTextMatcher, maximumBusinessKeyLength } from "@bpmn-lean/platform-contracts";
import type { PublicWorkTask, WorkTaskSnapshot } from "@bpmn-lean/platform-contracts";

type HostedInstance = Readonly<{ hostingProcessInstanceId: string; processInstanceId: string }>;

/** Where the business keys of instances are kept. `damaged` counts those that could not be read. */
export interface BusinessKeyReader {
  readBusinessKeys(instances: readonly HostedInstance[]): Promise<Readonly<{
    keys: readonly (HostedInstance & Readonly<{ processId: string; businessKey: string }>)[];
    damaged: number;
  }>>;
}

type BusinessKeys = NonNullable<PublicWorkTask["businessKeys"]>;
type FoundKeys = ReadonlyMap<string, NonNullable<BusinessKeys["thisProcess"]>>;

/** One entry of the list as a search sees it: the instance it belongs to, the started one that hosts that, and the texts of its row. */
export type SearchedEntry = HostedInstance & Readonly<{ texts: readonly (string | null | undefined)[] }>;

/** Which of `entries` match, by their places, and whether the business keys of all others could be searched as well. */
export type EntrySearch = (entries: readonly SearchedEntry[]) => Promise<Readonly<{ matches: readonly boolean[]; hasAllKeys: boolean }>>;

/**
 * Names in a list of tasks the business keys of each task's own instance and of the one that was started. It comes after the
 * actor's policy and the cut, so it asks for no more instances than two a shown task, and nobody gets a key of a task they may not
 * see. A search among all of the actor's tasks comes between the two, and also looks at the keys of the instances that a task's own was
 * reached through, which no row shows. A key only helps to recognize a task: where the keys cannot be
 * read, the list goes on without them, which is reported once for each outage. A damaged key is reported once, since only some lists have it and would otherwise report it by turns.
 */
export class TaskBusinessKeys {
  #isAwayTold = false;
  #isDamageTold = false;

  constructor(private readonly options: Readonly<{
    reader: BusinessKeyReader;
    /** The instances that `processInstanceId` was reached through, its caller first and the hosting one last. */
    callersWithin(hostingProcessInstanceId: string, processInstanceId: string): readonly string[];
    reportFailure(failure: DiagnosedFailure): void;
  }>) {}

  async addTo(snapshot: WorkTaskSnapshot): Promise<WorkTaskSnapshot> {
    if (snapshot.tasks.length === 0) return snapshot;
    const read = await this.#read(snapshot.tasks.flatMap(({ task, hostingInstance: { processInstanceId: hosting } }) => hosted(hosting, [task.id.processInstanceId, hosting])));
    return read === null ? snapshot : { ...snapshot, tasks: snapshot.tasks.map((task) => ({ ...task, ...businessKeysOf(task, read.found) })) };
  }

  /**
   * The search for `find`. An entry matches by the whole key also where its row shows only the beginning. The keys are read only of
   * entries that do not match without them, and only of those that the search is given, so that it must be given none that the reader
   * may not see. Without the keys it goes on by the other texts and says so.
   */
  searchFor(find: string): EntrySearch {
    const matches = findTextMatcher(find);
    return async (entries) => {
      const byTexts = entries.map(({ texts }) => matches(texts));
      const reached = entries.map(({ hostingProcessInstanceId: hosting, processInstanceId: own }, index) =>
        byTexts[index] === true ? [] : hosted(hosting, [own, ...this.options.callersWithin(hosting, own), hosting]));
      if (reached.every((instances) => instances.length === 0)) return { matches: byTexts, hasAllKeys: true };
      const read = await this.#read(reached.flat());
      return {
        matches: entries.map(({ texts }, index) => byTexts[index] === true || (read !== null && matches([...texts, ...keyTextsOf(reached[index]!, read.found)]))),
        hasAllKeys: read?.isWhole ?? false,
      };
    };
  }

  /** The keys of `asked`, each instance read once, `null` where none can be read. */
  async #read(asked: readonly HostedInstance[]): Promise<Readonly<{ found: FoundKeys; isWhole: boolean }> | null> {
    const instances = new Map(asked.map((instance) => [keyOf(instance.hostingProcessInstanceId, instance.processInstanceId), instance] as const));
    try {
      const { keys, damaged } = await this.options.reader.readBusinessKeys([...instances.values()]);
      const found = new Map(keys.map(({ hostingProcessInstanceId, processInstanceId, processId, businessKey }) =>
        [keyOf(hostingProcessInstanceId, processInstanceId), { processId, businessKey }] as const));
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

function hosted(hostingProcessInstanceId: string, instances: readonly string[]): readonly HostedInstance[] {
  return instances.map((processInstanceId) => ({ hostingProcessInstanceId, processInstanceId }));
}

function keyTextsOf(instances: readonly HostedInstance[], found: FoundKeys): readonly string[] {
  return instances.flatMap(({ hostingProcessInstanceId, processInstanceId }) => {
    const key = found.get(keyOf(hostingProcessInstanceId, processInstanceId));
    return key === undefined ? [] : [key.processId, key.businessKey];
  });
}

function businessKeysOf({ task, hostingInstance }: PublicWorkTask, found: FoundKeys): Pick<PublicWorkTask, "businessKeys"> {
  const hosting = hostingInstance.processInstanceId;
  const keyFor = (processInstanceId: string) => {
    const key = found.get(keyOf(hosting, processInstanceId));
    return key === undefined ? undefined : { ...key, businessKey: shown(key.businessKey) };
  };
  const thisProcess = keyFor(task.id.processInstanceId);
  const originalProcess = task.id.processInstanceId === hosting ? undefined : keyFor(hosting);
  if (thisProcess === undefined && originalProcess === undefined) return {};
  return { businessKeys: { ...(thisProcess === undefined ? {} : { thisProcess }), ...(originalProcess === undefined ? {} : { originalProcess }) } };
}

function keyOf(hostingProcessInstanceId: string, processInstanceId: string): string {
  return JSON.stringify([hostingProcessInstanceId, processInstanceId]);
}

/** A key that a Call Activity computes can have 1,024 bytes, and many of them would make the list as long. */
function shown(businessKey: string): string {
  const characters = [...businessKey];
  return characters.length <= maximumBusinessKeyLength ? businessKey : `${characters.slice(0, maximumBusinessKeyLength).join("")}…`;
}
