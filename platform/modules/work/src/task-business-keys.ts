import { DiagnosedFailure, FailureDiagnosis, maximumBusinessKeyLength } from "@bpmn-lean/platform-contracts";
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

/**
 * Names in a list of tasks the business keys of each task's own instance and of the one that was started. It comes after the
 * actor's policy and the cut, so it asks for no more instances than two a shown task, and nobody gets a key of a task they may not
 * see. A key only helps to recognize a task: where the keys cannot be read, the list goes on without them, which is reported once
 * for each outage. A damaged key is reported once, since only some lists have it and would otherwise report it by turns.
 */
export class TaskBusinessKeys {
  #isAwayTold = false;
  #isDamageTold = false;

  constructor(private readonly options: Readonly<{ reader: BusinessKeyReader; reportFailure(failure: DiagnosedFailure): void }>) {}

  async addTo(snapshot: WorkTaskSnapshot): Promise<WorkTaskSnapshot> {
    if (snapshot.tasks.length === 0) return snapshot;
    const instances = new Map(snapshot.tasks.flatMap(({ task, hostingInstance: { processInstanceId: hostingProcessInstanceId } }) =>
      [task.id.processInstanceId, hostingProcessInstanceId].map((processInstanceId) =>
        [keyOf(hostingProcessInstanceId, processInstanceId), { hostingProcessInstanceId, processInstanceId }] as const)));
    const found = new Map<string, NonNullable<BusinessKeys["thisProcess"]>>();
    try {
      const { keys, damaged } = await this.options.reader.readBusinessKeys([...instances.values()]);
      for (const { hostingProcessInstanceId, processInstanceId, processId, businessKey } of keys) {
        found.set(keyOf(hostingProcessInstanceId, processInstanceId), { processId, businessKey: shown(businessKey) });
      }
      this.#isAwayTold = false;
      if (damaged > 0 && !this.#isDamageTold) {
        this.#isDamageTold = true;
        this.options.reportFailure(new DiagnosedFailure(FailureDiagnosis.BusinessKeysUnreadable));
      }
    } catch (cause: unknown) {
      if (!this.#isAwayTold) {
        this.#isAwayTold = true;
        this.options.reportFailure(new DiagnosedFailure(FailureDiagnosis.BusinessKeysUnreadable, { cause }));
      }
      return snapshot;
    }
    return { ...snapshot, tasks: snapshot.tasks.map((task) => ({ ...task, ...businessKeysOf(task, found) })) };
  }
}

function businessKeysOf({ task, hostingInstance }: PublicWorkTask, found: ReadonlyMap<string, NonNullable<BusinessKeys["thisProcess"]>>): Pick<PublicWorkTask, "businessKeys"> {
  const hosting = hostingInstance.processInstanceId;
  const thisProcess = found.get(keyOf(hosting, task.id.processInstanceId));
  const originalProcess = task.id.processInstanceId === hosting ? undefined : found.get(keyOf(hosting, hosting));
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
