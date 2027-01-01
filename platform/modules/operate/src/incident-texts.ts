import { WaitingCause, cutText, findTextMatcher, maximumStepNameLength } from "@bpmn-lean/platform-contracts";
import type { ListedStepTexts, PublicAwaitedStep, PublicCalledProcess, PublicEntryBusinessKeys, PublicIncidentSnapshot, PublicProcessInstanceIdentity, PublicWaitingInstance } from "@bpmn-lean/platform-contracts";

import type { IncidentSearch, ReadInstance } from "./incident-list.js";

type Step = Readonly<{ processInstanceId: string; elementId: string }>;
type SearchedStep = Readonly<{ hostingProcessInstanceId: string; processInstanceId: string; texts: readonly (string | null | undefined)[] }>;

/** The name of a step in the file that its process came with, `null` for none, or why nobody can tell it: the file is not read yet, or it is lost. */
type StepName = Readonly<{ name: string | null }> | Readonly<{ unknown: "notYet" | "lost" }>;

type StepNames = Readonly<{
  stepNames(steps: readonly (Step & Readonly<{ hostingProcessInstanceId: string; definition: PublicProcessInstanceIdentity["definition"] }>)[]): Promise<readonly StepName[]>;
}>;

type IncidentTextsOptions = Readonly<{
  /** `forAnswer` begins the one time that an answer waits for names. */
  names: Readonly<{ forAnswer(): StepNames }>;
  keys: Readonly<{
    /** Which of the entries match by their texts or by a key of their instances, and whether each key that was needed could be read. */
    searchFor(find: string): (entries: readonly SearchedStep[]) => Promise<Readonly<{ matches: readonly boolean[]; hasAllKeys: boolean }>>;
    /** Of each entry the keys without which it would not match. */
    reasonsFor(find: string, entries: readonly SearchedStep[]): Promise<readonly (PublicEntryBusinessKeys | undefined)[]>;
  }>;
}>;

/**
 * What the list of incidents tells of its steps besides what the engine publishes, and the search by it: the name of a step, which only
 * the BPMN file has, and business keys.
 */
export class IncidentTexts {
  constructor(private readonly options: IncidentTextsOptions) {}

  /** What one answer needs, to the search `find` or without one. Its two parts wait for names only once between them. */
  forAnswer(find?: string): Readonly<{ search: IncidentSearch | undefined; addTo(snapshot: PublicIncidentSnapshot): Promise<PublicIncidentSnapshot> }> {
    const names = this.options.names.forAnswer();
    return {
      search: find === undefined ? undefined : this.#searchFor(find, names),
      addTo: async (snapshot) => await this.#addTo(snapshot, find, names),
    };
  }

  /** The search among all incidents and held steps. Names are asked only for entries that do not match without them, keys only for those that do not match by a name either. */
  #searchFor(find: string, names: StepNames): IncidentSearch {
    const matches = findTextMatcher(find);
    return async (read) => {
      const entries = read.flatMap((instance) => stepsOf(instance).map((listed) => ({ ...listed, hosting: instance.hostingInstance })));
      const byTexts = entries.map((entry) => matches(textsOf(entry)));
      const others = entries.filter((_, index) => byTexts[index] !== true);
      const named = await namesOf(others, names);
      const { matches: byNameOrKey, hasAllKeys } = await this.options.keys.searchFor(find)(others.map((entry, index) => searched(entry, named[index])));
      const found = new Set(entries.filter((_, index) => byTexts[index] === true).map(({ step }) => step));
      others.forEach(({ step }, index) => { if (byNameOrKey[index] === true) found.add(step); });
      const lacks = (why: "notYet" | "lost"): boolean => others.some(({ step }, index) => unknownOf(named[index]) === why && !found.has(step));
      return { isMatch: (step) => found.has(step), hasAllKeys, isMissingNames: lacks("notYet"), hasLostNames: lacks("lost") };
    };
  }

  /** The list with the names of its steps and, where it answers the search `find`, the keys that are the reason for a match. */
  async #addTo(snapshot: PublicIncidentSnapshot, find: string | undefined, names: StepNames): Promise<PublicIncidentSnapshot> {
    const { incidents, heldSteps, unsupportedIncidents, waitingSteps } = snapshot;
    const listed = [
      ...incidents.map((entry) => ({ entry, step: entry.incident.id.effectId, calledProcess: entry.incident.calledProcess })),
      ...(heldSteps ?? []).map((entry) => ({ entry, step: entry.heldStep.id.occurrence, calledProcess: undefined })),
      ...(unsupportedIncidents ?? []).map((entry) => ({ entry, step: entry.entry, calledProcess: entry.entry.calledProcess })),
    ].map((placed) => ({ ...placed, hosting: placed.entry.hostingInstance }));
    // An instance with waiting steps is no entry of the search, so no key is a reason for it, and it has the names of its steps alone.
    const waited = (waitingSteps?.instances ?? []).flatMap((entry) => [entry, ...otherSteps(entry).map(({ occurrence }) => ({ hostingInstance: entry.hostingInstance, occurrence }))]);
    if (listed.length === 0 && waited.length === 0) return snapshot;
    const named = await namesOf(listed, names);
    const waitedNames = new Map<string, string>();
    (await namesOf(waited.map(({ hostingInstance: hosting, occurrence: step }) => ({ hosting, step, calledProcess: undefined })), names)).forEach((name, index) => {
      const text = textOf(name);
      if (typeof text === "string") waitedNames.set(stepKey(waited[index]!), cutText(text, maximumStepNameLength));
    });
    const namedStep = <Entry extends Waited>(entry: Entry, hostingInstance: PublicProcessInstanceIdentity): Entry & ListedStepTexts => {
      const stepName = waitedNames.get(stepKey({ hostingInstance, occurrence: entry.occurrence }));
      return stepName === undefined ? entry : { ...entry, stepName };
    };
    const reasons = find === undefined ? [] : await this.options.keys.reasonsFor(find, listed.map((entry, index) => searched(entry, named[index])));
    const texts = new Map<object, ListedStepTexts>(listed.map(({ entry }, index) => {
      const [name, businessKeys] = [textOf(named[index]), reasons[index]];
      return [entry, { ...(typeof name === "string" ? { stepName: cutText(name, maximumStepNameLength) } : {}), ...(businessKeys === undefined ? {} : { businessKeys }) }];
    }));
    const told = <Entry extends object>(entry: Entry): Entry & ListedStepTexts => ({ ...entry, ...texts.get(entry) });
    return {
      ...snapshot,
      incidents: incidents.map(told),
      ...(heldSteps === undefined ? {} : { heldSteps: toldEach(heldSteps, told) }),
      ...(unsupportedIncidents === undefined ? {} : { unsupportedIncidents: toldEach(unsupportedIncidents, told) }),
      ...(waitingSteps === undefined ? {} : { waitingSteps: { ...waitingSteps, instances: waitingSteps.instances.map((entry) => {
        const told = namedStep(entry, entry.hostingInstance);
        const other = <Named extends Waited>(step: Named) => namedStep(step, entry.hostingInstance);
        switch (told.cause) {
          case WaitingCause.Calls: return { ...told, awaitedSteps: toldEach(told.awaitedSteps, other) };
          case WaitingCause.FreePlace:
          case WaitingCause.EarlierDates: return { ...told, follows: other(told.follows) };
          case WaitingCause.EarlierSignals: return told;
        }
      }) } }),
    };
  }
}

type Waited = Readonly<{ occurrence: Step }>;

/** The steps that an entry of waiting steps names beside its own. */
function otherSteps(entry: PublicWaitingInstance): readonly PublicAwaitedStep[] {
  switch (entry.cause) {
    case WaitingCause.Calls: return entry.awaitedSteps;
    case WaitingCause.FreePlace:
    case WaitingCause.EarlierDates: return [entry.follows];
    case WaitingCause.EarlierSignals: return [];
  }
}

const stepKey = ({ hostingInstance, occurrence: { processInstanceId, elementId } }: Waited & Readonly<{ hostingInstance: PublicProcessInstanceIdentity }>): string =>
  JSON.stringify([hostingInstance.processInstanceId, processInstanceId, elementId]);

async function namesOf(entries: readonly PlacedStep[], names: StepNames): Promise<readonly StepName[]> {
  if (entries.length === 0) return [];
  return await names.stepNames(entries.map(({ step: { processInstanceId, elementId }, hosting }) =>
    ({ processInstanceId, elementId, hostingProcessInstanceId: hosting.processInstanceId, definition: hosting.definition })));
}

const textOf = (name: StepName | undefined): string | null | undefined => name !== undefined && "name" in name ? name.name : undefined;
const unknownOf = (name: StepName | undefined): "notYet" | "lost" | undefined => name !== undefined && "unknown" in name ? name.unknown : undefined;

/** `calledProcess` as the row of the step names it. */
type CalledStep = Readonly<{ step: Step; calledProcess: PublicCalledProcess | undefined }>;
type PlacedStep = CalledStep & Readonly<{ hosting: PublicProcessInstanceIdentity }>;

function toldEach<Entry, Told>([first, ...rest]: readonly [Entry, ...Entry[]], told: (entry: Entry) => Told): readonly [Told, ...Told[]] {
  return [told(first), ...rest.map(told)];
}

function searched(placed: PlacedStep, name: StepName | undefined): SearchedStep {
  return { hostingProcessInstanceId: placed.hosting.processInstanceId, processInstanceId: placed.step.processInstanceId, texts: [...textsOf(placed), textOf(name)] };
}

const textsOf = ({ step, calledProcess, hosting: { definition, processInstanceId } }: PlacedStep): readonly string[] =>
  [definition.processId, processInstanceId, step.processInstanceId, step.elementId, ...(calledProcess === undefined ? [] : [calledProcess.processId])];

function stepsOf({ incidents, unsupportedIncidents, heldSteps }: ReadInstance): readonly CalledStep[] {
  return [
    ...incidents.map(({ incident: { id, calledProcess } }) => ({ step: id.effectId, calledProcess })),
    ...unsupportedIncidents.map((step) => ({ step, calledProcess: step.calledProcess })),
    ...heldSteps.map(({ id }) => ({ step: id.occurrence, calledProcess: undefined })),
  ];
}
