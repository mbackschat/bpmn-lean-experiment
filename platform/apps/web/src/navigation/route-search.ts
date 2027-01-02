import { decodeListPlace } from "@bpmn-lean/platform-contracts";
import { parseSearchWith, stringifySearchWith } from "@tanstack/react-router";

/** A text in quotation marks as JSON writes it, which only a text that itself begins with one needs. */
function quotedText(text: string): unknown {
  if (!text.startsWith('"')) throw new SyntaxError("The text has no quotation marks.");
  return JSON.parse(text);
}

/**
 * How the address holds a page's selection: each text as it is. The router's own reading takes a text for JSON, by which an order
 * number that somebody types into the address becomes a number, and a long one another number.
 */
export const parseAddressSearch = parseSearchWith(quotedText);
export const stringifyAddressSearch = stringifySearchWith(JSON.stringify, quotedText);

export type WorkSearch = Readonly<{
  task?: string;
  view?: "form" | "diagram" | "details";
  find?: string;
  /** The place in the list after which its page begins. Without one it is the first. */
  after?: string;
}>;

export type DefinitionSearch = Readonly<{
  process?: string;
  version?: number;
  tab?: "diagram" | "start" | "triggers" | "metrics";
  view?: "showcases";
  model?: string;
  q?: string;
  all?: boolean;
}>;

const operationsTabs = ["process-instances", "incidents", "timers", "messages", "claimed-tasks", "audit", "metrics"] as const;
type OperationsTab = typeof operationsTabs[number];

export function isOperationsTab(value: string): value is OperationsTab {
  return operationsTabs.some((tab) => tab === value);
}

export type OperationsSearch = Readonly<{
  tab?: OperationsTab;
  instance?: string;
  incident?: string;
  view?: "overview" | "diagram" | "history" | "operator-history" | "audit";
  auditType?: "tasks" | "incidents";
  auditInstance?: string;
  filterInstance?: string;
  process?: string;
  version?: number;
  source?: string;
  key?: string;
  /** The search among the incidents and held steps. */
  find?: string;
  /** The search among the claimed tasks. */
  findClaimed?: string;
  /** As `after` of `WorkSearch`, in the list of claimed tasks. */
  afterClaimed?: string;
  /** The instance whose page led to the form that sends a Message, until the form has it. */
  sendTo?: string;
}>;

/** What the forms of a version are kept under for as long as the address names it. */
export const versionFormKey = (process: string | undefined, version: number | undefined): string => JSON.stringify([process, version]);

export type WorkspaceNavigation<Search> = Readonly<{
  search: Search;
  navigate: (search: Search, replace?: boolean) => void;
  retainSelection: (key: string | null) => void;
}>;

export function validateWorkSearch(input: Record<string, unknown>): WorkSearch {
  return {
    ...textField(input, "task"),
    ...choiceField(input, "view", ["form", "diagram", "details"]),
    ...textField(input, "find"), ...placeField(input, "after"),
  };
}

export function validateDefinitionSearch(input: Record<string, unknown>): DefinitionSearch {
  return {
    ...textField(input, "process"), ...versionField(input),
    ...choiceField(input, "tab", ["diagram", "start", "triggers", "metrics"]),
    ...choiceField(input, "view", ["showcases"]),
    ...textField(input, "model"), ...textField(input, "q"),
    ...(input.all === true ? { all: true } : {}),
  };
}

export function validateOperationsSearch(input: Record<string, unknown>): OperationsSearch {
  return {
    ...choiceField(input, "tab", operationsTabs),
    ...choiceField(input, "view", ["overview", "diagram", "history", "operator-history", "audit"]),
    ...textField(input, "instance"), ...textField(input, "incident"),
    ...choiceField(input, "auditType", ["tasks", "incidents"]), ...textField(input, "auditInstance"),
    ...textField(input, "filterInstance"), ...textField(input, "process"),
    ...versionField(input), ...textField(input, "source"), ...textField(input, "key"), ...textField(input, "find"), ...textField(input, "findClaimed"), ...placeField(input, "afterClaimed"), ...textField(input, "sendTo"),
  };
}

/** The router reads `4711` and `true` as a number and a truth value, but only where these are written just like the text. */
function textField<Key extends string>(input: Record<string, unknown>, key: Key): Partial<Record<Key, string>> {
  const given = input[key];
  const value = typeof given === "number" || typeof given === "boolean" ? String(given) : given;
  return typeof value === "string" && value.length > 0 && value.length <= 4096
    ? { [key]: value } as Record<Key, string> : {};
}

/** A place that no list can have written leads to the first page. */
function placeField<Key extends string>(input: Record<string, unknown>, key: Key): Partial<Record<Key, string>> {
  try {
    return { [key]: decodeListPlace(input[key]) } as Record<Key, string>;
  } catch {
    return {};
  }
}

function versionField(input: Record<string, unknown>): Readonly<{ version?: number }> {
  return typeof input.version === "number" && Number.isSafeInteger(input.version) && input.version > 0
    ? { version: input.version } : {};
}

function choiceField<Key extends string, const Value extends string>(
  input: Record<string, unknown>, key: Key, values: readonly Value[],
): Partial<Record<Key, Value>> {
  const value = input[key];
  return values.some((candidate) => candidate === value) ? { [key]: value } as Record<Key, Value> : {};
}
