/**
 * Every button either holds its press to `takesClick` or stands below with what it does, so that a new one decides which it is.
 *
 * The list names what may do without the rule and not what needs it: a button's call reaches the platform through properties and
 * hooks of other files, which a reading of the sources cannot follow, so a list of the final actions would not see a new one.
 * Not seen: an action that no button, link or question sends, such as one of a switch.
 */
import assert from "node:assert/strict";
import { readdir, readFile } from "node:fs/promises";
import { test } from "node:test";
import { fileURLToPath } from "node:url";

import { parseAst, transformWithEsbuild } from "vite";

/** Components that hand a click on to the place that holds it to the rule, by the property that carries it. */
const heldByTheOneWhoPasses: Readonly<Record<string, string>> = { DefinitionScheduleItem: "onCancel" };

/** What a button is called and what its press does, as the compiler writes both. */
const withoutTheRule: readonly string[] = [
  // It reads again or further, searches, or saves a file.
  "Button Apply audit filters > submits",
  "Button Apply filters > submits",
  "Button Clear search > () => { setTyped(\"\"); send(void 0); field.current?.focus(); }",
  "Button Download diagrammed BPMN > () => { try { downloadDefinitionPresentation(presentation); setDownloadError(null); } catch (error) { setDownloadError(errorMessage(error)); } }",
  "Button Download execution history > download.start",
  "Button isOperatorAuditWhole(shown.value) ? \"Download operator audit\" : \"Download incomplete operator audit\" > () => { downloadOperatorAudit(shown); }",
  "Button Later occurrences > () => { onLater(page.laterFrom ?? \"\"); }",
  "Button Load more processes > () => { void further.load(); }",
  "Button Look for the file again > onReadAgain",
  "Button Next audit page > loadNext",
  "Button Next occurrences > onFirst",
  "Button Read again > onReadAgain",
  "Button Read decision tables again > () => setAttempt((count) => count + 1)",
  "Button Read notices again > readAgain",
  "Button Read the calls again > () => { void load(); }",
  "Button Read the task again > onReadAgain",
  "Button Refresh > readNow",
  "Button Refresh history > () => setRevision((value) => value + 1)",
  "Button Refresh timers > onReload",
  "Button Retry > readNow",
  "Button Retry incident detail > onRetry",
  "Button Retry process list > () => { definitions.readNow(); }",
  "Button Retry process versions > () => { versions.readNow(); }",
  "Button Search > submits",
  "Button [ \"Load \", family, \" actions again\" ] > () => { void load(loaded && cursor !== null ? cursor : void 0, true); }",
  "Button [ \"Load more \", family, \" actions\" ] > () => { void load(cursor, true); }",
  "Button busy === \"list\" ? \"Refreshing\\u2026\" : \"Refresh schedules\" > () => { void refreshList(); }",
  "Button busy === \"load\" ? \"Loading\\u2026\" : \"Refresh capabilities\" > () => { void refreshCapabilities(); }",
  "Button busy === \"more\" ? \"Loading\\u2026\" : \"Load more\" > () => { void loadMore(); }",
  "Button busy === \"refresh\" ? \"Refreshing\\u2026\" : \"Refresh publication\" > () => { void refresh(); }",
  "Button busy === \"search\" ? \"Searching\\u2026\" : \"Search\" > submits",
  "Button older === \"reading\" ? \"Loading\\u2026\" : \"Load more\" > loadOlder",
  "Button working ? \"Working\\u2026\" : \"Refresh\" > onRefresh",
  // It goes elsewhere, or shows something else on the same page.
  "Button Add BPMN definition > () => setDeployOpen(true)",
  "Button Back to Process instances > backToCollection",
  "Button Back to Process instances > onBack",
  "Button Back to definitions > onBack",
  "Button Back to incidents > backToCollection",
  "Button Back to incidents > onBack",
  "Button Back to showcase catalog > () => setSelected(null)",
  "Button Back to showcase catalog > () => { returnModelId.current = selected.id; setSelected(null); setError([]); }",
  "Button Cancel > () => setDeployOpen(false)",
  "Button Collapse all areas > () => setExpandedAreas(/* @__PURE__ */ new Set())",
  "Button Collapse all families > () => setExpandedFamilies(/* @__PURE__ */ new Set())",
  "Button Duration > () => { selectMode(FlowNodeMetricMode.Duration); }",
  "Button Expand all areas > () => setExpandedAreas(new Set(areas.keys()))",
  "Button Expand all families > () => setExpandedFamilies(new Set(families.keys()))",
  "Button Explore > () => { setSelected(model); setError([]); }",
  "Button Explore process showcases > () => { listed.stopReading(); setShowCatalog(true); }",
  "Button Frequency > () => { selectMode(FlowNodeMetricMode.Frequency); }",
  "Button Open instance > () => { openInstance(processInstanceId); }",
  "Button Open the instance to cancel it > onOpenInstance",
  "Button View details > (event) => { const row = event.target; if (row instanceof HTMLButtonElement) onOpen(instance, row); }",
  "Button View execution history > () => selectTab(\"history\")",
  "Button View instance in Operations > () => onOpenInstance(result.instance, !result.contentCompared)",
  "Button View instance in Operations > () => { onOpenInstance({ ...target, definition: publication.definition }, false); }",
  "Button [ key === shownKey ? \"Hide\" : \"Show\", \" the diagram of \", called.processId, \", version \", called.version ] > () => { setMissing([]); setShownKey(key === shownKey ? null : key); }",
  "Button presentation.backLabel > onBack",
  "Button processInstanceId > () => { openInstance(processInstanceId); }",
  "Button ← Back to tasks > onBack",
  "a (elements) > (event) => { if (event.button !== 0 || event.ctrlKey || event.metaKey || event.shiftKey || event.altKey) return; event.preventDefault(); onHome(); }",
  "a label > (event) => { if (event.button !== 0 || event.ctrlKey || event.metaKey || event.shiftKey || event.altKey) return; event.preventDefault(); onNavigate(id); }",
  // It changes what is entered or chosen, which a button that holds the rule sends.
  "Button Add input > () => { const id = nextInputId.current++; setInputs((rows) => [...rows, { id, name: \"\", value: \"\" }]); }",
  "Button New command > beginNewCommand",
  "Button choice.late.length === 1 ? \"Take in this Process instance\" : `Take in these ${instances(choice.late.length)}` > choice.takeInLate",
  "Button label > () => onChange(value)",
  "Button offer > () => { toggle(processInstanceId); }",
  "Button storedText !== nothing && isShort(storedText) ? `Keep ${storedText}` : keepStored > onKeep",
  // It sends the same request again under the same identity, so nothing happens twice.
  "Button Ask again > resubmit",
  "Button Retry completion > onRetry",
  "Button retainedIncidentActionLabel(\"cancelInstance\") > resubmit",
  "Button retainedIncidentActionLabel(\"releaseHeldStep\") > releases.resubmit",
  "Button retainedIncidentActionLabel(retainedKind) > onResubmit",
  // Held otherwise: a schedule is created once for each press, a deployment needs a file chosen first, and the panel of the
  // planned starts holds their two buttons where it passes `onCancel`, which is checked.
  "Button Cancel > onCancel",
  "Button Deploy definition > submits",
  "Button Remove from the list > onCancel",
  "Button busy === \"create\" ? \"Creating\\u2026\" : \"Create schedule\" > submits",
];

type Node = Readonly<{ type: string; start: number; end: number; name?: string; value?: unknown; callee?: Node; arguments?: readonly Node[]; properties?: readonly Node[]; key?: Node }>;

function visit(node: unknown, found: (node: Node) => void): void {
  if (Array.isArray(node)) for (const child of node) visit(child, found);
  else if (typeof node === "object" && node !== null) {
    if (typeof (node as Node).type === "string") found(node as Node);
    for (const child of Object.values(node)) visit(child, found);
  }
}

/** The presses of one source file that do not go through the rule. */
async function pressesWithoutTheRule(file: string, source: string): Promise<readonly string[]> {
  const { code } = await transformWithEsbuild(source, file, { loader: "tsx", jsx: "automatic" });
  const written = (node: Node): string => node.type === "Literal" ? String(node.value) : code.slice(node.start, node.end).replace(/\s+/gu, " ");
  const presses: string[] = [];
  visit(parseAst(code), (node) => {
    if (node.type !== "CallExpression" || !["jsx", "jsxs", "createElement"].includes(node.callee?.name ?? "")) return;
    const [element, given] = node.arguments ?? [];
    if (element === undefined || given?.type !== "ObjectExpression") return;
    const tag = written(element);
    const properties = new Map((given.properties ?? []).flatMap((property) => property.type === "Property"
      ? [[String(property.key!.name ?? property.key!.value), property.value as Node] as const] : []));
    const question = tag === "ConfirmationDialog" ? "onConfirm" : heldByTheOneWhoPasses[tag];
    const type = properties.get("type");
    const sends = question !== undefined ? [question]
      : ["onPress", "onClick"].filter((name) => properties.has(name));
    const isSubmit = type !== undefined && written(type) === "submit";
    if (sends.length === 0 && !isSubmit) return;
    const handlers = sends.map((name) => written(properties.get(name)!));
    if (handlers.some((handler) => handler === "submitIfTaken" || handler.includes("takesClick("))) return;
    const label = properties.get(tag === "ConfirmationDialog" ? "confirmLabel" : "children");
    const called = label === undefined ? "" : written(label);
    presses.push(`${tag} ${called.includes("jsx") ? "(elements)" : called} > ${isSubmit ? "submits " : ""}${handlers.join(" ")}`.trimEnd());
  });
  return presses;
}

test("every button holds its press to the click rule, or is listed as one that may do without it", async () => {
  const sources = fileURLToPath(new URL("../src/", import.meta.url));
  const found: string[] = [];
  for (const file of (await readdir(sources, { recursive: true })).filter((name) => name.endsWith(".tsx"))) {
    found.push(...await pressesWithoutTheRule(file, await readFile(`${sources}/${file}`, "utf8")));
  }
  assert.deepEqual([...new Set(found)].sort(), [...withoutTheRule].sort());
});
