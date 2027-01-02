import assert from "node:assert/strict";
import { fileURLToPath } from "node:url";
import { test } from "node:test";

import type { PublicIncident } from "@bpmn-lean/platform-contracts";
import { createElement } from "react";
import type { ComponentType } from "react";
import { renderToStaticMarkup } from "react-dom/server";
import { build } from "vite";

import type { IncidentDetailPageProps } from "../src/incident-detail-workspace.tsx";

const dependencies = ["react/jsx-runtime", "react", "@bpmn-lean/platform-contracts", "@bpmn-lean/platform-ui-kit"] as const;
const { IncidentDetailPage } = await loadPage();

const incident = incidentOf(1);

function incidentOf(generation: number): PublicIncident {
  const effectId = { processInstanceId: "process-1", elementId: "Charge", activation: 1 };
  return {
    incident: {
      id: { generation, effectId },
      effect: { id: effectId, descriptor: { protocol: "activity", operation: "charge" }, withheldInputs: 0 },
    },
    hostingInstance: { processInstanceId: "process-1", definition: { processId: "Order", version: 1 } },
    availableInteractions: [
      { kind: "retryIncident", incidentId: { generation, effectId } },
      { kind: "cancelIncidentProcess", processInstanceId: "process-1", incidentId: { generation, effectId } },
    ],
  } as unknown as PublicIncident;
}

type Notice = NonNullable<IncidentDetailPageProps["actionNotice"]>;
const notices: readonly Notice[] = ([
  "committed", "indeterminate", "rejectedCurrent", "rejectedNoLongerCurrent", "outcomeUnknown", "outcomeUnknownNoLongerCurrent", "pending", "refused", "transportFailure", "verificationUnavailable",
] as const).map((view) => ({
  message: `The action is ${view}.`,
  view,
  checking: false,
  retryable: view === "indeterminate" || view === "transportFailure",
}));
const tabs = ["overview", "diagram", "audit"] as const;
const warning = /<p[^>]* id="([^"]+)"[^>]*>This step failed again after an earlier Retry\. Another Retry calls its handler again, and anything the handler writes outside this Process can be written again\.<\/p>/u;

test("the failed element is called a step, since a Script or a decision fails as a Service Task does", () => {
  assert.match(render({}), /<dt>Step<\/dt><dd><code>Charge<\/code>/u);
  for (const tab of tabs) assert.doesNotMatch(render({ tab }), /Service Task/u);
});

test("how an action stands is told on every tab", () => {
  for (const tab of tabs) {
    for (const notice of notices) {
      assert.equal(render({ tab, actionNotice: notice }).split(notice.message).length, 2, `${tab}, ${notice.view}`);
    }
  }
});

test("an uncertain action closes the way back and can be submitted again on every tab", () => {
  for (const tab of tabs) {
    for (const notice of notices.filter(({ retryable }) => retryable)) {
      const html = render({ tab, actionNotice: notice, retainedKind: "retryIncident" });
      assert.match(html, /<button[^>]* disabled=""[^>]*>Back to incidents</u);
      assert.match(html, /<button(?![^>]* disabled=)[^>]*>Submit Retry again</u);
      assert.doesNotMatch(html, />(?:Retry|Cancel Process)<\/button>/u);
    }
  }
});

test("a repair whose outcome is unknown leaves the step's own actions open while its incident is current", () => {
  const unknown = (view: "outcomeUnknown" | "outcomeUnknownNoLongerCurrent"): string =>
    render({ actionNotice: { message: "The outcome is unknown.", view, retryable: false, checking: false } });
  assert.match(unknown("outcomeUnknown"), />Retry<\/button>/u);
  assert.doesNotMatch(unknown("outcomeUnknownNoLongerCurrent"), />(?:Retry|Cancel Process)<\/button>/u);
});

test("the old interactions are withheld while the incident is being read again", () => {
  const ended: Notice = { message: "Retry was refused.", view: "refused", retryable: false, checking: true };
  const checking = render({ actionNotice: ended });
  assert.match(checking, /<dt>Current interactions<\/dt><dd>Being checked<\/dd>/u);
  assert.doesNotMatch(checking, />(?:Retry|Cancel Process)</u);

  const current = render({ actionNotice: { ...ended, checking: false } });
  assert.doesNotMatch(current, /Being checked/u);
  assert.match(current, />Retry<\/button>[\s\S]*>Cancel Process<\/button>/u);
});

test("an incident without a Cancel leads to the page of its instance, which has one", () => {
  const onOpenInstance = () => undefined;
  const { availableInteractions: [retry] } = incident;
  const withoutCancel = render({ incident: { ...incident, availableInteractions: [retry] }, onOpenInstance });
  assert.doesNotMatch(withoutCancel, />Cancel Process<\/button>/u);
  assert.match(withoutCancel, />Open the instance to cancel it<\/button>/u);
  assert.doesNotMatch(render({ onOpenInstance }), /Open the instance/u, "one page offers one Cancel");
});

test("a repeated Retry is offered with the warning that the handler runs and may write again", () => {
  assert.doesNotMatch(render({}), warning);
  for (const generation of [2, 3]) {
    const repeated = incidentOf(generation);
    const html = render({ incident: repeated });
    const id = warning.exec(html)?.[1];
    assert.ok(id !== undefined, `generation ${generation}`);
    assert.match(html, new RegExp(`<button[^>]* aria-describedby="${id}"[^>]*>Retry</button>`, "u"));
    assert.match(html, />Cancel Process<\/button>/u);
    const checking: Notice = { message: "Retry was refused.", view: "refused", retryable: false, checking: true };
    assert.doesNotMatch(render({ incident: repeated, actionNotice: checking }), warning, "no Retry is offered");
  }
});

test("a Script's incident says why it stopped, what a Retry does and what else is left, and warns of no handler", () => {
  for (const generation of [1, 2]) {
    const of = incidentOf(generation);
    const html = render({ incident: { ...of, incident: { ...of.incident, script: true, scriptFailure: "scriptTime" } } });
    assert.match(html, /The script did not end within its time limit\. Another attempt can end differently only if the computer was overloaded\./u);
    assert.match(html, /Retry runs the same script again\. The script is given the values that its step began with, so changing a variable now does not help\. If it ends the same way, cancel the Process instance/u);
    assert.match(html, />Retry<\/button>/u);
    assert.doesNotMatch(html, /handler/u);
  }
  assert.doesNotMatch(render({}), /script/u);
});

test("a Script that stopped before its reason was kept says so, what a Retry does, and nothing of a handler", () => {
  for (const generation of [1, 2]) {
    const of = incidentOf(generation);
    const html = render({ incident: { ...of, incident: { ...of.incident, script: true, effect: { ...of.incident.effect, withheldInputs: 2 } } } });
    assert.match(html, /The script failed, and the reason is not known, because the engine did not keep it at that time\. If the script fails again after a Retry, the reason stands here\./u);
    assert.match(html, /Retry runs the same script again\./u);
    assert.doesNotMatch(html, /handler|sends the same/u);
  }
});

test("an incident says how many input values its step was given, that they are not shown, and that a Retry sends the same ones", () => {
  const given = (withheldInputs: number, more: object = {}) =>
    render({ incident: { ...incident, incident: { ...incident.incident, effect: { ...incident.incident.effect, withheldInputs }, ...more } } });
  assert.ok(given(3).includes("This step was given 3 input values. They are not shown here. Retry sends the same values again."));
  assert.ok(given(1).includes("This step was given 1 input value. It is not shown here. Retry sends the same value again."));
  assert.doesNotMatch(given(0), /input value/u);
  const script = given(3, { script: true, scriptFailure: "scriptThrew" });
  assert.match(script, /This step was given 3 input values\. They are not shown here\.<[\s\S]*Retry runs the same script again\. The script is given the values that its step began with/u);
  assert.doesNotMatch(script, /sends the same/u, "said once");
  for (const html of [given(3), script]) assert.match(html, />Retry<\/button>[\s\S]*>Cancel Process<\/button>/u);
});

test("an incident in a called process names it, says what Retry repeats and what Cancel ends, and shows no diagram of another file as its own", () => {
  const effectId = { processInstanceId: "called-1", elementId: "Charge", activation: 1 };
  const called = (more: object) => ({ ...incident, incident: { ...incident.incident, id: { generation: 1, effectId }, ...more } }) as unknown as PublicIncident;
  const calledProcess = { processId: "Payment", version: 4, sourceSha256: "a".repeat(64) };
  const page = (of: PublicIncident, tab: typeof tabs[number] = "overview") => render({ incident: of, tab }).replaceAll("<!-- -->", "");
  const note = /This step is in a called Process\. Retry repeats this step alone\. Cancelling ends the whole instance\s+of <code>Order<\/code> with every instance it called\./u;
  for (const more of [{}, { calledProcess }]) {
    const html = page(called(more));
    assert.match(html, note);
    assert.match(html, /<dt>Called Process instance<\/dt><dd><code>called-1<\/code>/u);
    assert.match(html, />Retry<\/button>[\s\S]*>Cancel Process<\/button>/u);
    assert.equal(html.includes("<dt>Called Process</dt><dd><code>Payment</code>, version 4</dd>"), "calledProcess" in more);
  }
  assert.doesNotMatch(page(incident), /called/iu);
  assert.match(page(called({ calledProcess }), "diagram"), /Looking for the file of the called process <code>Payment<\/code>, version 4…/u);
  assert.doesNotMatch(page(called({ calledProcess }), "diagram"), /The diagram of/u, "never the caller's, whatever IDs it has");
  for (const own of [called({}), incident]) assert.match(page(own, "diagram"), /The diagram of Order with Charge/u, "a process of the same file is in its diagram");
});

test("a repeated Retry whose outcome is uncertain is submitted again under the same warning on every tab", () => {
  for (const tab of tabs) {
    for (const notice of notices.filter(({ retryable }) => retryable)) {
      const again = (generation: number, retainedKind: IncidentDetailPageProps["retainedKind"]) =>
        render({ tab, actionNotice: notice, retainedKind, incident: incidentOf(generation) });
      const html = again(2, "retryIncident");
      const id = warning.exec(html)?.[1];
      assert.ok(id !== undefined, `${tab}, ${notice.view}`);
      assert.equal(html.split(`id="${id}"`).length, 2, "one warning on the page");
      assert.match(html, new RegExp(`<button[^>]* aria-describedby="${id}"[^>]*>Submit Retry again</button>`, "u"));
      assert.doesNotMatch(again(1, "retryIncident"), warning, "a first Retry");
      const cancel = again(2, "cancelIncidentProcess");
      assert.match(cancel, />Submit Cancel Process again<\/button>/u);
      assert.doesNotMatch(cancel, warning, "Cancel calls no handler");
    }
  }
});

function render(props: Partial<IncidentDetailPageProps>): string {
  const nothing = () => undefined;
  return renderToStaticMarkup(createElement(IncidentDetailPage, {
    actionNotice: null,
    api: {} as IncidentDetailPageProps["api"],
    busy: false,
    definitionApi: {} as IncidentDetailPageProps["definitionApi"],
    incident,
    onBack: nothing,
    onCancel: nothing,
    onResubmit: nothing,
    onRetry: nothing,
    onTabChange: nothing,
    retainedKind: null,
    tab: "overview",
    ...props,
  }));
}

async function loadPage(): Promise<Readonly<{ IncidentDetailPage: ComponentType<IncidentDetailPageProps> }>> {
  const built = await build({
    configFile: false,
    logLevel: "silent",
    build: {
      minify: false,
      ssr: fileURLToPath(new URL("../src/incident-detail-workspace.tsx", import.meta.url)),
      target: "esnext",
      write: false,
      rollupOptions: {
        external: (id) => dependencies.includes(id as typeof dependencies[number]) || id.includes("definition-diagram"),
      },
    },
  });
  if (Array.isArray(built) || !("output" in built)) throw new Error("Unexpected incident page build result.");
  const chunk = built.output.find((entry) => entry.type === "chunk");
  if (chunk === undefined) throw new Error("The incident page test bundle is missing.");
  let runnable = chunk.code.replace(
    /import \{ DefinitionDiagram \} from ['"][^'"]+['"];/u,
    "const DefinitionDiagram = ({ definition, highlight }) => `The diagram of ${definition.processId} with ${highlight.elementId}`;",
  );
  for (const dependency of dependencies) {
    for (const quote of ["'", '"']) {
      runnable = runnable.replaceAll(`${quote}${dependency}${quote}`, JSON.stringify(import.meta.resolve(dependency)));
    }
  }
  return await import(`data:text/javascript;base64,${Buffer.from(runnable).toString("base64")}`);
}
