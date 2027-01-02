import assert from "node:assert/strict";
import { fileURLToPath } from "node:url";
import { test } from "node:test";

import { UnsupportedTaskReason } from "@bpmn-lean/platform-contracts";
import type { DefinitionCallsResponse, DefinitionDecisionFilesResponse, DefinitionDeployResult, DefinitionNoticesResponse, DeployedDefinitionVersion, DeploymentNotice, LostDefinitionVersionsResponse, PublicCallerInForce, PublicTimerStart, StatedHistoryDays, VersionHistoryDays } from "@bpmn-lean/platform-contracts";
import { RouterContextProvider, createMemoryHistory, createRootRoute, createRouter } from "@tanstack/react-router";
import { Children, createElement, isValidElement } from "react";
import type { ComponentType, ReactElement, ReactNode } from "react";
import { renderToStaticMarkup } from "react-dom/server";
import type { DefinitionApiClient, DefinitionDeploymentInput } from "../src/definitions-api.ts";
import type { FurtherCallers } from "../src/definition-calls.tsx";
import type { DefinitionWorkspaceProps, VersionNoticesReading, VersionReading } from "../src/definition-workspace.tsx";
import type { EndedInstancesProps } from "../src/ended-instances.tsx";
import { pageOf, settled, visibleBrowser } from "./hook-page.ts";
import { clickButton } from "./shared-button.ts";
import { build } from "vite";

const dependencies = ["react/jsx-runtime", "react", "@bpmn-lean/platform-ui-kit", "@bpmn-lean/platform-contracts", "@tanstack/react-query", "@tanstack/react-router"] as const;

async function bundled(source: string): Promise<unknown> {
  const built = await build({
    configFile: false, logLevel: "silent",
    build: {
      minify: false, write: false, target: "esnext",
      ssr: fileURLToPath(new URL(source, import.meta.url)),
      rollupOptions: { external: (id) => dependencies.includes(id as typeof dependencies[number]) },
    },
  });
  if (Array.isArray(built) || !("output" in built)) throw new Error("Unexpected definition workspace test bundle.");
  const chunk = built.output.find((entry) => entry.type === "chunk" && entry.isEntry);
  if (chunk === undefined || chunk.type !== "chunk") throw new Error("Definition workspace test bundle is missing.");
  let runnable = chunk.code;
  for (const dependency of dependencies) {
    runnable = runnable.replaceAll(`'${dependency}'`, JSON.stringify(import.meta.resolve(dependency)));
    runnable = runnable.replaceAll(`"${dependency}"`, JSON.stringify(import.meta.resolve(dependency)));
  }
  return await import(`data:text/javascript;base64,${Buffer.from(runnable).toString("base64")}`);
}

const module = await bundled("../src/deferred-definition-workspace.tsx") as Readonly<{
  readDefinitionDeploymentInput: (form: FormData) => Promise<DefinitionDeploymentInput>;
}>;
type DecisionFileApi = Pick<DefinitionApiClient, "getDecisionFile">;
type DecisionFileShown = Readonly<{ api: DecisionFileApi; processId: string; version: number; file: DefinitionDecisionFilesResponse["files"][number] }>;
const { DecisionFileDownload, DecisionFileList } = await bundled("../src/definition-decision-files.tsx") as Readonly<{
  DecisionFileDownload: (shown: DecisionFileShown) => ReactElement;
  DecisionFileList: ComponentType<Readonly<{ api: DecisionFileApi; answer: DefinitionDecisionFilesResponse }>>;
}>;
const { CallsOfVersion, useCallsOfVersion, useFurtherCallers } = await bundled("../src/definition-calls.tsx") as Readonly<{
  useFurtherCallers: (api: Pick<DefinitionApiClient, "getCallers">, definition: DeployedDefinitionVersion, first: DefinitionCallsResponse["callersInForce"]) => FurtherCallers;
  useCallsOfVersion: (api: Pick<DefinitionApiClient, "getCalls">, definition: DeployedDefinitionVersion) => Readonly<{ view: DefinitionCallsResponse | "unknown" | null }>;
  CallsOfVersion: ComponentType<Readonly<{ answer: DefinitionCallsResponse; again: null; further: FurtherCallers }>>;
}>;
const { LostVersions } = await bundled("../src/lost-versions.tsx") as Readonly<{
  LostVersions: ComponentType<Readonly<{ lost: LostDefinitionVersionsResponse; disabled: boolean }>>;
}>;
const { EndedInstances } = await bundled("../src/ended-instances.tsx") as Readonly<{ EndedInstances: ComponentType<EndedInstancesProps> }>;
const { DefinitionWorkspace, NoticesOfVersion, NoticesReading, TimerStartChoice, useVersionNotices } = await bundled("../src/definition-workspace.tsx") as Readonly<{
  DefinitionWorkspace: ComponentType<DefinitionWorkspaceProps>;
  NoticesOfVersion: ComponentType<Readonly<{ answer: DefinitionNoticesResponse }>>;
  NoticesReading: ComponentType<VersionNoticesReading>;
  useVersionNotices: (asked: Readonly<{ api: Pick<DefinitionApiClient, "getNotices">; definition: DeployedDefinitionVersion; deployment: DefinitionDeployResult | null }>) => VersionReading;
  TimerStartChoice: ComponentType<Readonly<{ disabled: boolean }>>;
}>;

function deploymentForm(): FormData {
  const form = new FormData();
  form.set("source", new File(["<definitions/>"], "literal.bpmn"));
  form.set("semanticProfile", "literal-profile");
  form.set("sourceOverlay", new File([], ""));
  form.set("sourceOverlayId", "");
  form.set("sourceOverlaySha256", "");
  return form;
}

test("keeps omitted overlay deployment exact and captures metadata before reading files", async () => {
  const form = deploymentForm();
  const pending = module.readDefinitionDeploymentInput(form);
  form.set("semanticProfile", "later-profile");
  assert.deepEqual(await pending, {
    bytes: new TextEncoder().encode("<definitions/>"), sourceId: "literal.bpmn", semanticProfile: "literal-profile",
  });
});

test("takes the chosen DMN files with their names, and none where none is chosen", async () => {
  const form = deploymentForm();
  form.set("decisionFiles", new File([], ""));
  assert.equal("decisionFiles" in await module.readDefinitionDeploymentInput(form), false);
  form.delete("decisionFiles");
  form.append("decisionFiles", new File(["<b/>"], "b.dmn"));
  form.append("decisionFiles", new File(["<a/>"], "a.dmn"));
  const encoder = new TextEncoder();
  assert.deepEqual((await module.readDefinitionDeploymentInput(form)).decisionFiles, [
    { name: "b.dmn", bytes: encoder.encode("<b/>") }, { name: "a.dmn", bytes: encoder.encode("<a/>") },
  ]);
  form.append("decisionFiles", new File([], "empty.dmn"));
  await assert.rejects(module.readDefinitionDeploymentInput(form), /nonempty DMN files/u);
});

test("reads the choice for the timer only where one was made, and refuses another word", async () => {
  const form = deploymentForm();
  form.set("timerStart", "");
  assert.equal("timerStart" in await module.readDefinitionDeploymentInput(form), false);
  form.set("timerStart", "held");
  assert.equal((await module.readDefinitionDeploymentInput(form)).timerStart, "held");
  form.set("timerStart", "paused");
  await assert.rejects(module.readDefinitionDeploymentInput(form), TypeError);
});

test("the deployment form says beside the choice for the timer what no choice means", () => {
  const html = renderToStaticMarkup(createElement(TimerStartChoice, { disabled: false }));
  assert.match(html, /<select name="timerStart" aria-describedby="([^"]+)">.*<option value="" selected="">Same as the version before<\/option>.*<p id="\1"[^>]*>A held timer stays held\. [^<]* An active timer whose date has passed starts one instance at once\.<\/p>/su);
});

test("reads exact overlay bytes and literal identity without parsing or calculating them", async () => {
  const form = deploymentForm();
  const bytes = new TextEncoder().encode('{ "id": "another-id" }\n');
  form.set("sourceOverlay", new File([bytes], "ignored-name.json"));
  form.set("sourceOverlayId", " literal 🚀 ");
  form.set("sourceOverlaySha256", "a".repeat(64));
  const pending = module.readDefinitionDeploymentInput(form);
  form.set("sourceOverlayId", "later-id");
  assert.deepEqual((await pending).sourceOverlay, { id: " literal 🚀 ", sha256: "a".repeat(64), bytes });
});

test("refuses partial triples, empty selected overlays, malformed identities and excessive files", async () => {
  const mutations = [
    (form: FormData) => form.set("sourceOverlayId", "alone"),
    (form: FormData) => form.set("sourceOverlay", new File(["{}"], "overlay.json")),
    (form: FormData) => form.set("sourceOverlay", new File([], "empty.json")),
    (form: FormData) => form.set("sourceOverlayId", new File(["identity"], "identity.txt")),
    (form: FormData) => form.set("sourceOverlayId", "🚀".repeat(257)),
    (form: FormData) => form.set("sourceOverlaySha256", "A".repeat(64)),
    (form: FormData) => form.set("sourceOverlay", new File([new Uint8Array(65_537)], "large.json")),
  ];
  for (const [index, mutate] of mutations.entries()) {
    const form = deploymentForm();
    if (index >= 2) {
      form.set("sourceOverlay", new File(["{}"], "overlay.json"));
      form.set("sourceOverlayId", "literal");
      form.set("sourceOverlaySha256", "a".repeat(64));
    }
    mutate(form);
    await assert.rejects(module.readDefinitionDeploymentInput(form), TypeError);
  }
});

const review: DeployedDefinitionVersion = {
  processId: "Process_Review", version: 3, semanticProfile: "literal-profile", sourceOverlay: null,
  source: {
    kind: "bpmnSource", id: "review.bpmn", sha256: "a".repeat(64), byteLength: 1,
    declaredEncoding: null, decodedAs: "UTF-8",
  },
  startCapabilities: { messageStarts: [], timerStarts: [] },
};

test("processes and versions that are missing because the platform cannot read their record are counted on the page", () => {
  const html = workspaceAfter(null, { unnamedDefinitions: 1, unnamedVersions: 2 }).replaceAll("<!-- -->", "");
  assert.match(html, /1 process is missing here, because the platform cannot read its record\. Tell whoever runs the platform: the log of the platform server names what is missing\./u);
  assert.match(html, /2 versions of this process are missing here, because the platform cannot read their records\. Tell whoever runs the platform/u);
  assert.doesNotMatch(workspaceAfter(null).replaceAll("<!-- -->", ""), /missing here/u);
});

test("only a member of the operations group is offered a deployment, everybody else reads who can do it, and nobody anything before it is known", () => {
  const shown = (isOperator: boolean | null) => workspaceAfter(null, { operator: { isOperator, askAgain: () => undefined } }).replaceAll("<!-- -->", "");
  const button = /<button[^>]*>Add BPMN definition<\/button>/u;
  assert.match(shown(true), button);
  assert.match(shown(true), /Select or deploy a definition to inspect it\./u);
  assert.doesNotMatch(shown(true), /operations group/u);
  const others = shown(false);
  assert.doesNotMatch(others, button);
  assert.match(others, /<p>Only members of the operations group can deploy a process model\. Ask one of them, or ask whoever runs the platform to add you to the group\. You can start the processes that are deployed\.<\/p>/u);
  assert.match(others, /<p>Select a definition to inspect it\.<\/p>/u);
  assert.match(shown(null), /<p>Checking whether you can deploy a process model…<\/p>/u);
  assert.doesNotMatch(shown(null), button);
});

test("a deployment dialog asks again who the person is as it opens, and stays with what was chosen while it refuses to send", async (t) => {
  let asked = 0;
  let isOperator = true;
  const sent: string[] = [];
  const unused = {} as never;
  const page = pageOf(() => (DefinitionWorkspace as unknown as (props: DefinitionWorkspaceProps) => ReactElement)({
    api: unused, correlatedMessageApi: unused, messageStartPublicationApi: unused, scheduleApi: unused,
    operator: { isOperator, askAgain: () => { asked += 1; } },
    definitions: [], versions: [], pendingVersions: [], selected: null, deployment: null, timerChoice: null, error: null, loading: false, notReadSinceMs: null, oldSinceMs: null,
    onDeploy: async () => { sent.push("model"); return false; }, onOpenDefinition: async () => undefined, onSelectVersion: () => undefined,
  }));
  t.after(() => { page.leave(); });
  type Shown = Readonly<{ children?: ReactNode; title?: string; isOpen?: boolean; type?: string; role?: string; isDisabled?: boolean; onSubmit?: (event: object) => void }>;
  const elementsOf = (node: ReactNode): readonly Shown[] => Children.toArray(node).flatMap((child) => isValidElement<Shown>(child) ? [child.props, ...elementsOf(child.props.children)] : []);
  const dialog = () => elementsOf(page.result).find(({ title }) => title === "Add BPMN definition")!;
  const state = () => {
    const inside = elementsOf(dialog().children);
    return [dialog().isOpen, inside.find(({ type }) => type === "submit")!.isDisabled, inside.some(({ role }) => role === "alert")];
  };
  const submit = async () => {
    elementsOf(dialog().children).find(({ onSubmit }) => onSubmit !== undefined)!.onSubmit!({ preventDefault: () => undefined });
    await page.settle();
  };
  assert.equal(asked, 0);
  clickButton(elementsOf(page.result).find(({ children }) => children === "Add BPMN definition")!, { detail: 1 });
  await page.settle();
  assert.deepEqual([asked, state()], [1, [true, false, false]]);
  isOperator = false;
  page.draw();
  await submit();
  assert.deepEqual([state(), sent], [[true, true, true], []]);
  isOperator = true;
  page.draw();
  await submit();
  assert.deepEqual([state(), sent], [[true, false, false], ["model"]]);
});

/** The workspace with no definition selected, as it first shows the answer to a deployment. */
function deployedWorkspace(notices: readonly DeploymentNotice[], historyDays: StatedHistoryDays = { kind: "none" }): string {
  return workspaceAfter({
    status: "deployed",
    definition: review,
    notices,
    historyDays,
    timerStart: null,
  });
}

function workspaceAfter(deployment: unknown, over: object = {}): string {
  const unused = {} as never;
  const router = createRouter({ routeTree: createRootRoute(), history: createMemoryHistory() });
  const workspace = createElement(DefinitionWorkspace, {
    api: unused, operator: { isOperator: true, askAgain: () => undefined }, correlatedMessageApi: unused, messageStartPublicationApi: unused, scheduleApi: unused,
    definitions: [], versions: [], pendingVersions: [], selected: null, error: null, loading: false, notReadSinceMs: null, oldSinceMs: null,
    onDeploy: async () => false, onOpenDefinition: async () => undefined, onSelectVersion: () => undefined,
    deployment, ...over,
  } as never);
  return renderToStaticMarkup(createElement(RouterContextProvider, { router, children: workspace }));
}

test("lists a deployment's notices as sentences, not as an error", () => {
  const html = deployedWorkspace([
    { code: "reader.dataArrowIgnored", element: "Task_Review", detail: "DataObjectReference_1" },
    { code: "reader.inputArrowIgnored", element: "Task_Charge", detail: "DataObjectReference_2" },
    { code: "reader.outputArrowIgnored", element: "Task_Review", detail: "DataObjectReference_3" },
    { code: "reader.futureNotice", element: "Task_Approve", detail: "Flow_9" },
    { code: "reader.valueListIgnored", element: "Task_Rate", detail: "Input_1" },
  ]);

  assert.match(html, /Admitted and deployed/u);
  const labelled = /<p id="([^"]+)"><strong>5 notices about this model<\/strong><\/p><ul aria-labelledby="([^"]+)">/u.exec(html);
  assert.ok(labelled !== null && labelled[1] === labelled[2], "the list is named by its visible heading");
  assert.equal(html.match(/<li>/gu)?.length, 5);
  assert.match(html, /<li>Task <code>Task_Review<\/code>: the data arrow drawn from <code>DataObjectReference_1<\/code> is ignored, by CIB Seven and by this engine: the arrow itself passes nothing to the task and does not make it wait\. If the task is in a loop, keep the arrow, because removing it can change when the loop ends\.<\/li>/u);
  assert.match(html, /<li>Step <code>Task_Charge<\/code>: the data arrow drawn from <code>DataObjectReference_2<\/code> is ignored, by CIB Seven and by this engine: the arrow itself passes nothing to the step and does not make it wait\.<\/li>/u);
  assert.match(html, /<li>Step <code>Task_Review<\/code>: the data arrow drawn to <code>DataObjectReference_3<\/code> is ignored, by CIB Seven and by this engine: the arrow writes nothing to this data\.<\/li>/u);
  assert.match(html, /<li>Task <code>Task_Rate<\/code>: its decision has a list of allowed values, first at <code>Input_1<\/code>\. The list is not checked/u);
  // A code this page does not know is shown with what it names, never dropped and never a crash.
  assert.match(html, /<li>Element <code>Task_Approve<\/code>:[^<]*<code>reader\.futureNotice<\/code>[^<]*<code>Flow_9<\/code>/u);
  assert.doesNotMatch(html, /role="alert"|Not deployed|rejected/u);
});

test("what a deployment did to a lost version is said before the notices about the model, and not counted as one", () => {
  const html = deployedWorkspace([
    { code: "platform.lostVersionReplaced", element: "Order", detail: "3" }, { code: "reader.valueListIgnored", element: "Task_Rate", detail: "Input_1" },
    { code: "platform.deploymentUnreadable", element: "Order", detail: "7 and 9" },
  ]);
  assert.match(html, /<p>Version 3 of Order, which this platform does not have, was the last readable one and is replaced by this one\. What it had scheduled has ended[^<]*<\/p><p>The engine has deployments whose process and version nobody can read\. Its own numbers for them: 7 and 9\.[^<]*<\/p><p id="[^"]+"><strong>1 notice about this model/u);
  const back = deployedWorkspace([{ code: "platform.versionRestoredNotCurrent", element: "Order", detail: "3" }]);
  assert.match(back, /<p>The version has come back under its number\. It is not the current one: the engine has a later one of Order, version 3\.<\/p>/u);
  assert.doesNotMatch(back, /about this model/u);
  const restored = { code: "platform.versionRestored", element: "Order", detail: "3" };
  assert.match(deployedWorkspace([restored]), /had this file as version 3 of Order, which this platform had lost\. It has come back under that number\. The engine had it as the current version\.<\/p>/u);
  assert.match(deployedWorkspace([restored, { code: "platform.deploymentUnreadable", element: "Order", detail: "7" }]), /come back under that number\.<\/p>/u, "an unreadable one can be the current one");
  assert.match(deployedWorkspace([{ ...restored, code: "platform.lostVersionReplaced" }]), /was the current one and is replaced/u);
});

test("a deployment near the engine's limit says how many it has taken, beside the notices about the model", () => {
  const html = deployedWorkspace([{ code: "platform.engineDeploymentsRunningOut", element: "Order", detail: "3277 of 4096" }]);
  assert.match(html, /<p>The engine has taken 3277 of 4096 deployments that it can ever take\. After the last one it refuses every new version[^<]*<\/p>/u);
  assert.doesNotMatch(html, /about this model/u);
});

test("a Message start that needs content is told with its Start Event and the words of the platform", () => {
  const html = deployedWorkspace([{ code: "platform.messageStartNeedsContent", element: "Start_Shop", detail: "it stores what its Message brings." }]);
  assert.match(html, /<li>Start Event <code>Start_Shop<\/code>: it stores what its Message brings\.<\/li>/u);
});

test("a task without a group is told with who can do it and how others can", () => {
  const html = deployedWorkspace([{ code: "platform.taskWithoutGroup", element: "Review", detail: "candidateGroups" }]);
  assert.match(html, /<li>Task <code>Review<\/code>: the model names no group for it, so only members of the operations group see it in Tasks, where they can claim and complete it\. Name one candidate group for the people who are to do it[^<]*<\/li>/u);
});

test("a task for one person without a group is told with who sees it, and who does it when that person cannot", () => {
  const html = deployedWorkspace([{ code: "platform.taskWithoutGroup", element: "Review", detail: "assignee" }]);
  assert.match(html, /<li>Task <code>Review<\/code>: it is for one person, and the model names no group beside them\. Nobody else sees it in Tasks\. [^<]*an operator has to free it under Claimed tasks, and then only members of the operations group can claim it\.[^<]*<\/li>/u);
});

test("a task for one person beside a group is told with when that group sees it", () => {
  const html = deployedWorkspace([{ code: "platform.taskForOnePerson", element: "Review", detail: "candidateGroups" }]);
  assert.match(html, /<li>Task <code>Review<\/code>: it is for one person first\. Its candidate group sees nothing of it in Tasks until that person releases it or an operator frees it under Claimed tasks\. Where an expression names nobody, the group sees it from the beginning\.[^<]*<\/li>/u);
});

test("a task that has a group and cannot be claimed all the same is told with the reason, and with every condition for a claim", () => {
  for (const reason of Object.values(UnsupportedTaskReason)) {
    const always = deployedWorkspace([{ code: "platform.taskNotClaimable", element: "Review", detail: reason }]);
    assert.match(always, /<li>Task <code>Review<\/code>: [^<]+, so nobody can claim it in Tasks\. [^<]*it needs one candidate group or one person as its assignee, no candidate users/u);
    assert.doesNotMatch(always, /no group is named|undefined|its \w+ is not supported/u);
  }
  assert.match(deployedWorkspace([{ code: "platform.taskPerhapsNotClaimable", element: "Review", detail: "candidateUsers" }]),
    /it names candidate users if an expression says so as the task opens, and then nobody can claim it in Tasks\./u);
});

test("an entry that something of its task writes over is told with the task and the words of the platform", () => {
  const detail = "what is entered for amount is lost, because an output parameter of the task writes Total after it.";
  assert.match(deployedWorkspace([{ code: "platform.entryNotKept", element: "Review", detail }]), /<li>Task <code>Review<\/code>: what is entered for amount is lost, [^<]* after it\.<\/li>/u);
  assert.match(deployedWorkspace([{ code: "platform.entryNotDeclared", element: "Review", detail: "its output parameter for Far reads Other." }]), /<li>Task <code>Review<\/code>: its output parameter for Far reads Other\.<\/li>/u);
});

test("a retry cycle at a Manual Task is told with what holds instead and where a cycle works", () => {
  assert.match(deployedWorkspace([{ code: "reader.retryCycleIgnored", element: "Prepare", detail: "R1/PT1M" }]),
    /<li>Manual Task <code>Prepare<\/code>: its retry cycle <code>R1\/PT1M<\/code> is ignored, by CIB Seven and by this engine\. [^<]*three times[^<]*<\/li>/u);
});

test("a retry cycle at a step that is not asynchronous is told with what holds instead and what makes it count", () => {
  assert.match(deployedWorkspace([{ code: "reader.retryCycleNotAsynchronous", element: "Pay", detail: "R5/PT10M" }]),
    /<li>Step <code>Pay<\/code>: the retry cycle <code>R5\/PT10M<\/code> is ignored, by CIB Seven and by this engine[^<]*three times[^<]*<code>camunda:asyncBefore=&quot;true&quot;<\/code>[^<]*<\/li>/u);
});

test("a retry cycle at a Sub-Process or Call Activity is told with where it counts, and never with a mark that would not help", () => {
  const html = deployedWorkspace([{ code: "reader.retryCycleNotInside", element: "Billing", detail: "R5/PT10M" }]);
  assert.match(html, /<li>Step <code>Billing<\/code>: the retry cycle <code>R5\/PT10M<\/code> is ignored, by CIB Seven and by this engine\. It does not count for the steps inside or in the called Process\. Write it at each of those steps that may fail, together with <code>camunda:asyncBefore=&quot;true&quot;<\/code>\.<\/li>/u);
  assert.doesNotMatch(html, /three times/u);
});

test("a retry cycle that counts for a Sub-Process's own job alone is told with what CIB Seven does and where to write it", () => {
  assert.match(deployedWorkspace([{ code: "reader.retryCycleOwnJobOnly", element: "Billing", detail: "R5/PT10M" }]),
    /<li>Step <code>Billing<\/code>: the retry cycle <code>R5\/PT10M<\/code> counts here only for entering or leaving the step, not for work inside it or in the called Process\. In CIB Seven it also counts for a step inside that runs before the next wait and before the next asynchronous continuation, if the outer step has an asynchronous start\. Write the cycle at each of those steps that may fail as well, together with <code>camunda:asyncBefore=&quot;true&quot;<\/code>\.<\/li>/u);
});

test("a start at which the model's variable for the starter stays empty is told with why and with two ways to keep the name", () => {
  assert.match(deployedWorkspace([{ code: "engine.starterNotGiven", element: "Begin", detail: "starter" }]),
    /<li>Start Event <code>Begin<\/code>: an instance begun here does not know who started it, and <code>starter<\/code> stays empty\. The process has an Event Sub-Process that begins on a condition without interrupting, and the name could begin it twice\. Name the one variable the condition is about with <code>camunda:variableName<\/code>; this helps unless that is <code>starter<\/code> itself\. Or mark the start Event <code>camunda:asyncBefore=&quot;true&quot;<\/code>\. That keeps the name too, but no start value begins such an Event Sub-Process once more then, and the start is answered before the first step has run\.<\/li>/u);
});

test("a list that no repetition fills is told with what is stored instead, how to keep all, and the step that names it", () => {
  const html = deployedWorkspace([
    { code: "reader.outputCollectionIgnored", element: "Review", detail: "Results" }, { code: "reader.ignoredCollectionNamed", element: "Report", detail: "Results" },
  ]);
  assert.match(html, /<li>Step <code>Review<\/code> is repeated and names the list <code>Results<\/code> for its results\. That list is not filled, by CIB Seven or by this engine\. Values that the repetitions store under one shared name replace each other, so only the last one stays\. To keep them all, repeat a Sub-Process and put the step into it, not repeated itself\. Give the step an input parameter for its result, such as <code>one<\/code>, and an output parameter that adds the result to a text that is there before the loop, such as <code>\$\{all\.concat\(one\)\}<\/code>\. All results together can have 8,192 plain letters\. Nothing limits a single result, so a long one can leave no room for the others: use this for short answers\.<\/li>/u);
  // The step may be the one that fills the list, which the notice cannot tell.
  assert.match(html, /<li>Step <code>Report<\/code> names the list <code>Results<\/code>, which the repeated step does not fill\. If <code>Report<\/code> reads the list and nothing else fills it, it finds none: it can then wait without end, fail, or go on without it\.<\/li>/u);
});

test("a version that the engine keeps as it read it earlier says that its notices may not hold and what to do before a new start", () => {
  const shown = (notices: DefinitionNoticesResponse["notices"], over: Partial<DefinitionNoticesResponse> = { isRegisteredOtherwise: true }): string =>
    renderToStaticMarkup(createElement(NoticesOfVersion, { answer: { processId: "Order", version: 3, notices, historyDays: { kind: "none" }, ...over } })).replaceAll("<!-- -->", "");
  const cycle = [{ code: "reader.retryCycleIgnored", element: "Prepare", detail: "R1/PT1M" }];
  assert.match(shown(cycle), /still follow the earlier reading, so what the notices say may not hold for them\. You cannot start this version here any more: deploy the file again and start the new version\.[\s\S]*its retry cycle/u);
  assert.match(shown([]), /still follow the earlier reading\. You cannot start/u);
  assert.doesNotMatch(shown(cycle, {}), /earlier reading/u);
});

test("a deployment tells what its model says of ended instances, and how to repair days that were not understood, before the first start", () => {
  const unread = { code: "reader.historyDaysNotUnderstood", element: review.processId, detail: '"P1Y"' };
  const html = deployedWorkspace([unread], { kind: "notUnderstood", text: "P1Y" }).replaceAll("<!-- -->", "");
  assert.match(html, new RegExp(`<li>Process <code>${review.processId}</code>: the value <code>&quot;P1Y&quot;</code> of <code>camunda:historyTimeToLive</code> was not understood\\. Instances of this version are never deleted\\. ` +
    "Write whole days, such as <code>P365D</code>, and deploy the file again\\. Instances that were started before stay with this version\\.</li>", "u"));
  assert.match(html, /Ended instances:<\/strong> they stay for good, since the model&#x27;s value <code>P1Y<\/code> was not understood\./u);
});

test("days under a name that is not read are told with the name that is, and those of other Processes with the one that counts", () => {
  const other = deployedWorkspace([{ code: "reader.historyDaysOfOtherProcess", element: review.processId, detail: 'Archive "P3650D"' }], { kind: "none" }).replaceAll("<!-- -->", "");
  assert.match(other, new RegExp(`<li>Only the days of Process <code>${review.processId}</code> count for ended instances of this version, which is named after it\\. ` +
    "The file gives other Processes days too, and these count nowhere: <code>Archive &quot;P3650D&quot;</code>\\. For a Process to have days of its own, deploy it in a file of its own\\.</li>", "u"));
  assert.doesNotMatch(other, /never deleted|for good/u);
  const named = deployedWorkspace([{ code: "reader.historyDaysNameNotRead", element: review.processId, detail: 'operaton:historyTimeToLive="P3650D"' }], { kind: "notUnderstood", text: "P3650D" })
    .replaceAll("<!-- -->", "");
  assert.match(named, new RegExp(`<li>Process <code>${review.processId}</code>: <code>operaton:historyTimeToLive=&quot;P3650D&quot;</code> is not read, because its namespace is another than CIB Seven&#x27;s\\. ` +
    "Only <code>camunda:historyTimeToLive</code> counts, with the prefix for <code>http://camunda\\.org/schema/1\\.0/bpmn</code>\\. Without it, instances of this version are never deleted\\. If its days are not the ones you want, write them there and deploy the file again\\. " +
    "Instances that were started before stay with this version\\.</li>", "u"));
  assert.match(named, /they stay for good, since the model&#x27;s value <code>P3650D<\/code> was not understood\./u);
});

test("the page tells the four states of a version's days apart, 0 in words, and that nothing is deleted yet", () => {
  const shown = (historyDays: VersionHistoryDays, notices: readonly DeploymentNotice[] | null = []): string => renderToStaticMarkup(createElement(EndedInstances,
    { reading: { answer: { notices, historyDays } } })).replaceAll("<!-- -->", "").replaceAll(/<[^>]+>/gu, "").replaceAll("&#x27;", "'");
  const yet = " This platform deletes none yet.";
  const states: readonly (readonly [string, string])[] = [
    [shown({ kind: "days", days: 180 }), `Ended instances: the model keeps each for 180 days.${yet}`],
    [shown({ kind: "days", days: 1 }), `Ended instances: the model keeps each for 1 day.${yet}`],
    [shown({ kind: "days", days: 2_147_483_647 }), `Ended instances: the model keeps each for 2,147,483,647 days.${yet}`],
    [shown({ kind: "days", days: 0 }), `Ended instances: the model wants each deleted as soon as it has ended.${yet}`],
    [shown({ kind: "none" }), `Ended instances: the model names no days for them.${yet}`],
    [shown({ kind: "notUnderstood", text: "P1Y" }), "Ended instances: they stay for good, since the model's value P1Y was not understood."],
    [shown({ kind: "notUnderstood", text: "" }), "Ended instances: they stay for good, since the model gives an empty value, which is no number of days."],
    [shown({ kind: "notUnderstood", text: " " }), "Ended instances: they stay for good, since the model gives an empty value, which is no number of days."],
    [shown({ kind: "notRead" }), "Ended instances: they stay for now, since nobody has read yet how many days the model keeps them."],
    [shown({ kind: "notRead" }, null), "Ended instances: they stay for now, since this version's files cannot be read."],
  ];
  for (const [text, expected] of states) assert.equal(text, expected);
  const waiting = renderToStaticMarkup(createElement(EndedInstances, { reading: null }));
  const failed = renderToStaticMarkup(createElement(EndedInstances, { reading: { error: "The server did not answer." } }));
  assert.match(waiting, /Ended instances:<\/strong> reading what the model says/u, "the line keeps its place, so that no panel below moves");
  assert.match(failed, /what the model says of them could not be read/u);
  assert.equal(new Set([...states.map(([text]) => text), waiting, failed]).size, states.length + 1, "only the two empty values read the same");
});

test("a version opened later shows its notices, none where it has none, and says when nobody can tell them", () => {
  const shown = (notices: DefinitionNoticesResponse["notices"]): string =>
    renderToStaticMarkup(createElement(NoticesOfVersion, { answer: { processId: "Order", version: 3, notices, historyDays: { kind: "none" } } })).replaceAll("<!-- -->", "");
  assert.match(shown([{ code: "reader.outputCollectionIgnored", element: "Review", detail: "Results" }]), /<strong>1 notice about this model<\/strong>[\s\S]*names the list <code>Results<\/code>/u);
  assert.equal(shown([]), "");
  assert.match(shown(null), /This version(?:'|&#x27;)s files cannot be read, so nobody can tell [^<]* or a stored file is missing or damaged\. Asking again does not change that\. Deploy the files again: the answer says why, or you get a version whose files can be read\. If it fails without a reason, a stored file may be damaged, and deploying the same files does not repair it\. Then tell an operator of the platform the process and the version\.</u);
});

test("the notices of the version just deployed stand once on the page, and those of another version are read", async () => {
  const notices = [{ code: "reader.outputCollectionIgnored", element: "Review", detail: "Results" }];
  const deployment = { status: "deployed", definition: review, notices, historyDays: { kind: "none" }, timerStart: null } as const;
  const asked = async (selected: DeployedDefinitionVersion): Promise<readonly number[]> => {
    const versions: number[] = [];
    const api = { getNotices: async ({ version }: DeployedDefinitionVersion) => { versions.push(version); return { processId: "", version, notices, historyDays: { kind: "none" } } as const; } };
    const page = pageOf(() => useVersionNotices({ api, definition: selected, deployment }));
    await page.settle();
    page.leave();
    return versions;
  };
  assert.deepEqual(await asked(review), []);
  assert.deepEqual(await asked({ ...review, version: 2 }), [2]);
});

test("the names of the Messages that start a process are read also for the version just deployed, and those of one version never stand for another", async () => {
  const named = (version: number) => ({ processId: "Order", version, notices: [], historyDays: { kind: "none" }, messageNames: [{ messageId: "M", name: `Name ${version}` }] }) as const;
  const started = (version: number): DeployedDefinitionVersion =>
    ({ ...review, version, startCapabilities: { messageStarts: [{ startEventId: "S", channel: { kind: "directMessage", messageId: "M" } }], timerStarts: [] } });
  const [one, two] = [started(1), started(2)];
  const api = { getNotices: async ({ version }: DeployedDefinitionVersion) => named(version) };
  let definition = one;
  const drawn: unknown[] = [];
  const page = pageOf(() => {
    const told = useVersionNotices({ api, definition, deployment: { status: "deployed", definition: one, notices: [], historyDays: { kind: "none" }, timerStart: null } });
    drawn.push([definition.version, told.reading, told.read !== null && "answer" in told.read ? told.read.answer.version : null]);
    return told;
  });
  await page.settle();
  assert.deepEqual(drawn.at(-1), [1, null, 1]);
  drawn.length = 0;
  definition = two;
  page.draw();
  await page.settle();
  page.leave();
  assert.deepEqual([(drawn[0] as unknown[])[2], (drawn.at(-1) as unknown[])[2]], [null, 2]);
});

test("whichever comes first, the version's own answer or its deployment's, no drawing of the page shows the notices twice", async () => {
  const notices = [{ code: "platform.taskWithoutGroup", element: "Check", detail: "candidateGroups" }];
  const api = { getNotices: async ({ processId, version }: DeployedDefinitionVersion) => ({ processId, version, notices, historyDays: { kind: "none" } }) as const };
  const deployed = { status: "deployed", definition: review, notices, historyDays: { kind: "none" }, timerStart: null } as const;
  for (const steps of [[null, deployed], [deployed, deployed], [null, deployed, null, deployed]]) {
    let deployment: DefinitionDeployResult | null = steps[0]!;
    const drawn: number[] = [];
    const page = pageOf(() => {
      const { reading } = useVersionNotices({ api, definition: review, deployment });
      drawn.push((deployment === null ? 0 : 1) + (reading === null ? 0 : 1));
    });
    for (const step of steps) {
      deployment = step;
      page.draw();
      await page.settle();
      assert.equal(drawn.at(-1), 1);
    }
    page.leave();
    assert.ok(Math.max(...drawn) === 1, `drawn ${drawn.join(", ")} times`);
  }
});

test("the page asks once for the notices of a version, tells that they could not be read, and shows what the next try brings", async () => {
  const requests: PromiseWithResolvers<DefinitionNoticesResponse>[] = [];
  const api = { getNotices: async () => {
    const request = Promise.withResolvers<DefinitionNoticesResponse>();
    requests.push(request);
    return await request.promise;
  } };
  const page = pageOf(() => useVersionNotices({ api, definition: review, deployment: null }));
  const shown = (): string => renderToStaticMarkup(createElement(NoticesReading, page.result)).replaceAll("<!-- -->", "");
  await page.settle();
  assert.deepEqual([shown(), requests.length], ["", 1]);
  requests[0]!.reject(new Error("The server did not answer."));
  await page.settle();
  assert.match(shown(), /role="alert">The notices about this version could not be read: The server did not answer\.[\s\S]*<button[^>]*>[^]*Read notices again/u);
  page.result.readAgain();
  await page.settle();
  assert.equal(requests.length, 2);
  assert.equal(shown(), "", "the failure is gone while the next try runs");
  requests[1]!.resolve({ processId: review.processId, version: review.version, historyDays: { kind: "none" }, notices: [{ code: "reader.outputCollectionIgnored", element: "Review", detail: "Results" }] });
  await page.settle();
  assert.match(shown(), /<strong>1 notice about this model<\/strong>/u);
  page.leave();
});

test("an explicit start that was not followed after a loss is told so, and only then", () => {
  const at = "2026-12-29T02:00:00.000Z";
  const timer: PublicTimerStart = {
    processId: "Order", version: 3, startEventId: "S", schedule: null, state: "held", revision: 1, pending: false, engineLacks: null, readAt: at,
    setBy: { by: "recovered", actorId: null, fromVersion: null, at }, nextDueAt: null, startingDueAt: null, lastStart: null, lastStartByHand: null, notMade: [],
  };
  const answer = (timerStart: PublicTimerStart, timerChoice: "active" | "held" | null): string =>
    workspaceAfter({ status: "deployed", definition: review, notices: [], historyDays: { kind: "none" }, timerStart }, { timerChoice });
  assert.match(answer(timer, "active"), /Not started as you chose, because this platform had lost a version of the process\./u);
  for (const html of [answer(timer, null), answer(timer, "held"), answer({ ...timer, state: "active" }, "active")]) assert.doesNotMatch(html, /Not started as you chose/u);
});

test("the form offers to restore a version only while lost ones are known", () => {
  const render = (lost: LostDefinitionVersionsResponse): string => renderToStaticMarkup(createElement(LostVersions, { lost, disabled: false })).replaceAll("<!-- -->", "").replaceAll(/\s+/gu, " ");
  assert.equal(render({ versions: [], unreadableDeployments: [] }), "");
  const version = { processId: "Order", version: 3, deployment: 8, sourceSha256: "5f2c".repeat(16), semanticProfile: "p", sourceOverlayId: null, decisionFiles: ["a1b2".repeat(16)], current: true };
  const html = render({ versions: [version, { ...version, version: 2, deployment: 4, current: false, decisionFiles: [] }], unreadableDeployments: [5] });
  assert.match(html, new RegExp(`Version 3 of Order, the current one: the file with the checksum <code>${version.sourceSha256}</code>, profile p, a DMN file with the checksum <code>${version.decisionFiles[0]!}</code>`, "u"));
  assert.match(html, /<select name="asVersion"><option value="" selected="">A new version<\/option><option value="3">Restore as version 3 of Order<\/option><option value="2">Restore as version 2 of Order<\/option><\/select>/u);
  assert.match(html, /replaces the current one, and what the current one had scheduled ends[\s\S]*does not make the file the current version[\s\S]*one more deployment whose process and version nobody can read, under the number 5\./u);
  assert.doesNotMatch(render({ versions: [], unreadableDeployments: [5, 6] }), /select/u);
});

test("the version to restore goes with the files, and none is sent for a new version", async () => {
  const form = deploymentForm();
  form.set("asVersion", "");
  assert.equal("asVersion" in await module.readDefinitionDeploymentInput(form), false);
  form.set("asVersion", "2");
  assert.equal((await module.readDefinitionDeploymentInput(form)).asVersion, 2);
});

test("a refusal counts its findings, and a check that did not finish passes for none", () => {
  const refused = (...codes: readonly string[]) => workspaceAfter({ status: "rejected", complete: false, source: null,
    diagnostics: codes.map((code) => ({ code, element: null, evidence: `Because of ${code}.` })) });
  assert.match(refused("gateway.fork", "gateway.join"), /returned (?:<!-- -->)?2(?:<!-- -->)? admission finding(?:<!-- -->)?s/u);
  const unfinished = refused("host.admission.noVerdict");
  assert.match(unfinished, /The engine did not finish checking this model\./u);
  assert.doesNotMatch(unfinished, /finding/u);
  assert.match(unfinished, /Because of host\.admission\.noVerdict\./u);
});

test("a long refusal shows twenty findings and says how many more there are", () => {
  const refused = (count: number) => workspaceAfter({ status: "rejected", source: null,
    diagnostics: Array.from({ length: count }, (_, index) => ({ code: "decision.feel", element: null, evidence: `Cell ${index + 1}.` })) }).replaceAll("<!-- -->", "");
  assert.match(refused(23), /returned 23 admission findings/u);
  assert.equal(refused(23).match(/<li>/gu)?.length, 20);
  assert.match(refused(23), /<p>and 3 more<\/p>/u);
  assert.equal(refused(20).match(/<li>/gu)?.length, 20);
  assert.doesNotMatch(refused(20), /more<\/p>/u);
});

test("a version's page names its DMN files, their decisions and who has the same decision in another file", () => {
  const list = (files: DefinitionDecisionFilesResponse["files"]) =>
    renderToStaticMarkup(createElement(DecisionFileList, { api: { getDecisionFile: async () => assert.fail("nobody asked for a file") }, answer: { processId: "Process/A", version: 2, files } })).replaceAll("<!-- -->", "");
  assert.equal(list([]), "");
  const html = list([{ name: "rate 1.dmn", sha256: "a".repeat(64), byteLength: 5, decisions: [
    { id: "rate", elsewhere: [{ processId: "Process_B", version: 3 }, { processId: "Process_C", version: 1 }] }, { id: "discount", elsewhere: [] },
  ] }]);
  assert.match(html, /<span[^>]*>rate 1\.dmn<\/span><button[^>]* aria-label="Download rate 1\.dmn"[^>]*>Download<\/button>/u);
  assert.doesNotMatch(html, /href=/u, "a link would save whatever the server answers, a refusal too");
  assert.match(html, /<code>rate<\/code><p[^>]*>The newest version of 2 other processes has this decision in a different file: <span><code>Process_B<\/code>, version 3<\/span><span>; <code>Process_C<\/code>, version 1<\/span>\.<\/p>/u);
  assert.match(html, /<code>discount<\/code><\/dd>/u);
  assert.ok(html.includes("a".repeat(64)));
});

test("a DMN file is saved under its name once it has arrived, and a refusal is told and saves nothing", async (t) => {
  const file = { name: "rate 1.dmn", sha256: "a".repeat(64), byteLength: 4, decisions: [] };
  const saved: unknown[] = [];
  Object.assign(globalThis, { document: {
    createElement: () => { const link = { href: "", download: "", click: () => { saved.push([link.download, link.href.startsWith("blob:")]); }, remove: () => undefined }; return link; },
    body: { append: () => undefined },
  } });
  t.after(() => { Reflect.deleteProperty(globalThis, "document"); });
  let answer = Promise.withResolvers<Blob>();
  const asked: unknown[] = [];
  const api = { getDecisionFile: async (wanted: unknown) => { asked.push(wanted); return await answer.promise; } };
  const page = pageOf(() => DecisionFileDownload({ api, processId: "Process/A", version: 2, file }));
  type Shown = ReactElement<Readonly<{ children?: ReactNode; isPending?: boolean; role?: string }>>;
  const within = (element: Shown | ReactElement): readonly Shown[] =>
    Children.toArray((element.props as Readonly<{ children?: ReactNode }>).children).filter((child) => isValidElement<object>(child));
  const shown = () => within(page.result);
  const button = () => within(shown()[0]!)[1]!;
  const press = (): void => { clickButton(button().props, { detail: 1 }); };
  press();
  await settled();
  assert.deepEqual([asked, button().props.isPending, saved], [[{ processId: "Process/A", version: 2, ...file }], true, []]);
  answer.resolve(new Blob(["<a/>"]));
  await settled();
  assert.deepEqual([button().props.isPending, shown().length, saved], [false, 1, [["rate 1.dmn", true]]]);

  answer = Promise.withResolvers<Blob>();
  press();
  answer.reject(new Error("You are not signed in."));
  await settled();
  const [, told] = shown();
  assert.equal(told!.props.role, "alert");
  assert.match(renderToStaticMarkup(createElement("p", null, told!.props.children)).replaceAll("<!-- -->", ""), /rate 1\.dmn could not be downloaded: You are not signed in\./u);
  assert.equal(saved.length, 1);
  answer = Promise.withResolvers<Blob>();
  press();
  await settled();
  assert.equal(shown().length, 1, "a new attempt takes the old refusal away");
  answer.resolve(new Blob(["<a/>"]));
  await settled();
  assert.equal(saved.length, 2);
});

test("reading the definitions again adds only the note that takes no room", () => {
  const note = /<p class="[^"]*_note_[^"]*" role="status">Refreshing definitions…<\/p>/u;
  const again = workspaceAfter(null, { selected: review, loading: true });
  assert.match(again, note);
  assert.equal(again.replace(note, ""), workspaceAfter(null, { selected: review }));
  assert.doesNotMatch(workspaceAfter(null, { loading: true }), note);
});

test("a deployment without notices shows no list", () => {
  const html = deployedWorkspace([]);

  assert.match(html, /Admitted and deployed/u);
  assert.doesNotMatch(html, /notice|<ul/u);
});

const noCalls: DefinitionCallsResponse = {
  processId: "Check", version: 3, state: "registered", waitsFor: null, refusal: null, pendingCallers: { listed: [], more: 0 }, areProcessesKnown: true,
  numbers: [{ processId: "Check", version: 3, newest: 3 }],
  calls: { listed: [], more: 0, changes: { listed: [], more: 0 }, steps: { listed: [], more: 0, cycle: null } },
  callersInForce: { listed: [], total: 0, behind: 0, nextCursor: null }, olderCallers: { listed: [], more: 0 },
};
const process = (processId: string, version: number) => ({ processId, version, upload: { processId, version } });
const all = <Entry,>(...listed: readonly Entry[]) => ({ listed, more: 0 });
const step = (processId: string, file = processId) => ({ processId, file });
const steps = (...listed: readonly ReturnType<typeof step>[]) => ({ listed, more: 0, cycle: null });
const inForce = (...listed: DefinitionCallsResponse["callersInForce"]["listed"]) => ({ listed, total: listed.length, behind: listed.filter(({ available }) => available !== null).length, nextCursor: null });
const noneFurther: FurtherCallers = { listed: [], unnamed: 0, nextCursor: null, isPending: false, hasFailed: false, load: async () => undefined };

/** What a person reads, without the markup. */
function callsText(answer: Partial<DefinitionCallsResponse>, further = noneFurther): string {
  const router = createRouter({ routeTree: createRootRoute(), history: createMemoryHistory({ initialEntries: ["/"] }) });
  const element = createElement(CallsOfVersion, { answer: { ...noCalls, ...answer }, again: null, further });
  const html = renderToStaticMarkup(createElement(RouterContextProvider, { router, children: element }));
  assert.equal(html.match(/<button/gu)?.length ?? 0, further.nextCursor === null ? 0 : 1, "a person deploys each caller, none is offered for all");
  return html.replaceAll(/<\/(?:p|li|h2|h3)>/gu, "\n").replaceAll(/<[^>]*>/gu, "").replaceAll(/ +/gu, " ");
}

test("an open page reads the calls again by itself, sooner while the engine has not taken the version, and one failure changes nothing", async (t) => {
  t.mock.timers.enable({ apis: ["setTimeout"] });
  visibleBrowser(t);
  let [asked, isAway, answer] = [0, false, { ...noCalls, state: "pending" } as DefinitionCallsResponse];
  const api = { getCalls: async () => { asked += 1; if (isAway) throw new Error("away"); return answer; } };
  const page = pageOf(() => useCallsOfVersion(api, review));
  const pass = async (ms: number): Promise<number> => { t.mock.timers.tick(ms); await page.settle(); return asked; };
  await page.settle();
  assert.deepEqual([await pass(4_999), await pass(1)], [1, 2]);
  answer = noCalls;
  assert.equal(await pass(5_000), 3);
  assert.equal(page.result.view, noCalls);
  isAway = true;
  assert.deepEqual([await pass(29_999), await pass(1), page.result.view], [3, 4, noCalls]);
  await pass(30_000);
  assert.equal(page.result.view, "unknown", "a second failure in a row is told");
  page.leave();
  t.mock.timers.tick(120_000);
  assert.equal(asked, 5);
});

test("a process says first how many still use an older version and what that means, then what deploying again changes", () => {
  assert.equal(callsText({}), "", "one that calls nothing and is not called shows nothing");
  const text = callsText({
    callersInForce: inForce(
      { caller: process("Order", 4), path: [process("Check", 2)], available: 3, changes: all({ processId: "Check", from: [2], to: [3] }), steps: steps(step("Order")) },
      { caller: process("Return", 1), path: [process("Check", 3)], available: null, changes: all(), steps: steps() },
    ),
    olderCallers: { listed: [{ caller: process("Order", 3), called: [process("Check", 1)] }], more: 7 },
  });
  assert.match(text, /^Calls between processes\nProcesses that call it\n1 process still uses an older version of Check\.\nCheck version 3 is deployed\. Order version 4 still calls Check version 2, even for instances started tomorrow\. Deploy a new version of Order to use version 3\. Existing instances of Order, and starts that name version 4, keep version 2\.\nDeploying Order again would change now:\nCheck: version 3 instead of version 2\n/u);
  assert.match(text, /This process calls the newest version:\nReturn version 1 →calls Check version 3\n/u);
  assert.match(text, /Older versions that call it\nInstances of these versions that still run use it, and so do starts that name one of them\.\nOrder version 3 calls Check version 1\n7 more older versions are not listed\./u);
  assert.match(text, /Instances that wait inside a calling process are not reached from here\. Open the calling process\./u);
});

test("a version that the engine cannot take says why, what ends it and who waits for it", () => {
  const evidence = "`Score` version 1 was deployed with other profile options than `Check` has now. Deploy `Score` again with the profile of `Check`, then `Check`.";
  const text = callsText({ state: "pending", numbers: [], refusal: { code: "host.call.options", evidence }, pendingCallers: { listed: [{ processId: "Order", version: 2 }, { processId: "Shop", version: 1 }], more: 3 } });
  assert.match(text, /cannot be started or called\.(?: Until then .* is active\.)? It cannot be taken with the processes it calls as they are now\.\n`Score` version 1 was deployed with other profile options/u);
  assert.match(text, /This version need not be sent again: once the reason is gone, the platform takes it by itself, which can take five minutes\. To give it up, deploy a later version of Check, which takes its place\.\n/u);
  assert.match(text, /Other versions wait for this one: Order version 2 and Shop version 1 and 3 more\.\n/u);
});

test("files that need each other are told as that, without a list of deployments that never ends", () => {
  const cycle = { listed: [], more: 0, cycle: { processId: "Util", file: "Order", calledFrom: "Check" } };
  const text = callsText({ processId: "Order", version: 1, numbers: [{ processId: "Order", version: 1, newest: 1 }], calls: {
    ...all({ caller: process("Order", 1), path: [process("Check", 1), process("Util", 1)], available: 2 }), changes: all({ processId: "Util", from: [1], to: [2] }), steps: cycle } });
  assert.match(text, /Deploying again does not change that, however often: the file of Check calls Util, which comes with the file of Order, and that file calls the first one in turn\. Move Util to a file of its own\./u);
  assert.doesNotMatch(text, /deploy the files below|would change now/u);
});

test("the processes in use that call it are counted whole and listed part by part", async () => {
  const caller = (at: number, available: number | null = null): PublicCallerInForce => ({ caller: process(`Caller_${String(at)}`, 1), path: [process("Check", available === null ? 3 : 2)], available, changes: all(), steps: steps() });
  const first = { listed: [caller(1, 3), caller(2, 3)], total: 5, behind: 3, nextCursor: "v1.first" };
  const text = callsText({ callersInForce: first }, { ...noneFurther, nextCursor: "v1.first", hasFailed: true });
  assert.match(text, /3 processes still use an older version of Check\.\n/u);
  assert.match(text, /2 of 5 processes are listed, those that use an older version first\.\nThe next processes could not be read\.\nLoad more processes/u);
  let [isAway, asked] = [true, [] as string[]];
  const api = { getCallers: async ({ processId, version }: DeployedDefinitionVersion, cursor: string) => {
    asked.push(cursor);
    if (isAway) throw new Error("away");
    return { processId, version, callersInForce: { ...first, ...cursor === "v1.first" ? { unnamed: 2 } : { unnamed: 1 }, listed: cursor === "v1.first" ? [caller(3, 3)] : [caller(4)], nextCursor: cursor === "v1.first" ? "v1.next" : null } };
  } };
  let shown = first;
  const page = pageOf(() => useFurtherCallers(api, review, shown));
  const load = async () => { const loading = page.result.load(); await page.settle(); await loading; await page.settle(); return [page.result.listed.map((one) => one.caller.processId), page.result.unnamed, page.result.nextCursor, page.result.hasFailed]; };
  await page.settle();
  assert.deepEqual(await load(), [[], 0, "v1.first", true]);
  isAway = false;
  assert.deepEqual(await load(), [["Caller_3"], 2, "v1.next", false]);
  assert.deepEqual(await load(), [["Caller_3", "Caller_4"], 3, null, false]);
  assert.deepEqual(asked, ["v1.first", "v1.first", "v1.next"]);
  shown = { ...first, nextCursor: "v1.other" };
  page.draw();
  await page.settle();
  assert.deepEqual([page.result.listed, page.result.unnamed, page.result.nextCursor], [[], 0, "v1.other"], "after a change of the order the list starts again");
  page.leave();
});

test("callers that cannot be named are counted, so that nobody takes the list for all of them or the process for one that nobody calls", () => {
  const text = callsText({ callersInForce: { ...inForce(), total: 3, unnamed: 1 }, olderCallers: { ...all(), unnamed: 1 } }, { ...noneFurther, unnamed: 2 });
  assert.match(text, /3 processes that call this one are missing here, because the platform cannot read their records\. So this list of callers is not complete\. Tell whoever runs the platform/u);
  assert.match(text, /1 older version that calls this one is missing here, because the platform cannot read its record\. Instances of such a version that still run use this one\./u);
  assert.match(text, /Instances that wait inside a calling process are not reached from here/u);
});

test("where a version on the way cannot be read, nobody is told what to deploy", () => {
  const unknown = { ...steps(), isUnknown: true } as const;
  const text = callsText({ processId: "Order", version: 1, numbers: [{ processId: "Order", version: 1, newest: 1 }], calls: {
    ...all({ caller: process("Order", 1), path: [process("Check", 1), process("Score", 1)], available: 2 }), changes: all(), steps: unknown },
    callersInForce: inForce({ caller: process("Shop", 1), path: [process("Order", 1)], available: 2, changes: all(), steps: unknown }) });
  assert.equal(text.match(/What to deploy to use version 2 cannot be told, because the platform cannot read its record of a version on the way\./gu)?.length, 2);
  assert.doesNotMatch(text, /would change|Deploy /u);
});

test("a version kept back by a damaged record is told as saved and as a matter for the operator, and never as one that comes by itself", () => {
  const refusal = { code: "host.call.options", evidence: "Deploy `Score` again." };
  const waitsFor = { processId: "Score", file: "Score", version: 1 };
  for (const held of [{}, { refusal }, { waitsFor }]) {
    const text = callsText({ state: "pending", numbers: [], needsOperator: true, ...held });
    assert.match(text, /The file is saved, so do not send it again\. But the platform cannot read a record that it needs before the engine can take the version, and waiting alone does not change that\. Tell whoever runs the platform: the log of the platform server names the record\./u);
    assert.doesNotMatch(text, /by itself|five minutes/u);
  }
  assert.doesNotMatch(callsText({ state: "pending", numbers: [], needsOperator: true, areProcessesKnown: false }), /by itself|five minutes/u);
});

test("a waiting version whose record cannot be read says what that holds up", () => {
  const text = callsText({ state: "pending", numbers: [], areProcessesKnown: false });
  assert.match(text, /The platform cannot read its record of this version\. Until it can, neither this version of Check nor a later one comes into use, and who calls another process of its file is not known\./u);
  assert.doesNotMatch(text, /from before an update/u);
});

test("a chain is told as its present way, with what is available and the files to deploy in their order", () => {
  const text = callsText({
    processId: "Order", version: 4, numbers: [{ processId: "Order", version: 4, newest: 4 }],
    calls: { ...all({ caller: process("Order", 4), path: [process("Check", 2)], available: null }, { caller: process("Order", 4), path: [process("Check", 2), process("Score", 1)], available: 2 }),
      changes: all(), steps: steps(step("Check", "Credit"), step("Order")) },
  });
  assert.match(text, /Score version 2 is deployed\. Order version 4 still calls Score version 1 through Check version 2, even for instances started tomorrow\. To use version 2, deploy the files below in their order\./u);
  assert.match(text, /Deploying Order alone would change nothing yet\.\nDeploy Check, which is in the file of Credit, and see on its page that the new version calls the newest ones\.\nDeploy Order, and see that it calls the version deployed before\.\n/u);
  assert.match(text, /Order version 4 →calls Check version 2 →calls Score version 1: Score version 2 is available\n/u);
  assert.doesNotMatch(text, /not reached from here/u);
});

test("an older version gives no advice, a waiting one says for what it waits, and an unknown called version says so", () => {
  const calls = { ...all({ caller: process("Check", 3), path: [{ processId: "Score", version: 1, upload: null }], available: 2 }), changes: all({ processId: "Score", from: [1], to: [2] }), steps: steps(step("Check")) };
  const older = callsText({ numbers: [{ processId: "Check", version: 3, newest: 5 }], calls });
  assert.match(older, /A newer version of Check is deployed\. Only instances of version 3 that still run and starts that name it use this one/u);
  assert.match(older, /Score version 1 \(this platform does not know this version\)/u);
  assert.doesNotMatch(older, /Deploy/u);
  assert.doesNotMatch(callsText({ numbers: [{ processId: "Check", version: 3, newest: 5 }, { processId: "Util", version: 1, newest: 1 }], calls }), /Deploy/u, "a neighbour in force changes nothing");
  const waiting = callsText({ state: "pending", numbers: [], waitsFor: { processId: "Score", file: "Score", version: 1 } });
  assert.match(waiting, /The engine has not taken this version yet[\s\S]*It waits for Score, which it calls: version 1 of Score was sent earlier and is not taken yet either\./u);
  assert.match(waiting, /The platform asks for it again by itself\. This can take up to five minutes\./u);
  assert.match(waiting, /cannot be started or called\. Until then a version before it goes on starting instances if its timer is active\./u);
  assert.doesNotMatch(callsText({ state: "pending", version: 1, numbers: [], waitsFor: { processId: "Score", file: "Score", version: 1 } }), /a version before it/u);
  const evidence = "Version 1 of `Bundle`, which was sent later and contains `Check`, is in use already.";
  assert.equal(callsText({ state: "refused", numbers: [], refusal: { code: "platform.version.replaced", evidence } }),
    `Calls between processes\nThis version cannot come into use any more. ${evidence} If this one is to be the current one, send its file again.\n`);
  assert.equal(callsText({ state: "refused", refusal: { code: "x", evidence: null } }), "", "a refusal of the engine is told to its sender alone");
  assert.match(callsText({ numbers: [], areProcessesKnown: false }), /If it contains a second process, who calls that one is not known\./u);
  assert.match(callsText({ calls: null }), /The engine no longer tells which versions this one calls\./u);
  const numbered = callsText({ numbers: [{ processId: "Check", version: 5, newest: 5 }], callersInForce: inForce({
    caller: { ...process("Order", 2), upload: { processId: "Credit", version: 1 } }, path: [{ ...process("Check", 5), upload: { processId: "Check", version: 3 } }], available: null, changes: all(), steps: steps() }) });
  assert.match(numbered, /In the engine this upload is Check version 5\.[\s\S]*Order version 2 \(your upload 1 of Credit\) →calls Check version 5 \(your upload 3\)/u);
});

test("while no version is shown, as between two processes, no panel is there to take an answer", () => {
  type Requests = Readonly<{ show: (kind: string, panel: object) => void; stillShown: (kind: string) => () => boolean }>;
  type Child = Readonly<{ props?: Readonly<{ startAttempts?: Readonly<{ requests: Requests }> }> }> | null;
  let selected: DeployedDefinitionVersion | null = review;
  const unused = {} as never;
  const draw = DefinitionWorkspace as unknown as (props: object) => Readonly<{ props: Readonly<{ children: readonly Child[] }> }>;
  const page = pageOf(() => draw({
    api: unused, operator: { isOperator: true, askAgain: () => undefined }, correlatedMessageApi: unused, messageStartPublicationApi: unused, scheduleApi: unused,
    definitions: [], versions: [], pendingVersions: [], selected, error: null, loading: false, notReadSinceMs: null, oldSinceMs: null,
    onDeploy: async () => false, onOpenDefinition: async () => undefined, onSelectVersion: () => undefined, deployment: null,
  }));
  const requests = page.result.props.children.flatMap((child) => child?.props?.startAttempts?.requests ?? [])[0]!;
  requests.show("start", {});
  const isStillShown = requests.stillShown("start");
  page.draw();
  assert.equal(isStillShown(), true);
  selected = null;
  page.draw();
  assert.equal(isStillShown(), false);
  page.leave();
});
