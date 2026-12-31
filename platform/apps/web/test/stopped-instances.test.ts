/** What an operator reads on the Incidents page of instances that stopped, of the room for waiting ones, and of Signals that left some out. */
import assert from "node:assert/strict";
import { fileURLToPath } from "node:url";
import { test } from "node:test";

import { ProcessStop, ProcessStopReason } from "@bpmn-lean/platform-contracts";
import type { PublicFailingInstances, PublicStoppedInstances } from "@bpmn-lean/platform-contracts";
import { createElement } from "react";
import type { ComponentType } from "react";
import { renderToStaticMarkup } from "react-dom/server";
import { build } from "vite";

type Section<View> = ComponentType<Readonly<{ view: View | "unknown" | null; openInstance?: (id: string) => void }>>;
type Ingress = PublicFailingInstances["engine"]["ingress"];
type Named = PublicStoppedInstances["named"][number];

const dependencies = ["react/jsx-runtime", "react", "@bpmn-lean/platform-contracts", "@bpmn-lean/platform-ui-kit"] as const;
const { StoppedInstancesSection } = await loadModule<{ StoppedInstancesSection: Section<PublicStoppedInstances> }>("stopped-instances.tsx");
const { WaitingRoomSection, CutSignalsSection } = await loadModule<Record<"WaitingRoomSection" | "CutSignalsSection", Section<PublicFailingInstances>>>("engine-limits.tsx");

const instance = { processInstanceId: "order-1", definition: { processId: "Order", version: 3 } } as unknown as Named["instance"];
const stopped = (count: number, named: readonly Named[] = [], everyInstance = true): PublicStoppedInstances => ({ count, named, everyInstance });
const saying = (over: Partial<Ingress>): PublicFailingInstances =>
  ({ instances: [], unnamed: 0, more: false, engine: { parts: [], more: false, ingress: { known: true, stands: [], waiting: null, cutSignals: [], ...over } } });
const room = (instances: number, addresses = 0): PublicFailingInstances =>
  saying({ waiting: { instances: { held: instances, limit: 8_192 }, addresses: { held: addresses, limit: 65_536 } } });
function render<View>(section: Section<View>, view: View | "unknown" | null, openInstance?: (id: string) => void): string {
  return renderToStaticMarkup(createElement(section, { view, ...(openInstance === undefined ? {} : { openInstance }) })).replaceAll("<!-- -->", "").replaceAll(/\s+/gu, " ");
}

test("a stopped instance is named with what happened, why, and what an operator can do, and nothing offers to resume it", () => {
  const html = render(StoppedInstancesSection, stopped(1, [{ instance, stopped: ProcessStop.StoppedByEngine, stopReason: ProcessStopReason.WaitingInstancesFull }]), () => undefined);
  for (const text of ["1 Process instance goes on no more, although its Process did not end.", "What they did stays done", "Nobody who had one of their tasks is told", "Nothing resumes a stopped instance.", "start the work again", "If this page also warns above",
    "while as many instances waited as the engine takes", "Open Process instance order-1"]) assert.ok(html.includes(text), text);
  assert.doesNotMatch(html, /more are not named|local mode|Temporal/u);
});

test("each reason and each stop without one has its own words", () => {
  const read = (how: ProcessStop, stopReason: ProcessStopReason | null) => render(StoppedInstancesSection, stopped(1, [{ instance, stopped: how, stopReason }]));
  const texts = [...Object.values(ProcessStopReason).map((reason) => read(ProcessStop.StoppedByEngine, reason)), ...Object.values(ProcessStop).map((how) => read(how, null))];
  assert.equal(new Set(texts).size, texts.length);
  for (const text of texts) assert.doesNotMatch(text, /undefined|host\./u);
});

test("those that could not be named are told as a number, a question without an answer as such, and none as nothing", () => {
  assert.match(render(StoppedInstancesSection, stopped(1_200, [{ instance, stopped: ProcessStop.StoppedUnknown, stopReason: null }])), /1,200 Process instances go on no more.*1,199 more are not named here/u);
  assert.match(render(StoppedInstancesSection, stopped(2, [], false)), /None of them can be named here.*In local mode/u);
  assert.match(render(StoppedInstancesSection, "unknown"), /could not read it/u);
  for (const quiet of [null, stopped(0), stopped(0, [], false)]) assert.equal(render(StoppedInstancesSection, quiet), "");
});

test("the room for waiting instances warns from four fifths of either limit on, and says when it is reached", () => {
  for (const quiet of [null, "unknown" as const, saying({}), room(6_553, 52_428)]) assert.equal(render(WaitingRoomSection, quiet), "");
  for (const near of [room(6_554), room(0, 52_429)]) assert.match(render(WaitingRoomSection, near), /soon takes no further waiting instance.*Once one of these limits is reached, the engine stops each/u);
  assert.match(render(WaitingRoomSection, room(6_554, 7)), /6,554 of at most 8,192 Process instances.*for 7 of at most 65,536 different names/u);
  for (const text of ["An open task counts too if a Message or a Signal can interrupt it or go with it", "Cancel Process on its page under Operations, Process instances", "The two numbers here then fall"]) assert.ok(render(WaitingRoomSection, room(6_554)).includes(text), text);
  for (const full of [room(8_192), room(1, 65_536)]) assert.match(render(WaitingRoomSection, full), /stops every further instance that comes to wait.*One of these limits is reached\. The engine stops each/u);
});

test("a Signal that left waiting instances out tells how many it reached, that others wait still, and what sending it again does", (context) => {
  context.mock.timers.enable({ apis: ["Date"], now: Date.parse("2026-12-30T00:00:00.000Z") });
  const cut = { at: "2026-12-01T00:00:00.000Z", instance, reached: 1_000 };
  const html = render(CutSignalsSection, saying({ cutSignals: [cut, { ...cut, instance: null }] }));
  for (const text of ["reaches about 1,000 waiting instances at most", "How many is not known", "Those left out still wait", "These pages cannot send a Signal", "only where all its steps may happen twice", "then begins once more as well", "1,000, and left others out", "<code>Order</code> version 3",
    "An instance that the platform cannot name"]) assert.ok(html.includes(text), text);
  for (const quiet of [null, "unknown" as const, saying({}), saying({ cutSignals: [{ ...cut, at: "2026-11-30T00:00:00.000Z" }] })]) assert.equal(render(CutSignalsSection, quiet), "");
});

async function loadModule<Module>(name: string): Promise<Module> {
  const built = await build({
    configFile: false,
    logLevel: "silent",
    build: {
      minify: false,
      ssr: fileURLToPath(new URL(`../src/${name}`, import.meta.url)),
      target: "esnext",
      write: false,
      rollupOptions: { external: (id) => dependencies.includes(id as typeof dependencies[number]) },
    },
  });
  if (Array.isArray(built) || !("output" in built)) throw new Error("Unexpected section build result.");
  const chunk = built.output.find((entry) => entry.type === "chunk");
  if (chunk === undefined) throw new Error("The section's test bundle is missing.");
  let runnable = chunk.code;
  for (const dependency of dependencies) {
    for (const quote of ["'", '"']) {
      runnable = runnable.replaceAll(`${quote}${dependency}${quote}`, JSON.stringify(import.meta.resolve(dependency)));
    }
  }
  return await import(`data:text/javascript;base64,${Buffer.from(runnable).toString("base64")}`) as Module;
}
