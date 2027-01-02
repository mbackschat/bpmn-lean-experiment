/** The instances the platform has no record of, on the Incidents page: what an operator reads of each version, and while the search goes on. */
import assert from "node:assert/strict";
import { fileURLToPath } from "node:url";
import { test } from "node:test";

import type { PublicInstanceSearch } from "@bpmn-lean/platform-contracts";
import { createElement } from "react";
import type { ComponentType } from "react";
import { renderToStaticMarkup } from "react-dom/server";
import { build } from "vite";

import { privateFactPaths } from "@bpmn-lean/platform-contracts/testing";

type View = PublicInstanceSearch | "unknown" | null;

const dependencies = ["react/jsx-runtime", "react", "@bpmn-lean/platform-contracts", "@bpmn-lean/platform-ui-kit"] as const;
const { InstanceSearchSection, tellsUnrecordedInstance } = await loadSection();

const checksum = "5f2c".repeat(16);
const version = (number: number, state: PublicInstanceSearch["versions"][number]["state"], instances: number) =>
  ({ processId: "Order_Process", version: number, sourceSha256: checksum, state, instances });
const nothing: PublicInstanceSearch = { looking: false, searchedAt: "2026-12-28T10:00:00.000Z", versions: [], deployments: [], moreVersions: false, undecided: 0, takenUp: 0, foreign: 0 };
const restored: PublicInstanceSearch = { ...nothing, versions: [version(3, "present", 9), version(4, "missing", 3)], undecided: 3 };
const render = (view: View): string => renderToStaticMarkup(createElement(InstanceSearchSection, { view })).replaceAll("<!-- -->", "").replaceAll(/\s+/gu, " ");

test("the instances found are told with the versions they run, and for a missing one which file must become which number", () => {
  const html = render(restored);
  for (const text of ["The platform found 3 instances that it has no record of and cannot show, probably because its database was restored", "9 instances run version 3 of Order_Process and are still to be taken up.",
    "9 instances that the platform found in the engine are still to be taken up. Until then the lists do not show their tasks and incidents.",
    `3 instances run version 4 of Order_Process, which the platform does not have. Deploy the file with the checksum <code>${checksum}</code> again as version 4, together with the DMN files it had, if any.`,
    "names every version that the platform lost. There the file with the highest number of its process comes back by itself, and an older one once you choose the version to restore, in any order.", "3 more instances could not be asked yet whether they really began.",
    "The platform has searched for everything that began before", 'dateTime="2026-12-28T10:00:00.000Z"']) assert.ok(html.includes(text), text);
  assert.doesNotMatch(html, /still looking/u);
});

test("a number that another file took is told as lost, and asks for no deployment", () => {
  const html = render({ ...nothing, versions: [version(4, "replaced", 1)], moreVersions: true });
  assert.doesNotMatch(html, /taken/u);
  assert.match(html, /at least one instance that[\s\S]*One instance runs version 4 of Order_Process, but the platform has something else as version 4[\s\S]*cannot show this instance\.[\s\S]*more versions than are listed/u);
  assert.doesNotMatch(html, /Deploy/u);
});

test("instances whose version cannot be read are told of, and nobody reads that the platform has a record of all", () => {
  const unreadable: PublicInstanceSearch = { ...nothing, hasUnreadable: true };
  assert.equal(tellsUnrecordedInstance(unreadable), true);
  const html = render(unreadable);
  assert.match(html, /role="alert">The platform found instances that it has no record of, and cannot read which version they run\. The lists, the tasks and the histories do not show them\. Tell whoever runs the platform: its log names them within a day\./u);
  assert.doesNotMatch(html, /has a record of every|than are listed here/u);
});

test("a version that cannot be read is told of beside those that can, and apart from versions that have no room", () => {
  const beside = { ...nothing, versions: [version(4, "missing", 3), version(5, "present", 2)], hasUnreadable: true } as const;
  const damaged = /role="alert">The platform found more instances that it has no record of, and cannot read which version they run, so they are not listed here\. The lists, the tasks and the histories do not show them\. Tell whoever runs the platform: its log names them within a day\./u;
  const html = render(beside);
  assert.match(html, damaged);
  assert.match(html, /The platform found at least 3 instances that[\s\S]*At least 2 instances that the platform found/u);
  assert.doesNotMatch(html, /There are more versions than are listed here/u);
  const both = render({ ...beside, moreVersions: true });
  assert.match(both, damaged);
  assert.match(both, /There are more versions than are listed here\./u);
});

test("what was taken up is told with what is left of it, and is no alarm", () => {
  const some = render({ ...nothing, versions: [version(3, "present", 40)], takenUp: 160 });
  assert.match(some, /role="status">The platform found 160 instances in the engine that it had no record of, and has taken them up: the lists show them, and the page of each says so\. 40 more are still to be taken up\. Until then the lists do not show their tasks and incidents\. The step statistics of a version can be unavailable until the history of each instance taken up was read\./u);
  const asking = render({ ...nothing, looking: true, takenUp: 1 });
  assert.match(asking, /still looking[\s\S]*has taken it up[^.]*\. The step statistics/u);
  assert.doesNotMatch(asking, /still to be taken up|Until then/u);
  const all = render({ ...nothing, takenUp: 1 });
  assert.match(all, /found one instance in the engine that it had no record of, and has taken it up: the lists show it/u);
  for (const html of [some, all]) assert.doesNotMatch(html, /role="alert"|lists[^.]*unavailable/u);
  assert.doesNotMatch(all, /still to be/u);
});

test("a version that the engine has not confirmed yet is told as waiting, and asks for no deployment", () => {
  const html = render({ ...nothing, versions: [version(4, "unconfirmed", 2)] });
  assert.match(html, /2 instances run version 4 of Order_Process, which the platform has, but the engine has not confirmed that version yet\. Once it does, they are taken up\./u);
  assert.doesNotMatch(html, /Deploy|something else/u);
});

test("while the search is not through the page says that instances may be missing, and names no restore where none was found", () => {
  const html = render({ ...nothing, looking: true, searchedAt: null, undecided: 1 });
  assert.match(html, /role="status">The platform is still looking for instances that it has no record of\. Some may be missing in the lists\.[\s\S]*One instance without a record could not be asked yet whether it really began\./u);
  assert.doesNotMatch(html, /restored|has a record of every/u);
});

test("what the engine began by itself in a lost version is told with the file to deploy, or with its number alone", () => {
  const html = render({ ...nothing, versions: [version(3, "present", 9)], deployments: [
    { number: 7, processId: "Order_Process", sourceSha256: checksum, instances: 2 }, { number: 8, processId: null, sourceSha256: null, instances: 1 },
  ] });
  for (const text of ["The platform found 3 instances that it has no record of and cannot show", "9 instances that the platform found in the engine are still to be taken up.",
    `2 instances run a version of Order_Process that the platform does not have. Deploy the file with the checksum <code>${checksum}</code> again, together with the DMN files it had, if any, as the version that it was, unless somebody else deployed it to the same engine. The engine has it under the number 7.`,
    "One instance runs a version that the platform could not match with one of its own yet: nobody told which file it is. The engine has it under the number 8.",
    "Bring the versions back before you deploy anything new of the same process"]) assert.ok(html.includes(text), text);
  assert.doesNotMatch(render({ ...nothing, deployments: [{ number: 8, processId: null, sourceSha256: null, instances: 1 }] }), /Deploy/u);
});

test("what is no instance is told without an alarm", () => {
  const html = render({ ...nothing, foreign: 2 });
  assert.match(html, /2 entries in the engine&#x27;s list are no instance[\s\S]*has a record of every instance that the engine holds and that began before/u);
  assert.doesNotMatch(html, /role="alert"|restored/u);
  assert.match(render("unknown"), /role="status"[\s\S]*Reload the page to ask again/u);
  assert.equal(render(null), "");
});

test("the section names nothing of Temporal's own, and asks for attention only where instances may be missing", () => {
  const views: ReadonlyArray<readonly [View, boolean]> = [
    [restored, true], [{ ...nothing, versions: [version(4, "replaced", 1)] }, true], [{ ...nothing, looking: true }, true], [{ ...nothing, undecided: 1 }, true],
    [{ ...nothing, versions: [version(3, "present", 1)] }, true], [{ ...nothing, takenUp: 3 }, false],
    [nothing, false], [{ ...nothing, foreign: 2 }, false], [{ ...nothing, deployments: [{ number: 7, processId: null, sourceSha256: null, instances: 4 }] }, true], ["unknown", false], [null, false],
  ];
  for (const [view, attention] of views) {
    assert.equal(tellsUnrecordedInstance(view), attention, JSON.stringify(view));
    assert.deepEqual(privateFactPaths(render(view)), [], JSON.stringify(view));
    assert.doesNotMatch(render(view), /Product 2|Temporal/u);
  }
});

async function loadSection(): Promise<Readonly<{
  InstanceSearchSection: ComponentType<Readonly<{ view: View }>>;
  tellsUnrecordedInstance: (view: View) => boolean;
}>> {
  const built = await build({
    configFile: false,
    logLevel: "silent",
    build: {
      minify: false,
      ssr: fileURLToPath(new URL("../src/instance-search.tsx", import.meta.url)),
      target: "esnext",
      write: false,
      rollupOptions: { external: (id) => dependencies.includes(id as typeof dependencies[number]) },
    },
  });
  if (Array.isArray(built) || !("output" in built)) throw new Error("Unexpected instance search build result.");
  const chunk = built.output.find((entry) => entry.type === "chunk");
  if (chunk === undefined) throw new Error("The instance search test bundle is missing.");
  let runnable = chunk.code;
  for (const dependency of dependencies) {
    for (const quote of ["'", '"']) {
      runnable = runnable.replaceAll(`${quote}${dependency}${quote}`, JSON.stringify(import.meta.resolve(dependency)));
    }
  }
  return await import(`data:text/javascript;base64,${Buffer.from(runnable).toString("base64")}`) as Awaited<ReturnType<typeof loadSection>>;
}
