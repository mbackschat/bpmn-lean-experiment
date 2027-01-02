/** What the Definitions page still shows when its lists cannot be read again, and what it must never show then. */
import assert from "node:assert/strict";
import { test } from "node:test";
import type { TestContext } from "node:test";

import type { DefinitionDeployResult, DeployedDefinitionVersion } from "@bpmn-lean/platform-contracts";

import { DefinitionApiError } from "../src/definitions-api.ts";
import type { DefinitionDeploymentInput } from "../src/definitions-api.ts";
import type { DefinitionSearch, WorkspaceNavigation } from "../src/navigation/route-search.ts";
import { useListedDefinitions } from "../src/use-listed-definitions.ts";
import { pageOf, visibleBrowser } from "./hook-page.ts";

const definition = (processId: string, version: number): DeployedDefinitionVersion => ({
  processId, version, semanticProfile: "profile", sourceOverlay: null, startCapabilities: { messageStarts: [], timerStarts: [] },
  source: { kind: "bpmnSource", id: `${processId}.bpmn`, sha256: "a".repeat(64), byteLength: 1, declaredEncoding: "UTF-8", decodedAs: "UTF-8" },
});
const deployed = (version: DeployedDefinitionVersion): DefinitionDeployResult => ({ status: "deployed", definition: version, notices: [], historyDays: { kind: "none" }, timerStart: null });
const input = async (): Promise<DefinitionDeploymentInput> => ({ bytes: new Uint8Array([1]), sourceId: "order.bpmn", semanticProfile: "profile" });
const readAtMs = Date.UTC(2026, 11, 31, 9);

/** The page at the address `search`, over a server that holds `stored` and answers no reading while `isAway`. */
async function opened(t: TestContext, search: DefinitionSearch | undefined, stored: DeployedDefinitionVersion[], isAway = false, pending: [number, ...number[]] | null = null) {
  t.mock.timers.enable({ apis: ["setTimeout", "Date"], now: readAtMs });
  visibleBrowser(t);
  /** `unread` holds the processes whose newest version cannot be read. */
  const server = { isAway, unread: new Set<string>(), unnamed: {} as { unnamed?: number }, held: null as Promise<void> | null, stored, deploys: async (): Promise<DefinitionDeployResult> => { throw new Error("nothing to deploy"); } };
  const answer = async <Answer>(value: Answer): Promise<Answer> => {
    await server.held;
    if (server.isAway) throw new Error("The definitions could not be read.");
    return value;
  };
  const api = {
    listDefinitions: () => answer({
      definitions: [...new Map(server.stored.map((entry) => [entry.processId, entry])).values()].filter(({ processId }) => !server.unread.has(processId)),
      ...server.unnamed, ...(server.unread.size === 0 ? {} : { unnamed: server.unread.size }),
    }),
    listVersions: (processId: string) => answer({ processId, versions: server.stored.filter((entry) => entry.processId === processId), ...(pending === null ? {} : { pending }), ...server.unnamed }),
    deploy: () => server.deploys(),
  };
  const address = { search };
  const navigation = (): WorkspaceNavigation<DefinitionSearch> | undefined => address.search === undefined ? undefined : {
    search: address.search, navigate: (next) => { address.search = next; }, retainSelection: () => undefined,
  };
  const forbidden = { times: 0 };
  const page = pageOf(() => useListedDefinitions(api, navigation(), true, () => { forbidden.times += 1; }));
  const settle = async (): Promise<void> => { for (let turn = 0; turn < 4; turn += 1) await page.settle(); };
  const pass = async (ms: number): Promise<void> => { t.mock.timers.tick(ms); await settle(); };
  const shown = () => {
    const { selected, versions, error, notReadSinceMs } = page.result;
    return { selected: selected === null ? null : `${selected.processId} ${String(selected.version)}`, versions: versions.map(({ version }) => version), error, notReadSinceMs };
  };
  await settle();
  return { address, forbidden, page, pass, server, settle, shown };
}

test("a deployment that succeeded shows its version and closes its form, also where the lists cannot be read then", async (t) => {
  const { address, page, pass, server, settle, shown } = await opened(t, { process: "Order", version: 1 }, [definition("Order", 1)]);
  assert.deepEqual(shown(), { selected: "Order 1", versions: [1], error: null, notReadSinceMs: null });
  await pass(60_000);
  server.isAway = true;
  server.deploys = async () => deployed(definition("Order", 2));
  assert.equal(await page.result.deploy(input), true, "nothing of the form is to be sent again");
  await settle();
  const kept = { selected: "Order 2", versions: [1, 2], error: null };
  assert.deepEqual(shown(), { ...kept, notReadSinceMs: null }, "a server that is just started anew is no news");
  assert.deepEqual(address.search, { process: "Order", version: 2 });
  await pass(5_000);
  assert.deepEqual(shown(), { ...kept, notReadSinceMs: readAtMs });
  server.isAway = false;
  server.stored = [definition("Order", 1), definition("Order", 2), definition("Order", 3)];
  await pass(10_000);
  assert.deepEqual(shown(), { ...kept, versions: [1, 2, 3], notReadSinceMs: null });
  page.leave();
});

test("the first version of a process that is deployed while the lists cannot be read stands without those of the process before", async (t) => {
  const { page, server, settle, shown } = await opened(t, { process: "Order", version: 1 }, [definition("Order", 1)]);
  server.isAway = true;
  server.deploys = async () => deployed(definition("Invoice", 1));
  assert.equal(await page.result.deploy(input), true);
  await settle();
  assert.deepEqual(shown(), { selected: "Invoice 1", versions: [1], error: null, notReadSinceMs: null });
  assert.deepEqual(page.result.versions.map(({ processId }) => processId), ["Invoice"]);
  assert.deepEqual(page.result.definitions.map(({ processId }) => processId), ["Order", "Invoice"]);
  page.leave();
});

test("a stored version that is not in use yet closes its form too, and its reason stays", async (t) => {
  const { page, pass, server, settle, shown } = await opened(t, { process: "Order", version: 1 }, [definition("Order", 1)]);
  server.isAway = true;
  server.deploys = async () => { throw new DefinitionApiError(409, "versionPending", "The version is stored and not in use yet."); };
  assert.equal(await page.result.deploy(input), true);
  await settle();
  const { error, ...rest } = shown();
  assert.deepEqual(rest, { selected: "Order 1", versions: [1], notReadSinceMs: null });
  assert.match(error ?? "", /not in use yet/u);
  server.isAway = false;
  await pass(5_000);
  assert.equal(shown().error, error, "a list that comes by itself does not take the reason away");
  page.leave();
});

test("a deployment by somebody who left the operations group asks who they are now, and a repeat after a lost answer says that the earlier one may be stored", async (t) => {
  const { forbidden, page, server, settle, shown } = await opened(t, { process: "Order", version: 1 }, [definition("Order", 1)]);
  const refusal = "Only members can deploy. This request stored nothing.";
  const deploy = async (answer: () => Promise<DefinitionDeployResult>): Promise<string | null> => {
    server.deploys = answer;
    await page.result.deploy(input);
    await settle();
    return shown().error;
  };
  const refuse = async (): Promise<never> => { throw new DefinitionApiError(403, "forbidden", refusal); };
  const lose = async (): Promise<never> => { throw new TypeError("network unavailable"); };
  assert.deepEqual([await deploy(refuse), forbidden.times], [refusal, 1]);
  assert.match(await deploy(lose) ?? "", /^network unavailable\. The version may be stored all the same/u);
  const both = `${refusal} An earlier try that got no answer may have stored the version all the same: look for it under Definitions.`;
  assert.deepEqual([await deploy(refuse), await deploy(refuse), forbidden.times], [both, both, 3]);
  const second = definition("Order", 2);
  assert.equal(await deploy(async () => { server.stored.push(second); return deployed(second); }), null);
  assert.equal(await deploy(refuse), refusal);
  page.leave();
});

test("what is chosen stays when the lists cannot be read again on the return to the page, with and without an address", async (t) => {
  for (const search of [{ process: "Order", version: 1 }, undefined]) {
    await t.test(search === undefined ? "without" : "with", async (inner) => {
      const { page, pass, server, settle, shown } = await opened(inner, search, [definition("Order", 1), definition("Order", 2)]);
      const chosen = shown();
      const chosenObject = page.result.selected;
      server.isAway = true;
      assert.equal(await page.result.refresh(), true);
      await settle();
      assert.deepEqual(shown(), chosen);
      await pass(5_000);
      assert.deepEqual(shown(), { ...chosen, notReadSinceMs: readAtMs });
      server.isAway = false;
      server.stored = structuredClone(server.stored);
      await pass(10_000);
      assert.deepEqual(shown(), chosen);
      assert.equal(page.result.selected, chosenObject, "a form below the version that is read once more does not begin anew");
      page.leave();
    });
  }
});

test("another version of the list that is shown can be chosen while nothing can be read, and another process shows nothing of the former", async (t) => {
  const { address, page, pass, server, settle, shown } = await opened(t, { process: "Order", version: 2 }, [definition("Order", 1), definition("Order", 2), definition("Invoice", 2)]);
  server.isAway = true;
  address.search = { process: "Order", version: 1 };
  page.draw();
  assert.equal(shown().selected, null, "until the answer the former version is not shown for the asked one");
  await settle();
  assert.deepEqual(shown(), { selected: "Order 1", versions: [1, 2], error: null, notReadSinceMs: null });
  address.search = { process: "Invoice", version: 2 };
  page.draw();
  const nothing = { selected: null, versions: [], notReadSinceMs: null };
  assert.deepEqual(shown(), { ...nothing, error: null });
  await settle();
  assert.deepEqual(shown(), { ...nothing, error: "The definitions could not be read." });
  await pass(10_000);
  assert.deepEqual(shown(), { ...nothing, error: "The definitions could not be read." });
  address.search = { process: "Order", version: 9 };
  page.draw();
  await settle();
  assert.equal(shown().selected, null, "a version that is in no list is not guessed");
  page.leave();
});

test("a person who asks for another process and then stays for the sake of a half-filled form still has that form", async (t) => {
  const { address, page, pass, server, settle, shown } = await opened(t, { process: "Order", version: 1 }, [definition("Order", 1), definition("Invoice", 2)]);
  const [before, form, stayed] = [shown(), page.result.selected, address.search];
  server.held = new Promise(() => undefined);
  const unanswered = page.result.refresh();
  await settle();
  assert.equal(page.result.loading, true);
  await page.result.openDefinition(definition("Invoice", 2));
  // The page asks before the address changes, and here the answer was to stay.
  address.search = stayed;
  page.draw();
  await settle();
  assert.deepEqual(shown(), before);
  assert.equal(page.result.selected, form);
  assert.equal(page.result.loading, false, "the reading that was given up is waited for no more");
  void unanswered;
  server.held = null;
  await pass(5_000);
  assert.deepEqual(shown(), before);
  page.leave();
});

test("a list that was read and does not have the asked process takes the selection away, which is an answer and no failure", async (t) => {
  const { page, server, settle, shown } = await opened(t, { process: "Order", version: 1 }, [definition("Order", 1)]);
  server.stored = [definition("Invoice", 1)];
  await page.result.refresh();
  await settle();
  assert.deepEqual(shown(), { selected: null, versions: [], error: "Definition unavailable. This process is not in the published definition list.", notReadSinceMs: null });
  page.leave();
});

test("a page whose lists never came shows what was deployed, and says that they do not come", async (t) => {
  const { page, pass, server, settle, shown } = await opened(t, {}, [], true);
  assert.deepEqual(shown(), { selected: null, versions: [], error: "The definitions could not be read.", notReadSinceMs: null });
  await pass(60_000);
  server.deploys = async () => deployed(definition("Order", 3));
  assert.equal(await page.result.deploy(input), true);
  await settle();
  await pass(5_000);
  assert.deepEqual(shown(), { selected: "Order 3", versions: [3], error: null, notReadSinceMs: readAtMs + 60_000 });
  page.leave();
});

test("a version that is not in use yet stays told so when the lists do not come after a deployment", async (t) => {
  const { page, server, settle, shown } = await opened(t, { process: "Order", version: 1 }, [definition("Order", 1), definition("Order", 2)], false, [2]);
  assert.deepEqual(page.result.pendingVersions, [2]);
  server.isAway = true;
  server.deploys = async () => deployed(definition("Order", 3));
  assert.equal(await page.result.deploy(input), true);
  await settle();
  assert.deepEqual([shown().versions, page.result.pendingVersions], [[1, 2, 3], [2]]);
  server.deploys = async () => deployed(definition("Order", 2));
  await page.result.deploy(input);
  await settle();
  assert.deepEqual(page.result.pendingVersions, [], "one that is deployed is in use");
  page.leave();
});

test("lists that are hours old are told so from the first moment of the return, and as not read again from the first failure", async (t) => {
  const { page, pass, server, settle, shown } = await opened(t, { process: "Order", version: 1 }, [definition("Order", 1)]);
  assert.equal(page.result.oldSinceMs, null);
  await pass(3 * 60 * 60_000);
  const { promise, resolve } = Promise.withResolvers<void>();
  server.held = promise;
  server.isAway = true;
  void page.result.refresh();
  await settle();
  assert.deepEqual([page.result.oldSinceMs, shown().notReadSinceMs, shown().selected], [readAtMs, null, "Order 1"]);
  resolve();
  await settle();
  assert.deepEqual([page.result.oldSinceMs, shown().notReadSinceMs, shown().selected], [null, readAtMs, "Order 1"]);
  page.leave();
});

test("processes and versions that the lists lack are told as many as the last reading counted", async (t) => {
  const { page, pass, server } = await opened(t, { process: "Order", version: 1 }, [definition("Order", 1)]);
  const told = () => [page.result.unnamedDefinitions, page.result.unnamedVersions];
  assert.deepEqual(told(), [undefined, undefined]);
  server.unnamed = { unnamed: 2 };
  await page.result.refresh();
  await pass(0);
  assert.deepEqual(told(), [2, 2]);
  server.unnamed = {};
  await page.result.refresh();
  await pass(0);
  assert.deepEqual(told(), [undefined, undefined]);
  page.leave();
});

test("an address of an older version opens it although the newest of its process cannot be read", async (t) => {
  const { address, page, server, settle, shown } = await opened(t, { process: "Order", version: 1 }, [definition("Order", 1), definition("Invoice", 1)]);
  server.unread.add("Order");
  await page.result.refresh();
  await settle();
  assert.deepEqual(shown(), { selected: "Order 1", versions: [1], error: null, notReadSinceMs: null });
  address.search = { process: "Order", version: 2 };
  page.draw();
  await settle();
  assert.deepEqual([shown().selected, shown().error], [null, "Definition version unavailable. Choose a retained version."], "the one that cannot be read is not replaced by another");
  address.search = { process: "Unknown", version: 1 };
  page.draw();
  await settle();
  assert.deepEqual([shown().selected, shown().error], [null, "Definition unavailable. This process is not in the published definition list."]);
  page.leave();
});
