/** What the page does when its sign-in ends, when somebody else signs in and when the first person is back, and that nothing typed or sent is mistaken then. */
import assert from "node:assert/strict";
import { test } from "node:test";
import type { TestContext } from "node:test";

import type { DeployedDefinitionVersion, PublicUnknownInstance } from "@bpmn-lean/platform-contracts";

import { createBrowserFetch } from "../src/browser-fetch.ts";
import { adviseUnlessRefused } from "../src/definition-submission-advice.ts";
import { DefinitionStartAttempts } from "../src/definition-start-attempt.ts";
import { IncidentActionOperation, refusedIncidentActionMessage } from "../src/incident-action-operation.ts";
import type { IncidentActionRefusal } from "../src/incident-action-operation.ts";
import { submitCancellation } from "../src/instance-cancellation.ts";
import { OpenRequestKind, OpenRequests, tabStorage } from "../src/open-requests.ts";
import { NotAdmittedError, PagePerson, pagePerson } from "../src/page-person.ts";
import { loadAnewWhenShownAgain, useSignedInPerson } from "../src/signed-in-person.ts";
import { failedChangeText } from "../src/timer-starts-api.ts";
import { releaseOf, submitInstanceRelease } from "../src/unknown-instance-release.ts";
import { outdatesTaskDetail, resolveCompletionError } from "../src/work-completion-operation.ts";
import { pageOf, settled, visibleBrowser } from "./hook-page.ts";

const origin = "https://platform.test/";
const ended = "This did nothing, because your sign-in has ended. Sign in in a new tab, then send it again.";
const notForThisPage = "page was not opened for the person who is signed in now.";

const json = (body: object, status = 200, person: string | null = null): Response =>
  new Response(JSON.stringify(body), { status, headers: { "content-type": "application/json", ...(person === null ? {} : { "Bpmn-Person": person }) } });
const refusal = (status: number, code: string, message: string, person: string | null = null): Response => json({ error: { code, message } }, status, person);

/** A redirect as a browser hands it to a page that does not follow one, which no constructor makes. */
const redirect = (): Response => Object.defineProperties(new Response(null), { type: { value: "opaqueredirect" }, status: { value: 0 } });

/** The gateway with the platform behind it, where `signedIn` is at the browser; each tab of it is one `tab()`. */
function gateway(t: TestContext) {
  const state: { signedIn: string | null; redirects: boolean } = { signedIn: "Anna", redirects: false };
  const sent: [method: string, pagePerson: string | null, redirect: RequestRedirect | undefined][] = [];
  const done: string[] = [];
  t.mock.method(globalThis, "fetch", async (_input: unknown, init: RequestInit = {}) => {
    const [method, page] = [init.method ?? "GET", new Headers(init.headers).get("Bpmn-Page-Person")];
    sent.push([method, page, init.redirect]);
    const person = state.signedIn;
    if (person === null) return state.redirects ? redirect() : new Response("<html>Sign in</html>", { status: 401 });
    if (method !== "GET" && page !== person) return refusal(409, "personChanged", "Nothing was done.", person);
    if (method !== "GET") done.push(`${method} by ${person}`);
    return json({ for: person }, 200, person);
  });
  const tab = () => {
    const person = new PagePerson();
    const ask = createBrowserFetch(person);
    return { person, read: async () => await (await ask(origin)).json() as unknown, change: async () => await ask(origin, { method: "PUT", body: "{}" }), ask };
  };
  return { state, sent, done, tab };
}

const refusedWith = (message: string | RegExp) => (error: unknown): boolean => {
  assert.ok(error instanceof NotAdmittedError, String(error));
  if (typeof message === "string") assert.equal(error.message, message);
  else assert.match(error.message, message);
  return true;
};

test("the page says with each change for whom it was opened, which is whom the first answer named, and follows no redirect", async (t) => {
  const { sent, tab } = gateway(t);
  const { read, change, person } = tab();
  assert.equal(person.state().person, null);
  await read();
  await change();
  assert.deepEqual(sent, [["GET", null, "manual"], ["PUT", "Anna", "manual"]]);
  assert.deepEqual(person.state(), { person: "Anna", signIn: null, hindrance: null, isBack: false });
});

test("a sign-in that ended is told of readings and changes alike, by a 401 and by a redirect, until an answer comes for the same person again", async (t) => {
  const { state, tab, done } = gateway(t);
  const { read, change, person } = tab();
  await read();
  const told: (string | null)[] = [];
  t.after(person.watch(() => { told.push(person.state().hindrance?.kind ?? null); }));
  for (const redirects of [false, true]) {
    Object.assign(state, { signedIn: null, redirects });
    await assert.rejects(read(), refusedWith("Your sign-in has ended."));
    await assert.rejects(change(), refusedWith(ended));
    state.signedIn = "Anna";
    assert.deepEqual(await read(), { for: "Anna" });
  }
  assert.deepEqual(told, ["ended", null, "ended", null]);
  await change();
  assert.deepEqual(done, ["PUT by Anna"]);
});

test("once another person signs in in a second tab, the first shows nothing of theirs, sends nothing in their name, and goes on when its own person is back", async (t) => {
  const { state, sent, done, tab } = gateway(t);
  const first = tab();
  await first.read();
  state.signedIn = "Bob";
  const second = tab();
  assert.deepEqual(await second.read(), { for: "Bob" });
  await second.change();

  await assert.rejects(first.change(), refusedWith(`This did nothing, because this ${notForThisPage}`));
  assert.deepEqual(first.person.state(), { person: "Anna", signIn: null, hindrance: { kind: "otherPerson", person: "Bob" }, isBack: false });
  const before = sent.length;
  await assert.rejects(first.read(), refusedWith(`This ${notForThisPage}`));
  await assert.rejects(first.change(), refusedWith(/^This did nothing/u));
  assert.equal(sent.length, before, "nothing leaves the page any more");

  const whoever = createBrowserFetch(first.person, true);
  await assert.rejects(whoever(origin), refusedWith(`This ${notForThisPage}`));
  state.signedIn = "Anna";
  await (await whoever(origin)).json();
  await first.change();
  assert.deepEqual(done, ["PUT by Bob", "PUT by Anna"]);
  await assert.rejects(second.read(), refusedWith(`This ${notForThisPage}`));
});

test("a reading that is answered for another person is no answer for the page, also where a change told nobody before", async (t) => {
  const { state, tab } = gateway(t);
  const { read, person } = tab();
  await read();
  state.signedIn = "J%C3%BCrgen";
  await assert.rejects(read(), refusedWith(`This ${notForThisPage}`));
  assert.deepEqual(person.state().hindrance, { kind: "otherPerson", person: "J%C3%BCrgen" });
});

test("a change that was taken under another name is never told as one that did nothing", async (t) => {
  const person = new PagePerson();
  person.named("Anna");
  for (const answer of [() => json({ state: "committed" }, 200, "Bob"), () => refusal(409, "conflict", "Somebody else has it.", "Bob"), () => refusal(500, "internalFailure", "Internal server error.", "Bob")]) {
    person.named("Anna");
    t.mock.method(globalThis, "fetch", async () => answer());
    const given = await createBrowserFetch(person)(origin, { method: "PUT" });
    assert.deepEqual(await given.json(), await answer().json());
    assert.equal(person.state().hindrance?.kind, "otherPerson");
  }
});

test("where the gateway does not name the person, the page has the platform's words for it, and every other refusal goes to who asked", async (t) => {
  const person = new PagePerson();
  const ask = createBrowserFetch(person);
  const answers = { now: () => refusal(403, "personNotNamed", "Tell whoever runs the platform.") };
  t.mock.method(globalThis, "fetch", async () => answers.now());
  await assert.rejects(ask(origin), refusedWith("Tell whoever runs the platform."));
  await assert.rejects(ask(origin, { method: "POST" }), refusedWith("This did nothing. Tell whoever runs the platform."));
  assert.deepEqual(person.state().hindrance, { kind: "notNamed", message: "Tell whoever runs the platform." });

  for (const [answer, body] of [
    [() => refusal(403, "forbidden", "You may not.", "Anna"), /You may not/u], [() => new Response("<html>Forbidden</html>", { status: 403 }), /html/u], [() => new Response("null", { status: 409 }), /null/u],
  ] as const) {
    answers.now = answer;
    for (const method of ["GET", "DELETE"]) assert.match(await (await ask(origin, { method })).text(), body);
  }
  assert.equal(person.state().hindrance, null);
});

const definition = { processId: "Order", version: 1 } as DeployedDefinitionVersion;
const notAdmitted = new NotAdmittedError(ended);

test("of what was sent for the first time the page says that it did nothing and lets it go, and of a repeat it leaves the first sending open", async () => {
  const start = async (...failures: readonly Error[]) => {
    const requests = new OpenRequests({ getItem: () => null, setItem: () => undefined });
    const attempts = new DefinitionStartAttempts(() => "start-1", async () => undefined, requests);
    const told: string[] = [];
    for (const failure of failures) await attempts.start({ start: async () => { throw failure; } }, definition, {} as never).catch((error: unknown) => { told.push((error as Error).message); });
    return { told: told.at(-1), isOpen: requests.open(OpenRequestKind.Start, definition).length === 1 };
  };
  assert.deepEqual(await start(notAdmitted), { told: ended, isOpen: false });
  const repeated = await start(new TypeError("fetch failed"), notAdmitted);
  assert.equal(repeated.isOpen, true);
  assert.notEqual(repeated.told, ended, "and how to ask after it");

  await assert.rejects(adviseUnlessRefused("Look first.", false, Promise.reject(notAdmitted)), { message: ended });
  await assert.rejects(adviseUnlessRefused("Look first.", true, Promise.reject(notAdmitted)), { message: `${ended} Look first.` });
  assert.equal(failedChangeText(notAdmitted), ended);

  const released = async (repeat: boolean) =>
    await submitInstanceRelease({ releaseInstances: async () => { throw notAdmitted; } }, "release-1", releaseOf([] as readonly PublicUnknownInstance[], false), repeat);
  assert.deepEqual(await released(false), { message: `Nothing was released. ${ended}`, tone: "error", resubmit: false });
  assert.equal((await released(true)).resubmit, true);
});

test("an action on an incident that did nothing can be chosen again, and one whose first sending is open stays with the page", async () => {
  const failures: Error[] = [];
  const operation = new IncidentActionOperation({ submitAction: async () => { throw failures.shift()!; } });
  const cancel = () => operation.begin("cancel-1", { kind: "cancelInstance", processInstanceId: "order-1" } as never);
  failures.push(notAdmitted);
  cancel();
  const refused = await operation.submit() as IncidentActionRefusal;
  assert.equal(refusedIncidentActionMessage(refused), `Cancel Process was refused, and this submission sent nothing to the Process. ${ended}`);
  failures.push(notAdmitted);
  cancel();
  assert.deepEqual(await submitCancellation(operation), {
    message: `The cancellation was refused, and this submission sent nothing to the Process. ${ended}`, tone: "error", resubmit: false, end: "none",
  });
  failures.push(new TypeError("fetch failed"), notAdmitted);
  cancel();
  assert.equal((await submitCancellation(operation)).resubmit, true);
  assert.equal((await submitCancellation(operation)).resubmit, true);
});

test("a completion that did nothing leaves the form as it was typed and current, so that the same entries go once more", () => {
  const operation = { actionId: "complete-1", request: {} as never, submittedBefore: false, isHeld: false };
  const resolution = resolveCompletionError(operation, notAdmitted);
  assert.deepEqual(resolution, { operation: null, closeDetail: false, view: { kind: "notAccepted", message: ended, submitAgain: true }, isUntouched: true });
  assert.equal(outdatesTaskDetail(resolution), false);

  const repeated = resolveCompletionError({ ...operation, submittedBefore: true }, notAdmitted);
  assert.deepEqual([repeated.view.kind, repeated.operation?.actionId], ["transportFailed", "complete-1"]);
});

test("what a tab keeps of open requests is there for the person who sent them alone, and only once the page knows who that is", async (t) => {
  const kept = new Map<string, string>();
  Object.defineProperty(globalThis, "sessionStorage", { configurable: true, value: { getItem: (key: string) => kept.get(key) ?? null, setItem: (key: string, value: string) => { kept.set(key, value); } } });
  t.after(() => { Reflect.deleteProperty(globalThis, "sessionStorage"); });
  const open = (requests: OpenRequests) => requests.open(OpenRequestKind.Start, definition).map(({ id }) => id);
  const send = async (requests: OpenRequests, id: string) => { (await requests.send({ kind: OpenRequestKind.Start, definition, values: id }, () => id)).unanswered(); };
  const page = () => {
    const person = new PagePerson();
    return { person, requests: new OpenRequests(tabStorage(person)) };
  };

  const annas = page();
  await send(annas.requests, "before the first answer");
  assert.deepEqual([annas.requests.isKept(), kept.size], [false, 0]);
  let changes = 0;
  annas.requests.watch(() => { changes += 1; });
  annas.person.named("Anna");
  assert.deepEqual([changes, kept.size], [0, 0], "nobody said yet whether others sign in here as well");
  annas.person.signsIn("gateway");
  assert.deepEqual([changes, annas.requests.isKept()], [1, true]);
  await send(annas.requests, "after it");

  const bobs = page();
  bobs.person.named("Bob");
  bobs.person.signsIn("gateway");
  assert.deepEqual(open(bobs.requests), []);
  await send(bobs.requests, "Bob's");

  const carlas = page();
  carlas.person.named("Carla");
  carlas.person.signsIn("gateway");
  assert.deepEqual([...kept.keys()], ["bpmnLean.openRequests.Anna", "bpmnLean.openRequests.Bob"], "a page without a request writes nothing");

  const again = page();
  assert.deepEqual(open(again.requests), []);
  again.person.named("Anna");
  again.person.signsIn("gateway");
  assert.deepEqual(open(again.requests), ["before the first answer", "after it"]);
  again.person.named("Bob");
  assert.deepEqual(open(again.requests), ["before the first answer", "after it"], "the page stays the first person's");
});

test("where everybody is the one person, a tab keeps open requests under the key that it has always had, so that an update loses none", async (t) => {
  const kept = new Map<string, string>();
  Object.defineProperty(globalThis, "sessionStorage", { configurable: true, value: { getItem: (key: string) => kept.get(key) ?? null, setItem: (key: string, value: string) => { kept.set(key, value); } } });
  t.after(() => { Reflect.deleteProperty(globalThis, "sessionStorage"); });
  // As the page before the update wrote it.
  kept.set("bpmnLean.openRequests", JSON.stringify([{ kind: "start", processId: "Order", version: 1, id: "sent before the update", sentAt: "2027-01-01T00:00:00.000Z", digest: "a".repeat(64) }]));
  const openFor = (signIn: "singleUser" | "gateway") => {
    const person = new PagePerson();
    const requests = new OpenRequests(tabStorage(person));
    person.named("demo-user");
    person.signsIn(signIn);
    return requests.open(OpenRequestKind.Start, definition).map(({ id }) => id);
  };
  assert.deepEqual([openFor("singleUser"), openFor("gateway")], [["sent before the update"], []]);
});

test("a page that the browser shows again from its memory is hidden and loaded anew, unless everybody is the one person", () => {
  const shownAgain = (signIn: "singleUser" | "gateway" | null, persisted = true) => {
    const person = new PagePerson();
    if (signIn !== null) person.signsIn(signIn);
    const page = Object.assign(new EventTarget(), { document: { body: { hidden: false } }, location: { loads: 0, reload() { this.loads += 1; } } });
    loadAnewWhenShownAgain(page as never, person);
    page.dispatchEvent(new Event("pagehide"));
    const left = page.document.body.hidden;
    page.dispatchEvent(Object.assign(new Event("pageshow"), { persisted }));
    return [left, page.document.body.hidden, page.location.loads];
  };
  assert.deepEqual([shownAgain("gateway"), shownAgain(null), shownAgain("singleUser"), shownAgain("gateway", false)], [[true, true, 1], [true, true, 1], [false, false, 0], [true, true, 0]]);
});

test("who is signed in is asked when the page opens and whenever the person comes back to it, and again by itself only until it is known", async (t) => {
  t.mock.timers.enable({ apis: ["setTimeout"] });
  const { look } = visibleBrowser(t);
  const me = { person: "Anna", groups: [], isOperator: false, signIn: { kind: "gateway" } };
  const asked: string[] = [];
  let isAway = true;
  t.mock.method(globalThis, "fetch", async (input: URL) => {
    asked.push(input.pathname);
    if (isAway) throw new TypeError("fetch failed");
    return json(me, 200, "Anna");
  });
  const page = pageOf(() => useSignedInPerson(origin));
  t.after(() => { page.leave(); });
  await settled();
  assert.deepEqual([page.result.me, asked], [null, ["/api/v1/me"]]);
  isAway = false;
  t.mock.timers.tick(30_000);
  await settled();
  assert.deepEqual([page.result.me, asked.length, pagePerson.state().signIn], [me, 2, "gateway"]);
  t.mock.timers.tick(600_000);
  await settled();
  assert.equal(asked.length, 2);
  look(false);
  look(true);
  await settled();
  assert.equal(asked.length, 3);
});

test("a part of the page can ask at once whether its person is still an operator, and an answer that comes late takes nothing back", async (t) => {
  visibleBrowser(t);
  const answers: PromiseWithResolvers<Response>[] = [];
  t.mock.method(globalThis, "fetch", async () => {
    const answer = Promise.withResolvers<Response>();
    answers.push(answer);
    return await answer.promise;
  });
  const page = pageOf(() => useSignedInPerson(origin));
  t.after(() => { page.leave(); });
  const tell = async (index: number, isOperator: boolean): Promise<boolean | undefined> => {
    answers[index]!.resolve(json({ person: "Anna", groups: [], isOperator, signIn: { kind: "gateway" } }, 200, "Anna"));
    await settled();
    return page.result.me?.isOperator;
  };
  await settled();
  assert.equal(await tell(0, true), true);
  page.result.askAgain();
  page.result.askAgain();
  await settled();
  assert.equal(answers.length, 3);
  assert.equal(await tell(2, false), false);
  assert.equal(await tell(1, true), false);
});
