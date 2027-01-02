/** What a person sees whose sign-in ends while a form is open, or beside whom somebody else signs in, and that nothing they typed is lost. */
import { expect, test } from "@playwright/test";
import type { BrowserContext, Page } from "@playwright/test";

import { fixtureLabels, installPublicApiFixtures } from "./fixtures.ts";

type Session = { person: string | null; isRedirected?: boolean; isOperator?: boolean };

/** Opens a tab behind a gateway whose `session` all tabs of the browser share, as they do its cookie; each change that the platform took goes to `done`. */
async function openTab(context: BrowserContext, session: Session, done: string[]): Promise<Page> {
  const page = await context.newPage();
  await installPublicApiFixtures(page);
  await page.route("**/api/v1/**", async (route) => {
    const request = route.request();
    if (session.person === null) {
      return await route.fulfill(session.isRedirected === true
        ? { status: 302, headers: { location: "/signed-out.html" } }
        : { status: 401, contentType: "text/html", body: "<h1>Sign in</h1>" });
    }
    const person = encodeURIComponent(session.person);
    if (new URL(request.url()).pathname === "/api/v1/me") {
      return await route.fulfill({
        headers: { "Bpmn-Person": person },
        json: { person: session.person, groups: session.isOperator === true ? ["operators", "reviewers"] : ["reviewers"], isOperator: session.isOperator === true, signIn: { kind: "gateway", signOutUrl: "/signed-out.html" } },
      });
    }
    if (request.method() === "GET") return await route.fallback();
    if (request.headers()["bpmn-page-person"] !== person) {
      return await route.fulfill({ status: 409, headers: { "Bpmn-Person": person }, json: { error: { code: "personChanged", message: "Nothing was done." } } });
    }
    done.push(`${request.postData() ?? ""} by ${session.person}`);
    return await route.fallback();
  });
  await page.goto("/");
  return page;
}

/** A browser without a window counts every tab as seen, so a test says itself that the person came back to one. */
async function comeBackTo(page: Page): Promise<void> {
  await page.bringToFront();
  await page.evaluate(() => { document.dispatchEvent(new Event("visibilitychange")); });
}

async function editTask(page: Page): Promise<void> {
  await page.getByRole("button", { name: `Edit task: ${fixtureLabels.task}`, exact: true }).click();
  await page.getByRole("radio", { name: "False", exact: true }).press("Space");
  await expect(page.getByRole("radio", { name: "False", exact: true })).toBeChecked();
}

for (const isRedirected of [false, true]) {
  test(`a sign-in that ends while a form is open, told by ${isRedirected ? "a redirect" : "a 401"}, loses nothing that was entered @responsive`, async ({ context }) => {
    const session: Session = { person: "Anna Ärmel", isRedirected };
    const done: string[] = [];
    const page = await openTab(context, session, done);
    await expect(page.getByRole("complementary")).toContainText("Signed in as Anna Ärmel");
    await expect(page.getByRole("link", { name: "Sign out", exact: true })).toHaveAttribute("href", "/signed-out.html");
    await editTask(page);

    session.person = null;
    await page.getByRole("button", { name: "Complete task", exact: true }).click();
    await expect(page.getByRole("alert")).toHaveText("This did nothing, because your sign-in has ended. Sign in in a new tab, then send it again.");
    const notice = page.getByText("Your sign-in has ended. What you entered is still here.", { exact: false });
    await expect(notice).toBeVisible();
    await expect(page.getByRole("radio", { name: "False", exact: true })).toBeChecked();

    const opened = page.waitForEvent("popup");
    await page.getByRole("link", { name: "Sign in in a new tab", exact: true }).click();
    await (await opened).close();
    session.person = "Anna Ärmel";
    await comeBackTo(page);
    await expect(notice).toHaveCount(0);
    await expect(page.getByRole("radio", { name: "False", exact: true })).toBeChecked();
    await page.getByRole("button", { name: "Complete task", exact: true }).click();
    await expect.poll(() => done.length).toBe(1);
    expect(done[0]).toContain('"value":{"kind":"boolean","value":false}');
    expect(done[0]).toContain("by Anna Ärmel");
  });
}

test("once somebody else signs in in a second tab, the first one does nothing in their name, keeps what was entered, and goes on when its person is back", async ({ context }) => {
  const session: Session = { person: "Anna" };
  const done: string[] = [];
  const annas = await openTab(context, session, done);
  await editTask(annas);

  session.person = "Bob";
  const bobs = await openTab(context, session, done);
  await expect(bobs.getByRole("complementary")).toContainText("Signed in as Bob");
  await annas.bringToFront();
  await annas.getByRole("button", { name: "Complete task", exact: true }).click();
  await expect(annas.getByRole("alert")).toHaveText("This did nothing, because this page was not opened for the person who is signed in now.");
  const notice = annas.getByText("Bob is signed in now, but this page was opened for Anna.", { exact: false });
  await expect(notice).toBeVisible();
  await expect(annas.getByRole("complementary")).toContainText("Signed in as Anna");
  await expect(annas.getByRole("radio", { name: "False", exact: true })).toBeChecked();
  expect(done).toEqual([]);

  session.person = "Anna";
  await comeBackTo(annas);
  await expect(notice).toHaveCount(0);
  await annas.getByRole("button", { name: "Complete task", exact: true }).click();
  await expect.poll(() => done.length).toBe(1);
  expect(done[0]).toContain("by Anna");
});

test("a part that is first opened after the sign-in ended says so in its place and comes with another try, and the list of tasks stays", async ({ context }) => {
  const session: Session = { person: "Anna", isOperator: true };
  const page = await openTab(context, session, []);
  const edit = page.getByRole("button", { name: `Edit task: ${fixtureLabels.task}`, exact: true });
  await expect(edit).toBeVisible();

  session.person = null;
  await edit.click();
  const tasks = page.getByRole("region", { name: "Tasks", exact: true });
  await expect(tasks.getByRole("alert")).toHaveText("This part of the page could not be loaded. Your sign-in has ended. The rest of the page is still there. Try again once you are signed in.");
  await tasks.getByRole("button", { name: "← Back to tasks", exact: true }).click();
  await expect(edit).toBeFocused();
  await edit.click();
  session.person = "Anna";
  await tasks.getByRole("button", { name: "Try again", exact: true }).click();
  await expect(page.getByRole("button", { name: "Complete task", exact: true })).toBeVisible();

  session.person = null;
  await page.getByRole("link", { name: "Definitions", exact: true }).click();
  const gone = page.getByRole("alert").filter({ visible: true });
  await expect(gone).toContainText("Your sign-in has ended.");
  session.person = "Anna";
  await page.getByRole("button", { name: "Try again", exact: true }).click();
  await expect(gone).toHaveCount(0);
  await expect(page.getByRole("button", { name: "Add BPMN definition", exact: true })).toBeVisible();
  await expect(page.getByText("You are signed in again. What you entered is still here.", { exact: true })).toBeAttached();
});

test("the line on the sign-in stays in sight in a narrow window however far down the page is read, and leaves room for it", async ({ context }) => {
  const session: Session = { person: "Anna" };
  const page = await openTab(context, session, []);
  await page.setViewportSize({ width: 320, height: 480 });
  session.person = "A person with a rather long name";
  await comeBackTo(page);
  const line = page.getByText("is signed in now, but this page was opened for Anna.", { exact: false });
  await expect(line).toBeVisible();
  await page.evaluate(() => { window.scrollTo(0, document.documentElement.scrollHeight); });
  await expect(line).toBeInViewport();
  expect((await line.locator("..").boundingBox())!.height).toBeLessThan(240);
});

test("the browser asks before Sign out and a reload take an entry away that was not sent, and only then", async ({ context }) => {
  const page = await openTab(context, { person: "Anna" }, []);
  const asked: string[] = [];
  page.on("dialog", (dialog) => {
    asked.push(dialog.type());
    void dialog.dismiss();
  });
  await page.reload();
  await expect(page.getByRole("button", { name: `Edit task: ${fixtureLabels.task}`, exact: true })).toBeVisible();
  // What is typed into a search is not sent anywhere.
  await page.getByRole("search").getByRole("textbox").fill(fixtureLabels.task);
  await page.reload();
  expect(asked).toEqual([]);

  await editTask(page);
  await page.getByRole("link", { name: "Sign out", exact: true }).click();
  await expect.poll(() => asked).toEqual(["beforeunload"]);
  await expect(page.getByRole("radio", { name: "False", exact: true })).toBeChecked();
  await page.getByRole("button", { name: "Complete task", exact: true }).click();
  await expect(page.getByRole("heading", { name: "Tasks", exact: true })).toBeVisible();
  await page.getByRole("link", { name: "Sign out", exact: true }).click();
  await page.waitForURL("**/signed-out.html");
  expect(asked).toEqual(["beforeunload"]);
});

test("where nobody signs in, the page says so openly, also in a narrow window", async ({ page }) => {
  await installPublicApiFixtures(page);
  await page.goto("/");
  const openly = page.getByText("Everyone who opens this page acts as demo-user.", { exact: true });
  await expect(openly).toBeVisible();
  await page.setViewportSize({ width: 600, height: 900 });
  await expect(openly).toBeVisible();
});
