import { expect, test } from "@playwright/test";
import type { Page } from "@playwright/test";

import { installPublicApiFixtures } from "./fixtures.ts";

// The shared button takes every press but the second of a quick pair. The unit tests give the rule made-up clicks; what a
// browser says of a double click, of two taps and of a held key stands only here.
test.use({ hasTouch: true });

/** Longer than the half second within which a further press of a key or a finger still is the second of a pair. */
const pause = 600;

/**
 * An unclaimed task whose claim the server refuses, so that its button stays and takes presses again. Returns how often the claim
 * was sent, and a way to press that ends when the button is ready for the next press.
 */
async function refusedClaim(page: Page) {
  await installPublicApiFixtures(page);
  let sent = 0;
  await page.route("**/api/v1/work-tasks/**/claim", (route) => {
    sent += 1;
    return route.fulfill({ status: 503, json: { error: { code: "temporarilyUnavailable", message: "Not claimed in this fixture." } } });
  });
  await page.goto("/#/work");
  const claim = page.getByRole("row").filter({ hasText: "Validate corporate ownership evidence" }).getByRole("button", { name: "Claim", exact: true });
  await claim.scrollIntoViewIfNeeded();
  const pressed = async (press: () => Promise<void>): Promise<void> => {
    const answer = page.waitForResponse((response) => response.url().endsWith("/claim"));
    await press();
    await answer;
    await expect(claim).not.toHaveAttribute("aria-disabled", "true");
  };
  return { claim, pressed, sent: () => sent };
}

/** Time in which a press that was wrongly taken would have sent its request. */
const settled = (page: Page) => page.waitForTimeout(150);

test("a double click and a double tap on a button press it once, and a press after a pause counts", async ({ page }) => {
  const { claim, pressed, sent } = await refusedClaim(page);

  await pressed(() => claim.click());
  // What a browser says of the second click of a double click, wherever the answer has put the button meanwhile.
  await claim.hover();
  await page.mouse.down({ clickCount: 2 });
  await page.mouse.up({ clickCount: 2 });
  await settled(page);
  expect(sent()).toBe(1);
  await pressed(() => claim.click());
  expect(sent()).toBe(2);

  await page.waitForTimeout(pause);
  await pressed(() => claim.tap());
  await claim.tap();
  await settled(page);
  expect(sent()).toBe(3);
  await page.waitForTimeout(pause);
  await pressed(() => claim.tap());
  expect(sent()).toBe(4);
});

for (const key of ["Enter", " "]) {
  test(`a held ${key === " " ? "Space" : key} presses a button once, and a press after a pause counts`, async ({ page }) => {
    const { claim, sent } = await refusedClaim(page);
    await claim.focus();

    // A key that is already down is sent as one that the browser repeats.
    await page.keyboard.down(key);
    await page.waitForTimeout(pause);
    for (let repeat = 0; repeat < 3; repeat += 1) {
      await page.keyboard.down(key);
      await settled(page);
    }
    await page.keyboard.up(key);
    await page.waitForTimeout(pause);
    expect(sent()).toBe(1);

    await page.keyboard.press(key);
    await expect.poll(sent).toBe(2);
  });
}

test("the second of two taps presses nothing where the first has moved another button under the finger", async ({ page }) => {
  await installPublicApiFixtures(page);
  await page.goto("/");
  await page.getByRole("link", { name: "Definitions" }).click();
  await page.getByRole("button", { name: "Add input", exact: true }).click();
  await page.getByRole("button", { name: "Add input", exact: true }).click();
  const rows = page.getByRole("button", { name: /^Remove input \d$/u });
  await expect(rows).toHaveCount(2);
  await rows.first().scrollIntoViewIfNeeded();
  const box = (await rows.first().boundingBox())!;
  const [x, y] = [box.x + box.width / 2, box.y + box.height / 2];

  await page.touchscreen.tap(x, y);
  await expect(rows).toHaveCount(1);
  await page.touchscreen.tap(x, y);
  await page.waitForTimeout(pause);
  await expect(rows).toHaveCount(1);
  await rows.first().tap();
  await expect(rows).toHaveCount(0);
});
