import assert from "node:assert/strict";
import { test } from "node:test";

import { createElement } from "react";
import { renderToStaticMarkup } from "react-dom/server";

import { LaterPart, partFile } from "../src/later-part.ts";

const failedWith = (error: unknown): LaterPart => {
  const part = new LaterPart({ loading: "Loading…", children: createElement("p", null, "The part") });
  part.state = LaterPart.getDerivedStateFromError(error);
  return part;
};

test("a part whose file did not arrive says so in its own place, and what a reload costs", async () => {
  const error = await partFile(Promise.reject(new TypeError("Failed to fetch dynamically imported module"))).catch((reason: unknown) => reason);
  const html = renderToStaticMarkup(failedWith(error).render());
  assert.match(html, /^<p role="alert">This part of the page could not be loaded\./u);
  assert.match(html, /submit or copy what you entered first\. Then reload the page/u);
  assert.doesNotMatch(html, /fetch|module/u);
});

test("a part that loads is shown, and a fault in its own code is not called a failed load", async () => {
  assert.equal(await partFile(Promise.resolve("file")), "file");
  assert.equal(renderToStaticMarkup(createElement(LaterPart, { loading: "Loading…", children: createElement("p", null, "The part") })), "<p>The part</p>");
  const fault = new RangeError("a fault of the part");
  assert.throws(() => failedWith(fault).render(), fault);
});
