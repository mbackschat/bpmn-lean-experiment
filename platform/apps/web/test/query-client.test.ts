import assert from "node:assert/strict";
import { readdir, readFile } from "node:fs/promises";
import { test } from "node:test";

import { MutationObserver, onlineManager } from "@tanstack/react-query";

import { createQueryClient } from "../src/query-client.ts";

test("a browser that takes itself for offline still sends what a person does and still reads", async (t) => {
  onlineManager.setOnline(false);
  t.after(() => onlineManager.setOnline(true));
  const client = createQueryClient();
  t.after(() => client.clear());
  const sent: string[] = [];
  void new MutationObserver(client, { mutationFn: async () => { sent.push("claim"); } }).mutate();
  void client.fetchQuery({ queryKey: ["task"], queryFn: async () => { sent.push("reading"); return null; } });
  await new Promise((resolve) => setImmediate(resolve));
  assert.deepEqual(sent.sort(), ["claim", "reading"]);
});

test("a page still reads again once the browser finds itself online", () => {
  assert.equal(createQueryClient().defaultQueryOptions({ queryKey: ["task"] }).refetchOnReconnect, true);
});

test("a reading asks once, and no source of the page says otherwise for itself", async () => {
  assert.equal(createQueryClient().defaultQueryOptions({ queryKey: ["task"] }).retry, false);
  const sources = new URL("../src/", import.meta.url);
  const files = (await readdir(sources, { recursive: true })).filter((file) => /\.tsx?$/u.test(file) && file !== "query-client.ts");
  assert.ok(files.length > 50);
  const own = /new QueryClient\(|\bretry(?:Delay)?: |\.setDefaultOptions\(|\.setQueryDefaults\(/u;
  const texts = await Promise.all(files.map(async (file) => [file, await readFile(new URL(file, sources), "utf8")] as const));
  assert.deepEqual(texts.filter(([, text]) => own.test(text)).map(([file]) => file), []);
});
