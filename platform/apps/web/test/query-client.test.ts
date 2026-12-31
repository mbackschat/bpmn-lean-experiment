import assert from "node:assert/strict";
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
