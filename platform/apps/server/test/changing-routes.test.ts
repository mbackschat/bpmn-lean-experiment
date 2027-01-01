import assert from "node:assert/strict";
import { glob, readFile } from "node:fs/promises";
import { test } from "node:test";

import { PublicApiErrorCode } from "@bpmn-lean/platform-contracts";

import { changingRoutes, namedMethods } from "./support/changing-routes.ts";
import type { ChangingRoute } from "./support/changing-routes.ts";
import { repositoryFile, withSilenceableServer } from "./support/silenceable-server.ts";
import type { Answer } from "./support/silenceable-server.ts";

test("every route that changes something names who may use it", async () => {
  const platform = repositoryFile("platform/");
  const named: Record<string, Record<string, number>> = {};
  for await (const file of glob(["modules/*/src/**/*.ts", "foundation/*/src/**/*.ts", "apps/server/src/**/*.ts", "apps/recovery-worker/src/**/*.ts"], { cwd: platform })) {
    for (const [, method] of (await readFile(new URL(file, platform), "utf8")).matchAll(/["'`](DELETE|PATCH|POST|PUT)["'`]/gu)) {
      const counts = named[file] ??= {};
      counts[method!] = (counts[method!] ?? 0) + 1;
    }
  }
  assert.deepEqual(named, namedMethods, "name a route that is new in `changingRoutes`, with who may use it, and then count its method");
  const told = (pairs: readonly (readonly [string, string])[]) => [...new Set(pairs.map((pair) => pair.join(" ")))].toSorted();
  assert.deepEqual(
    told(changingRoutes.map(({ file, method }) => [file, method])),
    told(Object.entries(named).flatMap(([file, counts]) => Object.keys(counts).map((method) => [file, method] as const))),
  );
});

const isForbidden = ({ status, body }: Answer): boolean =>
  status === 403 && (body as Readonly<{ error: Readonly<{ code: string }> }>).error.code === PublicApiErrorCode.Forbidden;
/** Whether no route has the address, or none takes the method there. */
const isUnknown = ({ status, body }: Answer): boolean =>
  status === 405 || (body as Readonly<{ error?: Readonly<{ message: string }> }>).error?.message === "Resource not found.";

test("the server refuses each route of the operations group to everybody else, and no other route", async () => {
  await withSilenceableServer(async ({ actAs, failures, send }) => {
    const askAll = async (): Promise<readonly ChangingRoute[]> => {
      const refused: ChangingRoute[] = [];
      for (const route of changingRoutes) {
        const answer = await send(route.method, route.path, ...(route.body === undefined ? [] : [route.body]));
        assert.equal(isUnknown(answer), false, `${route.method} ${route.path}: ${JSON.stringify(answer)}`);
        if (isForbidden(answer)) refused.push(route);
      }
      return refused;
    };
    await actAs("reviewers");
    assert.deepEqual(await askAll(), changingRoutes.filter(({ mayUse }) => mayUse === "operationsGroup"));
    await actAs("operators");
    assert.deepEqual(await askAll(), []);
    assert.deepEqual(failures.reports, []);
  });
});
