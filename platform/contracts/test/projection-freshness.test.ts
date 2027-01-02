import assert from "node:assert/strict";
import { test } from "node:test";

import {
  decodeProjectionFreshness,
  ProjectionFreshnessHttpHeader,
  projectionFreshnessResponseHeaders,
} from "@bpmn-lean/platform-contracts";

test("formats the exact projection freshness response headers", () => {
  assert.deepEqual(
    projectionFreshnessResponseHeaders({
      observedAfterEpochMs: 1_723_891_200_000,
      nowEpochMs: 1_723_891_205_000,
      maxAgeMs: 30_000,
    }),
    {
      [ProjectionFreshnessHttpHeader.ObservedAfterEpochMs]: "1723891200000",
      [ProjectionFreshnessHttpHeader.NowEpochMs]: "1723891205000",
      [ProjectionFreshnessHttpHeader.MaxAgeMs]: "30000",
    },
  );
});

test("rejects unsafe, negative, and zero projection freshness values", () => {
  for (const value of [
    { observedAfterEpochMs: -1, nowEpochMs: 1, maxAgeMs: 1 },
    { observedAfterEpochMs: 0.5, nowEpochMs: 1, maxAgeMs: 1 },
    { observedAfterEpochMs: Number.MAX_SAFE_INTEGER + 1, nowEpochMs: 1, maxAgeMs: 1 },
    { observedAfterEpochMs: 0, nowEpochMs: 0.5, maxAgeMs: 1 },
    { observedAfterEpochMs: 0, nowEpochMs: 1, maxAgeMs: 0 },
    { observedAfterEpochMs: 0, nowEpochMs: 1, maxAgeMs: 1.5 },
    { observedAfterEpochMs: 0, nowEpochMs: 1, maxAgeMs: Number.MAX_SAFE_INTEGER + 1 },
  ]) {
    assert.throws(() => projectionFreshnessResponseHeaders(value), TypeError);
  }
});

test("reads back what the headers tell, nothing where there are none, and refuses a part of them or a damaged one", () => {
  const freshness = { observedAfterEpochMs: 1_723_891_200_000, nowEpochMs: 1_723_891_205_000, maxAgeMs: 30_000 };
  const headers = projectionFreshnessResponseHeaders(freshness);
  assert.deepEqual(decodeProjectionFreshness(new Headers(headers)), freshness);
  assert.equal(decodeProjectionFreshness(new Headers()), null);
  for (const name of Object.values(ProjectionFreshnessHttpHeader)) {
    for (const text of [null, "", "-1", "1.5", "soon"]) {
      const damaged = new Headers(headers);
      if (text === null) damaged.delete(name);
      else damaged.set(name, text);
      assert.throws(() => decodeProjectionFreshness(damaged), TypeError, `${name}: ${String(text)}`);
    }
  }
});
