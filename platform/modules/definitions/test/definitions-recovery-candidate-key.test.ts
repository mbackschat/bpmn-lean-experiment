import assert from "node:assert/strict";
import { test } from "node:test";

import {
  DefinitionsRecoveryFamily,
  decodeDefinitionsRecoveryCandidateKey,
  encodeDefinitionsRecoveryCandidateKey,
  PostgresqlDefinitionsRecoveryCandidateSource,
} from "@bpmn-lean/platform-definitions";
import { isUnrecoverableKey } from "@bpmn-lean/platform-recovery-runtime";

test("recovery candidate keys preserve full Unicode and composite Schedule identity", () => {
  const candidates = [
    {
      family: DefinitionsRecoveryFamily.EngineRegistration,
      processId: "process\u0000😀",
    },
    {
      family: DefinitionsRecoveryFamily.ConfirmedRegistration,
      processInstanceId: "confirmed\u0000😀",
    },
    {
      family: DefinitionsRecoveryFamily.DirectStart,
      processInstanceId: "direct\u0000😀",
    },
    {
      family: DefinitionsRecoveryFamily.Schedule,
      reference: {
        processId: "process\u0000segment",
        version: 7,
        scheduleId: "schedule\u0000😀",
      },
    },
    {
      family: DefinitionsRecoveryFamily.MessageStart,
      publicationId: "publication\u0000😀",
    },
    {
      family: DefinitionsRecoveryFamily.TimerStart,
      processId: "process\u0000😀",
    },
    {
      family: DefinitionsRecoveryFamily.HistoryDays,
      reference: { processId: "process\u0000😀", version: 7 },
    },
  ] as const;

  for (const candidate of candidates) {
    const encoded = encodeDefinitionsRecoveryCandidateKey(candidate);
    const detached = Uint8Array.from(encoded);
    assert.deepEqual(
      decodeDefinitionsRecoveryCandidateKey(candidate.family, detached),
      candidate,
    );
    detached.fill(0);
    assert.notDeepEqual(encoded, detached);
  }
});

test("a page serves the readable keys beside one that does not decode and one longer than a lease can name", async () => {
  // Each U+0001 takes six bytes in the key: 682 of them are the longest that fit.
  const ids = ["\u0001".repeat(682), "\u0001".repeat(683), "sound"];
  const source = new PostgresqlDefinitionsRecoveryCandidateSource({
    query: async () => ({
      rowCount: 4,
      rows: [Uint8Array.of(0xff), ...ids.map((id) => Buffer.from(id))].map((publication_id) => ({ publication_id, wrapped: false })),
    }),
  } as never);
  const keys = await source.listCandidateKeys(DefinitionsRecoveryFamily.MessageStart, 10);
  assert.deepEqual(keys.map(isUnrecoverableKey), [true, false, true, false]);
  assert.deepEqual(
    keys.filter((key) => !isUnrecoverableKey(key)).map((key) => decodeDefinitionsRecoveryCandidateKey(DefinitionsRecoveryFamily.MessageStart, key)),
    [ids[0], ids[2]].map((publicationId) => ({ family: DefinitionsRecoveryFamily.MessageStart, publicationId })),
  );
});

test("recovery candidate keys reject noncanonical JSON and family-shape drift", () => {
  assert.throws(
    () => decodeDefinitionsRecoveryCandidateKey(
      DefinitionsRecoveryFamily.MessageStart,
      new TextEncoder().encode('["publication\\u002did"]'),
    ),
    /not canonical JSON/u,
  );
  assert.throws(
    () => decodeDefinitionsRecoveryCandidateKey(
      DefinitionsRecoveryFamily.Schedule,
      encodeDefinitionsRecoveryCandidateKey({
        family: DefinitionsRecoveryFamily.MessageStart,
        publicationId: "publication-id",
      }),
    ),
    /wrong shape/u,
  );
});
