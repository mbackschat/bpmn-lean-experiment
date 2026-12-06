/**
 * The variant-matrix guard (A1, AD7): the committed `model-corpus/variant-matrix.json` is `variant-matrix.ts`'s output,
 * and every variant under every profile is admitted with catalog capabilities or refused with a vocabulary code; a form
 * BPMN 2.0.2 forbids is never admitted.
 */
import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import { test } from "node:test";

import { computeVariantMatrix, matrixProfiles, renderVariantMatrix, variantMatrixPath } from "./variant-matrix.ts";

const entries = await computeVariantMatrix();
const vocabulary = JSON.parse(await readFile(new URL("../../contracts/schemas/vocabulary.schema.json", import.meta.url), "utf8")) as
  { $defs: { refusalCode: { enum: string[] } } };
const refusalCodes = new Set(vocabulary.$defs.refusalCode.enum);

test("the committed variant matrix is the generator's output", async () => {
  assert.equal(await readFile(variantMatrixPath, "utf8"), renderVariantMatrix(entries),
    "run node model-corpus/test/variant-matrix.ts --write after ./scripts/pnpm.sh run build:differential");
});

test("a form BPMN forbids is refused under every profile", () => {
  const admitted = entries.filter(({ bpmn }) => bpmn === "forbidden").flatMap(({ id, outcomes }) =>
    matrixProfiles.filter((profile) => !("refused" in outcomes[profile])).map((profile) => `${profile} ${id}`));
  assert.deepEqual(admitted, []);
});

test("every variant is admitted with catalog capabilities or refused with a vocabulary code", () => {
  const unsettled = entries.flatMap(({ id, outcomes }) => matrixProfiles.flatMap((profile) => {
    const outcome = outcomes[profile];
    if ("refused" in outcome) return refusalCodes.has(outcome.refused) ? [] : [`${profile} ${id}: ${outcome.refused} is no vocabulary code`];
    if ("unclassified" in outcome) return [`${profile} ${id}: ${outcome.unclassified}`];
    return outcome.admitted.length > 0 ? [] : [`${profile} ${id}: admitted without capabilities`];
  }));
  assert.deepEqual(unsettled, []);
});
