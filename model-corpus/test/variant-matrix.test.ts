/**
 * The variant-matrix guard (A1, AD7): the committed `model-corpus/variant-matrix.json` is `variant-matrix.ts`'s output,
 * and every variant under every profile is admitted with catalog capabilities or refused with a vocabulary code; a form
 * BPMN 2.0.2 forbids is admitted only under a profile selecting the register relation its variant names.
 */
import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import { test } from "node:test";

import { computeVariantMatrix, matrixProfiles, matrixRelations, renderVariantMatrix, variantMatrixPath, verdictFindings } from "./variant-matrix.ts";

const entries = await computeVariantMatrix();
const vocabulary = JSON.parse(await readFile(new URL("../../contracts/schemas/vocabulary.schema.json", import.meta.url), "utf8")) as
  { $defs: { refusalCode: { enum: string[] } } };
const refusalCodes = new Set(vocabulary.$defs.refusalCode.enum);

test("the committed variant matrix is the generator's output", async () => {
  assert.equal(await readFile(variantMatrixPath, "utf8"), renderVariantMatrix(entries),
    "run node model-corpus/test/variant-matrix.ts --write after ./scripts/pnpm.sh run build:differential");
});

const relations = matrixRelations();

test("a form BPMN forbids is refused unless the profile selects the relation that admits it, and admitted where it does", () => {
  assert.deepEqual(verdictFindings(entries, relations), []);
});

test("every relation a forbidden variant names is selected by some profile and left out by the standards profile", () => {
  const named = [...new Set(entries.flatMap(({ admittedBy }) => (admittedBy === undefined ? [] : [admittedBy])))];
  assert.deepEqual(named.filter((relation) => !matrixProfiles.some((profile) => relations[profile].includes(relation)) ||
    relations["bpmn-2.0.2"].includes(relation)), []);
});

// The guard's own sensitivity: each planted defect is one finding, and only that one.
test("the guard reports a mislabelled, an unrefused and an over-refused variant", () => {
  const admittedAllowed = entries.find(({ bpmn, outcomes }) => bpmn === "allowed" && !("refused" in outcomes["bpmn-2.0.2"]))!;
  const extension = entries.find(({ admittedBy }) => admittedBy !== undefined)!;
  const planted = (id: string, replace: (entry: typeof entries[number]) => typeof entries[number]) =>
    verdictFindings(entries.map((entry) => (entry.id === id ? replace(entry) : entry)), relations);
  assert.deepEqual(planted(admittedAllowed.id, (entry) => ({ ...entry, bpmn: "forbidden" })),
    matrixProfiles.map((profile) => `${profile} ${admittedAllowed.id}: admitted although BPMN forbids it`));
  assert.deepEqual(planted(extension.id, (entry) => ({ ...entry, outcomes: { ...entry.outcomes, "bpmn-2.0.2": { admitted: [] } } })),
    [`bpmn-2.0.2 ${extension.id}: admitted although BPMN forbids it`]);
  assert.deepEqual(planted(extension.id, (entry) => ({ ...entry, outcomes: { ...entry.outcomes, "cibseven-2.2.0": { refused: "x" } } })),
    [`cibseven-2.2.0 ${extension.id}: refused although the profile selects ${extension.admittedBy!}`]);
  assert.deepEqual(planted(admittedAllowed.id, (entry) => ({ ...entry, admittedBy: "CIB-EXT-0053" })),
    [`${admittedAllowed.id}: allowed by BPMN, yet admitted only by CIB-EXT-0053`]);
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
