import assert from "node:assert/strict";
import { test } from "node:test";

import { hangWord, type Hung } from "./hang-rows.ts";

const many = (count: number, ms: number, word: string): readonly Hung[] => Array.from({ length: count }, () => ({ ms, word, deadlineMs: 5_000 }));

test("the word on how long a question hangs leaves the answered ones out and says nothing with too few of the others", () => {
  assert.match(hangWord([...many(80, 5_001, "code 4"), ...many(20, 3, "code 9"), ...many(200, 900, "answer")]), /^HANGS ALL ITS TIME: 80 % of 100/u);
  assert.match(hangWord([...many(20, 5_001, "code 4"), ...many(80, 3, "code 9")]), /^IS REFUSED AT ONCE: 20 %/u);
  assert.match(hangWord([...many(50, 5_001, "code 4"), ...many(50, 3, "code 9")]), /^HANGS IN PART: 50 %/u);
  assert.match(hangWord([...many(49, 5_001, "code 4"), ...many(500, 5_001, "answer")]), /^SAYS NOTHING/u);
  assert.match(hangWord(many(5, 2, "code 9"), 5), /^IS REFUSED/u);
});
