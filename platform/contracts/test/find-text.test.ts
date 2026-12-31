import assert from "node:assert/strict";
import { test } from "node:test";

import { decodeFindText, findTextMatcher, FindTextError, matchWorkTasksPath, maximumFindTextLength, workTasksPath } from "@bpmn-lean/platform-contracts";

test("every word must occur in one of an entry's texts, whole or in part, whatever its case or how an accent is written", () => {
  const review = ["Prüfung der Bestellung", "Review_1", "Order", null, undefined, "ORDER-4711 b"];
  for (const find of ["review", "REV 4711", "  prüf\n order ", "pru\u0308fung", "der-4711 B best"]) assert.equal(findTextMatcher(find)(review), true, find);
  for (const find of ["review 4712", "reviewer", "null", "undefined", "1order"]) assert.equal(findTextMatcher(find)(review), false, find);
});

test("a search has one word at least and 200 characters at most, and what is refused says why", () => {
  const longest = "\u{1F680}".repeat(maximumFindTextLength);
  assert.equal(decodeFindText(longest), longest);
  assert.throws(() => decodeFindText(`${longest}x`), { name: "FindTextError", message: "A search takes at most 200 characters, and this one has 201. Use fewer words." });
  for (const value of ["", " \n", "\u{D83D}", 4711, undefined]) assert.throws(() => decodeFindText(value), FindTextError);
});

test("the address of the task list carries one search and nothing else", () => {
  assert.equal(workTasksPath(), "/api/v1/work-tasks");
  const path = workTasksPath("Prüfung & 100% +1#");
  assert.deepEqual([matchWorkTasksPath("/api/v1/work-tasks"), matchWorkTasksPath(path), matchWorkTasksPath("/api/v1/work")], [{}, { find: "Prüfung & 100% +1#" }, null]);
  for (const query of ["", "find", "find=", "find=%20", "find=a&find=b", "find=a&other=b", "private=value", `find=${"x".repeat(201)}`, "find=%ff"]) {
    assert.throws(() => matchWorkTasksPath(`/api/v1/work-tasks?${query}`), TypeError, query);
  }
});
