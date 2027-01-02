import assert from "node:assert/strict";
import { test } from "node:test";

import { claimedTasksPath, decodeFindText, findTextMatcher, FindTextError, ListPlaceError, matchClaimedTasksPath, matchWorkTasksPath, maximumListPlaceLength, maximumFindTextLength, storedFindText, storedFindWords, workTasksPath } from "@bpmn-lean/platform-contracts";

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

test("the address of a list of tasks carries one search, and one place after which its page begins", () => {
  assert.equal(workTasksPath(), "/api/v1/work-tasks");
  const path = workTasksPath("Prüfung & 100% +1#");
  assert.deepEqual([matchWorkTasksPath("/api/v1/work-tasks"), matchWorkTasksPath(path), matchWorkTasksPath("/api/v1/work")], [{}, { find: "Prüfung & 100% +1#" }, null]);
  for (const query of ["", "find", "find=", "find=%20", "find=a&find=b", "find=a&other=b", "private=value", `find=${"x".repeat(201)}`, "find=%ff", "after=a&find=b", "after=a&after=b", "find=a&after=b&after=c", "find=a&", "again=true", "after=a&again=true", "find=a&again=", "find=a&again=false", "find=a&again=true&again=true", "find=a&again=true&after=b"]) {
    assert.throws(() => matchWorkTasksPath(`/api/v1/work-tasks?${query}`), TypeError, query);
  }
  const longest = "a".repeat(maximumListPlaceLength);
  for (const [pathOf, match] of [[workTasksPath, matchWorkTasksPath], [claimedTasksPath, matchClaimedTasksPath]] as const) {
    assert.deepEqual([match(pathOf(undefined, longest)), match(pathOf("a&after=b", "W_-9"))], [{ after: longest }, { find: "a&after=b", after: "W_-9" }]);
    assert.deepEqual([match(pathOf("a", "W1", true)), match(pathOf("a&again=true", undefined, true)), match(pathOf("a", "W1", false))], [{ find: "a", after: "W1", isRepeated: true }, { find: "a&again=true", isRepeated: true }, { find: "a", after: "W1" }]);
    assert.equal(pathOf(undefined, "W1", true), pathOf(undefined, "W1"), "only a search is repeated");
    for (const after of ["", "a b", "a%20b", "a=", "%FF", `${longest}a`]) {
      assert.throws(() => match(`${pathOf()}?after=${after}`), { name: "ListPlaceError", message: "This page of the list cannot be read any more. Go to its first page." }, after);
      assert.throws(() => pathOf(undefined, after), ListPlaceError, after);
    }
  }
});

test("the texts of an entry find the same words when they are stored as one, and the character of code 0 is stored and found as another", () => {
  const pieces = ["a", "B", "ß", "é", "e\u0301", "İ", " ", "\n", "-", "1", "\u{1F680}", "\u0000"];
  let seed = 7;
  const random = (below: number) => { seed = (seed * 48_271) % 2_147_483_647; return seed % below; };
  const word = (length: number) => Array.from({ length }, () => pieces[random(pieces.length)]).join("");
  let found = 0;
  for (let round = 0; round < 20_000; round += 1) {
    const texts = [word(random(6)), null, word(random(6)), undefined, word(random(6))];
    const find = word(1 + random(4));
    if (find.trim() === "") continue;
    const stored = storedFindText(texts);
    const inStored = storedFindWords(find).every((part) => stored.includes(part));
    assert.equal(inStored, findTextMatcher(find)(texts), JSON.stringify([texts, find]));
    assert.equal(stored.includes("\u0000"), false);
    found += Number(inStored);
  }
  assert.ok(found > 2_000);
  assert.equal(storedFindText(["a\uD83D"]), "a\uFFFD");
  assert.equal(storedFindText(["Order", "4711", "order", "4711-B"]), "order\n4711\n4711-b", "a text that an entry has twice, as most tasks have their instance, is stored once");
});
