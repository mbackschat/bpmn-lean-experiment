/**
 * What the closure walk costs where called processes nest (issue #361): it takes each visit once per innermost Call, so
 * its visits grow with the model and not with the ways through the Calls. Where throws share their compensation handlers, a
 * handler's completion leads to each handler and throw once, and not once per throw. The witnesses count visits and the
 * tasks they lead to, not seconds, or only that admission answers at all, and the unit pairing holds Lean's walk to the same counts (`packages/differential/test/kernel-unit-pairing.integration-test.ts`).
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { fixture } from "./lean-paired.ts";
import { chain, compensateAll, handlerScope, parts, throwing, userTask } from "./compensation-support.ts";
import { activity, base, boundary, callWork, compensationTrigger, definitionRef, elementId, end, flow, gateway, refusalOf, scope, start, text, wired, type Json } from "./admission-refusal-support.ts";
import { along, user } from "./occurrence-race-witnesses.ts";

const escalation: Json = { escalation: { payload: { code: "X" } } };
const error: Json = { error: { payload: { code: "X", message: null } } };

type Cost = Readonly<{ visits: number; tasks: number; checked: boolean }>;
const costOf = (program: Json): Cost => fixture("closureVisits", [program], {}) as Cost;

/** `levels` called processes below the root, each level calling the next twice in sequence and the last ending with `thrown`. */
function nested(levels: number, thrown: Json | "none"): Json {
  const elements: Json[] = [];
  const flows: Json[] = [];
  const processes: Json[] = [];
  for (let level = 0; level <= levels; level += 1) {
    const called = text(`P${String(level + 1)}`);
    const body = level === levels ? [] : ["A", "B"].map((name) => activity(`${name}${String(level)}`, callWork({ calledElement: called })));
    const own = [start(`S${String(level)}`), ...body, end(`E${String(level)}`, level === levels ? thrown : "none")];
    const ids = own.map(elementId);
    elements.push(...own);
    flows.push(...ids.slice(1).map((id, index) => flow(`to${id}`, ids[index] ?? "", id)));
    if (level > 0) {
      processes.push({ definition: definitionRef(`P${String(level)}`), children: ids, variables: [], executable: true,
        declarations: [], priorities: { job: null, task: null }, listeners: [] });
    }
  }
  return wired({ ...base(), elements, flows, processes });
}

for (const levels of [8, 16]) {
  test(`a walk through ${String(levels)} levels of doubled Calls takes a number of visits linear in the model`, () => {
    const program = nested(levels, escalation);
    const elements = (program.elements as Json[]).length;
    const { visits, checked } = costOf(program);
    assert.ok(checked, "the walk checker accepts the answer");
    assert.ok(visits <= 4 * elements, `${String(visits)} visits over ${String(elements)} elements`);
  });
}

for (const count of [4, 8, 16]) {
  test(`${String(count)} throws that share ${String(count)} compensation handlers lead each completion to every one of them once`, () => {
    const names = [...Array(count).keys()].map(String);
    const { visits, tasks, checked } = costOf(chain(
      [...names.map((name) => throwing(`T${name}`, compensateAll)), ...names.map((name) => userTask(`A${name}`, `H${name}`))], "none",
      parts(...names.map((name) => handlerScope(`H${name}`, [])))));
    assert.ok(checked, "the walk checker accepts the answer");
    assert.ok(visits <= 8 * count, `${String(visits)} visits`);
    assert.ok(tasks <= 8 * count * count, `${String(tasks)} tasks`);
  });
}

// The order checks also climb from a raise and follow an Error out of the called processes, each once per Call.
test("admission settles twelve levels of doubled Calls, whatever the innermost process raises", () => {
  assert.equal(refusalOf(nested(12, escalation), true), null);
  assert.equal(refusalOf(nested(12, error), true), null);
});

// Which tokens rest beside each other is searched once a level. Once a join, over a list of pairs, twelve joins took Lean over 250 s (2026-12-25).
test("admission settles sixteen splits in a row, each closed by an Inclusive join, before a compensable Sub-Process", () => {
  const rounds = [...Array(16).keys()].map(String);
  const elements = [start("S"), ...rounds.flatMap((round) => [gateway(`F${round}`, "parallel"), user(`T${round}`), user(`U${round}`), gateway(`J${round}`, { inclusive: { candidates: [], default: null } })]),
    scope("A", "embedded", {}, { compensationHandlers: ["Ah"], boundaries: [boundary("Ab", compensationTrigger, { interrupting: false })] }), start("As", null, [], "A"), end("Ax", "none", "A"),
    user("Ah", null, { forCompensation: true, incoming: [], outgoing: [] }), user("V"), throwing("Q", compensateAll), end("E")];
  const flows = along(`S>F0 ${rounds.map((round) => `F${round}>T${round} F${round}>U${round} T${round}>J${round} U${round}>J${round} J${round}>${round === rounds.at(-1) ? "A" : `F${String(Number(round) + 1)}`}`).join(" ")} As>Ax A>V V>Q Q>E`);
  assert.equal(refusalOf(wired({ ...base(), elements, flows }), true), null);
});

// The call-cycle check visits each process once; following every way there took over 100 s here (2026-12-17).
test("admission finds no call cycle in eighteen levels of doubled Calls", () => {
  assert.equal(refusalOf(nested(18, "none"), true), null);
});
