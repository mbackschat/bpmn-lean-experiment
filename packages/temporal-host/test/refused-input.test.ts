/**
 * That a Run decides by what its Event History holds alone. The server drops an Update that a validator refused, and the Workflow Task that
 * brought it stays in the history where something else came with it. A rebuild runs without that Update, after whose job the SDK had asked
 * the conditions (`temporal-stand-in.ts`), so what waits would wake there in another order had a condition read what no job refreshes.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import { wireProgram } from "./fixtures/boundary-sequence.ts";
import { onLateServer } from "./fixtures/late-server.ts";
import { flows, service, user } from "./fixtures/service-tasks.ts";

const { turnFirings } = await import(new URL("../dist/due-steps.js", import.meta.url).href) as typeof import("../src/due-steps.ts");

const reminds = (id: string, when: string): string => `<bpmn:boundaryEvent id="${id}" attachedToRef="U" cancelActivity="false"><bpmn:timerEventDefinition id="${id}D"><bpmn:timeCycle>${when}</bpmn:timeCycle></bpmn:timerEventDefinition></bpmn:boundaryEvent>`;
const throws = `<bpmn:intermediateThrowEvent id="T"><bpmn:signalEventDefinition id="TD" signalRef="S"/></bpmn:intermediateThrowEvent>`;
const ends = (id: string): string => `<bpmn:endEvent id="${id}"/>`;

/** `Remind` throws a Signal for each date, and waits for that to be settled before the next. `Quiet` fills the turn meanwhile. */
const reminded = `<bpmn:parallelGateway id="Split"/>${user("U")}${reminds("Remind", "R/PT1S")}${throws}${ends("End2")}${reminds("Quiet", `R${String(turnFirings - 2)}/PT0.1S`)}${ends("End3")}`;
const ways = [["Start", "Split"], ["Split", "U"], ["U", "End"], ["Remind", "T"], ["T", "End2"], ["Quiet", "End3"]] as const;

for (const [what, elements, options] of [
  ["ends", reminded + flows(...ways), {}],
  ["is to end and waits for a service", reminded + service("Asked") + ends("End4") + flows(...ways, ["Split", "Asked"], ["Asked", "End4"]), { services: 60_000 }],
] as const) {
  test(`a Run that ${what} is rebuilt as it went, though a refused input came with the Timer for its next turn`, async (context) => {
    const world = await onLateServer(context, await wireProgram("message", [], elements, "S"), { signals: true, offers: 30, settles: 300, ...options });
    await world.outage(20_000);
    await world.pass(500);
    const [before, refused] = [world.judged.length, world.complete("U", 7)];
    world.rolls(true);
    await world.outage(1_200);
    await world.until(() => refused() !== null);
    world.rolls(false);
    assert.equal(before >= turnFirings, true, "the turn is full");
    assert.notEqual(refused(), "committed");
    await world.until(() => world.temporal.run("W")!.ordinal === 2, 120_000);
    await world.replays();
  });
}
