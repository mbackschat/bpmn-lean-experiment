/**
 * What an instance makes up for after nobody ran its Workflow (`waiting-timers.ts`): the Signals its Timers missed go to
 * the ingress one at a time, so that the commands of others get their turn. The compiled Workflows, Activities and clients
 * run on the real kernel over the stand-in for Temporal.
 */
import assert from "node:assert/strict";
import { test } from "node:test";

import type { HostConfig, HostSnapshot } from "../src/host-contract.ts";
import { wireProgram } from "./fixtures/boundary-sequence.ts";
import { firesAt } from "./fixtures/host-views.ts";
import type { JsonValue } from "../src/port.ts";
import { chainOf, hosted, reached, waitsAt } from "./fixtures/hosted-population.ts";

const { ProcessClient } = await import(new URL("../dist/client.js", import.meta.url).href) as typeof import("../src/client.ts");

const { kernelPort } = await import(new URL("../dist/kernel-port.js", import.meta.url).href) as { kernelPort: { timerInput: (timer: { readonly elementId: string }, ...rest: never[]) => unknown } };
const { chainCapacity } = await import(new URL("../dist/capacity.js", import.meta.url).href) as { chainCapacity: { pendingTimers: number } };

const durable = { scheduling: "durable", historyEventBudget: null } as unknown as HostConfig;
const flow = (id: string, source: string, target: string): string => `<bpmn:sequenceFlow id="${id}" sourceRef="${source}" targetRef="${target}"/>`;
const ticking = (id: string, target: string): string =>
  `<bpmn:boundaryEvent id="${id}" attachedToRef="U" cancelActivity="false"><bpmn:timerEventDefinition id="${id}D"><bpmn:timeCycle>R/PT1S</bpmn:timeCycle></bpmn:timerEventDefinition></bpmn:boundaryEvent>${flow(`${id}F`, id, target)}`;
/** Beside the User Task `U`, `Tick` throws `S` each second, `Tock` too if `twice`, and `Check` throws nothing. */
const reminding = (twice = false) => wireProgram("message", ["N"], [
  `<bpmn:userTask id="U"/>${ticking("Tick", "Throw")}${ticking("Check", "End3")}${twice ? ticking("Tock", "Throw") : ""}`,
  `<bpmn:intermediateThrowEvent id="Throw"><bpmn:signalEventDefinition id="ThrowD" signalRef="S"/></bpmn:intermediateThrowEvent><bpmn:endEvent id="End2"/><bpmn:endEvent id="End3"/>`,
  flow("F0", "Start", "U"), flow("F1", "U", "End"), flow("F3", "Throw", "End2"),
].join(""), "S", { key: "Reminder" });

const thrower = (id: string): string => `<bpmn:intermediateThrowEvent id="${id}"><bpmn:signalEventDefinition id="${id}D" signalRef="S"/></bpmn:intermediateThrowEvent>`;
const user = (id: string): string => `<bpmn:userTask id="${id}"/>`;
const end = (id: string): string => `<bpmn:endEvent id="${id}"/>`;
type When = readonly ["timeDate" | "timeDuration" | "timeCycle", string];
const timerOf = (id: string, [kind, value]: When): string => `<bpmn:timerEventDefinition id="${id}D"><bpmn:${kind}>${value}</bpmn:${kind}></bpmn:timerEventDefinition>`;
const boundary = (id: string, on: string, when: When, interrupts = true): string =>
  `<bpmn:boundaryEvent id="${id}" attachedToRef="${on}" cancelActivity="${String(interrupts)}">${timerOf(id, when)}</bpmn:boundaryEvent>`;
const paths = (...lines: readonly (readonly string[])[]): string => lines.map((line) => line.slice(1).map((target, index) =>
  flow(`${line[index]!}_${target}`, line[index]!, target)).join("")).join("");
const process = (...parts: readonly string[]) => wireProgram("message", ["N"], parts.join(""), "S", { beside: `<bpmn:error id="Broke" errorCode="broke"/>` });

/** The User Task `on`, which `Tick` reminds of by a Signal each second. */
const reminded = (on: string): string => `${user(on)}${boundary("Tick", on, ["timeCycle", "R/PT1S"], false)}${thrower("Throw")}${end("End2")}${paths(["Tick", "Throw", "End2"])}`;
/** `U`, reminded of until `Deadline` ends it after `duration` and leads to `Late`; completed, it leads to `After`. */
const deadlined = (duration: string) => process(reminded("U"), boundary("Deadline", "U", ["timeDuration", duration]), user("Late"), user("After"),
  paths(["Start", "U", "After", "End"], ["Deadline", "Late", "End"]));

const chain = chainOf("R");
const chainTasks = `task ${chain}`;

/** `R` of `program` and the listener `L`, once `outageMs` have passed in which no Worker ran `R`. */
async function afterOutage(program: Awaited<ReturnType<typeof reminding>>, outageMs = 50_000) {
  const world = await hosted(program, { config: durable });
  const { temporal, holds } = world;
  const begun = temporal.now;
  const pass = async (ms: number): Promise<void> => {
    let over = false;
    temporal.after(ms, "the test", "the test waited", () => { over = true; });
    assert.ok(await temporal.settle(() => over, { limit: 5_000 }));
  };
  holds(({ actor }) => actor === chainTasks);
  await pass(outageMs);
  const labels = (what: string): number => temporal.history.filter((label) => label.startsWith(what)).length;
  /** How many Signals of `R` the ingress settled. */
  const settled = (): number => labels(`answer of emitSettled ${chain}`);
  /** How many Signals `R` offered the ingress. */
  const thrown = (): number => temporal.history.filter((label) => label.startsWith(`offerEmit of ${chain}`) && label.endsWith("begins")).length;
  return {
    ...world, begun, pass,
    /** From now on the ingress takes `ms` for a Signal, in which `R` goes on as far as it can. */
    slowIngress: (ms = 450) => {
      const since = new Map<string, number>();
      holds(({ label }) => {
        if (!label.startsWith("readPopulationIntents of")) return false;
        if (!since.has(label)) {
          since.set(label, temporal.now);
          temporal.after(ms, "the ingress", "the ingress worked", () => undefined);
        }
        return temporal.now < since.get(label)! + ms;
      });
    },
    settled,
    /** Goes on until `done`, and says how many Signals of `R` were offered and not settled at the most. */
    until: async (done: () => boolean): Promise<number> => {
      let most = 0;
      assert.ok(await temporal.settle(() => {
        most = Math.max(most, thrown() - settled());
        return done();
      }, { limit: 5_000 }));
      return most;
    },
    thrown,
    /** Sends `R` the input `sent` as a caller does. */
    send: (sent: Readonly<Record<string, unknown>>): void => {
      void temporal.as("a caller", () => new ProcessClient(temporal.client(), "q").command(chain, { commandId: "sent", ...sent } as JsonValue, "sent"));
    },
    /** Completes the User Task `elementId` of `R` as a person does. */
    completing: (elementId: string) => ({ kind: "command", occurrence: { processInstanceId: "R", elementId, activation: 1 }, action: { kind: "completeUserTask", values: [] } }),
    at: (elementId: string): boolean => waitsAt(temporal, "R", elementId),
    snapshot: (): HostSnapshot | null => {
      const page = temporal.peek(chain, "hostView", 0) as { readonly text: string } | undefined;
      return page === undefined ? null : JSON.parse(page.text) as HostSnapshot;
    },
    /** The seconds since `R` began at which the Timer `elementId` is due next, 0 while a new Run has not told it. */
    due: (elementId: string) => {
      const page = temporal.peek(chain, "hostView", 0) as { readonly text: string } | undefined;
      if (page === undefined) return 0;
      const wait = (JSON.parse(page.text) as HostSnapshot).view!.openWaits.find(({ id }) => id.elementId === elementId);
      return (firesAt(wait) ?? assert.fail(`no ${elementId}`)) / 1_000 - Math.floor(begun / 1_000);
    },
  };
}

test("the Signals of fifty missed dates go to the ingress one at a time, and a Timer that throws nothing is on time", async () => {
  const { slowIngress, until, due, settled, thrown } = await afterOutage(await reminding());
  slowIngress();
  assert.deepEqual([due("Tick"), due("Check")], [1, 1]);
  assert.equal(await until(() => settled() === 2), 1);
  assert.ok(due("Tick") <= 4, String(due("Tick")));
  assert.equal(await until(() => due("Check") >= 50), 1);
  assert.ok(due("Tick") < 20, `its dates wait for no Signal of the other's, which stands at ${String(due("Tick"))}`);
  assert.equal(await until(() => due("Tick") > 60 && thrown() === due("Tick") - 1), 1, "each date throws its Signal once");
});

test("a Message for another instance waits for one of the missed Signals at most", async () => {
  const { slowIngress, until, settled, due, temporal, publish, answer } = await afterOutage(await reminding());
  slowIngress();
  await until(() => waitsAt(temporal, "L", "Last") && settled() === 3);
  assert.deepEqual(reached(await answer(publish("m", "Z"))), ["committed", "L", undefined]);
  assert.ok(settled() <= 4, String(settled()));
  assert.ok(due("Tick") < 10, "far from made up for");
});

test("a Run goes on while a Timer waits, and the next ones make up for each date once", async () => {
  const { slowIngress, until, due, thrown, temporal, rolls } = await afterOutage(await reminding());
  slowIngress();
  rolls(chainTasks);
  assert.equal(await until(() => due("Tick") > 5), 1);
  assert.ok(temporal.run(chain)!.ordinal > 1);
  rolls(null);
  assert.equal(await until(() => due("Tick") > 60 && thrown() === due("Tick") - 1), 1);
});

test("two Timers that wait take turns by their dates", async () => {
  const { slowIngress, until, due, thrown } = await afterOutage(await reminding(true));
  slowIngress();
  for (const date of [5, 10, 20]) {
    // Each was on time once, so both threw together at first.
    assert.ok(await until(() => due("Tick") > date) <= 2);
    assert.ok(Math.abs(due("Tick") - due("Tock")) <= 1);
  }
  await until(() => thrown() === due("Tick") + due("Tock") - 2);
});

test("a Timer that waits ends with its task, and the instance with it", async () => {
  const { slowIngress, until, settled, thrown, temporal, send, completing } = await afterOutage(await reminding());
  slowIngress();
  await until(() => settled() === 2 && thrown() === 3);
  send(completing("U"));
  await until(() => temporal.run(chain)?.status === "COMPLETED" && settled() === 3);
  assert.equal(thrown(), 3, "the Signal thrown before is settled, and none comes after it");
});

test("a Timer set in time does not wait for the Signals before it", async () => {
  const { slowIngress, until, due, pass, begun, temporal } = await afterOutage(await reminding(), 1);
  slowIngress(10_000);
  await pass(5_500);
  assert.equal(due("Tick"), 1 + Math.floor((temporal.now - begun) / 1_000));
  assert.ok(await until(() => due("Tick") === 9) > 5);
});

/** Two ways on from the wait `G`, by the dates of `A`, which throws `S`, and of `B`, which does not; the one of `first` is opened first. */
const race = (gateway: boolean, first: "A" | "B", dates: { readonly A: string; readonly B: string }, owing: boolean) => {
  const order = first === "A" ? ["A", "B"] as const : ["B", "A"] as const;
  const event = (id: "A" | "B"): string => {
    const when = ["timeDate", `1970-01-01T${dates[id]}Z`] as const;
    return gateway ? `<bpmn:intermediateCatchEvent id="${id}">${timerOf(id, when)}</bpmn:intermediateCatchEvent>` : boundary(id, "G", when);
  };
  return process(user("U"), owing ? thrower("Owed") : "", gateway ? `<bpmn:eventBasedGateway id="G"/>` : user("G"), ...order.map(event), thrower("ThrowA"),
    user("WonByA"), user("WonByB"), paths(["Start", "U", ...owing ? ["Owed"] : [], "G"], ...order.flatMap((id) => gateway ? [["G", id]] : []),
      ["A", "ThrowA", "WonByA", "End"], ["B", "WonByB", "End"], ...gateway ? [] : [["G", "End"]]));
};
/** Which way the instance went, while the ingress still works on the Signal it owes, if it owes one. */
async function winner(program: ReturnType<typeof race>): Promise<string> {
  const { slowIngress, until, send, completing, at } = await afterOutage(await program, 1);
  slowIngress();
  send(completing("U"));
  await until(() => at("WonByA") || at("WonByB"));
  return at("WonByA") ? "A" : "B";
}

for (const gateway of [true, false]) {
  const where = gateway ? "an Event-Based Gateway" : "one task with two deadlines";
  test(`at ${where} the earlier of two passed dates decides the way, though it throws a Signal and one is under way`, async () => {
    for (const first of ["A", "B"] as const) {
      assert.equal(await winner(race(gateway, first, { A: "00:10:00", B: "00:11:00" }, true)), "A", first);
      assert.equal(await winner(race(gateway, first, { A: "00:11:00", B: "00:10:00" }, true)), "B", first);
    }
  });

  test(`at ${where} two dates of the same instant decide as in an instance that owes no Signal`, async () => {
    for (const first of ["A", "B"] as const) {
      const same = { A: "00:10:00", B: "00:10:00" };
      assert.equal(await winner(race(gateway, first, same, true)), await winner(race(gateway, first, same, false)), first);
    }
  });
}

test("a deadline set in time comes after the reminders due before it, and none of them is lost", async () => {
  const { slowIngress, until, thrown, at, temporal, begun } = await afterOutage(await deadlined("PT59.5S"));
  slowIngress();
  assert.equal(await until(() => at("Late") && thrown() >= 59), 1);
  assert.equal(thrown(), 59);
  const late = (temporal.now - begun) / 1_000;
  assert.ok(late > 76 && late < 79, String(late));
});

test("a deadline that passed during the outage comes after the reminders due before it", async () => {
  const { slowIngress, until, thrown, at } = await afterOutage(await deadlined("PT19.5S"));
  slowIngress();
  assert.equal(await until(() => at("Late") && thrown() >= 19), 1);
  assert.equal(thrown(), 19);
});

test("a deadline in a branch that takes nothing from the reminders is on time while the ingress stands", async () => {
  const program = process(`<bpmn:parallelGateway id="Fork"/>`, reminded("U"), user("V"), boundary("Deadline", "V", ["timeDuration", "PT60S"]), user("Late"), end("End3"),
    paths(["Start", "Fork", "U", "End"], ["Fork", "V", "End3"], ["Deadline", "Late", "End3"]));
  const { slowIngress, until, settled, at, temporal, begun } = await afterOutage(await program);
  slowIngress(1_000_000);
  await until(() => at("Late"));
  assert.deepEqual([Math.round((temporal.now - begun) / 1_000), settled(), at("U")], [60, 0, true]);
});

test("a person who completes the task while its deadline waits wins, and nothing of the task fires after it", async () => {
  const { slowIngress, until, thrown, settled, at, send, completing, pass, holds } = await afterOutage(await deadlined("PT40S"));
  slowIngress(1_000_000);
  await pass(1_000);
  assert.deepEqual([at("Late"), thrown()], [false, 1], "the deadline waits for the second reminder");
  send(completing("U"));
  await until(() => at("After"));
  holds(() => false);
  await until(() => settled() === 1);
  await pass(5_000);
  assert.deepEqual([at("After"), at("Late"), thrown()], [true, false, 1]);
});

test("a cancellation ends an instance whose deadline waits", async () => {
  const { slowIngress, until, thrown, settled, at, send, pass, holds, temporal } = await afterOutage(await deadlined("PT40S"));
  slowIngress(1_000_000);
  await pass(1_000);
  assert.equal(at("Late"), false, "the deadline waits");
  send({ kind: "cancelInstance", processInstanceId: "R", externallyTerminated: true });
  await pass(1_000);
  holds(() => false);
  await until(() => temporal.run(chain)?.status === "COMPLETED" && settled() === 1);
  assert.equal(thrown(), 1);
});

/** `Sub`, in which the task `U` of `Inner` is reminded of, beside `E`, which ends `Sub` by an Error that leads to `Rescued`; `Deadline` ends `Sub` too. */
const nested = () => process(`<bpmn:subProcess id="Sub"><bpmn:startEvent id="SubStart"/><bpmn:parallelGateway id="Fork"/>${user("E")}<bpmn:endEvent id="Fails"><bpmn:errorEventDefinition id="FailsD" errorRef="Broke"/></bpmn:endEvent>`,
  `<bpmn:subProcess id="Inner"><bpmn:startEvent id="InnerStart"/>${reminded("U")}${end("InnerEnd")}${paths(["InnerStart", "U", "InnerEnd"])}</bpmn:subProcess>${end("SubEnd")}`,
  `${paths(["SubStart", "Fork", "E", "Fails"], ["Fork", "Inner", "SubEnd"])}</bpmn:subProcess>`,
  `<bpmn:boundaryEvent id="Broken" attachedToRef="Sub"><bpmn:errorEventDefinition id="BrokenD" errorRef="Broke"/></bpmn:boundaryEvent>`, boundary("Deadline", "Sub", ["timeDuration", "PT59.5S"]),
  user("Late"), user("Rescued"), paths(["Start", "Sub", "End"], ["Deadline", "Late", "End"], ["Broken", "Rescued", "End"]));

test("the deadline of an outer Sub-Process comes after the reminders deep inside it", async () => {
  const { slowIngress, until, thrown, at } = await afterOutage(await nested());
  slowIngress();
  assert.equal(await until(() => at("Late") && thrown() >= 59), 1);
  assert.equal(thrown(), 59);
});

test("an Error that ends the Sub-Process takes the reminder and the deadline that wait with it", async () => {
  const { slowIngress, until, thrown, settled, at, send, completing, pass, holds } = await afterOutage(await nested());
  slowIngress(1_000_000);
  await pass(15_000);
  assert.deepEqual([at("Late"), at("U"), thrown()], [false, true, 1], "the deadline is past and waits");
  send(completing("E"));
  await until(() => at("Rescued"));
  holds(() => false);
  await until(() => settled() === 1);
  await pass(5_000);
  assert.deepEqual([at("Rescued"), at("Late"), thrown()], [true, false, 1]);
});

/** Of a reminder without a place for what it leads to: when the deadline of its task is due, and whether its step is held, as nothing else ends within an hour (`due-steps.ts`). */
const withoutPlace = [["is held", "PT2H", 7_200, true], ["waits for a place", "PT5S", 5, false]] as const;
for (const [what, due, dueS, isHeld] of withoutPlace) {
  test(`a reminder whose step ${what} does not hold the deadline up`, async (context) => {
    const { pendingTimers } = chainCapacity;
    context.after(() => { chainCapacity.pendingTimers = pendingTimers; });
    // The third Timer that `Tick` leads to is one too many, so its first firing is refused. The limit is below the places kept free, too.
    chainCapacity.pendingTimers = 2;
    const program = process(user("U"), boundary("Tick", "U", ["timeCycle", "R/PT1S"], false), `<bpmn:intermediateCatchEvent id="Further">${timerOf("Further", ["timeDuration", "PT3H"])}</bpmn:intermediateCatchEvent>`,
      boundary("Deadline", "U", ["timeDuration", due]), user("Late"), end("End2"), paths(["Start", "U", "End"], ["Tick", "Further", "End2"], ["Deadline", "Late", "End"]));
    const { until, at, temporal, begun, snapshot, holds } = await afterOutage(await program, 3_000);
    holds(() => false);
    let held = 0;
    await until(() => {
      held = Math.max(held, snapshot()?.holds.length ?? 0);
      return at("Late");
    });
    assert.equal(held, isHeld ? 1 : 0);
    assert.equal(Math.round((temporal.now - begun) / 1_000), dueS);
    assert.equal(at("Further"), false, "the reminder's step never went");
  });
}

test("a deadline that waits behind a reminder goes on once the step of that one is held", async (context) => {
  const { pendingTimers } = chainCapacity;
  context.after(() => { chainCapacity.pendingTimers = pendingTimers; });
  const { slowIngress, until, thrown, at } = await afterOutage(await deadlined("PT40S"));
  slowIngress();
  await until(() => thrown() === 3);
  assert.equal(at("Late"), false, "the deadline waits");
  // The next date of the reminder is one Timer too many now, so its step is held, which ends with the task at once.
  chainCapacity.pendingTimers = 0;
  await until(() => at("Late"));
  assert.equal(thrown(), 3, "the dates left are not made up");
});

test("the Runs go on while a deadline waits, which comes last, and each reminder once", async () => {
  const { slowIngress, until, thrown, at, temporal, rolls } = await afterOutage(await deadlined("PT19.5S"));
  slowIngress();
  rolls(chainTasks);
  await until(() => thrown() === 5);
  rolls(null);
  assert.ok(temporal.run(chain)!.ordinal > 1);
  assert.equal(await until(() => at("Late") && thrown() >= 19), 1);
  assert.equal(thrown(), 19);
});

test("the kernel judges a deadline that waits once for each date it comes after", async (context) => {
  const { timerInput } = kernelPort;
  context.after(() => { kernelPort.timerInput = timerInput; });
  let judged = 0;
  kernelPort.timerInput = (timer, ...rest) => {
    if (timer.elementId === "Deadline") judged += 1;
    return timerInput(timer, ...rest);
  };
  const { slowIngress, until, at } = await afterOutage(await deadlined("PT19.5S"));
  slowIngress();
  await until(() => at("Late"));
  assert.equal(judged, 19);
});
