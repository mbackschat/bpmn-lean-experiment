import { World, until, durable, flow, xml, program, clock, kernelPort, as, priorities, load, Adr } from "./w2.mjs";
export * from "./w2.mjs";
import { pathToFileURL } from "node:url";
export const F = await import(pathToFileURL(`${process.env.CENSUS_CLONE}/packages/temporal-host/test/fixtures/order-burst.ts`).href);
console.warn = () => {};
export const random = (seed) => { let s = seed >>> 0; return () => { s = (s * 1664525 + 1013904223) >>> 0; return s / 2 ** 32; }; };
const sig = (id) => `<bpmn:signalEventDefinition id="${id}" signalRef="Sig"/>`;
// Throws on every completed task; the Signal is the fixture's recall, so its cascade ends recalled orders.
export const thrower = await program(xml("Thrower", `<bpmn:startEvent id="Start"/><bpmn:userTask id="T1"/><bpmn:intermediateThrowEvent id="Th1">${sig("e1")}</bpmn:intermediateThrowEvent><bpmn:userTask id="T2"/><bpmn:intermediateThrowEvent id="Th2">${sig("e2")}</bpmn:intermediateThrowEvent><bpmn:userTask id="T3"/><bpmn:endEvent id="End"/>${flow("a", "Start", "T1")}${flow("b", "T1", "Th1")}${flow("c", "Th1", "T2")}${flow("d", "T2", "Th2")}${flow("e", "Th2", "T3")}${flow("f", "T3", "End")}`).replace('name="S"', 'name="orders-recalled"'));
export const orders = Object.fromEntries(await Promise.all(Object.values(F.Order).map(async (o) => [o, await F.orderProgram(o)])));
export const kinds = Object.values(F.Order);
const { populationCapacity } = await load("population"); export const cap = populationCapacity;
export const ingress = (w) => [...w.runs.values()].find((r) => r.type === "runPopulationIngress");
export async function setUp(w, pop, published, recalled, throwers = 0) {
  const ok = async (p) => { const r = await until(w, p); if (r.pending || r.error || r.value.refused) throw new Error("setup " + JSON.stringify(r) + (r.error?.stack ?? "") + w.log.slice(-5).join("\n")); return r.value; };
  for (const k of kinds) await ok(pop.registerDeployment({ deploymentRequestId: k, digest: "d", program: orders[k] }));
  await ok(pop.registerDeployment({ deploymentRequestId: "thrower", digest: "d", program: thrower }));
  const c = w.processes(); const go = (id, d, p, start) => c.start({ workflowId: id, program: p, config: durable, population: { population: "P", deploymentId: d }, start });
  await ok(Promise.all([...F.orderInstances(published, recalled).map(({ order, instanceId, start }) => go(instanceId, kinds.indexOf(order) + 1, orders[order], start)),
    ...Array.from({ length: throwers }, (_, i) => go(`t${i}`, 4, thrower, { kind: "start", commandId: "start", instanceId: `t${i}`, variables: [] }))]));
}
export const again = async (w, stats, fn, max = 60) => { for (let n = 1; ; n++) { try { const r = await fn(); if (r?.refused === "host.population.queueFull" || r?.refused === "host.capacity.continuation" || r?.refused === "host.population.handOffsWaiting") { stats[`drain ${r.refused}`] = (stats[`drain ${r.refused}`] ?? 0) + 1; await w.sleep(1000); continue; } return r; } catch (e) { const k = e.message.replace(/population command \S+/, "command").slice(0, 60); stats[k] = (stats[k] ?? 0) + 1; if (n >= max) throw e; await w.sleep(500); } } };
