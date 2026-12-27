// One broadcast to R receivers whose carry does not fit, beside directly started instances that register: the Run's 2,000 Updates.
import { World, until, durable, clock, F, ingress, orders, kinds } from "./lib.mjs";
const [R, others, idLength] = process.argv.slice(2).map(Number); const w = new World(); const pop = w.population(durable);
for (const k of kinds) await until(w, pop.registerDeployment({ deploymentRequestId: k, digest: "d", program: orders[k] }));
const id = (kind, i) => `${kind}-${String(i).padStart(12, "0")}-4e1a-9b0c`.padEnd(idLength, "f"); const c = w.processes();
const go = (order, i) => { const instanceId = id(order, i); return c.start({ workflowId: instanceId, program: orders[order], config: durable, population: { population: "P", deploymentId: kinds.indexOf(order) + 1 }, start: { kind: "start", commandId: "start", instanceId, variables: [{ name: "orderId", value: { kind: "string", value: `A-${i}` } }] } }); };
for (let i = 0; i < R; i += 5) await until(w, Promise.all([0, 1, 2, 3, 4].map((k) => go("recalled", i + k))));
const run0 = ingress(w); console.log("before", run0.events, "events", run0.total, "Updates; Runs", w.log.filter((l) => l.includes(`continue ${run0.id} `)).length);
let answer = null; pop.command("broadcast", F.recall).then((v) => { answer = v; }, (e) => { answer = e; });
let started = 0, failedStarts = 0; const starting = (async () => { for (let i = 0; i < others; i++) { await w.sleep(300); go("goesOn", i).then(() => { started++; }, () => { failedStarts++; }); } })(); void starting;
// Each receiver takes real time: its Activity's task waits a little.
const slow = 250; const gate = w.gate.bind(w); w.gate = (label) => /^activity deliverPopulation .* 1$/.test(label) ? w.sleep(slow) : gate(label);
let last = [0, 0]; const ended = () => [...w.runs.values()].filter((x) => x.id.startsWith("recalled") && x.status === "COMPLETED").length;
for (let m = 1; m <= 60 && answer === null; m++) { await until(w, w.sleep(60000), 60001); const st = ingress(w); const now = ended(); if (m <= 8 || m % 10 === 0) console.log("minute", m, "ended", now, "Run Updates", st.total, "events", st.events, "started", started, failedStarts, JSON.stringify(globalThis.lastFit)); last = [now, last[0]]; }
console.log(answer === null ? "STANDS STILL" : JSON.stringify(answer.resolution?.kind ?? answer.message), JSON.stringify(w.refusals), "Runs", w.log.filter((l) => l.includes(`continue ${run0.id} `)).length); console.log(w.log.filter((l) => /retry/.test(l)).slice(-2).join("\n").slice(0, 500)); process.exit(0);
