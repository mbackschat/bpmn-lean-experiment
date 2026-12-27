// One plain broadcast to R receivers that throw nothing; while it is under way N instances start (one registration each) and,
// after `at` receivers, `big` publications of 60 KB are queued. Does it reach every receiver?
import { World, until, durable, F, ingress, orders, kinds, clock } from "./lib.mjs";
const [R, N, idLength, first, at, big, every, slow] = process.argv.slice(2).map(Number); const w = new World(); const pop = w.population(durable);
const t0 = performance.now();
for (const k of kinds) await until(w, pop.registerDeployment({ deploymentRequestId: k, digest: "d", program: orders[k] }));
const id = (kind, i) => `${kind}-${String(i).padStart(12, "0")}-4e1a-9b0c`.padEnd(idLength, "f"); const c = w.processes();
const go = (order, i) => { const instanceId = id(order, i); return c.start({ workflowId: instanceId, program: orders[order], config: durable, population: { population: "P", deploymentId: kinds.indexOf(order) + 1 }, start: { kind: "start", commandId: "start", instanceId, variables: [{ name: "orderId", value: { kind: "string", value: `A-${i}` } }] } }); };
for (let i = 0; i < R; i += 5) await until(w, Promise.all([0, 1, 2, 3, 4].filter((k) => i + k < R).map((k) => go("recalled", i + k))));
const runs = () => w.log.filter((l) => / continue \S*ingress/i.test(l) || l.includes(`continue ${ingress(w).id} `)).length;
console.log("set up in", Math.round(performance.now() - t0), "ms; Run", ingress(w).events, "events", ingress(w).total, "Updates; Runs", runs());
const gate = w.gate.bind(w); w.gate = (label) => /^activity deliverPopulation .* 1$/.test(label) ? w.sleep(slow) : gate(label);
let answer = null; pop.command("broadcast", F.recall).then((v) => { answer = v; }, (e) => { answer = e; });
const large = (b) => pop.command("publish", { ...F.orderPublication(b), commandId: `big${b}`, variables: [{ name: "pad", value: { kind: "string", value: "x".repeat(60000) } }] }).then((v) => outs.push(v.refused ?? v.resolution?.kind), (e) => outs.push(e.message.slice(0, 80)));
let started = 0, i = 0, queued = false; const outs = [];
const ended = () => [...w.runs.values()].filter((x) => x.id.startsWith("recalled") && x.status === "COMPLETED").length;
for (let b = 0; b < first; b++) large(b);
(async () => { while (answer === null && i < N) { await w.sleep(every); go("goesOn", i++).then(() => { started++; }, () => {}); } })();
(async () => { while (answer === null && !queued) { await w.sleep(100); if (ended() >= at) { queued = true; console.log("queued at", ended(), "Updates", ingress(w).total); for (let b = 0; b < big; b++) large(first + b); } } })();
for (let m = 1; m <= 40 && answer === null; m++) { await until(w, w.sleep(30000), 30001); const st = ingress(w); console.log("t", m * 30, "s ended", ended(), "Updates", st.total, "events", st.events, "started", started, "of", i, "Runs", runs()); if (performance.now() - t0 > 60000) break; }
const entries = answer?.resolution?.entries ?? []; const tally = {}; for (const e of entries) { const k = JSON.stringify(e.outcome ?? e.result ?? e.kind ?? e).slice(0, 90); tally[k] = (tally[k] ?? 0) + 1; }
console.log(answer === null ? "NOT ANSWERED" : answer.resolution?.kind ?? answer.refused ?? answer.message, "entries", entries.length, "ended", ended(), "of", R, tally, "last", JSON.stringify(entries.at(-1))?.slice(0, 300), "big", outs, JSON.stringify(w.refusals), Math.round(performance.now() - t0), "ms"); console.log(w.log.filter((l) => /failed|TypeError/.test(l)).slice(-2).join("\n").slice(0, 600)); process.exit(0);
