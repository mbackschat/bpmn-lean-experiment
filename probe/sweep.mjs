import { World, until, durable, clock, F, setUp, cap, ingress, random, priorities, as, again, orders, kinds, kernelPort, load } from "./lib.mjs";
const [from, to, tight] = [Number(process.argv[2]), Number(process.argv[3]), process.argv[4] === "tight"];
const { answerReserve, restingIngressBytes } = await load('population-carry'); const { emptyIngress } = await load('population'); const base = (() => { const f = { population: 'P', config: durable, rolloverEvents: null, continuationBytes: 0, historyBytes: 0, queryBytes: 196608 }; return restingIngressBytes(f, emptyIngress) + answerReserve(f); })();
const totals = {}, stats = {}; const add = (o, k, n = 1) => { o[k] = (o[k] ?? 0) + n; }; let shown = 0, maxHold = 0; const T = Date.now;
const started = process.hrtime.bigint();
for (let seed = from; seed <= to; seed++) {
  const t0 = process.hrtime.bigint(); const next = random(seed * 104729); const n = (k) => Math.floor(next() * k); let chaos = false, lost = 0, rolled = 0; const jitter = random(seed * 31 + 7); Math.random = jitter;
  const w = new World({ fault: (l) => chaos && lost < 12 && next() < 0.06 && /updateAnswer/.test(l) && ++lost > 0 });
  const bound = tight ? base + 6000 + n(8000) : null; // room for the state at rest, the answer reserve and a little
  const pop = w.population(durable, "P", [null, bound, null]);
  const P = 6 + n(24), R = n(14), H = n(4);
  let problem = null, r;
  try {
    await setUp(w, pop, P, R, H);
    const mix = next() < 0.5, inner = priorities(next, 8, 3000);
    w.pick = (open) => { if (rolled < 8 && next() < 0.004) { const live = [...w.runs.values()].filter((x) => x.status === "RUNNING" && x.type !== "runDeployment"); const x = next() < 0.6 ? ingress(w) : live[n(live.length)]; x.suggest = true; rolled++; } return mix ? n(open.length) : inner(open); };
    w.eager = () => next() < 0.01; w.queryBusy = (run) => run.scheduled && next() < 0.3; chaos = true;
    const op = (name, fn) => as(name, () => again(w, stats, fn)); const answers = [];
    const late = async (fn) => { if (next() < 0.4) await w.sleep(1 + n(20000)); return fn(); };
    for (let i = 0; i < P; i++) answers.push(late(() => op(`p${i}`, () => pop.command("publish", F.orderPublication(i)))).then((v) => ["publish", i, v]));
    for (let i = 0; i < P; i++) { if (next() < 0.2) answers.push(late(() => op(`q${i}`, () => pop.command("publish", F.orderPublication(i)))).then((v) => ["repeat", i, v]));
      if (next() < 0.15) answers.push(late(() => op(`o${i}`, () => pop.command("publish", F.orderPublication(1000 + i, `confirm-${i}`)))).then((v) => ["other", i, v])); }
    if (R > 0) answers.push(late(() => op("recall", () => pop.command("broadcast", F.recall))).then((v) => ["recall", 0, v]));
    for (let i = 0; i < H; i++) for (const el of ["T1"]) answers.push(late(() => op(`t${i}`, async () => { const v = await w.processes().command(`t${i}`, { kind: "command", commandId: `c-${el}`, occurrence: { processInstanceId: `t${i}`, elementId: el, activation: 1 }, action: { kind: "completeUserTask", values: [] } }).catch((e) => { if (/not-enabled|not-open|stale|unknown|no-/.test(e.message)) return { outcome: "committed", again: true }; throw e; }); return v; })).then((v) => ["throw", i, v]));
    for (let i = 0, d = next() < 0.4 ? 5 + n(25) : n(3); i < d; i++) 0 || answers.push(late(() => op(`d${i}`, () => pop.registerDeployment({ deploymentRequestId: `x${i}`, digest: "d", program: orders[kinds[i % 3]] }))).then((v) => ["deploy", i, v]));
    const asked = new Set(answers.map((_, i) => i)); answers.forEach((x, i) => x.then((v) => { asked.delete(i); if (process.env.D) w.log.push(`${clock.now} call ${i} ${v[0]} ${v[1]} ${v[2].refused ?? v[2].resolution?.kind ?? ''}`); }, () => {}));
    r = await until(w, Promise.all(answers), 3600000);
    chaos = false; w.eager = null;
    if (r.pending) { problem = "stands still"; if (process.env.D) { const st = ingress(w); console.log(JSON.stringify(w.states?.at?.(-1) ?? null)); console.log(w.log.map((l) => l.slice(0, 220)).join("\n"), "gates", w.gates.length, "timers", w.timers.length, [...w.runs.values()].filter((x) => x.held > 0).map((x) => [x.id, x.held, [...x.open.values()].map((u) => u.name)]), JSON.stringify(globalThis.lastAdmit), st.status, JSON.stringify(stats), [...asked].slice(0, 30), st.startedAt, st.events, st.total, clock.now); } } else if (r.error) problem = `error ${r.error.message.slice(0, 80)}`;
    else {
      await until(w, w.sleep(300000));
      const kind = (v) => v.refused ?? v.resolution?.kind ?? v.outcome ?? "deployed"; const code = (v) => v.resolution?.code;
      for (const [what, i, v] of r.value) { add(stats, `${what} ${kind(v)} ${code(v) ?? ""}`);
        if (what === "publish" && kind(v) !== "committed" && code(v) !== "command-content-mismatch") problem ??= `publish ${i} ${JSON.stringify(v)}`;
        if (what === "deploy" && !("deploymentId" in v) && !v.refused) problem ??= `deploy ${JSON.stringify(v)}`; }
      const ids = r.value.filter(([k, , v]) => k === "deploy" && "deploymentId" in v).map(([, , v]) => v.deploymentId); if (new Set(ids).size !== ids.length) problem ??= "one ordinal twice";
      // One content of an identifier runs, every caller of a content gets its answer, and a repeat its first one.
      for (let i = 0; i < P; i++) { const of = (k) => r.value.find(([x, j]) => x === k && j === i)?.[2]; const p = of("publish"), q = of("repeat"), o = of("other"); const mis = (v) => code(v) === "command-content-mismatch";
        if (o && mis(o) === mis(p)) problem ??= `both contents of ${i}: ${JSON.stringify([p, o])}`;
        if (q && JSON.stringify([q.resolution, q.chain]) !== JSON.stringify([p.resolution, p.chain])) problem ??= `the repeat of ${i} differs: ${JSON.stringify([p, q])}`;
        const chain = F.orderInstances(P, 0)[i].instanceId; if (!mis(p) && p.chain !== chain) problem ??= `chain of ${i}: ${p.chain}`;
        const run = w.runs.get(chain); const ended = run.status === "COMPLETED"; if (!mis(p) && i % 2 === 1 && !ended) problem ??= `${chain} did not end`; }
      const rec = r.value.find(([x]) => x === "recall")?.[2]; if (rec) { for (let i = 0; i < R; i++) if (w.runs.get(`recalled_${i}`).status !== "COMPLETED") problem ??= `recalled_${i} left`; }
      const left = []; for (const run of w.runs.values()) if (run.type === "runRegistryShard") { const reg = w.registry(run); left.push(...reg); }
      const due = [...w.runs.entries()].filter(([, x]) => x.type === "runProcess" && x.status === "RUNNING" && w.waits(x)).map(([id]) => id).sort(); if (JSON.stringify(left.sort()) !== JSON.stringify(due)) problem ??= `registry ${left} due ${due}`;
      const st = ingress(w); if (st.status !== "RUNNING") problem ??= `ingress ${st.status}`;
      if (w.ask(st.id, "populationBacklog") !== 0) problem ??= "backlog left";
      for (const [id, run] of w.runs) if (run.type === "runProcess" && run.held > 0) problem ??= `chain ${id} holds ${run.held}`;
    }
  } catch (e) { problem = `exception ${e.stack.slice(0, 300)}`; }
  for (const l of w.log) { if (l.startsWith("dropped")) add(stats, "dropped " + l.split(" ")[1]); if (/^(failed|validator|handler|fails)/.test(l)) problem ??= l.slice(0, 300); if (l.includes(` continue ${ingress(w)?.id} `)) add(stats, "ingress rollovers"); else if (/ continue /.test(l)) add(stats, "other rollovers"); }
  add(stats, "answers lost", lost); for (const [k, v] of Object.entries(w.refusals)) add(stats, `refused ${k}`, v);
  if (process.env.V) console.log(seed, problem ?? 'ok', Date.now === T ? '' : '', (Number(process.hrtime.bigint() - t0) / 1e9).toFixed(1), 's', clock.now, w.log.length); if (Number(process.hrtime.bigint() - started) / 1e9 > 340) { console.log('stopped by time after seed', seed); break; }
  add(totals, problem === null ? "ok" : problem.slice(0, 60));
  if (problem !== null && shown++ < 5) console.log(`seed ${seed}`, problem, JSON.stringify({ P, R, H, bound }), w.log.slice(-6).map((l) => l.slice(0, 200)), ingress(w) && w.ask(ingress(w).id, "populationBacklog"));
}
console.log(JSON.stringify({ totals, stats }, null, 1)); process.exit(0);
