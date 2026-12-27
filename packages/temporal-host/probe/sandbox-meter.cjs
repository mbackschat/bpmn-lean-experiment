// One meter for every arm: wall time, this thread's CPU time, its time waiting for a CPU (Linux schedstat) and its GC pauses.
// Preloaded with --require it also runs in the SDK's workflow thread, where SF_RECORD makes it time each entry into the VM.
const fs = require("node:fs");
const vm = require("node:vm");
const { PerformanceObserver, performance } = require("node:perf_hooks");
const { isMainThread } = require("node:worker_threads");

const pauses = [];
new PerformanceObserver((list) => { for (const e of list.getEntries()) pauses.push([e.startTime, e.duration]); }).observe({ entryTypes: ["gc"] });
const waited = () => { try { return Number(fs.readFileSync("/proc/thread-self/schedstat", "utf8").split(" ")[1]) / 1e6; } catch { return null; } };
const read = () => { const c = process.threadCpuUsage(); return { wait: waited(), cpu: (c.user + c.system) / 1000, sys: c.system / 1000, wall: performance.now() }; };
const round = (n) => n === null ? null : Math.round(n * 10) / 10;
/** GC entries reach the observer after the measured code returned to the event loop. */
const settle = () => new Promise((done) => setTimeout(done, 20));

function between(a, b) {
  return { wallMs: round(b.wall - a.wall), cpuMs: round(b.cpu - a.cpu), sysMs: round(b.sys - a.sys), waitMs: a.wait === null ? null : round(b.wait - a.wait), from: a.wall, to: b.wall };
}
async function withGc({ from, to, ...rest }) {
  await settle();
  const own = pauses.filter(([at]) => at >= from && at <= to);
  return { ...rest, gcMs: round(own.reduce((sum, [, ms]) => sum + ms, 0)), gcs: own.length };
}
exports.meter = async (run) => {
  const a = read(); const value = await run(); const b = read();
  return { value, cost: await withGc(between(a, b)) };
};
exports.round = round;

if (!isMainThread && process.env.SF_RECORD) {
  const original = vm.Script.prototype.runInContext;
  vm.Script.prototype.runInContext = function (context, options) {
    const args = context.__temporal_args;
    const what = args === undefined ? "load" : String(args[1]);
    const jobs = what === "activate" ? args[2][0].jobs.map((job) => Object.keys(job).find((key) => job[key] != null)) : [];
    const a = read(); let failed = null;
    try { return original.call(this, context, options); } catch (error) { failed = error.code ?? String(error); throw error; } finally {
      const cost = between(a, read());
      if (cost.wallMs > 20 || failed !== null) {
        void withGc(cost).then((entry) => fs.appendFileSync(process.env.SF_RECORD, `${JSON.stringify({ what, jobs, failed, ...entry })}\n`));
      }
    }
  };
}
