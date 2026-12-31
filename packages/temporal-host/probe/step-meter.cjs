// Preloaded with --require, so that it also stands in the SDK's thread for Workflows. There it times each entry into the
// Workflow's context, which is what the SDK bounds at 5 s, and writes the ones of 20 ms and more, and every failed one, to STEP_RECORD.
// While the file STEP_RECORD.gc exists, the next entry is followed by a collection and the size of the thread's heap.
const fs = require("node:fs");
const vm = require("node:vm");
const { isMainThread } = require("node:worker_threads");

const record = process.env.STEP_RECORD;
if (!isMainThread && record) {
  const original = vm.Script.prototype.runInContext;
  const waited = () => { try { return Number(fs.readFileSync("/proc/thread-self/schedstat", "utf8").split(" ")[1]) / 1e6; } catch { return 0; } };
  const write = (entry) => fs.appendFileSync(record, `${JSON.stringify(entry)}\n`);
  vm.Script.prototype.runInContext = function (context, options) {
    const args = context.__temporal_args;
    const what = args === undefined ? "load" : String(args[1]);
    const jobs = (what === "activate" ? args[2][0].jobs : []).map((job) => Object.keys(job).find((key) => job[key] != null));
    const [cpu, wait, at] = [process.threadCpuUsage(), waited(), performance.now()];
    let failed;
    try { return original.call(this, context, options); } catch (error) { failed = error.code ?? String(error); throw error; } finally {
      const [ms, used] = [performance.now() - at, process.threadCpuUsage(cpu)];
      if (ms >= 20 || failed !== undefined) {
        write({ what, jobs: jobs.join("+"), ms: Math.round(ms), cpuMs: Math.round((used.user + used.system) / 1000), waitMs: Math.round(waited() - wait), limit: options?.timeout, ...(failed === undefined ? {} : { failed }) });
      }
      if (fs.existsSync(`${record}.gc`)) {
        fs.rmSync(`${record}.gc`);
        global.gc?.();
        write({ what: "heap", heapMB: Math.round(process.memoryUsage().heapUsed / 1e6) });
      }
    }
  };
}
