/**
 * The evaluation distribution's `bpmn-worker` process (`Dockerfile` target `bpmn-worker`); `evaluation-worker.ts` owns
 * the behaviour, so a test can import it without starting a Worker.
 */
import { runEvaluationWorkerCommand } from "./evaluation-worker.js";

try {
  await runEvaluationWorkerCommand(process.env, process.argv.slice(2));
} catch (error) {
  // The message may quote the server's address and its name, but no file's content or path, so it is safe to print.
  process.stderr.write(`Evaluation BPMN Worker failed: ${error instanceof Error ? error.message : String(error)}\n`);
  // A failed Worker may never end (TD-009, `docs/TEMPORAL-DEFECTS-LEDGER.md`), and its native part keeps the process alive.
  process.exit(1);
}
