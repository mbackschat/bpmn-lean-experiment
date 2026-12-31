/** Part of a measurement, never merged: writes the Workflow bundle of the compiled packages as they are to the file named, so that one job can run several. */
import { writeFile } from "node:fs/promises";

const { loadWorkflowBundle } = await import(new URL("../dist/worker.js", import.meta.url).href) as typeof import("../src/worker.ts");
const file = process.argv[2];
if (file === undefined) throw new Error("name the file to write");
await writeFile(file, JSON.stringify(await loadWorkflowBundle()));
