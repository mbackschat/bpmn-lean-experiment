/** A process that has an extreme program admitted, as a server does, and says when that is under way. It would take far longer than its limit. */
import { setTimeout as pause } from "node:timers/promises";

import { meshed } from "../programs.ts";

const { AdmissionService, admissionLimits } =
  await import(new URL("../../../dist/admission-service.js", import.meta.url).href) as typeof import("../../../src/admission-service.ts");

const service = new AdmissionService({ ...admissionLimits, runMs: 2_500 });
await service.admit(await meshed(2, "First"), 30_000, () => undefined);
const checked = service.admit(await meshed(28, "Extreme"), 30_000, () => undefined);
// The process stands ready, so all that is left is to hand it the program.
await pause(1_000);
console.log("running");
await checked;
