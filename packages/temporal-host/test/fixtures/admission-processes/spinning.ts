import type { AdmissionOrder, AdmissionReply } from "../../../src/admission-process.ts";

/** Never ends the admission of a program with `spin`, and admits every other one at once; one with `tell` gets the number of its process as a refusal. */
process.on("message", ({ program }: AdmissionOrder) => {
  const { spin, tell } = JSON.parse(program) as { readonly spin?: number; readonly tell?: number };
  if (spin !== undefined) for (;;);
  const refusals = tell === undefined ? [] : [{ code: String(process.pid) }];
  process.send?.({ answer: { refusals, skipped: [] } } as unknown as AdmissionReply);
});
