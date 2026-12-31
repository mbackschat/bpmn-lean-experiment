import type { AdmissionOrder } from "../../../src/admission-process.ts";

/** Fills its heap until V8 ends the process: with one array far past the limit for a program with `atOnce`, otherwise bit by bit. */
process.on("message", ({ program }: AdmissionOrder) => {
  if ((JSON.parse(program) as { readonly atOnce?: true }).atOnce) "x".repeat(16_000_000).split("");
  const kept: object[] = [];
  for (;;) kept.push({ kept: kept.length });
});
