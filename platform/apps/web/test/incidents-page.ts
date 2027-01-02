import { fileURLToPath } from "node:url";

import type { ComponentType } from "react";
import { build } from "vite";

/** The Incidents page without the detail of one incident, whose diagram needs a browser. */
export async function loadIncidentsPage(): Promise<Readonly<Record<"IncidentsOverview" | "IncidentsPanel", ComponentType<Record<string, unknown>>>>> {
  const dependencies = ["react/jsx-runtime", "react", "@bpmn-lean/platform-contracts", "@bpmn-lean/platform-ui-kit"] as const;
  const detail = /incident-detail-load/u;
  const built = await build({
    configFile: false,
    logLevel: "silent",
    build: {
      minify: false,
      ssr: fileURLToPath(new URL("../src/incidents-panel.tsx", import.meta.url)),
      target: "esnext",
      write: false,
      rollupOptions: { external: (id) => dependencies.includes(id as typeof dependencies[number]) || detail.test(id) },
    },
  });
  if (Array.isArray(built) || !("output" in built)) throw new Error("Unexpected Incidents page build result.");
  const chunk = built.output.find((entry) => entry.type === "chunk");
  if (chunk === undefined) throw new Error("The Incidents page test bundle is missing.");
  let runnable = chunk.code.replaceAll(/import \{ ([\w, ]+) \} from ['"]([^'"]+)['"];/gu, (statement, names: string, source: string) =>
    detail.test(source) ? names.split(", ").map((name) => `class ${name} { static Current = "current"; load() {} clear() {} }`).join("") : statement);
  for (const dependency of dependencies) {
    for (const quote of ["'", '"']) {
      runnable = runnable.replaceAll(`${quote}${dependency}${quote}`, JSON.stringify(import.meta.resolve(dependency)));
    }
  }
  return await import(`data:text/javascript;base64,${Buffer.from(runnable).toString("base64")}`) as Awaited<ReturnType<typeof loadIncidentsPage>>;
}
