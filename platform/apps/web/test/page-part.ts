import { fileURLToPath } from "node:url";

import { isValidElement } from "react";
import type { ReactNode } from "react";
import { build } from "vite";

const dependencies = ["react/jsx-runtime", "react", "@bpmn-lean/platform-contracts", "@bpmn-lean/platform-ui-kit", "@tanstack/react-query", "@tanstack/react-router"] as const;

/** The properties of every element in `node`, from the outside in. */
export function propsOf(node: ReactNode): readonly object[] {
  return Array.isArray(node) ? node.flatMap(propsOf) : isValidElement<Readonly<{ children?: ReactNode }>>(node) ? [node.props, ...propsOf(node.props.children)] : [];
}

/** What a file of the page's source exports, with its styles and markup built as for the browser. */
export async function loadPart<Part>(file: string): Promise<Part> {
  const built = await build({
    configFile: false, logLevel: "silent",
    build: {
      minify: false, ssr: fileURLToPath(new URL(`../src/${file}`, import.meta.url)), target: "esnext", write: false,
      rollupOptions: { external: (id) => id.endsWith("/definitions-api.ts") || dependencies.includes(id as typeof dependencies[number]) },
    },
  });
  if (Array.isArray(built) || !("output" in built)) throw new Error("Unexpected build result of the page's part.");
  const chunk = built.output.find((entry) => entry.type === "chunk");
  if (chunk === undefined) throw new Error("The bundle of the page's part is missing.");
  // The part knows an error of the platform by its class, which is this test's own one only if both take it from the source.
  let runnable = chunk.code.replaceAll(/["'][^"'\n]*\/definitions-api\.ts["']/gu, JSON.stringify(import.meta.resolve("../src/definitions-api.ts")));
  for (const dependency of dependencies) for (const quote of ["'", '"']) {
    runnable = runnable.replaceAll(`${quote}${dependency}${quote}`, JSON.stringify(import.meta.resolve(dependency)));
  }
  return await import(`data:text/javascript;base64,${Buffer.from(runnable).toString("base64")}`) as Part;
}
