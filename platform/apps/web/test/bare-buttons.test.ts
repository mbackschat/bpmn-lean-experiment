/**
 * The shared button of the UI kit holds its press to the click rule by itself, unless it says `everyPress`. That holds only while
 * no press with an effect goes past it: so no page draws a button of its own, takes the library's, or makes another element
 * pressable. A link may be pressed, since it leads somewhere.
 */
import assert from "node:assert/strict";
import { readdir, readFile } from "node:fs/promises";
import { test } from "node:test";
import { fileURLToPath } from "node:url";

import { parseAst, transformWithEsbuild } from "vite";

const roots = ["../src/", "../../../ui-kit/src/"].map((root) => fileURLToPath(new URL(root, import.meta.url)));
/** The one place that may take the library's button. */
const sharedButton = "ui-kit/src/button.tsx";
const librarysButton = /^(?:react-aria-components(?:\/Button)?|react-aria(?:\/.*)?|@react-aria\/.*)$/u;
const pressHandlers = ["onClick", "onDoubleClick", "onMouseDown", "onMouseUp", "onPointerDown", "onPointerUp", "onPress"];
const pressableInputs: ReadonlySet<unknown> = new Set(["button", "image", "reset", "submit"]);

type Node = Readonly<{ type: string; name?: string; value?: unknown; source?: Node; callee?: Node; arguments?: readonly Node[]; properties?: readonly Node[]; key?: Node }>;

function visit(node: unknown, found: (node: Node) => void): void {
  if (Array.isArray(node)) for (const child of node) visit(child, found);
  else if (typeof node === "object" && node !== null) {
    if (typeof (node as Node).type === "string") found(node as Node);
    for (const child of Object.values(node)) visit(child, found);
  }
}

/** What in one source file can be pressed without the shared button, as the compiler reads it. */
async function pressesPastTheButton(file: string, source: string): Promise<readonly string[]> {
  const { code } = await transformWithEsbuild(source, file, { loader: file.endsWith(".tsx") ? "tsx" : "ts", jsx: "automatic" });
  const past: string[] = [];
  visit(parseAst(code), (node) => {
    if (node.type === "ImportDeclaration" && librarysButton.test(String(node.source!.value)) && file !== sharedButton) past.push(`${file} imports ${String(node.source!.value)}`);
    if (node.type !== "CallExpression" || !["jsx", "jsxs", "createElement"].includes(node.callee?.name ?? "")) return;
    const [element, given] = node.arguments ?? [];
    // An element of the page is named by a string; a component, which draws its own, by a name of the code.
    if (element?.type !== "Literal") return;
    const tag = String(element.value);
    const properties = new Map((given?.properties ?? []).flatMap((property) => property.type === "Property"
      ? [[String(property.key!.name ?? property.key!.value), property.value as Node] as const] : []));
    if (tag === "button") past.push(`${file} draws a <button>`);
    if (tag === "input" && pressableInputs.has(properties.get("type")?.value)) past.push(`${file} draws an <input> that is pressed`);
    if (properties.get("role")?.value === "button") past.push(`${file} gives a <${tag}> the role of a button`);
    const handlers = pressHandlers.filter((name) => properties.has(name));
    if (tag !== "a" && handlers.length > 0) past.push(`${file} presses a <${tag}> by ${handlers.join(" and ")}`);
  });
  return past;
}

test("nothing with an effect is pressed past the shared button", async () => {
  const past: string[] = [];
  for (const root of roots) {
    const names = (await readdir(root, { recursive: true })).filter((name) => /\.tsx?$/u.test(name) && !name.endsWith(".d.ts"));
    assert.ok(names.length > 5, `${root} holds the sources`);
    for (const name of names) {
      const file = `${root.split("/platform/").at(-1)!}${name}`.replace(/^apps\//u, "");
      past.push(...await pressesPastTheButton(file, await readFile(`${root}${name}`, "utf8")));
    }
  }
  assert.deepEqual(past, []);
});
