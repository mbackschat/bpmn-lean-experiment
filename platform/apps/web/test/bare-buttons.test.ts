/**
 * The shared button of the UI kit holds its press to the click rule by itself, unless it says `everyPress`. That holds only while
 * no press with an effect goes past it: so no page draws a button of its own, takes the library's, or makes another element
 * pressable. A link may be pressed, since it leads somewhere. An element that only watches the presses of what is in it, as a
 * section that notes which of its tabs was chosen, says so with `data-watches-presses`: it may hear them on their way down
 * (`…Capture`) and the keys.
 *
 * The type of the button refuses what it can of this. This guard reads the rest: the elements of the page, and what is spread into
 * one of them or into the button, which therefore must be written out in the same file.
 *
 * Not read, since it takes going out of one's way: `export … from` and `import()` of the library, its other pressable parts,
 * `React.createElement` as a member, `cloneElement`, `addEventListener`, a link with an effect, a `role` or `type` that is not
 * written out, and a form or a field that sends by itself.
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
const pressHandler = /^on(?:Click|DoubleClick|AuxClick|ContextMenu|MouseDown|MouseUp|PointerDown|PointerUp|TouchStart|TouchEnd|KeyDown|KeyUp|KeyPress|Press(?:Start|End|Up|Change)?)(?:Capture)?$/u;
/** What an element that only watches presses may hear. */
const watchingHandler = /^on(?:Key\w+|\w+Capture)$/u;
const pressableInputs: ReadonlySet<unknown> = new Set(["button", "image", "reset", "submit"]);

type Node = Readonly<{
  type: string; name?: string; value?: unknown; kind?: string; operator?: string; computed?: boolean; source?: Node; callee?: Node; key?: Node; id?: Node; init?: Node;
  argument?: Node; consequent?: Node; alternate?: Node; left?: Node; right?: Node; local?: Node; imported?: Node;
  arguments?: readonly Node[]; properties?: readonly Node[]; specifiers?: readonly Node[]; declarations?: readonly Node[];
}>;
type Given = readonly (readonly [name: string, value: Node])[];

function visit(node: unknown, found: (node: Node) => void): void {
  if (Array.isArray(node)) for (const child of node) visit(child, found);
  else if (typeof node === "object" && node !== null) {
    if (typeof (node as Node).type === "string") found(node as Node);
    for (const child of Object.values(node)) visit(child, found);
  }
}

/** What a spread brings, as far as it is written out in the file; `null` where it cannot be read. */
function spreadOf(node: Node | undefined, constants: ReadonlyMap<string, Node>): Given | null {
  const both = (first: Node | undefined, second: Node | undefined): Given | null => {
    const [one, other] = [spreadOf(first, constants), spreadOf(second, constants)];
    return one === null || other === null ? null : [...one, ...other];
  };
  switch (node?.type) {
    case "ObjectExpression": return givenTo(node, constants);
    case "ConditionalExpression": return both(node.consequent, node.alternate);
    // What stands before `&&` spreads nothing where it is what comes out.
    case "LogicalExpression": return node.operator === "&&" ? spreadOf(node.right, constants) : both(node.left, node.right);
    case "Identifier": return spreadOf(constants.get(node.name!), constants);
    default: return null;
  }
}

/** The names and values of an object as written, or `null` where a part of it cannot be read. */
function givenTo(object: Node, constants: ReadonlyMap<string, Node>): Given | null {
  const parts = (object.properties ?? []).map((property): Given | null => property.type !== "Property" ? spreadOf(property.argument, constants)
    : property.computed === true ? null : [[String(property.key!.name ?? property.key!.value), property.value as Node]]);
  return parts.includes(null) ? null : parts.flatMap((part) => part!);
}

/** What in one source file can be pressed without the shared button, as the compiler reads it. */
async function pressesPastTheButton(file: string, source: string): Promise<readonly string[]> {
  const { code } = await transformWithEsbuild(source, file, { loader: file.endsWith(".tsx") ? "tsx" : "ts", jsx: "automatic" });
  const tree = parseAst(code);
  const constants = new Map<string, Node>();
  const buttons = new Set<string>();
  visit(tree, (node) => {
    if (node.type === "VariableDeclaration" && node.kind === "const") {
      for (const { id, init } of node.declarations ?? []) if (id?.type === "Identifier" && init !== undefined) constants.set(id.name!, init);
    }
    if (node.type === "ImportDeclaration" && /^(?:@bpmn-lean\/platform-ui-kit|\.\/button(?:\.js)?)$/u.test(String(node.source!.value))) {
      for (const { imported, local } of node.specifiers ?? []) if (imported?.name === "Button") buttons.add(local!.name!);
    }
  });
  const past: string[] = [];
  visit(tree, (node) => {
    if (node.type === "ImportDeclaration" && librarysButton.test(String(node.source!.value)) && file !== sharedButton) past.push(`${file} imports ${String(node.source!.value)}`);
    if (node.type !== "CallExpression" || !["jsx", "jsxs", "createElement"].includes(node.callee?.name ?? "")) return;
    const [element, object] = node.arguments ?? [];
    // An element of the page is named by a string; a component, which draws its own, by a name of the code.
    const isButton = element?.type === "Identifier" && buttons.has(element.name!);
    if (element?.type !== "Literal" && !isButton) return;
    const tag = isButton ? "Button" : String(element!.value);
    const properties = object?.type === "ObjectExpression" ? object.properties ?? [] : [];
    const spreads = properties.filter(({ type }) => type !== "Property").map(({ argument }) => spreadOf(argument, constants));
    if (spreads.includes(null) || (object !== undefined && object.type !== "ObjectExpression" && object.value !== null)) past.push(`${file} spreads into a ${isButton ? tag : `<${tag}>`} what cannot be read`);
    const spread = spreads.flatMap((read) => read ?? []);
    // The type of the button says what may be written at it. What is spread into it, the type does not see whole.
    if (isButton) {
      for (const [name] of spread) if (name.startsWith("on") || name === "everyPress") past.push(`${file} spreads ${name} into a Button`);
      return;
    }
    const given: Given = [...properties.filter(({ type }) => type === "Property").map((property) => [String(property.key!.name ?? property.key!.value), property.value as Node] as const), ...spread];
    const values = (name: string): readonly unknown[] => given.filter(([written]) => written === name).map(([, value]) => value.value);
    if (tag === "button") past.push(`${file} draws a <button>`);
    if (tag === "input" && values("type").some((type) => pressableInputs.has(type))) past.push(`${file} draws an <input> that is pressed`);
    if (values("role").includes("button")) past.push(`${file} gives a <${tag}> the role of a button`);
    const watches = given.some(([name]) => name === "data-watches-presses");
    const handlers = given.map(([name]) => name).filter((name) => pressHandler.test(name) && !(watches && watchingHandler.test(name)));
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

test("the guard sees a press handler and a spread that would go past the button", async () => {
  const past = async (element: string): Promise<string> => (await pressesPastTheButton("web/src/probe.tsx",
    `import { Button } from "@bpmn-lean/platform-ui-kit";\nexport const probe = ${element};`)).join("; ");
  for (const [element, told] of [
    ["<div onPointerUp={cancel} />", "presses a <div> by onPointerUp"],
    ["<div onTouchEnd={cancel} />", "presses a <div> by onTouchEnd"],
    ["<div onKeyDown={cancel} />", "presses a <div> by onKeyDown"],
    ["<section onClickCapture={cancel} />", "presses a <section> by onClickCapture"],
    ["<section data-watches-presses onClick={cancel} />", "presses a <section> by onClick"],
    ["<div {...{ onMouseDown: cancel }} />", "presses a <div> by onMouseDown"],
    [`<div {...(given ? {} : { role: "button" })} />`, "the role of a button"],
    ["<div {...given} />", "spreads into a <div> what cannot be read"],
    ["<Button {...given}>Go</Button>", "spreads into a Button what cannot be read"],
    ["<Button {...{ onPointerUp: cancel }}>Go</Button>", "spreads onPointerUp into a Button"],
    ["<Button {...(given && { everyPress: true })}>Go</Button>", "spreads everyPress into a Button"],
  ] as const) assert.ok((await past(element)).includes(told), `${element}: ${await past(element)}`);
  assert.equal(await past("<section data-watches-presses onClickCapture={see} onKeyDownCapture={see} />"), "");
  assert.equal(await past(`<Button {...(given ? { "aria-describedby": here } : {})}>Go</Button>`), "");
});
